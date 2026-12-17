#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Run independent read-only post-build Lean checks in parallel with a memory budget.

After `lake build` finishes, CI and `scripts/full_check.py` run a suite of read-only
post-build audits against the compiled `.olean`/`.ilean` outputs. Running them serially
takes ~8 minutes on GitHub-hosted pull-request runners and ~3.7 minutes on merge-group
runners. This orchestrator schedules the event-appropriate subset longest-first (LPT)
under both a worker cap and an estimated private-RSS memory budget so heavy `.olean`
scanners overlap safely without exhausting RAM, buffers each subprocess's output to
prevent interleaving, preserves GitHub Actions `::notice` annotations and exact
exit-code gating, and tears down active process groups on cancellation.

Usage: python3 -B scripts/ci/run_post_build.py [--base REF] [--event EVENT]
           [--workers N] [--memory-budget-gib N]
Exit status: 0 when every selected check succeeds, 1 otherwise.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from dataclasses import dataclass
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading
import time
from typing import Sequence, TextIO

ROOT = Path(__file__).resolve().parents[2]
KNOWN_EVENTS = frozenset({"pull_request", "merge_group", "push", "workflow_dispatch", "local"})
ALL_EVENTS = KNOWN_EVENTS
NON_PUSH_EVENTS = frozenset({"pull_request", "merge_group", "workflow_dispatch", "local"})
PR_AND_LOCAL = frozenset({"pull_request", "local"})
PR_MG_AND_LOCAL = frozenset({"pull_request", "merge_group", "local"})
NON_PR_CI_EVENTS = frozenset({"merge_group", "push", "workflow_dispatch"})
BASE_PLACEHOLDER = "{BASE}"


@dataclass(frozen=True)
class Check:
    """One read-only post-build check managed by the parallel runner."""

    name: str
    command: tuple[str, ...]
    events: frozenset[str]
    needs_base: bool = False
    memory_weight_gib: int = 1
    est_seconds: int = 10


# Canonical order matches the former serial sequence in `.github/workflows/lean_action_ci.yml`
# and `scripts/full_check.py` so deterministic output replay stays familiar to contributors.
CHECKS: tuple[Check, ...] = (
    Check(
        name="Tidy statement ratchet",
        command=("python3", "-B", "scripts/check_tidy_surface.py", "--no-build-check"),
        events=ALL_EVENTS,
        memory_weight_gib=1,
        est_seconds=65,
    ),
    Check(
        name="Security premise report (changed modules)",
        command=(
            "python3", "-B", "scripts/check_security_premises.py",
            "--base", BASE_PLACEHOLDER, "--advisory", "--no-build-check",
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=3,
        est_seconds=83,
    ),
    Check(
        name="Reduction witness ratchet (changed modules)",
        command=(
            "python3", "-B", "scripts/check_reduction_witnesses.py",
            "--base", BASE_PLACEHOLDER, "--no-build-check",
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=3,
        est_seconds=91,
    ),
    Check(
        name="Named assumptions (whole library)",
        command=("python3", "-B", "scripts/check_hardness_assumptions.py", "--no-build-check"),
        events=NON_PUSH_EVENTS,
        memory_weight_gib=3,
        est_seconds=80,
    ),
    Check(
        name="Result registry references",
        command=("python3", "-B", "scripts/results_registry.py", "--compiled"),
        events=ALL_EVENTS,
        memory_weight_gib=1,
        est_seconds=33,
    ),
    Check(
        name="Changed-file lints",
        command=(
            "python3", "-B", "scripts/check_changed_files.py",
            "--base", BASE_PLACEHOLDER, "--no-build-check",
        ),
        events=PR_MG_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=1,
        est_seconds=40,
    ),
    Check(
        name="Dead code (changed files)",
        command=(
            "python3", "-B", "scripts/frontier_lint.py",
            "dead-code", "--base", BASE_PLACEHOLDER,
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=1,
        est_seconds=8,
    ),
    Check(
        name="Projection chain ratchet (changed modules)",
        command=(
            "python3", "-B", "scripts/frontier_lint.py",
            "projections", "--base", BASE_PLACEHOLDER,
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=1,
        est_seconds=1,
    ),
    Check(
        name="Projection chain report",
        command=("python3", "-B", "scripts/frontier_lint.py", "projections", "--report"),
        events=NON_PR_CI_EVENTS,
        memory_weight_gib=1,
        est_seconds=16,
    ),
    Check(
        name="checkInitImports",
        command=("lake", "exe", "checkInitImports"),
        events=ALL_EVENTS,
        memory_weight_gib=3,
        est_seconds=31,
    ),
)


@dataclass(frozen=True)
class CheckResult:
    name: str
    command: tuple[str, ...]
    returncode: int
    duration: float
    stdout: str
    stderr: str


def normalize_event(event: str | None = None) -> str:
    """Resolve the active execution mode (`local` outside CI; fail-closed on unknown CI events)."""
    raw = (event if event is not None else os.environ.get("GITHUB_EVENT_NAME", "")).strip()
    if not raw:
        return "local"
    if raw in KNOWN_EVENTS:
        return raw
    # Unknown CI events match the former `!= 'pull_request'` / `!= 'push'` workflow predicates.
    return "workflow_dispatch"


def detect_total_memory_gib(meminfo_path: Path = Path("/proc/meminfo")) -> float | None:
    """Read host total RAM in GiB from `/proc/meminfo`, or return `None` when unavailable."""
    try:
        for line in meminfo_path.read_text(encoding="utf-8").splitlines():
            if line.startswith("MemTotal:"):
                fields = line.split()
                if len(fields) >= 2:
                    return int(fields[1]) / (1024 * 1024)
    except (OSError, ValueError):
        return None
    return None


def _env_positive_int(name: str) -> int | None:
    raw = os.environ.get(name, "").strip()
    if not raw:
        return None
    try:
        value = int(raw)
    except ValueError as exc:
        raise ValueError(f"{name} must be a positive integer, got {raw!r}") from exc
    if value < 1:
        raise ValueError(f"{name} must be at least 1, got {value}")
    return value


def default_workers() -> int:
    override = _env_positive_int("POST_BUILD_WORKERS")
    if override is not None:
        return override
    return min(os.cpu_count() or 4, 8)


def default_memory_budget_gib(meminfo_path: Path = Path("/proc/meminfo")) -> int:
    """Reserve ~35% of host RAM for the OS page cache and kernel overhead."""
    override = _env_positive_int("POST_BUILD_MEMORY_BUDGET_GIB")
    if override is not None:
        return override
    total = detect_total_memory_gib(meminfo_path)
    if total is None:
        return 10
    return max(3, int(total * 0.65))


def select_checks(
    event: str | None,
    base: str | None,
    checks: Sequence[Check] = CHECKS,
) -> list[tuple[Check, tuple[str, ...]]]:
    """Select the checks for `event` and substitute `{BASE}` into each base-comparing command."""
    mode = normalize_event(event)
    base_str = (base or "").strip()
    selected: list[tuple[Check, tuple[str, ...]]] = []
    for check in checks:
        if mode not in check.events:
            continue
        if check.needs_base and not base_str:
            raise ValueError(f"{check.name!r} requires a non-empty --base for event {mode!r}")
        resolved = tuple(base_str if token == BASE_PLACEHOLDER else token for token in check.command)
        selected.append((check, resolved))
    return selected


def _exec_argv(command: tuple[str, ...]) -> list[str]:
    if command and command[0] == "python3":
        return [sys.executable, *command[1:]]
    return list(command)


def _terminate_process_group(proc: subprocess.Popen[str]) -> None:
    if proc.poll() is not None:
        return
    try:
        if os.name == "posix":
            os.killpg(proc.pid, signal.SIGTERM)
        else:
            proc.terminate()
    except OSError:
        return
    try:
        proc.wait(timeout=2)
    except subprocess.TimeoutExpired:
        try:
            if os.name == "posix":
                os.killpg(proc.pid, signal.SIGKILL)
            else:
                proc.kill()
        except OSError:
            pass


def _run_one(
    check: Check,
    command: tuple[str, ...],
    root: Path,
    active_lock: threading.Lock,
    active_procs: set[subprocess.Popen[str]],
    cancelled: threading.Event,
) -> CheckResult:
    if cancelled.is_set():
        return CheckResult(check.name, command, 130, 0.0, "", "cancelled before start\n")
    started = time.monotonic()
    popen_kwargs: dict[str, object] = {
        "cwd": root,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "text": True,
        "encoding": "utf-8",
        "errors": "replace",
    }
    if os.name == "posix":
        popen_kwargs["start_new_session"] = True
    proc = subprocess.Popen(_exec_argv(command), **popen_kwargs)
    with active_lock:
        active_procs.add(proc)
        should_cancel = cancelled.is_set()
    if should_cancel:
        _terminate_process_group(proc)
    try:
        stdout, stderr = proc.communicate()
    finally:
        with active_lock:
            active_procs.discard(proc)
    duration = time.monotonic() - started
    return CheckResult(
        name=check.name,
        command=command,
        returncode=proc.returncode,
        duration=duration,
        stdout=stdout,
        stderr=stderr,
    )


def _write_block(stream: TextIO, text: str) -> None:
    if not text:
        return
    stream.write(text)
    if not text.endswith("\n"):
        stream.write("\n")


def run_checks(
    selected: Sequence[tuple[Check, tuple[str, ...]]],
    *,
    workers: int | None = None,
    memory_budget_gib: int | None = None,
    root: Path = ROOT,
    github_actions: bool | None = None,
    out: TextIO = sys.stdout,
    err: TextIO = sys.stderr,
) -> int:
    """Execute `selected` checks in parallel under worker and memory budgets."""
    if not selected:
        err.write("run_post_build: no checks selected\n")
        return 1

    max_workers = max(1, min(workers if workers is not None else default_workers(), len(selected)))
    budget = max(1, memory_budget_gib if memory_budget_gib is not None else default_memory_budget_gib())
    in_gha = (
        github_actions
        if github_actions is not None
        else os.environ.get("GITHUB_ACTIONS") == "true"
    )

    pending = sorted(
        range(len(selected)),
        key=lambda idx: (-selected[idx][0].est_seconds, -selected[idx][0].memory_weight_gib, idx),
    )
    active_lock = threading.Lock()
    active_procs: set[subprocess.Popen[str]] = set()
    cancelled = threading.Event()

    def terminate_all() -> None:
        cancelled.set()
        with active_lock:
            snapshot = list(active_procs)
        for proc in snapshot:
            _terminate_process_group(proc)

    installed_handlers: list[tuple[int, object]] = []
    if threading.current_thread() is threading.main_thread():
        def handle_signal(signum: int, _frame: object) -> None:
            terminate_all()
            raise KeyboardInterrupt(f"terminated by signal {signum}")

        for sig_name in ("SIGTERM", "SIGINT"):
            sig = getattr(signal, sig_name, None)
            if sig is not None:
                installed_handlers.append((sig, signal.getsignal(sig)))
                signal.signal(sig, handle_signal)

    started = time.monotonic()
    results: dict[int, CheckResult] = {}
    running: dict[Future[CheckResult], int] = {}
    used_mem = 0

    try:
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            while pending or running:
                while len(running) < max_workers and pending:
                    admit_pos = next(
                        (
                            pos
                            for pos, idx in enumerate(pending)
                            if used_mem + selected[idx][0].memory_weight_gib <= budget
                            or not running
                        ),
                        None,
                    )
                    if admit_pos is None:
                        break
                    idx = pending.pop(admit_pos)
                    check, command = selected[idx]
                    used_mem += check.memory_weight_gib
                    fut = pool.submit(
                        _run_one, check, command, root, active_lock, active_procs, cancelled
                    )
                    running[fut] = idx
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for fut in done:
                    idx = running.pop(fut)
                    used_mem -= selected[idx][0].memory_weight_gib
                    res = fut.result()
                    results[idx] = res
                    if res.returncode == 0:
                        out.write(f"ok   {res.duration:6.2f}s  {res.name}\n")
                    else:
                        out.write(
                            f"FAIL {res.duration:6.2f}s  {res.name} (exit {res.returncode})\n"
                        )
                    out.flush()
    except KeyboardInterrupt:
        terminate_all()
        raise
    finally:
        for sig, previous in installed_handlers:
            signal.signal(sig, previous)

    wall = time.monotonic() - started
    ordered = [results[idx] for idx in range(len(selected))]
    failures = [res for res in ordered if res.returncode != 0]

    for res in ordered:
        if res.returncode == 0:
            if in_gha:
                out.write(f"::group::{res.name} ({res.duration:.2f}s)\n")
                _write_block(out, res.stdout)
                _write_block(out, res.stderr)
                out.write("::endgroup::\n")
            elif res.stdout.strip() or res.stderr.strip():
                out.write(f"--- {res.name} ({res.duration:.2f}s) ---\n")
                _write_block(out, res.stdout)
                _write_block(out, res.stderr)
        else:
            err.write(
                f"\n=== FAIL: {res.name} (exit {res.returncode}, {res.duration:.2f}s) ===\n"
            )
            _write_block(err, res.stdout)
            _write_block(err, res.stderr)
            if in_gha:
                for line in res.stdout.splitlines():
                    if line.startswith(("::notice", "::warning", "::error")):
                        out.write(line + "\n")
                out.write(
                    f"::error title={res.name} failed::"
                    f"Check exited with status {res.returncode}; see the Post-build audits log.\n"
                )
    out.flush()
    err.flush()

    cpu_sum = sum(res.duration for res in ordered)
    out.write(
        f"\nRan {len(ordered)} post-build check(s) in {wall:.2f}s "
        f"(serial sum {cpu_sum:.2f}s, {max_workers} worker(s), {budget} GiB budget): "
        f"{len(ordered) - len(failures)} ok, {len(failures)} failed.\n"
    )
    out.flush()
    return 1 if failures else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--base",
        default="",
        help="comparison commit/ref passed to changed-module checks (empty allowed on push/dispatch)",
    )
    parser.add_argument(
        "--event",
        default=None,
        help="event name override (default: $GITHUB_EVENT_NAME, or `local` when unset)",
    )
    parser.add_argument(
        "-j",
        "--workers",
        type=int,
        default=None,
        help="maximum parallel check subprocesses (default: min(cpus, 8))",
    )
    parser.add_argument(
        "--memory-budget-gib",
        type=int,
        default=None,
        help="private-RSS scheduling budget in GiB (default: ~65%% of MemTotal)",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root working directory",
    )
    args = parser.parse_args(argv)
    if args.workers is not None and args.workers < 1:
        parser.error("--workers must be at least 1")
    if args.memory_budget_gib is not None and args.memory_budget_gib < 1:
        parser.error("--memory-budget-gib must be at least 1")
    try:
        selected = select_checks(args.event, args.base)
        workers = args.workers if args.workers is not None else default_workers()
        budget = (
            args.memory_budget_gib
            if args.memory_budget_gib is not None
            else default_memory_budget_gib()
        )
    except ValueError as exc:
        print(f"run_post_build: {exc}", file=sys.stderr)
        return 1
    return run_checks(
        selected,
        workers=workers,
        memory_budget_gib=budget,
        root=args.root.resolve(),
    )


if __name__ == "__main__":
    raise SystemExit(main())
