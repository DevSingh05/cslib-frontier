# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for scripts/ci/run_post_build.py."""

from __future__ import annotations

import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from scripts.ci import run_post_build as runner


class SelectChecksTests(unittest.TestCase):
    def test_event_selection_matches_ci_matrix(self) -> None:
        pr = [c.name for c, _ in runner.select_checks("pull_request", "deadbeef")]
        mg = [c.name for c, _ in runner.select_checks("merge_group", "deadbeef")]
        push = [c.name for c, _ in runner.select_checks("push", "")]
        dispatch = [c.name for c, _ in runner.select_checks("workflow_dispatch", "")]
        unknown = [c.name for c, _ in runner.select_checks("schedule", "")]
        local = [c.name for c, _ in runner.select_checks("local", "origin/main")]

        expected_pr_and_local = [
            "Tidy statement ratchet",
            "Security premise report (changed modules)",
            "Reduction witness ratchet (changed modules)",
            "Named assumptions (whole library)",
            "Result registry references",
            "Changed-file lints",
            "Dead code (changed files)",
            "Projection chain ratchet (changed modules)",
            "checkInitImports",
        ]
        self.assertEqual(pr, expected_pr_and_local)
        self.assertEqual(local, expected_pr_and_local)
        self.assertEqual(
            mg,
            [
                "Tidy statement ratchet",
                "Named assumptions (whole library)",
                "Result registry references",
                "Changed-file lints",
                "Projection chain report",
                "checkInitImports",
            ],
        )
        self.assertEqual(
            push,
            [
                "Tidy statement ratchet",
                "Result registry references",
                "Projection chain report",
                "checkInitImports",
            ],
        )
        expected_dispatch = [
            "Tidy statement ratchet",
            "Named assumptions (whole library)",
            "Result registry references",
            "Projection chain report",
            "checkInitImports",
        ]
        self.assertEqual(dispatch, expected_dispatch)
        self.assertEqual(unknown, expected_dispatch)

    def test_base_substitution_and_fail_closed_when_missing(self) -> None:
        selected = dict(
            (check.name, cmd)
            for check, cmd in runner.select_checks("pull_request", "abc1234")
        )
        self.assertIn("abc1234", selected["Security premise report (changed modules)"])
        self.assertIn("abc1234", selected["Reduction witness ratchet (changed modules)"])
        self.assertIn("abc1234", selected["Changed-file lints"])
        self.assertIn("abc1234", selected["Dead code (changed files)"])
        self.assertIn("abc1234", selected["Projection chain ratchet (changed modules)"])
        for cmd in selected.values():
            self.assertNotIn(runner.BASE_PLACEHOLDER, cmd)

        for event in ("pull_request", "merge_group", "local"):
            with self.subTest(event=event):
                with self.assertRaisesRegex(ValueError, "non-empty --base"):
                    runner.select_checks(event, "")

    def test_normalize_event_reads_environment_when_unspecified(self) -> None:
        with patch.dict(os.environ, {}, clear=True):
            self.assertEqual(runner.normalize_event(None), "local")
        with patch.dict(os.environ, {"GITHUB_EVENT_NAME": "merge_group"}, clear=True):
            self.assertEqual(runner.normalize_event(None), "merge_group")
        with patch.dict(os.environ, {"GITHUB_EVENT_NAME": "repository_dispatch"}, clear=True):
            self.assertEqual(runner.normalize_event(None), "workflow_dispatch")


class BudgetAndConfigTests(unittest.TestCase):
    def test_detect_total_memory_and_default_budget(self) -> None:
        with tempfile.TemporaryDirectory(prefix="post-build-mem-") as tmp:
            mem16 = Path(tmp) / "mem16"
            mem16.write_text("MemTotal:       16384000 kB\nMemFree: 8000000 kB\n", encoding="utf-8")
            mem32 = Path(tmp) / "mem32"
            mem32.write_text("MemTotal:       32768000 kB\n", encoding="utf-8")
            with patch.dict(os.environ, {}, clear=True):
                self.assertEqual(runner.default_memory_budget_gib(mem16), 10)
                self.assertEqual(runner.default_memory_budget_gib(mem32), 20)
                self.assertEqual(runner.default_memory_budget_gib(Path(tmp) / "missing"), 10)
            with patch.dict(os.environ, {"POST_BUILD_MEMORY_BUDGET_GIB": "14"}, clear=True):
                self.assertEqual(runner.default_memory_budget_gib(mem16), 14)
            with patch.dict(os.environ, {"POST_BUILD_MEMORY_BUDGET_GIB": "0"}, clear=True):
                with self.assertRaises(ValueError):
                    runner.default_memory_budget_gib(mem16)


class SchedulerTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="run-post-build-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def _py(self, code: str) -> tuple[str, ...]:
        return ("python3", "-c", code)

    def test_parallel_execution_preserves_canonical_order_and_annotations(self) -> None:
        checks = (
            (
                runner.Check("first", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10),
                self._py(
                    "import time; time.sleep(0.15); "
                    "print('first-ok'); print('::notice title=First::found')"
                ),
            ),
            (
                runner.Check("second", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=20),
                self._py("import time; time.sleep(0.05); print('second-ok')"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        started = time.monotonic()
        code = runner.run_checks(
            checks, workers=2, memory_budget_gib=4, root=self.root,
            github_actions=True, out=out, err=err,
        )
        elapsed = time.monotonic() - started
        self.assertEqual(code, 0)
        self.assertEqual(err.getvalue(), "")
        stdout = out.getvalue()
        # Both ran concurrently; canonical replay emits `first` group before `second` group.
        self.assertLess(elapsed, 0.5)
        self.assertIn("::group::first (", stdout)
        self.assertIn("::notice title=First::found\n", stdout)
        self.assertIn("::group::second (", stdout)
        self.assertLess(stdout.index("::group::first ("), stdout.index("::group::second ("))
        self.assertIn("2 ok, 0 failed.", stdout)

    def test_memory_budget_prevents_overcommitting_heavy_checks(self) -> None:
        log = self.root / "events.log"
        # Two 3 GiB checks cannot overlap under a 4 GiB budget; a 1 GiB check may overlap one.
        script = (
            "import fcntl, os, sys, time\n"
            "name, dur, log_path = sys.argv[1], float(sys.argv[2]), sys.argv[3]\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'start {name}\\n')\n"
            "    fh.flush()\n"
            "time.sleep(dur)\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'end {name}\\n')\n"
            "    fh.flush()\n"
        )
        checks = (
            (
                runner.Check("heavy-a", (), runner.ALL_EVENTS, memory_weight_gib=3, est_seconds=30),
                ("python3", "-c", script, "heavy-a", "0.2", str(log)),
            ),
            (
                runner.Check("heavy-b", (), runner.ALL_EVENTS, memory_weight_gib=3, est_seconds=25),
                ("python3", "-c", script, "heavy-b", "0.2", str(log)),
            ),
            (
                runner.Check("light", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10),
                ("python3", "-c", script, "light", "0.15", str(log)),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=3, memory_budget_gib=4, root=self.root,
            github_actions=False, out=out, err=err,
        )
        self.assertEqual(code, 0, err.getvalue())
        events = log.read_text(encoding="utf-8").splitlines()
        # `heavy-a` and `heavy-b` must never be active concurrently.
        active: set[str] = set()
        saw_heavy_and_light = False
        for line in events:
            action, name = line.split(" ", 1)
            if action == "start":
                active.add(name)
                self.assertFalse({"heavy-a", "heavy-b"}.issubset(active), events)
                if "light" in active and ("heavy-a" in active or "heavy-b" in active):
                    saw_heavy_and_light = True
            else:
                active.remove(name)
        self.assertTrue(saw_heavy_and_light, events)

    def test_single_oversized_check_still_makes_progress(self) -> None:
        checks = (
            (
                runner.Check("giant", (), runner.ALL_EVENTS, memory_weight_gib=12, est_seconds=10),
                self._py("print('ran-giant')"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=2, memory_budget_gib=3, root=self.root,
            github_actions=False, out=out, err=err,
        )
        self.assertEqual(code, 0)
        self.assertIn("ran-giant", out.getvalue())

    def test_failure_runs_all_checks_and_surfaces_annotations_and_stderr(self) -> None:
        checks = (
            (
                runner.Check("failing", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=20),
                self._py(
                    "import sys; print('::notice title=Elsewhere::1 diff'); "
                    "print('boom-err', file=sys.stderr); sys.exit(2)"
                ),
            ),
            (
                runner.Check("passing", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10),
                self._py("print('still-ran')"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=2, memory_budget_gib=4, root=self.root,
            github_actions=True, out=out, err=err,
        )
        self.assertEqual(code, 1)
        stdout, stderr = out.getvalue(), err.getvalue()
        self.assertIn("FAIL", stdout)
        self.assertIn("ok   ", stdout)
        self.assertIn("1 ok, 1 failed.", stdout)
        self.assertIn("::notice title=Elsewhere::1 diff\n", stdout)
        self.assertIn("::error title=failing failed::", stdout)
        self.assertIn("still-ran", stdout)
        self.assertIn("=== FAIL: failing (exit 2,", stderr)
        self.assertIn("boom-err", stderr)

    def test_main_rejects_missing_base_on_pull_request(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", str(runner.ROOT / "scripts/ci/run_post_build.py"),
             "--event", "pull_request", "--base", ""],
            capture_output=True, text=True,
        )
        self.assertEqual(proc.returncode, 1)
        self.assertIn("non-empty --base", proc.stderr)


if __name__ == "__main__":
    unittest.main()
