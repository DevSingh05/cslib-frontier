/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram

/-!
# Counter programs with calls

Counter programs (`Turing.CounterProgram`) keep a constant number of counters. Here procedures over
the same registers and expressions (`Turing.CounterProgram.Expr`) also call each other, recursively,
so the number of stored registers grows with the depth of the calls. One machine runs every such
program (`Turing.CounterProgram.WithCalls.computableInSpace`). Composing procedures is a call
inside one program, so there is a single encoding of the call stack. A proof about a program does
not see that encoding: it bounds the encoded registers of each procedure, and a call charges those
of the caller.

A procedure starts with its arguments in its first registers and all other registers zero. Its
value is the content of register `0` when its body ends. As for counter programs, a register
outside the list reads `0`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Stmt`: statements: assignment, input read, sequence, branch,
  loop and call.
* `Turing.CounterProgram.WithCalls`: a list of procedure bodies.
* `Turing.CounterProgram.WithCalls.Runs`: the runs of a statement within a width and a budget.
* `Turing.CounterProgram.WithCalls.Returns`: the value of a procedure on arguments.

## Main results

* `Turing.CounterProgram.getD_write`: reading a written register.
* `Turing.CounterProgram.WithCalls.Runs.width_start`,
  `Turing.CounterProgram.WithCalls.Runs.width_end`: the width of the registers.
-/

public section

namespace Turing

namespace CounterProgram

deriving instance DecidableEq for Expr

/-- The registers `r` with `v` in register `i`, extended by zeros as needed. -/
@[expose] def write (r : List ℕ) : ℕ → ℕ → List ℕ
  | 0, v => v :: r.tail
  | i + 1, v => r.headD 0 :: write r.tail i v

theorem getD_write (r : List ℕ) (i v j : ℕ) :
    (write r i v).getD j 0 = if j = i then v else r.getD j 0 := by
  induction i generalizing r j with
  | zero => cases r <;> cases j <;> simp [write]
  | succ i ih =>
    cases r <;> cases j <;>
      simp only [write, List.headD, List.tail, List.getD_cons_zero, List.getD_cons_succ, ih,
        List.getD_nil] <;> simp

/-- The value that a read stores for an input bit: `1` for `true`, `0` for `false` and `2` past
the end of the input. -/
@[expose] def readCode : Option Bool → ℕ
  | some true => 1
  | some false => 0
  | none => 2

namespace WithCalls

/-- Statements of counter programs with calls. Tests compare two expressions. -/
inductive Stmt where
  | skip
  /-- Store the value of an expression in a register. -/
  | assign (i : ℕ) (e : Expr)
  /-- Store in register `i` the code of the input bit at the position given by `e`
  (`Turing.CounterProgram.readCode`). -/
  | read (i : ℕ) (e : Expr)
  | seq (s t : Stmt)
  /-- Run `s` if the value of `a` is less than that of `b`, and `t` otherwise. -/
  | ite (a b : Expr) (s t : Stmt)
  /-- Repeat the body while the value of `a` is less than that of `b`. -/
  | loop (a b : Expr) (s : Stmt)
  /-- Store in register `i` the value of procedure `p` on the values of the arguments. -/
  | call (i p : ℕ) (args : List Expr)
  deriving Inhabited, DecidableEq

end WithCalls

end CounterProgram

/-- A counter program with calls: the bodies of its procedures, by number. -/
structure CounterProgram.WithCalls where
  /-- The bodies of the procedures. -/
  procs : List CounterProgram.WithCalls.Stmt

namespace CounterProgram.WithCalls

open MultiTapeTM

/-- The body of procedure `p`; it does nothing if there is no such procedure. -/
@[expose] def body (P : WithCalls) (p : ℕ) : Stmt := P.procs.getD p .skip

/-- The encoded length of the registers. -/
abbrev width (r : List ℕ) : ℕ := (encList encNat r).length

/-- `P.Runs w W s r n r'`: on the input word `w`, the statement `s` takes the registers `r` to
`r'`. The registers have width at most `W` whenever a statement starts or ends. The registers that
wait at calls nested in `s` cost at most `n`: a call charges the width of the caller's registers
plus one to the budget of the callee. -/
inductive Runs (P : WithCalls) (w : List Bool) (W : ℕ) : Stmt → List ℕ → ℕ → List ℕ → Prop
  | skip {r : List ℕ} {n : ℕ} : width r ≤ W → Runs P w W .skip r n r
  | assign {i : ℕ} {e : Expr} {r : List ℕ} {n : ℕ} :
    width r ≤ W → width (write r i (e.eval r)) ≤ W →
    Runs P w W (.assign i e) r n (write r i (e.eval r))
  | read {i : ℕ} {e : Expr} {r : List ℕ} {n : ℕ} :
    width r ≤ W → width (write r i (readCode w[e.eval r]?)) ≤ W →
    Runs P w W (.read i e) r n (write r i (readCode w[e.eval r]?))
  | seq {s t : Stmt} {r r₁ r₂ : List ℕ} {n : ℕ} :
    Runs P w W s r n r₁ → Runs P w W t r₁ n r₂ → Runs P w W (.seq s t) r n r₂
  | ite_lt {a b : Expr} {s t : Stmt} {r r' : List ℕ} {n : ℕ} :
    a.eval r < b.eval r → Runs P w W s r n r' → Runs P w W (.ite a b s t) r n r'
  | ite_ge {a b : Expr} {s t : Stmt} {r r' : List ℕ} {n : ℕ} :
    b.eval r ≤ a.eval r → Runs P w W t r n r' → Runs P w W (.ite a b s t) r n r'
  | loop_ge {a b : Expr} {s : Stmt} {r : List ℕ} {n : ℕ} :
    width r ≤ W → b.eval r ≤ a.eval r → Runs P w W (.loop a b s) r n r
  | loop_lt {a b : Expr} {s : Stmt} {r r₁ r₂ : List ℕ} {n : ℕ} :
    a.eval r < b.eval r → Runs P w W s r n r₁ → Runs P w W (.loop a b s) r₁ n r₂ →
    Runs P w W (.loop a b s) r n r₂
  | call {i p : ℕ} {args : List Expr} {r r' : List ℕ} {n n₁ : ℕ} :
    width r ≤ W → Runs P w W (P.body p) (args.map (·.eval r)) n₁ r' →
    width (write r i (r'.getD 0 0)) ≤ W → width r + 1 + n₁ ≤ n →
    Runs P w W (.call i p args) r n (write r i (r'.getD 0 0))

namespace Runs

variable {P : WithCalls} {w : List Bool} {W : ℕ} {s : Stmt} {r r' : List ℕ} {n : ℕ}

/-- The registers have width at most `W` when a statement starts. -/
theorem width_start (h : P.Runs w W s r n r') : width r ≤ W := by
  induction h <;> assumption

/-- The registers have width at most `W` when a statement ends. -/
theorem width_end (h : P.Runs w W s r n r') : width r' ≤ W := by
  induction h <;> assumption

/-- A larger budget. -/
theorem mono {n' : ℕ} (h : P.Runs w W s r n r') (hn : n ≤ n') : P.Runs w W s r n' r' := by
  induction h generalizing n' with
  | skip hr => exact .skip hr
  | assign hr hr' => exact .assign hr hr'
  | read hr hr' => exact .read hr hr'
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hn) (ih₂ hn)
  | ite_lt hc _ ih => exact .ite_lt hc (ih hn)
  | ite_ge hc _ ih => exact .ite_ge hc (ih hn)
  | loop_ge hr hc => exact .loop_ge hr hc
  | loop_lt hc _ _ ih₁ ih₂ => exact .loop_lt hc (ih₁ hn) (ih₂ hn)
  | call hr hbody hr' hc _ => exact .call hr hbody hr' (hc.trans hn)

end Runs

/-- `P.Returns w W p args n v`: on the input word `w`, procedure `p` returns `v` on the arguments
`args`, within width `W` and budget `n`. -/
@[expose] def Returns (P : WithCalls) (w : List Bool) (W p : ℕ) (args : List ℕ) (n v : ℕ) :
    Prop :=
  ∃ r, P.Runs w W (P.body p) args n r ∧ r.getD 0 0 = v

end CounterProgram.WithCalls

end Turing
