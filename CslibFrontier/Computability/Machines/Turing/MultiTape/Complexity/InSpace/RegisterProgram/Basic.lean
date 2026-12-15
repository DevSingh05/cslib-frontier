/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-!
# Register programs

Procedures over registers that hold natural numbers. They read the input word bit by bit and call
each other, also recursively. One machine interprets every register program
(`Turing.MultiTapeTM.RegisterProgram.computableInSpace`). Composing procedures is a call inside one
program, so there is a single encoding of the call stack. A proof about a program does not see
that encoding: it bounds the encoded registers of each procedure, and a call charges those of the
caller.

A procedure starts with its arguments in its first registers and all other registers zero. Its
value is the content of register `0` when its body ends. Unwritten registers read as zero.

## Main definitions

* `Turing.MultiTapeTM.RegisterProgram.Expr`: expressions over the registers and the input word.
* `Turing.MultiTapeTM.RegisterProgram.Stmt`: statements: assignment, sequence, branch, loop and
  call.
* `Turing.MultiTapeTM.RegisterProgram`: a list of procedure bodies.
* `Turing.MultiTapeTM.RegisterProgram.Runs`: the runs of a statement within a width and a budget.
* `Turing.MultiTapeTM.RegisterProgram.Returns`: the value of a procedure on arguments.
-/

public section

namespace Turing.MultiTapeTM

namespace RegisterProgram

/-- The register `i`, zero if it was never written. -/
@[expose] def read (r : List ℕ) (i : ℕ) : ℕ := r.getD i 0

/-- The registers with `v` in register `i`, extended by zeros as needed. -/
@[expose] def write (r : List ℕ) (i v : ℕ) : List ℕ :=
  (r ++ List.replicate (i + 1 - r.length) 0).set i v

/-- Expressions over the registers and the input word. Comparisons give `1` or `0`. -/
inductive Expr where
  | const (n : ℕ)
  | reg (i : ℕ)
  | add (e₁ e₂ : Expr)
  /-- Truncated subtraction. -/
  | sub (e₁ e₂ : Expr)
  | mul (e₁ e₂ : Expr)
  | div (e₁ e₂ : Expr)
  | mod (e₁ e₂ : Expr)
  | lt (e₁ e₂ : Expr)
  | eq (e₁ e₂ : Expr)
  /-- The bit of the input word at a position, `0` past its end. -/
  | inputBit (e : Expr)
  /-- The length of the input word. -/
  | inputLength
  deriving DecidableEq, Repr

namespace Expr

/-- The value of an expression on the input word `w` and the registers `r`. -/
@[expose] def eval (w : List Bool) (r : List ℕ) : Expr → ℕ
  | const n => n
  | reg i => read r i
  | add e₁ e₂ => e₁.eval w r + e₂.eval w r
  | sub e₁ e₂ => e₁.eval w r - e₂.eval w r
  | mul e₁ e₂ => e₁.eval w r * e₂.eval w r
  | div e₁ e₂ => e₁.eval w r / e₂.eval w r
  | mod e₁ e₂ => e₁.eval w r % e₂.eval w r
  | lt e₁ e₂ => if e₁.eval w r < e₂.eval w r then 1 else 0
  | eq e₁ e₂ => if e₁.eval w r = e₂.eval w r then 1 else 0
  | inputBit e => if w[e.eval w r]? = some true then 1 else 0
  | inputLength => w.length

end Expr

/-- Statements. Tests take an expression as true when it is not zero. -/
inductive Stmt where
  | skip
  /-- Store the value of an expression in a register. -/
  | assign (i : ℕ) (e : Expr)
  | seq (s t : Stmt)
  | ite (e : Expr) (s t : Stmt)
  /-- Repeat the body while the test holds. -/
  | loop (e : Expr) (s : Stmt)
  /-- Store in register `i` the value of procedure `p` on the values of the arguments. -/
  | call (i p : ℕ) (args : List Expr)
  deriving Repr

end RegisterProgram

/-- A register program: the bodies of its procedures, by number. -/
structure RegisterProgram where
  /-- The bodies of the procedures. -/
  procs : List RegisterProgram.Stmt

namespace RegisterProgram

/-- The body of procedure `p`; it does nothing if there is no such procedure. -/
@[expose] def body (P : RegisterProgram) (p : ℕ) : Stmt := P.procs.getD p .skip

/-- The encoded length of the registers. -/
abbrev width (r : List ℕ) : ℕ := (encList encNat r).length

/-- `P.Runs w W s r n r'`: on the input word `w`, the statement `s` takes the registers `r` to
`r'`. The registers in control have width at most `W` whenever a statement starts and whenever a
procedure ends. The registers that wait at calls nested in `s` cost at most `n`: a call charges the
width of the caller's registers plus one to the budget of the callee. -/
inductive Runs (P : RegisterProgram) (w : List Bool) (W : ℕ) :
    Stmt → List ℕ → ℕ → List ℕ → Prop
  | skip {r : List ℕ} {n : ℕ} : width r ≤ W → Runs P w W .skip r n r
  | assign {i : ℕ} {e : Expr} {r : List ℕ} {n : ℕ} :
    width r ≤ W → Runs P w W (.assign i e) r n (write r i (e.eval w r))
  | seq {s t : Stmt} {r r₁ r₂ : List ℕ} {n : ℕ} :
    width r ≤ W → Runs P w W s r n r₁ → Runs P w W t r₁ n r₂ → Runs P w W (.seq s t) r n r₂
  | ite_pos {e : Expr} {s t : Stmt} {r r' : List ℕ} {n : ℕ} :
    width r ≤ W → e.eval w r ≠ 0 → Runs P w W s r n r' → Runs P w W (.ite e s t) r n r'
  | ite_zero {e : Expr} {s t : Stmt} {r r' : List ℕ} {n : ℕ} :
    width r ≤ W → e.eval w r = 0 → Runs P w W t r n r' → Runs P w W (.ite e s t) r n r'
  | loop_zero {e : Expr} {s : Stmt} {r : List ℕ} {n : ℕ} :
    width r ≤ W → e.eval w r = 0 → Runs P w W (.loop e s) r n r
  | loop_pos {e : Expr} {s : Stmt} {r r₁ r₂ : List ℕ} {n : ℕ} :
    width r ≤ W → e.eval w r ≠ 0 → Runs P w W s r n r₁ → Runs P w W (.loop e s) r₁ n r₂ →
    Runs P w W (.loop e s) r n r₂
  | call {i p : ℕ} {args : List Expr} {r r' : List ℕ} {n n₁ : ℕ} :
    width r ≤ W → Runs P w W (P.body p) (args.map (·.eval w r)) n₁ r' → width r' ≤ W →
    width r + 1 + n₁ ≤ n → Runs P w W (.call i p args) r n (write r i (read r' 0))

/-- `P.Returns w W p args n v`: on the input word `w`, procedure `p` returns `v` on the arguments
`args`, within width `W` and budget `n`. -/
@[expose] def Returns (P : RegisterProgram) (w : List Bool) (W : ℕ) (p : ℕ) (args : List ℕ)
    (n v : ℕ) : Prop :=
  ∃ r, P.Runs w W (P.body p) args n r ∧ width r ≤ W ∧ read r 0 = v

end RegisterProgram

end Turing.MultiTapeTM
