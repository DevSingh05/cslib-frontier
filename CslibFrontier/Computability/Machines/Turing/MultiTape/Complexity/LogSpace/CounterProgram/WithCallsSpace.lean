/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.CallRecursion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCalls

/-!
# Running counter programs with calls in small space

The value of a procedure of a counter program with calls is computable in space linear in the
width of its registers and in the budget of its waiting registers, and logarithmic in the length
of the input.

## Main results

* `Turing.CounterProgram.WithCalls.computableInSpace`: the value of a procedure in small space.

## Implementation notes

A frame of the recursion `Turing.MultiTapeTM.ComputableInSpace.recWithCalls` is a position in the
body of a procedure and its registers, with the same encoding for every procedure. The body of the
recursion does one step of a statement, evaluating expressions by
`Turing.CounterProgram.Expr.eval_inSpace`. A step that does not call answers with a call to an
empty procedure, so the body does not loop.
-/

public section

namespace Turing.CounterProgram.WithCalls

open MultiTapeTM

variable {α : Type} {encA : α ↪ List Bool}

/-- **Running counter programs with calls.** If procedure `p` of `P` returns `f a` on the
arguments `args a` within width `W a` and budget `B a`, then `f` is computable within space
`O(S + W + B + log n)` on inputs of length `n`, where `S` bounds the space of the arguments. -/
theorem computableInSpace (P : WithCalls) (p : ℕ) {args : α → List ℕ} {f : α → ℕ}
    {S W B : α → ℕ} (hargs : ComputableInSpace args encA (encList encNat) S)
    (h : ∀ a, P.Returns (encA a) (W a) p (args a) (B a) (f a)) :
    ComputableInSpace f encA encNat fun a => S a + W a + B a + Nat.log2 (encA a).length := by
  sorry

end Turing.CounterProgram.WithCalls
