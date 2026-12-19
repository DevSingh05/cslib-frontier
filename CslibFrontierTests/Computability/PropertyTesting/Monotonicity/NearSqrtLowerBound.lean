/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distance
import Mathlib.Tactic.NormNum

/-!
# Client tests for multilevel Talagrand monotonicity distributions and distance bounds

Strict-`module` concrete non-vacuous witnesses for
`CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distribution` and
`CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distance`:
- Concrete 2-level (`ℓ = 1`) multiplexer tree on `BitString 4` realizing `.zeroStar`, `.oneStar`,
  and `.leaf` outcomes, together with `multiplexerMap_mono_leaf` and `monotone_yesInstance`.
- Concrete violated `s`-edge witness showing `noInstance` is strictly non-monotone.
- Concrete instantiations of `noDistConst`, `card_middleBandEdgeLower_ge` at `n = 16`, and
  `prob_far_noInstance_ge` / `expect_relDistMonotone_noInstance_ge` at `n = 36`, `ℓ = 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound

open Cslib Cslib.BitString Cslib.BitString.NearSqrtMono Finset
open scoped BigOperators

/-- Concrete 2-level (`ℓ = 1`, `r = 1`, `N = 2`) multiplexer tree on `BitString 4`:
level 0 (terms) checks bit `0` on child `0` and bit `2` on child `1`; level 1 (clauses) checks
bit `3` on child `0` and bit `0` on child `1`. -/
private def sampleTree : MultiplexerTree 4 1 1 where
  label e _ :=
    if e.1.val = 0 then
      if e.2 (Fin.last e.1.val) = 0 then 0 else 2
    else
      if e.2 (Fin.last e.1.val) = 0 then 3 else 0

/-- Concrete `.zeroStar`, `.oneStar`, and `.leaf` evaluations of `multiplexerMap sampleTree`. -/
example :
    multiplexerMap sampleTree ![false, false, false, false] = .zeroStar ∧
    multiplexerMap sampleTree ![true, false, true, false] = .oneStar ∧
    multiplexerMap sampleTree ![true, false, false, false] = .leaf ![0, 0] := by
  decide

/-- Concrete monotonicity transition witness: raising bit `3` moves `![true, false, false, false]`
from `.leaf ![0, 0]` to `.oneStar` (`multiplexerMap_mono_leaf`). -/
example :
    multiplexerMap sampleTree ![true, false, false, true] = .leaf ![0, 0] ∨
    multiplexerMap sampleTree ![true, false, false, true] = .oneStar := by
  refine multiplexerMap_mono_leaf sampleTree (x := ![true, false, false, false]) ?_ (by decide)
  intro i
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · simp
  · simp
  · simp
  · simp
  · omega

/-- Concrete YES instance `yesInstance sampleTree` with non-constant leaf bits is monotone. -/
example : Monotone (yesInstance sampleTree fun u => decide (u 0 = 0)) :=
  monotone_yesInstance sampleTree _

/-- Concrete violated pair of `noInstance sampleTree 1 (fun _ => true)` inside the middle band
`[1, 3]` of `BitString 4`: both `x = ![true, false, false, false]` and
`y = ![true, true, false, false]` reach `.leaf ![0, 0]`, flipping secret bit `1`. -/
example :
    (![true, false, false, false] : BitString 4) ≤ ![true, true, false, false] ∧
    noInstance sampleTree 1 (fun _ => true) ![true, false, false, false] = true ∧
    noInstance sampleTree 1 (fun _ => true) ![true, true, false, false] = false := by
  refine ⟨?_, by decide, by decide⟩
  intro i
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · simp
  · simp
  · simp
  · simp
  · omega

/-- Concrete evaluation and strict positivity of `noDistConst`. -/
example : noDistConst 0 = 1 / 24 ∧ 0 < noDistConst 1 := by
  refine ⟨by unfold noDistConst; norm_num, noDistConst_pos 1⟩

/-- Concrete middle-band edge density witness at `n = 16`. -/
example (s : Fin 16) :
    (1 / 6 : ℝ) ≤ (#(middleBandEdgeLower 16 (Nat.sqrt 16) s) : ℝ) / (2 : ℝ) ^ 16 :=
  card_middleBandEdgeLower_ge le_rfl s

/-- Concrete `D_no` far-from-monotone probability bound (Lemma 10) at `n = 36, ℓ = 1`. -/
example :
    noDistConst 1 ≤
      𝔼 M : MultiplexerTree 36 (Nat.sqrt 36) 1, 𝔼 s : Fin 36,
        𝔼 b : LeafBits (2 ^ Nat.sqrt 36) 1,
          if noDistConst 1 ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 :=
  prob_far_noInstance_ge (n := 36) (ℓ := 1) le_rfl

/-- Concrete `D_no` expected distance bound at `n = 36, ℓ = 1` for fixed secret `0 : Fin 36`. -/
example :
    2 * noDistConst 1 ≤
      𝔼 M : MultiplexerTree 36 (Nat.sqrt 36) 1, 𝔼 b : LeafBits (2 ^ Nat.sqrt 36) 1,
        relDistMonotone (noInstance M (0 : Fin 36) b) :=
  expect_relDistMonotone_noInstance_ge (n := 36) (ℓ := 1) le_rfl (0 : Fin 36)

end CslibFrontierTests.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound
