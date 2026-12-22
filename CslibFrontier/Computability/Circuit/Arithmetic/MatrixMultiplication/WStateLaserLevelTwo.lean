/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.ConversionRate
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaser
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserExponent
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FinCases

/-!
# The laser-method bound on the rate of `W`, at level two

This file proves **a step of** [Singh][Singh2026WRate], Theorem 5.2, and falls short of the
theorem itself: it **assumes** the zero-penalty laser method `LaserMethodZeroPenalty`
([Le Gall][LeGall2014], Theorem 4.1 with `Γ = 0`), which is **not proved** in the library, and
derives from it, for every field `K`, `0.426125 ≤ r(W)`, where `r` is `mmRate`. Theorem 5.2
itself stays open here until `LaserMethodZeroPenalty` is proved.
The paper states `r(W) ≥ 0.42612`.

The proof follows the paper. `W^{⊗ 4}` with Hamming-weight levels `0, …, 4` in each party has
the block structure of `CW_2^{⊗ 2}` with levels added pairwise
(`Cslib.Tensor.hammingLevel`, `isTight_tpow_wState`).
Its fifteen blocks are, up to rotation of the parties:

* `(0, 0, 4)`: a single term, value bound `0`;
* `(0, 1, 3)` and `(0, 3, 1)`: EPR pairs `⟨1, 1, 4⟩`, value bound `τ log₂ 4`;
* `(0, 2, 2)`: an EPR pair `⟨1, 1, 6⟩`, value bound `τ log₂ 6`;
* `(1, 1, 2)`: the union of four blocks for the levels of the first two positions: two copies
  of `⟨2, 1, 2⟩` (levels `(1, 0, 1)`, `(0, 1, 1)`) and two of `⟨1, 2, 1⟩` (levels `(1, 1, 0)`,
  `(0, 0, 2)`). With weights `x/2, x/2, (1-x)/2, (1-x)/2`, which have product form, the laser
  method gives the value bound `2/3 + τ + (1/3)(h(x) + (1 - x) + 3 x τ)`; at
  `x = 2^{3τ} / (2^{3τ} + 2)` this is `v₁₁₂ = 2/3 + τ + (1/3) log₂ (2^{3τ} + 2)`
  (`leLogValue_block_one_one_two_of_laserMethodZeroPenalty`).

Here `τ = ρ / 3`. The weights `a, b, c, d` on the four block types have product form
`f(i) f(j) f(k)` on the tight set (`f = (c/d², 1, d, b d²/c, a d⁴/c²)`), so the laser method
applies with zero penalty and gives `λ ≤ log₂ V_ρ(W^{⊗ 4})` for
`λ = wLaserExponent ρ a b c d`. (The paper
argues `Γ = 0` by symmetrization and concavity; product form gives it directly.) The value bound
gives `3 λ / ρ ≤ r(W^{⊗ 12})` for `ρ ≥ ω`
(`three_mul_div_le_mmRate_cycSym_of_leLogValue`),
so `λ / (4 ρ) ≤ r(W)`. With `ω ≤ 9 / 4` (`omega_le_nine_quarters`) and the numerical bound
`nine_mul_le_wLaserExponent` this is
`0.426125 ≤ r(W)`.

Everything here holds over every field: the blocks are matched with matrix products by
inclusions of basis vectors, so no change of basis (and no `√(-1)`) is used.

## Main results

* `leLogValue_tpow_four_wState_of_laserMethodZeroPenalty`:
  `λ ≤ log₂ V_ρ(W^{⊗ 4})`.
* `div_le_mmRate_wState_of_laserMethodZeroPenalty`:
  `λ / (4 ρ) ≤ r(W)` for `ω ≤ ρ ≤ 3`.
* `mmRate_wState_ge_of_laserMethodZeroPenalty`:
  `0.426125 ≤ r(W)`.
* `isRestriction_cycSym_tpow_wState`: `W^{⊗ n} ⊗ (W^{⊗ n})^C ⊗ (W^{⊗ n})^{C²}` is a restriction
  of `W^{⊗ 3n}`.

## References

* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Lemma 5.1 and Theorem 5.2
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], Theorem 4.1
* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990]
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor Matrix

variable {K : Type*} [Field K]

/-! ### The block `(1, 1, 2)` of `W^{⊗ 4}` -/

/-- The level of the first two positions of a vector of `W^{⊗ 4}`: the weight `x 0 + x 1`. -/
private def pairLevel (x : Fin 4 → Fin 2) : Fin 3 :=
  ⟨(x 0 : ℕ) + x 1, by omega⟩

/-- The block of `W^{⊗ 4}` at the level triple `(1, 1, 2)`. -/
private abbrev block112 (K : Type*) [Field K] : Tensor K (Fin 4 → Fin 2) (Fin 4 → Fin 2)
    (Fin 4 → Fin 2) :=
  levelBlock hammingLevel hammingLevel hammingLevel (1, 1, 2) (tpow 4 (wState K))

/-- The levels of the first two positions are a tight decomposition of the block `(1, 1, 2)`:
they sum to `2`. -/
private theorem isTight_block112 : IsTight pairLevel pairLevel pairLevel (block112 K) := by
  refine ⟨fun i => (i : ℤ), fun i => (i : ℤ), fun i => (i : ℤ) - 2,
    fun _ _ h => Fin.ext (by simpa using h), fun _ _ h => Fin.ext (by simpa using h),
    fun _ _ h => Fin.ext (by simpa using h), fun x y z hxyz => ?_⟩
  simp only [levelBlock_apply, tpow_wState_apply, ne_eq, ite_eq_right_iff, Classical.not_imp,
    one_ne_zero, not_false_eq_true, and_true] at hxyz
  have h0 := hxyz.2 0
  have h1 := hxyz.2 1
  simp only [pairLevel]
  push_cast
  omega

/-- The rewriting used to evaluate a block of a block of `W^{⊗ 4}` at basis vectors. -/
private theorem levelBlock_block112_apply (s : Fin 3 × Fin 3 × Fin 3) (x y z : Fin 4 → Fin 2) :
    levelBlock pairLevel pairLevel pairLevel s (block112 K) x y z =
      if (pairLevel x, pairLevel y, pairLevel z) = s ∧
          (hammingLevel x, hammingLevel y, hammingLevel z) =
            ((1 : Fin 5), (1 : Fin 5), (2 : Fin 5)) ∧
          ∀ i, (x i : ℕ) + (y i : ℕ) + (z i : ℕ) = 1 then 1 else 0 := by
  simp only [levelBlock_apply, tpow_wState_apply, ite_and]

/-- The block `(1, 0, 1)` of the block `(1, 1, 2)` is `⟨2, 1, 2⟩`: positions `{a}` with
`a ∈ {0, 1}`, `{2 + b}` with `b ∈ {0, 1}`, and the complement. -/
private theorem isRestriction_mm_block112_one_zero_one :
    IsRestriction (mm 2 1 2 : Tensor K _ _ _)
      (levelBlock pairLevel pairLevel pairLevel (1, 0, 1) (block112 K)) := by
  refine ⟨incl fun a => fun t : Fin 4 => if (t : ℕ) = a.1 then 1 else 0,
    incl fun b => fun t : Fin 4 => if (t : ℕ) = 2 + b.2 then 1 else 0,
    (incl fun c => fun t : Fin 4 => if (t : ℕ) = c.1 ∨ (t : ℕ) = 2 + c.2 then 0 else 1)ᵀ, ?_⟩
  rw [restrict_incl]
  funext a b c
  rw [levelBlock_block112_apply, mm_apply]
  exact if_congr (by decide +revert) rfl rfl

/-- The block `(0, 1, 1)` of the block `(1, 1, 2)` is `⟨2, 1, 2⟩`. -/
private theorem isRestriction_mm_block112_zero_one_one :
    IsRestriction (mm 2 1 2 : Tensor K _ _ _)
      (levelBlock pairLevel pairLevel pairLevel (0, 1, 1) (block112 K)) := by
  refine ⟨incl fun a => fun t : Fin 4 => if (t : ℕ) = 2 + a.1 then 1 else 0,
    incl fun b => fun t : Fin 4 => if (t : ℕ) = b.2 then 1 else 0,
    (incl fun c => fun t : Fin 4 => if (t : ℕ) = 2 + c.1 ∨ (t : ℕ) = c.2 then 0 else 1)ᵀ, ?_⟩
  rw [restrict_incl]
  funext a b c
  rw [levelBlock_block112_apply, mm_apply]
  exact if_congr (by decide +revert) rfl rfl

/-- The block `(1, 1, 0)` of the block `(1, 1, 2)` is `⟨1, 2, 1⟩`. -/
private theorem isRestriction_mm_block112_one_one_zero :
    IsRestriction (mm 1 2 1 : Tensor K _ _ _)
      (levelBlock pairLevel pairLevel pairLevel (1, 1, 0) (block112 K)) := by
  refine ⟨incl fun a => fun t : Fin 4 => if (t : ℕ) = a.2 then 1 else 0,
    incl fun b => fun t : Fin 4 => if (t : ℕ) = 1 - b.1 then 1 else 0,
    (incl fun _ => fun t : Fin 4 => if 2 ≤ (t : ℕ) then 1 else 0)ᵀ, ?_⟩
  rw [restrict_incl]
  funext a b c
  rw [levelBlock_block112_apply, mm_apply]
  exact if_congr (by decide +revert) rfl rfl

/-- The block `(0, 0, 2)` of the block `(1, 1, 2)` is `⟨1, 2, 1⟩`. -/
private theorem isRestriction_mm_block112_zero_zero_two :
    IsRestriction (mm 1 2 1 : Tensor K _ _ _)
      (levelBlock pairLevel pairLevel pairLevel (0, 0, 2) (block112 K)) := by
  refine ⟨incl fun a => fun t : Fin 4 => if (t : ℕ) = 2 + a.2 then 1 else 0,
    incl fun b => fun t : Fin 4 => if (t : ℕ) = 3 - b.1 then 1 else 0,
    (incl fun _ => fun t : Fin 4 => if (t : ℕ) < 2 then 1 else 0)ᵀ, ?_⟩
  rw [restrict_incl]
  funext a b c
  rw [levelBlock_block112_apply, mm_apply]
  exact if_congr (by decide +revert) rfl rfl

/-- The four level triples of the nonzero blocks of the block `(1, 1, 2)`. -/
private def support112 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(1, 0, 1), (0, 1, 1), (1, 1, 0), (0, 0, 2)}

/-- The nonzero blocks of the block `(1, 1, 2)` are at the four level triples of
`support112`: the first two parties have weight `1`, so level at most `1`, and the levels sum
to `2`. -/
private theorem mem_support112_of_ne_zero {s : Fin 3 × Fin 3 × Fin 3}
    (hs : levelBlock pairLevel pairLevel pairLevel s (block112 K) ≠ 0) : s ∈ support112 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hy
  simp only [Pi.zero_apply] at hz
  rw [levelBlock_block112_apply] at hz
  split_ifs at hz with hc
  · obtain ⟨rfl, hl, hT⟩ := hc
    clear hs hx hy hz
    revert x y z
    decide +kernel
  · exact absurd rfl hz


/-- The weights `x/2, x/2, (1-x)/2, (1-x)/2` on the levels `(1,0,1), (0,1,1), (1,1,0), (0,0,2)`
of the block `(1, 1, 2)`. -/
private noncomputable def weight112 (x : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 1, 0, 1 | 0, 1, 1 => x / 2
  | 1, 1, 0 | 0, 0, 2 => (1 - x) / 2
  | _, _, _ => 0

/-- The value bounds of the four blocks of the block `(1, 1, 2)`. -/
private noncomputable def value112 (ρ : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 1, 0, 1 | 0, 1, 1 => ρ / 3 * Real.logb 2 4
  | _, _, _ => ρ / 3 * Real.logb 2 2

/-- The weights `weight112 x` are nonnegative for `0 ≤ x ≤ 1`. -/
private theorem weight112_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (s : Fin 3 × Fin 3 × Fin 3) : 0 ≤ weight112 x s.1 s.2.1 s.2.2 := by
  obtain ⟨i, j, k⟩ := s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [weight112] <;> linarith

/-- The weights `weight112 x` sum to `1`. -/
private theorem sum_weight112 (x : ℝ) :
    ∑ s : Fin 3 × Fin 3 × Fin 3, weight112 x s.1 s.2.1 s.2.2 = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, weight112]
  ring

/-- The weights `weight112 x` vanish off `support112`. -/
private theorem weight112_eq_zero_of_not_mem (x : ℝ) {s : Fin 3 × Fin 3 × Fin 3}
    (hs : s ∉ support112) : weight112 x s.1 s.2.1 s.2.2 = 0 := by
  obtain ⟨i, j, k⟩ := s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [weight112, support112]

/-- A block that restricts to a nonzero matrix product `⟨p, q, r⟩` is nonzero and has the value
bound `τ log₂ (pqr)`. -/
private theorem ne_zero_and_leLogValue_of_isRestriction_mm {X Y Z : Type*} [Fintype X]
    [Fintype Y] [Fintype Z] {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {T : Tensor K X Y Z} (hT : IsRestriction (mm p q r : Tensor K _ _ _) T) {ρ v : ℝ}
    (hv : v = ρ / 3 * Real.logb 2 (p * q * r)) : T ≠ 0 ∧ LeLogValue ρ T v :=
  ⟨hT.ne_zero (mm_ne_zero hp hq hr), hv ▸ leLogValue_of_isRestriction_mm hp hq hr ρ hT⟩

/-- Each of the four blocks of the block `(1, 1, 2)` is nonzero with value bound `value112`. -/
private theorem block112_bounds {s : Fin 3 × Fin 3 × Fin 3} (hs : s ∈ support112) (ρ : ℝ) :
    levelBlock pairLevel pairLevel pairLevel s (block112 K) ≠ 0 ∧
      LeLogValue ρ (levelBlock pairLevel pairLevel pairLevel s (block112 K))
        (value112 ρ s.1 s.2.1 s.2.2) := by
  simp only [support112, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ne_zero_and_leLogValue_of_isRestriction_mm two_pos one_pos two_pos
      isRestriction_mm_block112_one_zero_one (by norm_num [value112])
  · exact ne_zero_and_leLogValue_of_isRestriction_mm two_pos one_pos two_pos
      isRestriction_mm_block112_zero_one_one (by norm_num [value112])
  · exact ne_zero_and_leLogValue_of_isRestriction_mm one_pos two_pos one_pos
      isRestriction_mm_block112_one_one_zero (by norm_num [value112])
  · exact ne_zero_and_leLogValue_of_isRestriction_mm one_pos two_pos one_pos
      isRestriction_mm_block112_zero_zero_two (by norm_num [value112])

/-- The laser bound on the block `(1, 1, 2)` in closed form: at `x = A / (A + 2)` with
`A = 2 ^ ρ`, the entropy and value terms sum to `2/3 + ρ/3 + (1/3) log₂ (A + 2)`. -/
private theorem laser112_closedForm {ρ A x : ℝ} (hA : A = 2 ^ ρ) (hx : x = A / (A + 2)) :
    2 / 3 + ρ / 3 + Real.logb 2 (A + 2) / 3 =
      (4 * Real.negMulLog (1 / 2) + (2 * Real.negMulLog ((1 - x) / 2) + Real.negMulLog x)) /
          Real.log 2 / 3 + (x * (ρ / 3 * Real.logb 2 4) + (1 - x) * (ρ / 3 * Real.logb 2 2)) := by
  have hApos : 0 < A := hA ▸ Real.rpow_pos_of_pos two_pos ρ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA2 : 0 < A + 2 := by linarith
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hhalf : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  have h1x : (1 - x) / 2 = 1 / (A + 2) := by
    rw [hx]
    field_simp
    ring
  have hq : Real.negMulLog (1 / (A + 2)) = Real.log (A + 2) / (A + 2) := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  have hlogA : Real.log A = ρ * Real.log 2 := by rw [hA, Real.log_rpow two_pos]
  have hxlog : Real.negMulLog x = -(A / (A + 2)) * (ρ * Real.log 2 - Real.log (A + 2)) := by
    rw [Real.negMulLog, hx, Real.log_div hApos.ne' hA2.ne', hlogA]
  rw [h4, Real.logb_self_eq_one one_lt_two, hhalf, h1x, hq, hxlog, Real.logb, hx]
  field_simp
  ring

/-- **A step of** [Singh][Singh2026WRate], proof of Theorem 5.2, following
[Coppersmith and Winograd][CoppersmithWinograd1990], **assuming** the unproved zero-penalty laser
method `LaserMethodZeroPenalty K`: the value of the block `(1, 1, 2)`. From the laser method on
its four blocks, with weights `x/2, x/2, (1-x)/2, (1-x)/2` at
`x = 2^ρ / (2^ρ + 2)`, `2/3 + ρ/3 + (1/3) log₂ (2^ρ + 2) ≤ log₂ V_ρ`. -/
theorem leLogValue_block_one_one_two_of_laserMethodZeroPenalty
    (hlaser : LaserMethodZeroPenalty K) {ρ : ℝ} (hρ2 : 2 ≤ ρ) (hρ3 : ρ ≤ 3) :
    LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (1, 1, 2)
      (tpow 4 (wState K))) (2 / 3 + ρ / 3 + Real.logb 2 (2 ^ ρ + 2) / 3) := by
  set A : ℝ := 2 ^ ρ with hA
  have hApos : 0 < A := Real.rpow_pos_of_pos two_pos ρ
  set x : ℝ := A / (A + 2) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    linarith
  have hw : ∀ i j k, (i, j, k) ∈ (support112 : Set (Fin 3 × Fin 3 × Fin 3)) →
      weight112 x i j k = 1 * 1 * (if (k : ℕ) = 1 then x / 2 else (1 - x) / 2) := fun i j k hs => by
    simp only [support112, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [weight112]
  refine (leLogValue_of_productWeights_of_laserMethodZeroPenalty hlaser isTight_block112
    (S := (support112 : Set _))
    (fun s hs => mem_support112_of_ne_zero hs) ⟨weight112_nonneg hx0.le hx1.le, sum_weight112 x⟩
    (fun s hs => weight112_eq_zero_of_not_mem x hs) (fun _ => one_pos) (fun _ => one_pos)
    (fun k => by split_ifs <;> linarith) hw
    (m₁ := ![1 / 2, 1 / 2, 0]) (m₂ := ![1 / 2, 1 / 2, 0]) (m₃ := ![(1 - x) / 2, x, (1 - x) / 2])
    (fun b => by
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, weight112] <;> ring)
    (fun b => by
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, weight112] <;> ring)
    (fun b => by fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, weight112])
    hρ2 hρ3 (fun s hs => (block112_bounds hs ρ).1) (fun s hs => (block112_bounds hs ρ).2)).mono
    (le_of_eq ?_)
  have e4 : ∑ s : Fin 3 × Fin 3 × Fin 3, weight112 x s.1 s.2.1 s.2.2 * value112 ρ s.1 s.2.1 s.2.2 =
      x * (ρ / 3 * Real.logb 2 4) + (1 - x) * (ρ / 3 * Real.logb 2 2) := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, weight112, value112]
    ring
  rw [e4, laser112_closedForm hA hx]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.negMulLog_zero]
  ring

/-! ### The blocks of `W^{⊗ 4}` -/

/-- The numbers of `0/1` vectors of length `4` of each weight. -/
private theorem card_hammingLevel_four : ∀ j : Fin 5,
    Fintype.card {y : Fin 4 → Fin 2 // (hammingLevel y : ℕ) = j} = ![1, 4, 6, 4, 1] j := by
  decide

/-- The weights `a, b, c, d` on the blocks of types `(0,0,4)`, `(0,1,3)`, `(0,2,2)`, `(1,1,2)`
and their permutations. -/
private noncomputable def weight4 (a b c d : ℝ) (i j k : ℕ) : ℝ :=
  if i + j + k ≠ 4 then 0
  else if i = 4 ∨ j = 4 ∨ k = 4 then a
  else if i = 3 ∨ j = 3 ∨ k = 3 then b
  else if i = 0 ∨ j = 0 ∨ k = 0 then c
  else d

/-- The value bounds `0`, `τ log₂ 4`, `τ log₂ 6`, `v₁₁₂` of the four block types (on level
triples summing to `4`). -/
private noncomputable def value4 (ρ : ℝ) (i j k : ℕ) : ℝ :=
  if i = 4 ∨ j = 4 ∨ k = 4 then 0
  else if i = 3 ∨ j = 3 ∨ k = 3 then ρ / 3 * Real.logb 2 4
  else if i = 0 ∨ j = 0 ∨ k = 0 then ρ / 3 * Real.logb 2 6
  else 2 / 3 + ρ / 3 + Real.logb 2 (2 ^ ρ + 2) / 3

/-- On a level triple `(0, j, k)` summing to `4`, `value4` is the edge-block bound
`ρ / 3 · log₂ C(4, j)`, with `C(4, j)` the number of weight-`j` vectors of length `4`. -/
private theorem value4_zero_left (ρ : ℝ) (j k : Fin 5) (h : (j : ℕ) + k = 4) :
    value4 ρ 0 j k = ρ / 3 * Real.logb 2
      (Fintype.card {y : Fin 4 → Fin 2 // (hammingLevel y : ℕ) = j}) := by
  rw [card_hammingLevel_four]
  revert h
  fin_cases j <;> fin_cases k <;> norm_num [value4]

/-- `value4` is invariant under rotation of the level triple. -/
private theorem value4_rot (ρ : ℝ) (i j k : ℕ) : value4 ρ i j k = value4 ρ j k i := by
  have h : ∀ n, (i = n ∨ j = n ∨ k = n) ↔ (j = n ∨ k = n ∨ i = n) := fun n => by tauto
  simp only [value4, h]

/-- Every block of `W^{⊗ 4}` with level triple summing to `4` has the value bound `value4`:
blocks with a zero level are matrix products `⟨1, 1, C(4, j)⟩` up to rotation, and the others
are rotations of the block `(1, 1, 2)`. -/
private theorem leLogValue_block4 (hlaser : LaserMethodZeroPenalty K) {ρ : ℝ} (hρ2 : 2 ≤ ρ)
    (hρ3 : ρ ≤ 3) (s : Fin 5 × Fin 5 × Fin 5) (hs : (s.1 : ℕ) + s.2.1 + s.2.2 = 4) :
    LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel s (tpow 4 (wState K)))
      (value4 ρ s.1 s.2.1 s.2.2) := by
  have rot : ∀ i j k : Fin 5,
      LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow 4 (wState K)))
        (value4 ρ i j k) →
      LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (j, k, i) (tpow 4 (wState K)))
        (value4 ρ j k i) := fun i j k h => by
    have h' := h.cycRot
    rwa [cycRot_levelBlock, cycRot_tpow_wState, value4_rot] at h'
  have base : ∀ j k : Fin 5, (j : ℕ) + k = 4 →
      LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (0, j, k) (tpow 4 (wState K)))
        (value4 ρ 0 j k) := fun j k h =>
    (leLogValue_levelBlock_tpow_wState_zero_left ρ j k h).mono (le_of_eq (value4_zero_left ρ j k h))
  have h112 := (leLogValue_block_one_one_two_of_laserMethodZeroPenalty hlaser hρ2 hρ3 (K := K)).mono
    (le_of_eq (by norm_num [value4] : value4 ρ 1 1 2 = _))
  obtain ⟨i, j, k⟩ := s
  simp only at hs ⊢
  by_cases hi : i = 0
  · subst hi
    exact base j k (by simpa using hs)
  by_cases hj : j = 0
  · subst hj
    have h : (i : ℕ) + k = 4 := by simpa using hs
    exact rot _ _ _ (rot _ _ _ (base k i (by omega)))
  by_cases hk : k = 0
  · subst hk
    exact rot _ _ _ (base i j (by simpa using hs))
  have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
  have hk' : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
  rcases (by omega : ((i : ℕ) = 1 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2) ∨
      ((i : ℕ) = 1 ∧ (j : ℕ) = 2 ∧ (k : ℕ) = 1) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 1))
    with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨rfl, rfl, rfl⟩ : i = 1 ∧ j = 1 ∧ k = 2 := ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3⟩
    exact h112
  · obtain ⟨rfl, rfl, rfl⟩ : i = 1 ∧ j = 2 ∧ k = 1 := ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3⟩
    exact rot _ _ _ h112
  · obtain ⟨rfl, rfl, rfl⟩ : i = 2 ∧ j = 1 ∧ k = 1 := ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3⟩
    exact rot _ _ _ (rot _ _ _ h112)

/-- The vector with ones exactly at the positions `t` with `m ≤ t < m'`. -/
private def intervalVec (m m' : ℕ) : Fin 4 → Fin 2 :=
  fun t => if m ≤ (t : ℕ) ∧ (t : ℕ) < m' then 1 else 0

/-- The vectors with ones in the first `i`, the next `j` and the last `k` positions give a
nonzero entry of the block `(i, j, k)`. -/
private theorem intervalVec_spec (s : Fin 5 × Fin 5 × Fin 5)
    (hs : (s.1 : ℕ) + s.2.1 + s.2.2 = 4) :
    (hammingLevel (intervalVec 0 s.1), hammingLevel (intervalVec s.1 (s.1 + s.2.1)),
        hammingLevel (intervalVec (s.1 + s.2.1) 4)) = s ∧
      ∀ t, (intervalVec 0 s.1 t : ℕ) + (intervalVec s.1 (s.1 + s.2.1) t : ℕ) +
        (intervalVec (s.1 + s.2.1) 4 t : ℕ) = 1 := by
  revert s
  decide +kernel

/-- Every level triple summing to `4` is a nonzero block of `W^{⊗ 4}`. -/
private theorem levelBlock_tpow_four_wState_ne_zero (s : Fin 5 × Fin 5 × Fin 5)
    (hs : (s.1 : ℕ) + s.2.1 + s.2.2 = 4) :
    levelBlock hammingLevel hammingLevel hammingLevel s (tpow 4 (wState K)) ≠ 0 := by
  obtain ⟨hl, hT⟩ := intervalVec_spec s hs
  intro h
  have := congrFun (congrFun (congrFun h (intervalVec 0 s.1))
    (intervalVec s.1 (s.1 + s.2.1))) (intervalVec (s.1 + s.2.1) 4)
  simp [levelBlock_apply, hl, hT] at this

/-- The weights `weight4` are nonnegative for nonnegative `a, b, c, d`. -/
private theorem weight4_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (s : Fin 5 × Fin 5 × Fin 5) : 0 ≤ weight4 a b c d s.1 s.2.1 s.2.2 := by
  obtain ⟨i, j, k⟩ := s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [weight4] <;> linarith

/-- The weights `weight4` sum to `1` when `3 a + 6 b + 3 c + 3 d = 1`. -/
private theorem sum_weight4 {a b c d : ℝ} (h : 3 * a + 6 * b + 3 * c + 3 * d = 1) :
    ∑ s : Fin 5 × Fin 5 × Fin 5, weight4 a b c d s.1 s.2.1 s.2.2 = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_five, weight4]
  linarith

/-- The weights `weight4` vanish off the level triples summing to `4`. -/
private theorem weight4_eq_zero (a b c d : ℝ) {s : Fin 5 × Fin 5 × Fin 5}
    (hs : (s.1 : ℕ) + s.2.1 + s.2.2 ≠ 4) : weight4 a b c d s.1 s.2.1 s.2.2 = 0 := by
  obtain ⟨i, j, k⟩ := s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [weight4]

/-- The factor `f = (c / d², 1, d, b d² / c, a d⁴ / c²)` with `weight4 = f i f j f k` on the
tight set. -/
private noncomputable def factor4 (a b c d : ℝ) : Fin 5 → ℝ :=
  ![c / d ^ 2, 1, d, b * d ^ 2 / c, a * d ^ 4 / c ^ 2]

/-- The factors `factor4` are positive for positive `a, b, c, d`. -/
private theorem factor4_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (i : Fin 5) : 0 < factor4 a b c d i := by
  fin_cases i <;> simp only [factor4] <;> norm_num <;> positivity

/-- `weight4` has product form `f i f j f k` with `f = factor4` on the level triples summing to
`4`. -/
private theorem weight4_eq_mul (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (s : Fin 5 × Fin 5 × Fin 5) (hs : (s.1 : ℕ) + s.2.1 + s.2.2 = 4) :
    weight4 a b c d s.1 s.2.1 s.2.2 =
      factor4 a b c d s.1 * factor4 a b c d s.2.1 * factor4 a b c d s.2.2 := by
  have hc' := hc.ne'
  have hd' := hd.ne'
  obtain ⟨i, j, k⟩ := s
  revert hs
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [weight4, factor4] <;> field_simp

/-- The three marginals of `weight4` are `(2a + 2b + c, 2b + 2d, 2c + d, 2b, a)`. -/
private theorem marginal_weight4 (a b c d : ℝ) (g : Fin 5 × Fin 5 × Fin 5 → Fin 5)
    (hg : g = Prod.fst ∨ g = Prod.fst ∘ Prod.snd ∨ g = Prod.snd ∘ Prod.snd) (i : Fin 5) :
    (∑ s, if i = g s then weight4 a b c d s.1 s.2.1 s.2.2 else 0) =
      ![2 * a + 2 * b + c, 2 * b + 2 * d, 2 * c + d, 2 * b, a] i := by
  rcases hg with rfl | rfl | rfl <;>
    fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_five, weight4] <;> ring

/-- The weighted value bounds of the blocks of `W^{⊗ 4}`. -/
private theorem sum_weight4_mul_value4 (ρ a b c d : ℝ) :
    ∑ s : Fin 5 × Fin 5 × Fin 5, weight4 a b c d s.1 s.2.1 s.2.2 * value4 ρ s.1 s.2.1 s.2.2 =
      6 * b * (ρ / 3 * Real.logb 2 4) + 3 * c * (ρ / 3 * Real.logb 2 6) +
        3 * d * (2 / 3 + ρ / 3 + Real.logb 2 (2 ^ ρ + 2) / 3) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_five, weight4, value4]
  ring

/-- **A step of** [Singh][Singh2026WRate], proof of Theorem 5.2, **assuming** the unproved
zero-penalty laser method `LaserMethodZeroPenalty K`: the laser bound on the value of
`W^{⊗ 4}`. For `ρ ∈ [2, 3]` and positive weights with
`3 a + 6 b + 3 c + 3 d = 1`, `λ ≤ log₂ V_ρ(W^{⊗ 4})` with
`λ = wLaserExponent ρ a b c d`. -/
theorem leLogValue_tpow_four_wState_of_laserMethodZeroPenalty
    (hlaser : LaserMethodZeroPenalty K) {ρ : ℝ} (hρ2 : 2 ≤ ρ) (hρ3 : ρ ≤ 3) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum : 3 * a + 6 * b + 3 * c + 3 * d = 1) :
    LeLogValue ρ (tpow 4 (wState K)) (wLaserExponent ρ a b c d) := by
  have hf := factor4_pos ha hb hc hd
  refine (leLogValue_of_productWeights_of_laserMethodZeroPenalty hlaser (isTight_tpow_wState K 4)
    (S := {s | (s.1 : ℕ) + s.2.1 + s.2.2 = 4})
    (fun s hs => val_add_val_add_val_of_levelBlock_tpow_wState_ne_zero hs)
    ⟨weight4_nonneg ha.le hb.le hc.le hd.le, sum_weight4 hsum⟩
    (fun s hs => weight4_eq_zero a b c d hs) hf hf hf
    (fun i j k hs => weight4_eq_mul a b c d hc hd (i, j, k) hs)
    (marginal_weight4 a b c d _ (Or.inl rfl)) (marginal_weight4 a b c d _ (Or.inr (Or.inl rfl)))
    (marginal_weight4 a b c d _ (Or.inr (Or.inr rfl))) hρ2 hρ3
    (fun s hs => levelBlock_tpow_four_wState_ne_zero s hs)
    (fun s hs => leLogValue_block4 hlaser hρ2 hρ3 s hs)).mono (le_of_eq ?_)
  rw [sum_weight4_mul_value4, wLaserExponent, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ### The rate -/

/-- `W^{⊗ n} ⊗ (W^{⊗ n})^C ⊗ (W^{⊗ n})^{C²}` is a restriction of `W^{⊗ (n + (n + n))}`, since
`W` is invariant under rotation. -/
theorem isRestriction_cycSym_tpow_wState (n : ℕ) :
    IsRestriction (cycSym (tpow n (wState K))) (tpow (n + (n + n)) (wState K)) := by
  rw [cycSym, cycRot_tpow_wState, cycRot_tpow_wState, tpow_add, tpow_add]
  exact ((IsRestriction.refl _).tprod (isRestriction_of_reindex _ _ _ _)).trans
    (isRestriction_of_reindex _ _ _ _)

/-- **A step of** [Singh][Singh2026WRate], Theorem 5.2, which stays open: **assuming** the
zero-penalty laser method `LaserMethodZeroPenalty K` ([Le Gall][LeGall2014], Theorem 4.1 with
`Γ = 0`), which the library does not prove, the laser bound on the rate of `W`. For
`ω ≤ ρ ≤ 3` and positive weights with `3a + 6b + 3c + 3d = 1`, `λ / (4 ρ) ≤ r(W)` over every
field, for `λ = wLaserExponent ρ a b c d`. The paper allows nonnegative weights; positive
weights give the product form used for `Γ = 0`. -/
theorem div_le_mmRate_wState_of_laserMethodZeroPenalty (hlaser : LaserMethodZeroPenalty K)
    {ρ : ℝ} (hω : omega K ≤ ρ) (hρ3 : ρ ≤ 3) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hsum : 3 * a + 6 * b + 3 * c + 3 * d = 1) :
    wLaserExponent ρ a b c d / (4 * ρ) ≤ mmRate (wState K) := by
  have hρ2 : 2 ≤ ρ := (two_le_omega K).trans hω
  have hρ0 : 0 < ρ := by linarith
  have h1 := three_mul_div_le_mmRate_cycSym_of_leLogValue
    (leLogValue_tpow_four_wState_of_laserMethodZeroPenalty hlaser hρ2 hρ3 ha hb hc hd hsum) hω
  have h2 := mmRate_le_mul_of_isRestriction_tpow (by norm_num)
    (isRestriction_cycSym_tpow_wState (K := K) 4)
  have e : wLaserExponent ρ a b c d / (4 * ρ) = 3 * wLaserExponent ρ a b c d / ρ / 12 := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by norm_num)]
  cast_linarith

/-- **A step of** [Singh][Singh2026WRate], Theorem 5.2 (which states `r(W) ≥ 0.42612`), which
stays open: **assuming** the zero-penalty laser method `LaserMethodZeroPenalty K`
([Le Gall][LeGall2014], Theorem 4.1 with `Γ = 0`), which the library does not prove,
`r(W) ≥ 0.426125` over every field. The exponent bound `ω ≤ 9 / 4` is the theorem
`omega_le_nine_quarters`, and the point is `(b, c, d) = (0.0506, 0.0852, 0.1386)`, `a = 1 / 120`
(`nine_mul_le_wLaserExponent`). -/
theorem mmRate_wState_ge_of_laserMethodZeroPenalty (hlaser : LaserMethodZeroPenalty K) :
    (0.426125 : ℝ) ≤ mmRate (wState K) := by
  have h := div_le_mmRate_wState_of_laserMethodZeroPenalty hlaser (omega_le_nine_quarters K)
    (by norm_num) (a := 1 / 120) (b := 253 / 5000) (c := 213 / 2500) (d := 693 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum := nine_mul_le_wLaserExponent
  refine le_trans ?_ h
  rw [le_div_iff₀ (by norm_num)]
  norm_num at hnum ⊢
  linarith

end Cslib.Circuits.Arithmetic.MatrixMultiplication
