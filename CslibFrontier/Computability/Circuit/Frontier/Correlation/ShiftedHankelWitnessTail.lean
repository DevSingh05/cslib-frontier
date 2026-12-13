/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.ShiftedHankel
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Bounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EntrywisePolynomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededBinomialTail

/-!
# Average witness tails for the explicit shifted-Hankel target

Combine the shifted-Hankel rank estimate at a fixed data partition with either the moments of
seed-dependent crossing states or the accepting-witness tail at one fixed cut.

## Main results

* `rank_scaledWitnessPolynomial_le` bounds rank using total polynomial degree and cut width.
* `abs_correlation_shiftedHankelTarget_le_of_scaledPolynomial` uses global approximation error
  and a mean square bound without a restriction on the size of witness fibers.
* `abs_correlation_shiftedHankelTarget_le_of_stateMoments` lets each seed choose a cut and
  degree while preserving the data partition.
* `abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut` gives the finite cut criterion.
-/

public section

namespace Cslib.Circuits.Frontier

open Matrix Set
open scoped BigOperators

private theorem exists_shiftedHankel_rank_exception {m b u : ℕ}
    (D : Set (Fin (m * 2 ^ b))) {γ : ℝ} (hγ : 0 ≤ γ) (r t : ℕ)
    (hleft : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ D.ncard)
    (hright : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ Dᶜ.ncard) :
    ∃ B : Set (Fin (m * b + (m + m - 1 + u)) → Bool),
      (B.ncard : ℝ) / 2 ^ (m * b + (m + m - 1 + u)) ≤
        2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) ∧
      ∀ z ∉ B, 2 ^ b * r ≤
        (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank D := by
  refine ⟨{z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank D <
    2 ^ b * r}, ?_, fun _ hz => le_of_not_gt hz⟩
  rw [div_le_iff₀ (by positivity)]
  exact (ncard_bad_shiftedHankel_seeds_le (u := u) D hγ r t hleft hright).trans_eq (mul_comm _ _)

/-- **Seed-dependent circuit cuts for shifted Hankel.** The internal cut and the truncation
degree can respond to the seed. Only the induced data partition must stay fixed, so the rank
exception is paid once. Distinct witnesses with the same crossing state count once in both
moment budgets. -/
theorem abs_correlation_shiftedHankelTarget_le_of_stateMoments {σ : Signature}
    {m b u w : ℕ}
    (c : Circuit σ ((m * 2 ^ b + (m * b + (m + m - 1 + u))) + w) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool)
    (D : Set (Fin (m * 2 ^ b)))
    (L : (Fin (m * b + (m + m - 1 + u)) → Bool) → Set (Compiler.Vertex c))
    (d : (Fin (m * b + (m + m - 1 + u)) → Bool) → ℕ)
    {γ q δ μ : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q) (r t : ℕ) (hd : ∀ z, 0 < d z)
    (hleft : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ D.ncard)
    (hright : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ Dᶜ.ncard)
    (hgap : ∀ z, (2 : ℝ) ^ ((((Compiler.graph c).edgeCut (L z)).ncard + 1) * d z) ≤
      q ^ 2 * 2 ^ (2 ^ b * r)) :
    let N := Compiler.hiddenNetwork c I fun _ => Acc
    let a := fun z (x : Fin (m * 2 ^ b) → Bool) =>
      (N.feasibleCutStates (L z) (Fin.append x z)).ncard
    (∀ z, Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' N.readIn (L z) = D) →
    (𝔼 z, (∑ x, ((a z x - 1).choose (d z) : ℝ)) / (2 : ℝ) ^ (m * 2 ^ b)) ≤ δ →
    (𝔼 z, (∑ x, ∑ j ∈ Finset.range (d z), ((a z x).choose (j + 1) : ℝ)) /
      (2 : ℝ) ^ (m * 2 ^ b)) ≤ μ →
    |correlation (shiftedHankelTarget m b u)
      {v | ∃ y : Fin w → Bool, c.eval I (Fin.append v y) 0 ∈ Acc}| ≤
        2 * δ + √(1 + 4 * μ) * q + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
  intro N a hD ht hm
  obtain ⟨B, hb, hρ⟩ := exists_shiftedHankel_rank_exception (u := u) D hγ r t hleft hright
  have H := N.abs_correlation_seededQuadForms_le_of_stateMoments L
    (shiftedHankelMatrix m b u) (shiftedHankelTarget m b u)
    mem_shiftedHankelTarget_append_iff B d hd hq ht hm (by
      intro z hz
      rw [hD z]
      exact (hgap z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hρ z hz)) (sq_nonneg q)))
  simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one] at H
  exact H.trans (add_le_add le_rfl hb)

/-- At one fixed cut, a global average accepting-witness tail controls correlation with the
explicit shifted-Hankel target. The cut must leave enough data coordinates on both sides for the
rank estimate. Hidden witness inputs do not enter the seed density or the cut-rank hypothesis. -/
theorem abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut {σ : Signature}
    {m b u w d : ℕ}
    (c : Circuit σ ((m * 2 ^ b + (m * b + (m + m - 1 + u))) + w) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    {γ q δ : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q) (r t : ℕ) (hd : 0 < d)
    (hleft : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤
      (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
        (Compiler.hiddenNetwork c I fun _ => Acc).readIn L).ncard)
    (hright : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤
      (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
        (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)ᶜ.ncard)
    (htail : (∑ v : Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))) → Bool,
      (({y : Fin w → Bool | c.eval I (Fin.append v y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (m * 2 ^ b + (m * b + (m + m - 1 + u))))
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      q ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u)
      {v | ∃ y : Fin w → Bool, c.eval I (Fin.append v y) 0 ∈ Acc}| ≤
        2 * δ + q + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
  let k := m * b + (m + m - 1 + u)
  let D := Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L
  obtain ⟨B, hb, hρ⟩ := exists_shiftedHankel_rank_exception (u := u) D hγ r t hleft hright
  refine (abs_correlation_seededQuadForms_le_of_witnessTail c I Acc L
    (shiftedHankelMatrix m b u) (shiftedHankelTarget m b u)
    mem_shiftedHankelTarget_append_iff B hd hq htail ?_).trans ?_
  · intro z hz
    exact hgap.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hρ z hz)) (sq_nonneg q))
  · exact add_le_add le_rfl hb

open Classical in
/-- Evaluating a degree-`d` polynomial on a product-scaled witness sum costs at most
`(2^w + d).choose d` rank at a cut with `w` crossing wires. -/
theorem rank_scaledWitnessPolynomial_le {σ : Signature} {n k m : ℕ}
    (c : Circuit σ (n + k) m) (I : Interpretation σ Bool) (Acc : Fin m → Set Bool)
    (L : Set (Compiler.Vertex c)) (w : Fin k → Bool → ℝ) (v : Fin n → Bool → ℝ)
    (p : Polynomial ℝ) {d : ℕ} (hd : p.natDegree ≤ d) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    let F := fun x => p.eval (weightedWitnessCount c I Acc w x * ∏ i, v i (x i))
    (Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) => F (e.symm (i, j))).rank ≤
      (2 ^ ((Compiler.graph c).edgeCut L).ncard + d).choose d := by
  intro X e F
  let M := Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) =>
    weightedWitnessCount c I Acc w (e.symm (i, j))
  let G := Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) =>
    (∏ a : X, v a (i a)) * ∏ b : ↥Xᶜ, v b (j b)
  have hg : G.rank ≤ 1 := Matrix.rank_outer_le_one _ _
  let A := Matrix.of fun i j => M i j * G i j
  have hA : A.rank ≤ 2 ^ ((Compiler.graph c).edgeCut L).ncard := by
    refine (Cslib.ForMathlib.Matrix.rank_hadamard_le M G).trans ?_
    simpa only [mul_one] using Nat.mul_le_mul (rank_weightedWitnessCount_le c I Acc L w) hg
  have hf (i j) : F (e.symm (i, j)) = p.eval (A i j) := by
    let x := e.symm (i, j)
    have hi : X.domRestrict x = i := congrArg Prod.fst (e.apply_symm_apply (i, j))
    have hj : Xᶜ.domRestrict x = j := congrArg Prod.snd (e.apply_symm_apply (i, j))
    have hprod : G (X.domRestrict x) (Xᶜ.domRestrict x) = ∏ a, v a (x a) :=
      Fintype.prod_subtype_mul_prod_subtype (· ∈ X) (fun a => v a (x a))
    rw [hi, hj] at hprod
    simp only [A, Matrix.of_apply, hprod]
    rfl
  simp_rw [hf]
  exact (A.rank_row_eval_le_choose (fun _ => p) (fun _ => hd)).trans
    (Nat.choose_le_choose _ (Nat.add_le_add_right hA _))

open Classical in
/-- A low-degree real fit to the acceptance sign at a single cut suffices for shifted
Hankel. Only its global mean absolute error and mean square enter the estimate. -/
theorem abs_correlation_shiftedHankelTarget_le_of_scaledPolynomial {σ : Signature}
    {m b u w d : ℕ}
    (c : Circuit σ ((m * 2 ^ b + (m * b + (m + m - 1 + u))) + w) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    {γ q δ P : ℝ} (hP : 1 ≤ P) (hγ : 0 ≤ γ) (hq : 0 ≤ q) (r t : ℕ)
    (hleft : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤
      (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
        (Compiler.hiddenNetwork c I fun _ => Acc).readIn L).ncard)
    (hright : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤
      (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
        (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)ᶜ.ncard)
    (W : Fin w → Bool → ℝ) (v : Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))) → Bool → ℝ)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d)
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      q ^ 2 * 2 ^ (2 ^ b * r)) :
    let N := m * 2 ^ b + (m * b + (m + m - 1 + u))
    let T := {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}
    let F := fun x => p.eval (weightedWitnessCount c I (fun _ => Acc) W x * ∏ i, v i (x i))
    (∑ x, |(if x ∈ T then (1 : ℝ) else -1) - F x|) ≤ δ * 2 ^ N →
    (∑ x, F x ^ 2) ≤ P ^ 2 * 2 ^ (d + 3) * 2 ^ N →
    |correlation (shiftedHankelTarget m b u) T| ≤
      δ + P * q + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
  intro N T F herr hmass
  let X := (Compiler.hiddenNetwork c I fun _ => Acc).readIn L
  let D := Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' X
  obtain ⟨B, hb, hρ⟩ := exists_shiftedHankel_rank_exception (u := u) D hγ r t hleft hright
  let K : ℝ := 2 ^ (d + 3)
  have hK : 0 < K := by unfold K; positivity
  have h := abs_correlation_seededQuadForms_le_of_weightedRank (shiftedHankelMatrix m b u)
    (shiftedHankelTarget m b u) T mem_shiftedHankelTarget_append_iff B X F
    (ε := δ) (div_nonneg hq (Real.sqrt_nonneg K)) (by
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) herr
      by_cases hx : x ∈ T <;> simp [hx]) hmass
  rw [Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq (zero_le_one.trans hP), mul_assoc P,
    show √((2 : ℝ) ^ (d + 3)) * (q / √K) = q from mul_div_cancel₀ _ (by positivity)] at h
  refine (h ?_).trans (add_le_add le_rfl hb)
  intro z hz
  let a := ((Compiler.graph c).edgeCut L).ncard
  have ha : (2 ^ a + d).choose d ≤ 2 ^ ((a + 1) * d) := by
    refine (Nat.choose_add_le_add_one_pow _ _).trans ?_
    rw [pow_mul, pow_succ, mul_two]
    exact Nat.pow_le_pow_left (Nat.add_le_add_left Nat.one_le_two_pow _) _
  have H := (rank_scaledWitnessPolynomial_le c I (fun _ => Acc) L W v p hp).trans ha
  refine (Nat.cast_le.mpr H).trans ?_
  rw [div_pow, Real.sq_sqrt hK.le, div_mul_eq_mul_div, le_div_iff₀ hK]
  refine le_trans ?_ (hgap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hρ z hz)) (sq_nonneg q)))
  simp only [Nat.cast_pow, Nat.cast_ofNat, K, ← pow_add, Nat.add_assoc, a, le_refl]

end Cslib.Circuits.Frontier
