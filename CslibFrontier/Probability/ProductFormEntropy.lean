/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map

/-!
# Distributions of product form maximize entropy among their couplings

Let `P` be a distribution on triples `I × J × L` that, on a set `S` containing its support, has
*product form* `P (i, j, k) = f i · g j · h k` with positive factors. Then every distribution `Q`
supported in `S` with the same three marginals as `P` has `H(Q) ≤ H(P)`
(`Cslib.Probability.PMF.entropy_le_entropy_of_eq_mul_mul`).

The proof is Gibbs' inequality. Write `ℓ (i, j, k) = log f i + log g j + log h k`. Then
`-∑ P log P = -∑ P ℓ`, and `∑ Q ℓ` depends only on the marginals of `Q`, so it equals `∑ P ℓ`.
Termwise `-Q log Q + Q ℓ ≤ P - Q` (from `log x ≤ x - 1` where `Q > 0`), and summing gives
`H(Q) ≤ -∑ Q ℓ = H(P)`.

In the notation of [Le Gall][LeGall2014], §3, such a `P` has penalty `Γ_S(P) = 0`; this is the
observation of [Le Gall][LeGall2014], §4.2, and of [Singh][Singh2026WRate], §5 (the paragraph
before Theorem 5.4), that a product-form distribution is the maximum-entropy distribution with
its marginals.

## Main results

* `Cslib.Probability.PMF.entropy_le_entropy_of_eq_mul_mul`: product form maximizes entropy among
  distributions on `S` with the same marginals.
* `Cslib.Probability.PMF.ofRealWeights`, `Cslib.Probability.PMF.entropy_map_ofRealWeights`:
  distributions given by real weights, and the entropies of their images.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §§3–4
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], §5
-/

public section

namespace Cslib.Probability.PMF

variable {I J L : Type*}

/-- The expectation of a function of the first coordinate depends only on the first marginal. -/
private theorem sum_mul_fst_eq [Fintype I] [Fintype J] [Fintype L] {P Q : PMF (I × J × L)}
    (h : Q.map Prod.fst = P.map Prod.fst)
    (u : I → ℝ) : ∑ s, (Q s).toReal * u s.1 = ∑ s, (P s).toReal * u s.1 := by
  rw [← sum_map_mul Q Prod.fst u, ← sum_map_mul P Prod.fst u, h]

/-- **Product form maximizes entropy among couplings with the same marginals.** If `P` vanishes
off `S` and equals `f i · g j · h k` on `S` with positive `f`, `g`, `h`, then every `Q` vanishing
off `S` with the three marginals of `P` has `entropy Q ≤ entropy P`. -/
theorem entropy_le_entropy_of_eq_mul_mul [Finite I] [Finite J] [Finite L] {P Q : PMF (I × J × L)}
    {S : Set (I × J × L)}
    {f : I → ℝ} {g : J → ℝ} {h : L → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j)
    (hh : ∀ k, 0 < h k) (hPS : ∀ s, P s ≠ 0 → s ∈ S)
    (hP : ∀ s ∈ S, (P s).toReal = f s.1 * g s.2.1 * h s.2.2) (hQS : ∀ s, Q s ≠ 0 → s ∈ S)
    (h₁ : Q.map Prod.fst = P.map Prod.fst)
    (h₂ : Q.map (fun s => s.2.1) = P.map (fun s => s.2.1))
    (h₃ : Q.map (fun s => s.2.2) = P.map (fun s => s.2.2)) :
    entropy Q ≤ entropy P := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite L
  set ℓ : I × J × L → ℝ := fun s => Real.log (f s.1) + Real.log (g s.2.1) + Real.log (h s.2.2)
  -- `∑ Q ℓ = ∑ P ℓ`: each summand of `ℓ` sees one marginal
  have hmarg : ∑ s, (Q s).toReal * ℓ s = ∑ s, (P s).toReal * ℓ s := by
    have e2 : ∀ (R : PMF (I × J × L)), ∑ s, (R s).toReal * Real.log (g s.2.1) =
        ∑ j, ((R.map fun s => s.2.1) j).toReal * Real.log (g j) := fun R =>
      (sum_map_mul R (fun s => s.2.1) fun j => Real.log (g j)).symm
    have e3 : ∀ (R : PMF (I × J × L)), ∑ s, (R s).toReal * Real.log (h s.2.2) =
        ∑ k, ((R.map fun s => s.2.2) k).toReal * Real.log (h k) := fun R =>
      (sum_map_mul R (fun s => s.2.2) fun k => Real.log (h k)).symm
    simp only [ℓ, mul_add, Finset.sum_add_distrib, sum_mul_fst_eq h₁ fun i => Real.log (f i),
      e2, e3, h₂, h₃]
  -- `-∑ P log P = -∑ P ℓ`
  have hPℓ : ∑ s, Real.negMulLog (P s).toReal = -∑ s, (P s).toReal * ℓ s := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : P s = 0
    · simp [hs]
    · rw [Real.negMulLog, hP s (hPS s hs), Real.log_mul (mul_pos (hf _) (hg _)).ne' (hh _).ne',
        Real.log_mul (hf _).ne' (hg _).ne']
      ring
  -- termwise Gibbs: `-q log q + q ℓ ≤ p - q`
  have hterm : ∀ s, Real.negMulLog (Q s).toReal + (Q s).toReal * ℓ s ≤
      (P s).toReal - (Q s).toReal := by
    intro s
    rcases (ENNReal.toReal_nonneg (a := Q s)).eq_or_lt with hq | hq
    · rw [← hq, Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact ENNReal.toReal_nonneg
    · have hsS : s ∈ S := hQS s fun h0 => by simp [h0] at hq
      have hp : 0 < (P s).toReal := by
        rw [hP s hsS]; exact mul_pos (mul_pos (hf _) (hg _)) (hh _)
      have hℓ : ℓ s = Real.log (P s).toReal := by
        rw [hP s hsS, Real.log_mul (mul_pos (hf _) (hg _)).ne' (hh _).ne',
          Real.log_mul (hf _).ne' (hg _).ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
      rw [Real.log_div hp.ne' hq.ne'] at hlog
      rw [hℓ, Real.negMulLog]
      have := mul_le_mul_of_nonneg_left hlog hq.le
      have e : (Q s).toReal * ((P s).toReal / (Q s).toReal - 1) = (P s).toReal - (Q s).toReal := by
        field_simp
      linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self,
    hmarg] at hsum
  rw [entropy_eq_sum, entropy_eq_sum, hPℓ]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le

/-! ### Distributions given by real weights -/

/-- The distribution on a finite type with nonnegative real weights `w` summing to `1`. -/
@[expose] noncomputable def ofRealWeights {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (h₀ : ∀ s, 0 ≤ w s) (h₁ : ∑ s, w s = 1) : PMF Ω :=
  PMF.ofFintype (fun s => ENNReal.ofReal (w s)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h₀ s, h₁, ENNReal.ofReal_one]

theorem toReal_ofRealWeights {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (h₀ : ∀ s, 0 ≤ w s)
    (h₁ : ∑ s, w s = 1) (s : Ω) : (ofRealWeights w h₀ h₁ s).toReal = w s := by
  simp [ofRealWeights, ENNReal.toReal_ofReal (h₀ s)]

theorem ofRealWeights_ne_zero_iff {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (h₀ : ∀ s, 0 ≤ w s)
    (h₁ : ∑ s, w s = 1) (s : Ω) : ofRealWeights w h₀ h₁ s ≠ 0 ↔ w s ≠ 0 := by
  simp only [ofRealWeights, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨fun h => h.ne', fun h => (h₀ s).lt_of_ne' h⟩

/-- The entropy of an image of a distribution with real weights: the fibre sums of the
weights. -/
theorem entropy_map_ofRealWeights {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (w : Ω → ℝ) (h₀ : ∀ s, 0 ≤ w s) (h₁ : ∑ s, w s = 1) (f : Ω → β) :
    entropy ((ofRealWeights w h₀ h₁).map f) =
      (∑ b, Real.negMulLog (∑ a, if b = f a then w a else 0)) / Real.log 2 := by
  rw [entropy_eq_sum]
  simp only [map_apply_toReal, toReal_ofRealWeights]

end Cslib.Probability.PMF
