/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map

/-!
# Distributions of product form maximize entropy among their couplings

Let `P` be a distribution on triples `I × J × L` that, on a set `S` containing its support, has
*product form* `P (i, j, k) = f i · g j · h k` with positive factors. Then every distribution `Q`
supported in `S` with the same three marginals as `P` has `H(Q) ≤ H(P)`
(`Cslib.Probability.PMF.entropy_le_entropy_of_eq_mul_mul`).

The proof is Gibbs' inequality (`Cslib.Probability.PMF.entropy_le_sum_mul_surprisal`):
`H(Q)` is at most the cross-entropy `∑ Q · surprisal P`. Write
`ℓ (i, j, k) = log f i + log g j + log h k`. On `S` the surprisal of `P` is `-ℓ / log 2`, and
`∑ Q ℓ` depends only on the marginals of `Q`, so the cross-entropy equals
`-∑ P ℓ / log 2 = H(P)`.

In the notation of [Le Gall][LeGall2014], §3, such a `P` has penalty `Γ_S(P) = 0`. That a
product-form distribution is the maximum-entropy distribution with its marginals is stated in
[Singh][Singh2026WRate], §5 (the paragraph "Higher powers" before Theorem 5.4).

## Main results

* `Cslib.Probability.PMF.entropy_le_entropy_of_eq_mul_mul`: product form maximizes entropy among
  distributions on `S` with the same marginals.
* `Cslib.Probability.PMF.entropy_map_ofRealWeights`: the entropies of the images of a
  distribution given by real weights (`Cslib.Probability.PMF.ofRealWeights`).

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
    (hP : ∀ i j k, (i, j, k) ∈ S → (P (i, j, k)).toReal = f i * g j * h k)
    (hQS : ∀ s, Q s ≠ 0 → s ∈ S) (h₁ : Q.map Prod.fst = P.map Prod.fst)
    (h₂ : Q.map (Prod.fst ∘ Prod.snd) = P.map (Prod.fst ∘ Prod.snd))
    (h₃ : Q.map (Prod.snd ∘ Prod.snd) = P.map (Prod.snd ∘ Prod.snd)) :
    entropy Q ≤ entropy P := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite L
  replace hP : ∀ s ∈ S, (P s).toReal = f s.1 * g s.2.1 * h s.2.2 := fun ⟨i, j, k⟩ hs =>
    hP i j k hs
  set ℓ : I × J × L → ℝ := fun s => Real.log (f s.1) + Real.log (g s.2.1) + Real.log (h s.2.2)
  -- `∑ Q ℓ = ∑ P ℓ`: each summand of `ℓ` sees one marginal
  have hmarg : ∑ s, (Q s).toReal * ℓ s = ∑ s, (P s).toReal * ℓ s := by
    have e2 : ∀ (R : PMF (I × J × L)), ∑ s, (R s).toReal * Real.log (g s.2.1) =
        ∑ j, ((R.map (Prod.fst ∘ Prod.snd)) j).toReal * Real.log (g j) := fun R =>
      (sum_map_mul R (Prod.fst ∘ Prod.snd) fun j => Real.log (g j)).symm
    have e3 : ∀ (R : PMF (I × J × L)), ∑ s, (R s).toReal * Real.log (h s.2.2) =
        ∑ k, ((R.map (Prod.snd ∘ Prod.snd)) k).toReal * Real.log (h k) := fun R =>
      (sum_map_mul R (Prod.snd ∘ Prod.snd) fun k => Real.log (h k)).symm
    simp only [ℓ, mul_add, Finset.sum_add_distrib, sum_mul_fst_eq h₁ fun i => Real.log (f i),
      e2, e3, h₂, h₃]
  -- on distributions vanishing off `S`, the surprisal of `P` is `-ℓ / log 2`
  have hsur : ∀ R : PMF (I × J × L), (∀ s, R s ≠ 0 → s ∈ S) →
      ∑ s, (R s).toReal * surprisal P s = -(∑ s, (R s).toReal * ℓ s) / Real.log 2 := by
    intro R hR
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : R s = 0
    · simp [hs]
    · rw [surprisal, Real.logb, hP s (hR s hs), Real.log_mul (mul_pos (hf _) (hg _)).ne' (hh _).ne',
        Real.log_mul (hf _).ne' (hg _).ne']
      simp only [ℓ]
      ring
  have hsupp : Q.support ⊆ P.support := fun s hs => by
    rw [PMF.mem_support_iff] at hs ⊢
    intro h0
    have hPs := hP s (hQS s hs)
    rw [h0, ENNReal.toReal_zero] at hPs
    exact (mul_pos (mul_pos (hf _) (hg _)) (hh _)).ne hPs
  calc entropy Q ≤ ∑ s, (Q s).toReal * surprisal P s := entropy_le_sum_mul_surprisal hsupp
    _ = entropy P := by rw [hsur Q hQS, hmarg, ← hsur P hPS, entropy_eq_sum_surprisal]

/-! ### Distributions given by real weights -/

/-- The entropy of an image of a distribution with real weights: the fibre sums of the
weights. -/
theorem entropy_map_ofRealWeights {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    {w : Ω → ℝ} (h : (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1) (f : Ω → β) :
    entropy ((ofRealWeights h).map f) =
      (∑ b, Real.negMulLog (∑ a, if b = f a then w a else 0)) / Real.log 2 := by
  rw [entropy_eq_sum]
  simp only [map_apply_toReal, ofRealWeights_toReal]

end Cslib.Probability.PMF
