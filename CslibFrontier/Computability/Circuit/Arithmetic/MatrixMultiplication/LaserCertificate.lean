/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserMethod
public import CslibFrontier.Probability.ProductFormEntropy
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rational certificates for the zero-penalty laser method

One application of `Cslib.Circuits.Arithmetic.MatrixMultiplication.LaserMethodZeroPenalty` to
a tight tensor `T` whose labels all lie in `Fin (m + 1)`, with nonzero blocks on the level
triples `(i, j, k)` with `i + j + k = m` selected by a Boolean predicate `inS`, is checked here
from rational data (`Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert`):

* the distribution is the product form `P(i, j, k) = f₀(i) f₁(j) f₂(k)` on the selected
  triples, with positive rational factors summing to `1` there, so that it has zero penalty
  by `Cslib.Probability.PMF.entropy_le_entropy_of_eq_mul_mul` (this is the case `P = Q` of
  [Le Gall][LeGall2014], §5, Algorithm B);
* block values are lower bounds of the form `(a + b log 2 + c log(999/1000)) / log 2`
  (`Cslib.Circuits.Arithmetic.MatrixMultiplication.coeffValue`), with rational `a, b, c`;
* each marginal entropy term `-M log M` is bounded below with `log M ≤ log y + M / y - 1`
  at a grid point `y = 2^{-k} (999/1000)^j`
  (`Cslib.Circuits.Arithmetic.MatrixMultiplication.le_negMulLog_of_gridPt`), which is exact in
  the two constants `log 2` and `log (999/1000)`.

The resulting conditions (`Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert.Valid`) are
finitely many rational equalities and inequalities, decided by evaluation, and
`Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_of_nodeCert` turns them into a
value bound for `T`.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.coeffValue`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert.Valid`.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_of_nodeCert`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.coeffValue_edgeCoeff_le`: the lower bound for
  `ρ / 3 · log₂ N` at `ρ = 9 / 4`.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], Theorem 4.1
  and §5
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor Cslib.Probability.PMF Finset

/-! ### Logarithm bounds in the constants `log 2` and `log (999/1000)` -/

/-- The constant `log (999 / 1000)`. -/
@[expose] noncomputable def logC : ℝ := Real.log (999 / 1000)

theorem logC_def : logC = Real.log (999 / 1000) := rfl

theorem logC_neg : logC < 0 := Real.log_neg (by norm_num) (by norm_num)

/-- The real number `(a + b log 2 + c log (999/1000)) / log 2` of a coefficient triple. -/
@[expose] noncomputable def coeffValue (c : ℚ × ℚ × ℚ) : ℝ :=
  ((c.1 : ℝ) + c.2.1 * Real.log 2 + c.2.2 * logC) / Real.log 2

/-- The grid point `2^{-k} (999/1000)^j`. -/
@[expose] def gridPt (k j : ℕ) : ℚ := (1 / 2) ^ k * (999 / 1000) ^ j

theorem gridPt_pos (k j : ℕ) : (0 : ℝ) < (gridPt k j : ℝ) := by
  rw [gridPt]; push_cast; positivity

theorem log_gridPt (k j : ℕ) :
    Real.log (gridPt k j : ℝ) = -(k * Real.log 2) + j * logC := by
  rw [gridPt]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, one_div,
    Real.log_inv, logC]
  ring

/-- **`-M log M` from a grid point**: `log M ≤ log y + M / y - 1` for `y = 2^{-k} (999/1000)^j`
gives `M k log 2 - M j log(999/1000) - M (M / y - 1) ≤ -M log M`. -/
theorem le_negMulLog_of_gridPt {M : ℝ} (hM : 0 ≤ M) (k j : ℕ) :
    M * k * Real.log 2 - M * j * logC - M * (M / (gridPt k j : ℝ) - 1) ≤ Real.negMulLog M := by
  rcases hM.eq_or_lt with rfl | hM
  · simp
  have hy := gridPt_pos k j
  have h := Real.log_le_sub_one_of_pos (div_pos hM hy)
  rw [Real.log_div hM.ne' hy.ne', log_gridPt] at h
  rw [Real.negMulLog]
  nlinarith [mul_le_mul_of_nonneg_left h hM.le]

/-- The coefficients of the lower bound `ρ / 3 · log₂ N ≥ (3/4) (k log 2 + j log(999/1000) + 1 -
2^k (999/1000)^j / N) / log 2` at `ρ = 9 / 4`. -/
@[expose] def edgeCoeff (N k j : ℕ) : ℚ × ℚ × ℚ :=
  (3 / 4 * (1 - 2 ^ k * (999 / 1000) ^ j / N), 3 / 4 * k, 3 / 4 * j)

theorem coeffValue_edgeCoeff_le {N : ℕ} (hN : 0 < N) (k j : ℕ) :
    coeffValue (edgeCoeff N k j) ≤ 9 / 4 / 3 * Real.logb 2 N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : (0 : ℝ) < 2 ^ k * (999 / 1000) ^ j := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hy hN')
  rw [Real.log_div hy.ne' hN'.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [coeffValue, edgeCoeff, Real.logb, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hl2.le
  push_cast
  rw [logC]
  nlinarith

/-! ### Certificates -/

/-- **A product-form certificate** for one application of the zero-penalty laser method: the
factors `f₀, f₁, f₂` of the distribution, the grid exponents `(k, j)` and the value of every
marginal entry, and the certified coefficient triple of the value. -/
structure NodeCert where
  /-- The factor of the first label. -/
  f₀ : List ℚ
  /-- The factor of the second label. -/
  f₁ : List ℚ
  /-- The factor of the third label. -/
  f₂ : List ℚ
  /-- The grid exponents for the first marginal. -/
  kj₀ : List (ℕ × ℕ)
  /-- The grid exponents for the second marginal. -/
  kj₁ : List (ℕ × ℕ)
  /-- The grid exponents for the third marginal. -/
  kj₂ : List (ℕ × ℕ)
  /-- The first marginal. -/
  mg₀ : List ℚ
  /-- The second marginal. -/
  mg₁ : List ℚ
  /-- The third marginal. -/
  mg₂ : List ℚ
  /-- The certified value coefficients. -/
  val : ℚ × ℚ × ℚ

/-- A sum over the triples `(i, j, m - i - j)` with `i + j ≤ m`. -/
@[expose] def simplexSum (m : ℕ) (g : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), if i + j ≤ m then g i j (m - i - j) else 0

namespace NodeCert

variable (c : NodeCert) (m : ℕ) (inS : ℕ → ℕ → ℕ → Bool)

/-- The weight of a selected triple. -/
@[expose] def wt (i j k : ℕ) : ℚ :=
  if inS i j k then c.f₀.getD i 1 * c.f₁.getD j 1 * c.f₂.getD k 1 else 0

/-- The coordinate `ℓ` of a triple. -/
@[expose] def sel (ℓ i j k : ℕ) : ℕ := if ℓ = 0 then i else if ℓ = 1 then j else k

/-- The marginal `P_ℓ(b)`. -/
@[expose] def marg (ℓ b : ℕ) : ℚ :=
  simplexSum m fun i j k => if sel ℓ i j k = b then c.wt inS i j k else 0

/-- The stored marginal entry `P_ℓ(b)`. -/
@[expose] def mg (ℓ b : ℕ) : ℚ :=
  (if ℓ = 0 then c.mg₀ else if ℓ = 1 then c.mg₁ else c.mg₂).getD b 0

/-- The grid exponents of the marginal entry `P_ℓ(b)`. -/
@[expose] def kj (ℓ b : ℕ) : ℕ × ℕ :=
  (if ℓ = 0 then c.kj₀ else if ℓ = 1 then c.kj₁ else c.kj₂).getD b (0, 0)

/-- The coefficients of the lower bound on `-P_ℓ(b) log P_ℓ(b)`. -/
@[expose] def entTerm (ℓ b : ℕ) : ℚ × ℚ × ℚ :=
  (-(c.mg ℓ b * (c.mg ℓ b / gridPt (c.kj ℓ b).1 (c.kj ℓ b).2 - 1)),
    c.mg ℓ b * (c.kj ℓ b).1, -(c.mg ℓ b * (c.kj ℓ b).2))

/-- The certified lower bound, coefficient by coefficient: entropy terms divided by `3` plus the
weighted block values. -/
@[expose] def lb (cv : ℕ → ℕ → ℕ → ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  ((∑ ℓ ∈ range 3, ∑ b ∈ range (m + 1), (c.entTerm ℓ b).1) / 3 +
      simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).1),
    (∑ ℓ ∈ range 3, ∑ b ∈ range (m + 1), (c.entTerm ℓ b).2.1) / 3 +
      simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).2.1),
    (∑ ℓ ∈ range 3, ∑ b ∈ range (m + 1), (c.entTerm ℓ b).2.2) / 3 +
      simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).2.2))

/-- **Validity of a certificate**: positive factors, total weight `1`, the stored marginals, and
the certified value below the lower bound (the coefficient of `log (999/1000) < 0` above it). -/
@[expose] def Valid (cv : ℕ → ℕ → ℕ → ℚ × ℚ × ℚ) : Prop :=
  (∀ i, i < m + 1 → 0 < c.f₀.getD i 1) ∧ (∀ i, i < m + 1 → 0 < c.f₁.getD i 1) ∧
    (∀ i, i < m + 1 → 0 < c.f₂.getD i 1) ∧ simplexSum m (c.wt inS) = 1 ∧
    (∀ ℓ, ℓ < 3 → ∀ b, b < m + 1 → c.marg m inS ℓ b = c.mg ℓ b) ∧
    c.val.1 ≤ (c.lb m inS cv).1 ∧ c.val.2.1 ≤ (c.lb m inS cv).2.1 ∧
    (c.lb m inS cv).2.2 ≤ c.val.2.2

instance (cv : ℕ → ℕ → ℕ → ℚ × ℚ × ℚ) : Decidable (c.Valid m inS cv) := by
  unfold Valid; infer_instance

end NodeCert

/-! ### From certificates to value bounds -/

/-- A sum over `Fin (m + 1)³` of a function supported on the triples summing to `m`, as a
`simplexSum`. -/
theorem sum_fin_eq_simplexSum (m : ℕ) (g : ℕ → ℕ → ℕ → ℚ) :
    ∑ s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        (if (s.1 : ℕ) + s.2.1 + s.2.2 = m then (g s.1 s.2.1 s.2.2 : ℝ) else 0) =
      (simplexSum m g : ℝ) := by
  rw [simplexSum, Rat.cast_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rat.cast_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (i : ℕ) + j ≤ m
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨m - i - j, by omega⟩ : Fin (m + 1))]
    · simp only [show (i : ℕ) + j + (m - i - j) = m by omega, ↓reduceIte]
    · intro k _ hk
      split_ifs with h'
      · exact absurd (Fin.ext (by simp only; omega)) hk
      · rfl
    · simp
  · simp only [h, ↓reduceIte, Rat.cast_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h'
    · exact absurd h' (by omega)
    · rfl

/-- **A valid certificate gives a value bound**: for a tight tensor with labels in
`Fin (m + 1)` whose nonzero blocks are the selected triples summing to `m`, and lower bounds
`coeffValue (cv s)` on the values of those blocks, a valid certificate gives the lower bound
`coeffValue c.val` on the value of `T`, by the zero-penalty laser method. -/
theorem leLogValue_of_nodeCert {K : Type*} [Field K] (hlaser : LaserMethodZeroPenalty K)
    {ρ : ℝ} (hρ2 : 2 ≤ ρ) (hρ3 : ρ ≤ 3) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor K X Y Z) {m : ℕ} (lx : X → Fin (m + 1)) (ly : Y → Fin (m + 1))
    (lz : Z → Fin (m + 1)) (htight : IsTight lx ly lz T) (inS : ℕ → ℕ → ℕ → Bool)
    (c : NodeCert) (cv : ℕ → ℕ → ℕ → ℚ × ℚ × ℚ)
    (hsupp : ∀ s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1), levelBlock lx ly lz s T ≠ 0 ↔
      ((s.1 : ℕ) + s.2.1 + s.2.2 = m ∧ inS s.1 s.2.1 s.2.2 = true))
    (hval : ∀ s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1), (s.1 : ℕ) + s.2.1 + s.2.2 = m →
      inS s.1 s.2.1 s.2.2 = true →
      LeLogValue ρ (levelBlock lx ly lz s T) (coeffValue (cv s.1 s.2.1 s.2.2)))
    (hc : c.Valid m inS cv) : LeLogValue ρ T (coeffValue c.val) := by
  obtain ⟨h₀, h₁, h₂, hsum, hmg, hA, hB, hC⟩ := hc
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlc := logC_neg
  -- the weights
  have hwt : ∀ i j k : ℕ, i ≤ m → j ≤ m → k ≤ m → 0 ≤ c.wt inS i j k := fun i j k hi hj hk => by
    unfold NodeCert.wt
    split_ifs
    · exact (mul_pos (mul_pos (h₀ i (by omega)) (h₁ j (by omega)) ) (h₂ k (by omega))).le
    · exact le_rfl
  set w : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → ℝ := fun s =>
    if (s.1 : ℕ) + s.2.1 + s.2.2 = m then (c.wt inS s.1 s.2.1 s.2.2 : ℝ) else 0 with hw
  have hw0 : ∀ s, 0 ≤ w s := fun s => by
    simp only [hw]
    split_ifs
    · exact_mod_cast hwt _ _ _ (by omega) (by omega) (by omega)
    · exact le_rfl
  have hw1 : ∑ s, w s = 1 := by
    rw [hw, sum_fin_eq_simplexSum, hsum, Rat.cast_one]
  set P := ofRealWeights w hw0 hw1 with hP
  have hS : ∀ s, P s ≠ 0 → (s.1 : ℕ) + s.2.1 + s.2.2 = m ∧ inS s.1 s.2.1 s.2.2 = true :=
    fun s hs => by
      rw [hP, ofRealWeights_ne_zero_iff] at hs
      simp only [hw] at hs
      split_ifs at hs with h
      · refine ⟨h, ?_⟩
        by_contra hin
        simp [NodeCert.wt, hin] at hs
      · exact absurd rfl hs
  have hlas := hlaser T lx ly lz htight P (fun s hs => (hsupp s).mpr (hS s hs))
    (fun Q hQ e₁ e₂ e₃ => entropy_le_entropy_of_eq_mul_mul
      (S := {s | (s.1 : ℕ) + s.2.1 + s.2.2 = m ∧ inS s.1 s.2.1 s.2.2 = true})
      (f := fun i => (c.f₀.getD i 1 : ℝ)) (g := fun i => (c.f₁.getD i 1 : ℝ))
      (h := fun i => (c.f₂.getD i 1 : ℝ))
      (fun i => by exact_mod_cast h₀ i i.isLt) (fun i => by exact_mod_cast h₁ i i.isLt)
      (fun i => by exact_mod_cast h₂ i i.isLt) hS
      (fun s hs => by
        rw [hP, toReal_ofRealWeights]
        simp only [hw, hs.1, NodeCert.wt, hs.2, ↓reduceIte]
        push_cast
        ring)
      (fun s hs => (hsupp s).mp (hQ s hs)) e₁ e₂ e₃)
    ρ hρ2 hρ3 (fun s => coeffValue (cv s.1 s.2.1 s.2.2))
    (fun s hs => hval s (hS s hs).1 (hS s hs).2)
  refine hlas.mono ?_
  -- the marginal entropies
  have hent : ∀ (ℓ : ℕ) (g : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → Fin (m + 1)), ℓ < 3 →
      (∀ s, (g s : ℕ) = NodeCert.sel ℓ s.1 s.2.1 s.2.2) →
      ∑ b ∈ range (m + 1), (((c.entTerm ℓ b).1 : ℝ) +
          (c.entTerm ℓ b).2.1 * Real.log 2 + (c.entTerm ℓ b).2.2 * logC) ≤
        entropy (P.map g) * Real.log 2 := fun ℓ g hℓ hg => by
    rw [hP, entropy_map_ofRealWeights, div_mul_cancel₀ _ hl2.ne']
    have hm : ∀ b : Fin (m + 1), (∑ a, if b = g a then w a else 0) = (c.mg ℓ b : ℝ) :=
      fun b => by
        rw [← hmg ℓ hℓ b b.isLt, NodeCert.marg, ← sum_fin_eq_simplexSum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hw]
        by_cases hb : b = g a
        · have : NodeCert.sel ℓ a.1 a.2.1 a.2.2 = b := by rw [← hg, hb]
          simp [hb, this]
        · have : NodeCert.sel ℓ a.1 a.2.1 a.2.2 ≠ b := fun h => hb (Fin.ext (by rw [hg, h]))
          simp [hb, this]
    have hmnn : ∀ b : Fin (m + 1), 0 ≤ (c.mg ℓ b : ℝ) := fun b => by
      rw [← hm b]
      exact Finset.sum_nonneg fun a _ => by split_ifs; exacts [hw0 a, le_rfl]
    simp_rw [hm]
    rw [← Fin.sum_univ_eq_sum_range (fun b => ((c.entTerm ℓ b).1 : ℝ) +
      (c.entTerm ℓ b).2.1 * Real.log 2 + (c.entTerm ℓ b).2.2 * logC)]
    refine Finset.sum_le_sum fun b _ => ?_
    have := le_negMulLog_of_gridPt (hmnn b) (c.kj ℓ b).1 (c.kj ℓ b).2
    simp only [NodeCert.entTerm]
    push_cast
    linarith
  have e₀ := hent 0 Prod.fst (by norm_num) fun s => by simp [NodeCert.sel]
  have e₁ := hent 1 (fun s => s.2.1) (by norm_num) fun s => by simp [NodeCert.sel]
  have e₂ := hent 2 (fun s => s.2.2) (by norm_num) fun s => by simp [NodeCert.sel]
  -- the weighted block values
  have hv : (∑ s, (P s).toReal * coeffValue (cv s.1 s.2.1 s.2.2)) * Real.log 2 =
      (simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).1) : ℝ) +
        (simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).2.1) : ℝ) * Real.log 2 +
        (simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).2.2) : ℝ) * logC := by
    rw [← sum_fin_eq_simplexSum, ← sum_fin_eq_simplexSum, ← sum_fin_eq_simplexSum,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hP, toReal_ofRealWeights]
    simp only [hw, coeffValue]
    split_ifs
    · push_cast
      field_simp
    · simp
  -- assemble
  have hA' : (c.val.1 : ℝ) ≤ (c.lb m inS cv).1 := by exact_mod_cast hA
  have hB' : (c.val.2.1 : ℝ) ≤ (c.lb m inS cv).2.1 := by exact_mod_cast hB
  have hC' : ((c.lb m inS cv).2.2 : ℝ) ≤ c.val.2.2 := by exact_mod_cast hC
  simp only [NodeCert.lb] at hA' hB' hC'
  push_cast at hA' hB' hC'
  have h3 : ∀ f : ℕ → ℝ, ∑ ℓ ∈ range 3, f ℓ = f 0 + f 1 + f 2 := fun f => by
    simp [Finset.sum_range_succ]
  simp only [h3] at hA' hB' hC'
  rw [coeffValue, div_le_iff₀ hl2]
  have kB := mul_le_mul_of_nonneg_right hB' hl2.le
  have kC := mul_le_mul_of_nonpos_right hC' hlc.le
  rw [show ((entropy (P.map Prod.fst) + entropy (P.map fun s => s.2.1) +
      entropy (P.map fun s => s.2.2)) / 3 + ∑ s, (P s).toReal * coeffValue (cv s.1 s.2.1 s.2.2)) *
        Real.log 2 =
      (entropy (P.map Prod.fst) * Real.log 2 + entropy (P.map fun s => s.2.1) * Real.log 2 +
        entropy (P.map fun s => s.2.2) * Real.log 2) / 3 +
        (∑ s, (P s).toReal * coeffValue (cv s.1 s.2.1 s.2.2)) * Real.log 2 by ring, hv]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at e₀ e₁ e₂
  linarith

end Cslib.Circuits.Arithmetic.MatrixMultiplication
