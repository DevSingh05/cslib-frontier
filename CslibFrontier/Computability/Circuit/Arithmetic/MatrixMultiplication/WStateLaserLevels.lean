/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserCertificate
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateRecursion

/-!
# Le Gall's recursion for `W^{⊗ 2m}` from rational tables

The recursion of [Le Gall][LeGall2014], §5, with product-form (`P = Q`, Algorithm B)
witnesses as in [Singh][Singh2026WRate], Theorem 5.4, bounds the values of all blocks
`B_n(t)` of `W^{⊗ n}` for `n = 2, 4, 8, 16` from below. A table
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData`) records, for every sorted level
triple, a coefficient triple of its value bound (`coeffValue`), grid exponents for the edge
blocks `(0, j, n - j)`, and a laser certificate (`NodeCert`) for every other sorted triple. Two
decidable conditions make the table correct, given a correct table for `n / 2`:

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData.EdgeOK`: the edge entries are
  below `edgeCoeff`, so below `ρ/3 · log₂ C(n, j)`;
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData.NodeOK`: every other sorted triple
  `t` has a valid certificate for the laser method on the blocks of `B_n(t)` at first-half
  levels `s ≤ t`, whose block values are the sums of the table entries at `s` and `t - s`
  (`Cslib.Tensor.isRestriction_tprod_levelBlock_firstLevel`, `Cslib.Tensor.LeLogValue.tprod`),
  and the table entry is below the certified value.

Rotations and leg exchanges extend the bounds from sorted triples to all triples.
All of this is conditional on `LaserMethodZeroPenalty K` and is stated at `ρ = 9 / 4`.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.sort3`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData`.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_level_of_edges`: a level whose
  sorted triples are all edges.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_level_of_laserMethodZeroPenalty`:
  one step of the recursion.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §5
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Theorem 5.4
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

/-- The sorted rearrangement of a triple of natural numbers. -/
@[expose] def sort3 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min t.1 (min t.2.1 t.2.2),
    t.1 + t.2.1 + t.2.2 - min t.1 (min t.2.1 t.2.2) - max t.1 (max t.2.1 t.2.2),
    max t.1 (max t.2.1 t.2.2))

theorem sort3_rot (a b c : ℕ) : sort3 (b, c, a) = sort3 (a, b, c) := by
  simp only [sort3, Prod.mk.injEq]; omega

theorem sort3_swap (a b c : ℕ) : sort3 (b, a, c) = sort3 (a, b, c) := by
  simp only [sort3, Prod.mk.injEq]; omega

theorem sort3_of_le {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : sort3 (a, b, c) = (a, b, c) := by
  simp only [sort3, Prod.mk.injEq]; omega

/-- Coefficientwise comparison of coefficient triples, giving `coeffValue x ≤ coeffValue y`. -/
@[expose] def Le3 (x y : ℚ × ℚ × ℚ) : Prop := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ y.2.2 ≤ x.2.2

instance (x y : ℚ × ℚ × ℚ) : Decidable (Le3 x y) := by unfold Le3; infer_instance

theorem coeffValue_le_of_le3 {x y : ℚ × ℚ × ℚ} (h : Le3 x y) : coeffValue x ≤ coeffValue y := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h₁' : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast h₁
  have h₂' : (x.2.1 : ℝ) ≤ y.2.1 := by exact_mod_cast h₂
  have h₃' : (y.2.2 : ℝ) ≤ x.2.2 := by exact_mod_cast h₃
  rw [coeffValue, coeffValue]
  refine div_le_div_of_nonneg_right ?_ hl2.le
  nlinarith [mul_le_mul_of_nonneg_right h₂' hl2.le, mul_le_mul_of_nonpos_right h₃' logC_neg.le]

/-- Coefficientwise sum of coefficient triples. -/
@[expose] def add3 (x y : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

theorem coeffValue_add3 (x y : ℚ × ℚ × ℚ) :
    coeffValue (add3 x y) = coeffValue x + coeffValue y := by
  rw [coeffValue, coeffValue, coeffValue, add3]
  push_cast
  ring

/-- The empty certificate. -/
@[expose] def NodeCert.empty : NodeCert := ⟨[], [], [], [], [], [], [], [], [], (0, 0, 0)⟩

/-- **A table for one level**: value coefficients of the sorted level triples, grid exponents
of the edge blocks, and laser certificates of the other sorted triples. -/
structure LevelData where
  /-- The value coefficients of the sorted level triples. -/
  vals : List ((ℕ × ℕ × ℕ) × (ℚ × ℚ × ℚ))
  /-- The grid exponents of the edge blocks `(0, j, n - j)`, by `j`. -/
  edges : List (ℕ × ℕ)
  /-- The certificates of the sorted triples with no zero entry. -/
  certs : List ((ℕ × ℕ × ℕ) × NodeCert)

namespace LevelData

variable (D : LevelData)

/-- The value coefficients of a level triple, through its sorted rearrangement. -/
@[expose] def tbl (t : ℕ × ℕ × ℕ) : ℚ × ℚ × ℚ := (D.vals.lookup (sort3 t)).getD (0, 0, 0)

/-- The certificate of a sorted triple. -/
@[expose] def cert (t : ℕ × ℕ × ℕ) : NodeCert := (D.certs.lookup t).getD NodeCert.empty

theorem tbl_rot (a b c : ℕ) : D.tbl (b, c, a) = D.tbl (a, b, c) := by
  rw [tbl, tbl, sort3_rot]

theorem tbl_swap (a b c : ℕ) : D.tbl (b, a, c) = D.tbl (a, b, c) := by
  rw [tbl, tbl, sort3_swap]

/-- The selected first-half levels of the block `t`: those below `t`. -/
@[expose] def inSt (t : ℕ × ℕ × ℕ) (i j k : ℕ) : Bool := decide (i ≤ t.1 ∧ j ≤ t.2.1 ∧ k ≤ t.2.2)

/-- The block values in the splitting of `t`: the sums of the table entries at `s` and `t - s`. -/
@[expose] def cvt (t : ℕ × ℕ × ℕ) (i j k : ℕ) : ℚ × ℚ × ℚ :=
  add3 (D.tbl (i, j, k)) (D.tbl (t.1 - i, t.2.1 - j, t.2.2 - k))

/-- The edge entries of the table at level `n` are below `edgeCoeff`. -/
@[expose] def EdgeOK (n : ℕ) : Prop :=
  ∀ b, b < n + 1 → b ≤ n - b →
    Le3 (D.tbl (0, b, n - b)) (edgeCoeff (n.choose b) (D.edges.getD b (0, 0)).1
      (D.edges.getD b (0, 0)).2)

instance (n : ℕ) : Decidable (D.EdgeOK n) := by unfold EdgeOK; infer_instance

/-- The sorted triple `(a, b, m + m - a - b)` with no zero entry is certified from the table `E`
of level `m`. -/
@[expose] def NodeAt (E : LevelData) (m a b : ℕ) : Prop :=
  0 < a → a ≤ b → a + b ≤ m + m → b ≤ m + m - a - b →
    (D.cert (a, b, m + m - a - b)).Valid m (inSt (a, b, m + m - a - b))
        (E.cvt (a, b, m + m - a - b)) ∧
      Le3 (D.tbl (a, b, m + m - a - b)) (D.cert (a, b, m + m - a - b)).val

instance (E : LevelData) (m a b : ℕ) : Decidable (D.NodeAt E m a b) := by
  unfold NodeAt; infer_instance

/-- The other sorted entries of the table at level `m + m` are certified from the table `E` of
level `m`. -/
@[expose] def NodeOK (E : LevelData) (m : ℕ) : Prop :=
  ∀ a, a < m + m + 1 → ∀ b, b < m + m + 1 → D.NodeAt E m a b

instance (E : LevelData) (m : ℕ) : Decidable (D.NodeOK E m) := by
  unfold NodeOK; infer_instance

end LevelData

variable {K : Type*} [Field K]

/-- The statement for one level: every block of `W^{⊗ n}` has the value bound of the table. -/
@[expose] def LevelBound (K : Type*) [Field K] (n : ℕ) (D : LevelData) : Prop :=
  ∀ t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1), (t.1 : ℕ) + t.2.1 + t.2.2 = n →
    LeLogValue (9 / 4) (levelBlock hammingLevel hammingLevel hammingLevel t (tpow n (wState K)))
      (coeffValue (D.tbl (t.1, t.2.1, t.2.2)))

/-- The bounds of a level extend from sorted triples to all triples. -/
theorem levelBound_of_sorted {n : ℕ} {D : LevelData}
    (hs : ∀ t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1), t.1 ≤ t.2.1 → t.2.1 ≤ t.2.2 →
      (t.1 : ℕ) + t.2.1 + t.2.2 = n →
      LeLogValue (9 / 4) (levelBlock hammingLevel hammingLevel hammingLevel t (tpow n (wState K)))
        (coeffValue (D.tbl (t.1, t.2.1, t.2.2)))) :
    LevelBound K n D := by
  intro t
  refine forall_of_sorted (fun t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
    (t.1 : ℕ) + t.2.1 + t.2.2 = n →
      LeLogValue (9 / 4) (levelBlock hammingLevel hammingLevel hammingLevel t (tpow n (wState K)))
        (coeffValue (D.tbl (t.1, t.2.1, t.2.2)))) ?_ ?_ (fun a b c hab hbc => hs (a, b, c) hab hbc)
    t
  · intro a b c h hsum
    have := (h (by simp only at hsum ⊢; omega)).cycRot
    rwa [cycRot_levelBlock, cycRot_tpow_wState, ← D.tbl_rot] at this
  · intro a b c h hsum
    have := (h (by simp only at hsum ⊢; omega)).swap12
    rwa [swap12_levelBlock_tpow_wState, ← D.tbl_swap] at this

/-- The edge case of a sorted triple `(0, b, c)`. -/
theorem leLogValue_edge_of_edgeOK {n : ℕ} {D : LevelData} (hedge : D.EdgeOK n)
    (t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (h0 : (t.1 : ℕ) = 0) (hbc : t.2.1 ≤ t.2.2)
    (hsum : (t.1 : ℕ) + t.2.1 + t.2.2 = n) :
    LeLogValue (9 / 4) (levelBlock hammingLevel hammingLevel hammingLevel t (tpow n (wState K)))
      (coeffValue (D.tbl (t.1, t.2.1, t.2.2))) := by
  obtain ⟨a, b, c⟩ := t
  obtain rfl : a = 0 := Fin.ext h0
  have hbc' : (b : ℕ) ≤ c := hbc
  simp only [Fin.val_zero] at hsum ⊢
  have h := leLogValue_levelBlock_tpow_wState_edge (K := K) (9 / 4) b c (by omega)
  have hc : (c : ℕ) = n - b := by omega
  refine h.mono (le_trans ?_ (coeffValue_edgeCoeff_le (Nat.choose_pos (by omega))
    (D.edges.getD b (0, 0)).1 (D.edges.getD b (0, 0)).2))
  rw [hc]
  exact coeffValue_le_of_le3 (hedge b (by omega) (by omega))

/-- **A level of edges only**: if every sorted triple summing to `n` starts with `0`, the edge
entries give the bounds. -/
theorem leLogValue_level_of_edges {n : ℕ} {D : LevelData} (hedge : D.EdgeOK n)
    (hall : ∀ a b c : ℕ, a ≤ b → b ≤ c → a + b + c = n → a = 0) : LevelBound K n D :=
  levelBound_of_sorted fun t hab hbc hsum =>
    leLogValue_edge_of_edgeOK hedge t (hall _ _ _ hab hbc hsum) hbc hsum

/-- **One step of Le Gall's recursion**, conditional on the zero-penalty laser method: the
bounds of the table `E` at level `m` and the checks of the table `D` at level `m + m` give the
bounds of `D`. -/
theorem leLogValue_level_of_laserMethodZeroPenalty (hlaser : LaserMethodZeroPenalty K)
    {m : ℕ} {E D : LevelData} (hE : LevelBound K m E) (hedge : D.EdgeOK (m + m))
    (hnode : D.NodeOK E m) : LevelBound K (m + m) D := by
  refine levelBound_of_sorted fun t hab hbc hsum => ?_
  by_cases h0 : (t.1 : ℕ) = 0
  · exact leLogValue_edge_of_edgeOK hedge t h0 hbc hsum
  obtain ⟨a, b, c⟩ := t
  have hab' : (a : ℕ) ≤ b := hab
  have hbc' : (b : ℕ) ≤ c := hbc
  simp only at hsum h0 ⊢
  have hc : (c : ℕ) = m + m - a - b := by omega
  obtain ⟨hvalid, hle⟩ := hnode a a.isLt b b.isLt (by omega) hab' (by omega) (by omega)
  rw [← hc] at hvalid hle
  refine (leLogValue_of_nodeCert hlaser (by norm_num) (by norm_num) _ (firstLevel m)
    (firstLevel m) (firstLevel m) (isTight_firstLevel m (a, b, c)) _ _ _ ?_ ?_ hvalid).mono
    (coeffValue_le_of_le3 hle)
  · intro s
    rw [levelBlock_firstLevel_ne_zero_iff m (a, b, c) hsum s]
    simp [LevelData.inSt]
  · intro s hs hin
    simp only [LevelData.inSt, decide_eq_true_eq] at hin
    obtain ⟨h₁, h₂, h₃⟩ := hin
    let u : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
      (⟨a - s.1, by omega⟩, ⟨b - s.2.1, by omega⟩, ⟨c - s.2.2, by omega⟩)
    have hu := hE u (by simp only [u]; omega)
    have hs' := hE s hs
    have := (hs'.tprod hu).of_isRestriction
      (isRestriction_tprod_levelBlock_firstLevel K m s u (a, b, c) (by simp [u]; omega)
        (by simp [u]; omega) (by simp [u]; omega))
    rw [← coeffValue_add3] at this
    simpa [LevelData.cvt, u] using this

end Cslib.Circuits.Arithmetic.MatrixMultiplication
