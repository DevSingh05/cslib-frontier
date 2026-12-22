/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserMethod
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.WState
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.ProductFormEntropy
import CslibFrontier.Tactic.FinIndex

/-!
# Block structure of the powers of the `W` tensor

The tensor power `W^{⊗ n} = tpow n (wState K)` has index `x : Fin n → Fin 2` in each party, and
its coefficient at `(x, y, z)` is `1` when every position `i` carries exactly one `1` among
`x i, y i, z i`, and `0` otherwise (`Cslib.Tensor.tpow_wState_apply`). Grouping each party's
basis by Hamming weight (`Cslib.Tensor.hammingLevel`) gives a tight block decomposition with level
triples summing to `n` (`Cslib.Circuits.Arithmetic.MatrixMultiplication.isTight_tpow_wState`).
For `n = 2 m` this is the decomposition of `CW_2^{⊗ m}` with levels added over the factors used by
[Singh][Singh2026WRate], §5: block by block, `W ⊗ W` is `CW_2`
(`Cslib.Tensor.exists_reindex_levelBlock_tprod_wState`), and the Hamming weight of a pair of bits
is the level of `CW_2`. Working with the Hamming weight of `W^{⊗ n}` directly avoids the change of
basis and holds over every field.

A block of level triple `(0, k, n - k)` is an EPR pair: `e₀ ⊗ (∑ e_y ⊗ e_{ȳ})` over the
`y` of weight `k`, with `ȳ` the complement of `y`. It is a restriction of `⟨1, 1, N⟩` for `N` the
number of such `y` (`Cslib.Tensor.isRestriction_mm_levelBlock_tpow_wState`), so its value is at
least `N ^ {ρ/3}`. The `W` tensor and its powers are invariant under rotation
(`Cslib.Tensor.cycRot_tpow_wState`), so the blocks of level triples with a zero in another
position are rotations of these.

## Main definitions

* `Cslib.Tensor.hammingLevel`: the Hamming weight of a `0/1` vector, as an element of
  `Fin (n + 1)`.

## Main results

* `Cslib.Tensor.tpow_wState_apply`: the coefficients of `W^{⊗ n}`.
* `Cslib.Tensor.cycRot_tpow_wState`: `W^{⊗ n}` is invariant under rotation.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.isTight_tpow_wState`: the Hamming-weight
  decomposition is tight.
* `Cslib.Tensor.isRestriction_mm_levelBlock_tpow_wState`: the blocks `(0, k, n - k)` restrict
  `⟨1, 1, N⟩`.

## References

* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Lemma 5.1 and §5
-/

public section

namespace Cslib.Tensor

open Matrix

/-- The Hamming weight `∑ i, x i` of a `0/1` vector `x : Fin n → Fin 2`, in `Fin (n + 1)`. -/
@[expose] def hammingLevel {n : ℕ} (x : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨∑ i, (x i : ℕ), Nat.lt_succ_of_le <| calc
    ∑ i, (x i : ℕ) ≤ ∑ _i : Fin n, 1 :=
      Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (x i).isLt
    _ = n := by simp⟩

theorem val_hammingLevel {n : ℕ} (x : Fin n → Fin 2) :
    (hammingLevel x : ℕ) = ∑ i, (x i : ℕ) :=
  rfl

/-- The coefficients of `W^{⊗ n}`: `1` when every position carries exactly one `1`. -/
theorem tpow_wState_apply (R : Type*) [CommMonoidWithZero R] (n : ℕ) (x y z : Fin n → Fin 2) :
    tpow n (wState R) x y z =
      if ∀ i, (x i : ℕ) + (y i : ℕ) + (z i : ℕ) = 1 then 1 else 0 := by
  simp only [tpow_apply, wState_apply, Fintype.prod_ite_zero, Finset.prod_const_one]

/-- `W` is invariant under rotation. -/
@[simp] theorem cycRot_wState (R : Type*) [Zero R] [One R] : cycRot (wState R) = wState R := by
  funext i j k
  simp only [cycRot_apply, wState_apply]
  exact if_congr (by omega) rfl rfl

/-- `W^{⊗ n}` is invariant under rotation. -/
@[simp] theorem cycRot_tpow_wState (R : Type*) [CommMonoid R] [Zero R] (n : ℕ) :
    cycRot (tpow n (wState R)) = tpow n (wState R) := by
  rw [cycRot_tpow, cycRot_wState]

/-- The Hamming weight of the complement `i ↦ 1 - x i` is `n` minus the Hamming weight. -/
theorem val_hammingLevel_rev {n : ℕ} (x : Fin n → Fin 2) :
    (hammingLevel fun i => Fin.rev (x i) : ℕ) = n - hammingLevel x := by
  have h : ∀ i, ((Fin.rev (x i) : Fin 2) : ℕ) + (x i : ℕ) = 1 := fun i => by
    have := (x i).isLt; simp only [Fin.val_rev]; omega
  have hsum : (hammingLevel fun i => Fin.rev (x i) : ℕ) + hammingLevel x = n := by
    rw [val_hammingLevel, val_hammingLevel, ← Finset.sum_add_distrib, Finset.sum_congr rfl
      fun i _ => h i]
    simp
  omega

/-- **Blocks with a party at level `0` are EPR pairs**: the block of `W^{⊗ n}` at the level
triple `(0, k, n - k)` restricts `⟨1, 1, N⟩`, for `N` the number of `0/1` vectors of weight `k`.
The block is `e₀ ⊗ ∑_y e_y ⊗ e_{ȳ}` over the `y` of weight `k`. -/
theorem isRestriction_mm_levelBlock_tpow_wState (R : Type*) [CommSemiring R] {n k : ℕ}
    (hk : k ≤ n) :
    IsRestriction
      (mm 1 1 (Fintype.card {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k}) : Tensor R _ _ _)
      (levelBlock hammingLevel hammingLevel hammingLevel (0, ⟨k, by omega⟩, ⟨n - k, by omega⟩)
        (tpow n (wState R))) := by
  classical
  set e := (Fintype.equivFin {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k}).symm
  refine ⟨incl fun _ => fun _ => 0, incl fun b => (e b.2).val,
    (incl fun c => fun i => Fin.rev ((e c.2).val i))ᵀ, ?_⟩
  rw [restrict_incl]
  funext a b c
  have hl : (hammingLevel (fun _ : Fin n => (0 : Fin 2)), hammingLevel (e b.2).val,
      hammingLevel fun i => Fin.rev ((e c.2).val i)) =
      ((0 : Fin (n + 1)), (⟨k, by omega⟩ : Fin (n + 1)), (⟨n - k, by omega⟩ : Fin (n + 1))) := by
    simp only [Prod.mk.injEq, Fin.ext_iff, val_hammingLevel_rev, (e b.2).property, (e c.2).property]
    simp [val_hammingLevel]
  simp only [levelBlock_apply, hl, ite_true, tpow_wState_apply, mm_apply, Fin.val_zero, zero_add]
  refine if_congr ?_ rfl rfl
  have hiff : (∀ i, ((e b.2).val i : ℕ) + (Fin.rev ((e c.2).val i) : ℕ) = 1) ↔ b.2 = c.2 := by
    rw [← e.injective.eq_iff, Subtype.ext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    have h1 := ((e b.2).val i).isLt
    have h2 := ((e c.2).val i).isLt
    fin_index
  rw [hiff]
  simp [Subsingleton.elim a.1 c.1, Subsingleton.elim a.2 b.1]

end Cslib.Tensor

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

/-- The levels of every nonzero coefficient of `W^{⊗ n}` sum to `n`. -/
theorem val_hammingLevel_add_of_tpow_wState_ne_zero {K : Type*} [Field K] {n : ℕ}
    {x y z : Fin n → Fin 2} (h : tpow n (wState K) x y z ≠ 0) :
    (hammingLevel x : ℕ) + hammingLevel y + hammingLevel z = n := by
  rw [tpow_wState_apply] at h
  simp only [val_hammingLevel, ← Finset.sum_add_distrib, (ite_ne_right_iff.mp h).1,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- The Hamming-weight decomposition of `W^{⊗ n}` is tight: the levels of every nonzero
coefficient sum to `n`. -/
theorem isTight_tpow_wState (K : Type*) [Field K] (n : ℕ) :
    IsTight hammingLevel hammingLevel hammingLevel (tpow n (wState K)) := by
  refine ⟨fun i => (i : ℤ), fun i => (i : ℤ), fun i => (i : ℤ) - n,
    fun _ _ h => Fin.ext (by simpa using h), fun _ _ h => Fin.ext (by simpa using h),
    fun _ _ h => Fin.ext (by simpa using h), fun x y z hxyz => ?_⟩
  push_cast [← val_hammingLevel_add_of_tpow_wState_ne_zero hxyz]
  ring

/-- Some `0/1` vector of length `n` has weight `k`, for `k ≤ n`. -/
private theorem nonempty_hammingLevel_eq {n k : ℕ} (hk : k ≤ n) :
    Nonempty {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k} := by
  classical
  refine ⟨⟨fun i => if (i : ℕ) < k then 1 else 0, ?_⟩⟩
  rw [val_hammingLevel]
  simp only [apply_ite Fin.val, Fin.val_one, Fin.val_zero, Finset.sum_boole]
  rw [Fin.card_filter_val_lt, min_eq_right hk, Nat.cast_id]

variable {K : Type*} [Field K]

/-- The block of `W^{⊗ n}` at `(0, j, k)` has value at least `N ^ {ρ/3}`, for `N` the number of
`0/1` vectors of weight `j`. -/
theorem leLogValue_levelBlock_tpow_wState_zero_left {n : ℕ} (ρ : ℝ) (j k : Fin (n + 1))
    (hjk : (j : ℕ) + k = n) :
    LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (0, j, k)
      (tpow n (wState K)))
      (ρ / 3 * Real.logb 2 (Fintype.card {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = j})) := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = n - j := by simp only at hjk; omega
  have hN := Fintype.card_pos (α := {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = j})
    (h := nonempty_hammingLevel_eq (by simp only at hjk; omega))
  simpa using leLogValue_of_isRestriction_mm one_pos one_pos hN ρ
    (isRestriction_mm_levelBlock_tpow_wState K (n := n) (k := j) (by simp only at hjk; omega))

/-- The block of `W^{⊗ n}` at `(i, 0, k)` is the rotation of the rotation of the block at
`(0, k, i)`, so it has the same value bound. -/
theorem leLogValue_levelBlock_tpow_wState_zero_mid {n : ℕ} (ρ : ℝ) (i k : Fin (n + 1))
    (hik : (i : ℕ) + k = n) :
    LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (i, 0, k)
      (tpow n (wState K)))
      (ρ / 3 * Real.logb 2 (Fintype.card {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k})) := by
  have h := (leLogValue_levelBlock_tpow_wState_zero_left (K := K) ρ k i
    (by omega)).cycRot.cycRot
  rwa [cycRot_levelBlock, cycRot_tpow_wState, cycRot_levelBlock, cycRot_tpow_wState] at h

/-- The block of `W^{⊗ n}` at `(i, j, 0)` is the rotation of the block at `(0, i, j)`. -/
theorem leLogValue_levelBlock_tpow_wState_zero_right {n : ℕ} (ρ : ℝ) (i j : Fin (n + 1))
    (hij : (i : ℕ) + j = n) :
    LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (i, j, 0)
      (tpow n (wState K)))
      (ρ / 3 * Real.logb 2 (Fintype.card {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = i})) := by
  have h := (leLogValue_levelBlock_tpow_wState_zero_left (K := K) ρ i j hij).cycRot
  rwa [cycRot_levelBlock, cycRot_tpow_wState] at h

/-- A nonzero block of `W^{⊗ n}` has level triple summing to `n`. -/
theorem val_add_val_add_val_of_levelBlock_tpow_wState_ne_zero {n : ℕ} {i j k : Fin (n + 1)}
    (hs : levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow n (wState K)) ≠ 0) :
    (i : ℕ) + j + k = n := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hy
  simp only [levelBlock_apply, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hl, hT⟩ := hz
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using hl
  exact val_hammingLevel_add_of_tpow_wState_ne_zero hT

end Cslib.Circuits.Arithmetic.MatrixMultiplication
