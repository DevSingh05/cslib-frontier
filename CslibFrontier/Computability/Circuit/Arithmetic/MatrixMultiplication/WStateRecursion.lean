/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaser
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueProduct
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power
import Mathlib.Data.Fintype.Powerset

/-!
# The recursive block structure of `W^{⊗ 2m}`

The recursion of [Le Gall][LeGall2014], §5, analyses `CW_q^{⊗ 2m}` through `CW_q^{⊗ m}`: a
block of the square is a sum of products of two blocks of the factor. For the `W`-tensor this
file proves the corresponding facts about the Hamming-weight blocks
`B_n(t) = levelBlock hammingLevel hammingLevel hammingLevel t (W^{⊗ n})`, over every field:

* `Cslib.Tensor.card_hammingLevel_eq`: there are `C(n, k)` vectors of weight `k`, so the blocks
  `(0, j, n - j)` restrict `⟨1, 1, C(n, j)⟩`
  (`Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_levelBlock_tpow_wState_edge`);
* `Cslib.Tensor.levelBlock_tpow_wState_ne_zero`: every level triple summing to `n` is a nonzero
  block;
* `Cslib.Tensor.swap12_levelBlock_tpow_wState`: exchanging the first two legs of `B_n(i, j, k)`
  gives `B_n(j, i, k)`;
* splitting `W^{⊗ (m + m)}` into its two halves, with `Cslib.Tensor.firstLevel` the weight of
  the first half: the block of `B_{m+m}(t)` at first-half levels `s` restricts
  `B_m(s) ⊗ B_m(t - s)` (`Cslib.Tensor.isRestriction_tprod_levelBlock_firstLevel`), the
  first-half levels are a tight decomposition of `B_{m+m}(t)`
  (`Cslib.Circuits.Arithmetic.MatrixMultiplication.isTight_firstLevel`), and its nonzero blocks
  are exactly the `s` summing to `m` with `s ≤ t`
  (`Cslib.Circuits.Arithmetic.MatrixMultiplication.levelBlock_firstLevel_ne_zero_iff`).

`Cslib.Circuits.Arithmetic.MatrixMultiplication.forall_of_sorted` reduces statements about all
level triples, closed under rotation and exchange, to sorted triples.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §5
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], §5
-/

public section

namespace Cslib.Tensor

open Matrix

/-- A `0/1` digit as a natural number is the indicator of being `1`. -/
private theorem val_eq_ite_one (a : Fin 2) : (a : ℕ) = if a = 1 then 1 else 0 := by
  revert a; decide

/-- The weight of a `0/1` vector is the number of its `1` positions. -/
theorem val_hammingLevel_eq_card {n : ℕ} (x : Fin n → Fin 2) :
    (hammingLevel x : ℕ) = (Finset.univ.filter fun i => x i = 1).card := by
  rw [val_hammingLevel, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => val_eq_ite_one (x i)

/-- **There are `C(n, k)` vectors of weight `k`.** -/
theorem card_hammingLevel_eq (n k : ℕ) :
    Fintype.card {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k} = n.choose k := by
  classical
  have e : {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k} ≃
      {s : Finset (Fin n) // s.card = k} :=
    { toFun := fun y => ⟨Finset.univ.filter fun i => y.val i = 1, by
        rw [← val_hammingLevel_eq_card]; exact y.property⟩
      invFun := fun s => ⟨fun i => if i ∈ s.val then 1 else 0, by
        rw [val_hammingLevel_eq_card]
        convert s.property using 2
        ext i
        by_cases hi : i ∈ s.val <;> simp [hi]⟩
      left_inv := fun y => by
        refine Subtype.ext (funext fun i => ?_)
        have := val_eq_ite_one (y.val i)
        by_cases hi : y.val i = 1
        · simp [hi]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_false]
          exact Fin.ext (by simp_all)
      right_inv := fun s => by
        refine Subtype.ext (Finset.ext fun i => ?_)
        by_cases hi : i ∈ s.val <;> simp [hi] }
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

/-- The vector with ones exactly at the positions `a ≤ i < b`. -/
@[expose] def intervalVec (n a b : ℕ) : Fin n → Fin 2 :=
  fun i => if a ≤ (i : ℕ) ∧ (i : ℕ) < b then 1 else 0

theorem val_hammingLevel_intervalVec {n a b : ℕ} (hb : b ≤ n) :
    (hammingLevel (intervalVec n a b) : ℕ) = b - a := by
  have h : (hammingLevel (intervalVec n a b) : ℕ) =
      ∑ i ∈ Finset.range n, if a ≤ i ∧ i < b then 1 else 0 := by
    rw [val_hammingLevel, ← Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then 1 else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [intervalVec]
    split_ifs <;> rfl
  rw [h, Finset.sum_boole]
  have : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico, Nat.cast_id]

/-- **Every level triple summing to `n` is a nonzero block of `W^{⊗ n}`**: the vectors with
ones in the first `i`, the next `j` and the last `k` positions give a coefficient `1`. -/
theorem levelBlock_tpow_wState_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ}
    (s : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (hs : (s.1 : ℕ) + s.2.1 + s.2.2 = n) :
    levelBlock hammingLevel hammingLevel hammingLevel s (tpow n (wState R)) ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h (intervalVec n 0 s.1))
    (intervalVec n s.1 (s.1 + s.2.1))) (intervalVec n (s.1 + s.2.1) n)
  have hl : (hammingLevel (intervalVec n 0 s.1), hammingLevel (intervalVec n s.1 (s.1 + s.2.1)),
      hammingLevel (intervalVec n (s.1 + s.2.1) n)) = s := by
    simp only [Prod.ext_iff, Fin.ext_iff]
    rw [val_hammingLevel_intervalVec (by omega), val_hammingLevel_intervalVec (by omega),
      val_hammingLevel_intervalVec le_rfl]
    omega
  have hT : ∀ i : Fin n, (intervalVec n 0 s.1 i : ℕ) + (intervalVec n s.1 (s.1 + s.2.1) i : ℕ) +
      (intervalVec n (s.1 + s.2.1) n i : ℕ) = 1 := fun i => by
    have := i.isLt
    simp only [intervalVec]
    split_ifs <;> simp only [Fin.val_one, Fin.val_zero] <;> omega
  simp [levelBlock_apply, hl, hT] at this

/-- `W` is invariant under exchanging the first two legs. -/
@[simp] theorem swap12_wState (R : Type*) [Zero R] [One R] : swap12 (wState R) = wState R := by
  funext i j k
  simp only [swap12_apply, wState_apply]
  exact if_congr (by omega) rfl rfl

/-- `W^{⊗ n}` is invariant under exchanging the first two legs. -/
@[simp] theorem swap12_tpow_wState (R : Type*) [CommMonoid R] [Zero R] (n : ℕ) :
    swap12 (tpow n (wState R)) = tpow n (wState R) := by
  funext x y z
  simp only [swap12_apply, tpow_apply, wState_apply]
  exact Finset.prod_congr rfl fun i _ => if_congr (by omega) rfl rfl

/-- Exchanging the first two legs of a block gives the block of the exchanged tensor. -/
theorem swap12_levelBlock {R X Y Z I J L : Type*} [Zero R] [DecidableEq I] [DecidableEq J]
    [DecidableEq L] (lx : X → I) (ly : Y → J) (lz : Z → L) (i : I) (j : J) (k : L)
    (T : Tensor R X Y Z) :
    swap12 (levelBlock lx ly lz (i, j, k) T) = levelBlock ly lx lz (j, i, k) (swap12 T) := by
  funext y x z
  simp only [swap12_apply, levelBlock_apply, Prod.mk.injEq]
  exact if_congr (by tauto) rfl rfl

/-- Exchanging the first two legs of the block `B_n(i, j, k)` of `W^{⊗ n}` gives `B_n(j, i, k)`. -/
theorem swap12_levelBlock_tpow_wState (R : Type*) [CommMonoid R] [Zero R] {n : ℕ}
    (i j k : Fin (n + 1)) :
    swap12 (levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow n (wState R))) =
      levelBlock hammingLevel hammingLevel hammingLevel (j, i, k) (tpow n (wState R)) := by
  rw [swap12_levelBlock, swap12_tpow_wState]

/-- The weight of the first half of a vector of length `m + m`. -/
@[expose] def firstLevel (m : ℕ) (x : Fin (m + m) → Fin 2) : Fin (m + 1) :=
  hammingLevel fun i => x (Fin.castAdd m i)

/-- The weight of a vector of length `m + m` is the sum of the weights of its halves. -/
theorem val_hammingLevel_add (m : ℕ) (x : Fin (m + m) → Fin 2) :
    (hammingLevel x : ℕ) = firstLevel m x + hammingLevel fun i => x (Fin.natAdd m i) := by
  rw [firstLevel, val_hammingLevel, val_hammingLevel, val_hammingLevel, Fin.sum_univ_add]

/-- `W^{⊗ (m + m)}` evaluated through its two halves. -/
theorem tpow_add_wState_apply (R : Type*) [CommMonoid R] [Zero R] (m : ℕ)
    (x y z : Fin (m + m) → Fin 2) :
    tpow (m + m) (wState R) x y z =
      tpow m (wState R) (fun i => x (Fin.castAdd m i)) (fun i => y (Fin.castAdd m i))
        (fun i => z (Fin.castAdd m i)) *
      tpow m (wState R) (fun i => x (Fin.natAdd m i)) (fun i => y (Fin.natAdd m i))
        (fun i => z (Fin.natAdd m i)) := by
  simp only [tpow_apply]
  exact Fin.prod_univ_add _

/-- **Splitting a block of `W^{⊗ (m + m)}`**: for level triples `s + u = t`, the block of
`B_{m+m}(t)` at first-half levels `s` is `B_m(s) ⊗ B_m(u)`, up to splitting index vectors into
halves. -/
theorem isRestriction_tprod_levelBlock_firstLevel (R : Type*) [CommSemiring R] (m : ℕ)
    (s u : Fin (m + 1) × Fin (m + 1) × Fin (m + 1))
    (t : Fin (m + m + 1) × Fin (m + m + 1) × Fin (m + m + 1))
    (h₁ : (s.1 : ℕ) + u.1 = t.1) (h₂ : (s.2.1 : ℕ) + u.2.1 = t.2.1)
    (h₃ : (s.2.2 : ℕ) + u.2.2 = t.2.2) :
    IsRestriction
      (tprod (levelBlock hammingLevel hammingLevel hammingLevel s (tpow m (wState R)))
        (levelBlock hammingLevel hammingLevel hammingLevel u (tpow m (wState R))))
      (levelBlock (firstLevel m) (firstLevel m) (firstLevel m) s
        (levelBlock hammingLevel hammingLevel hammingLevel t (tpow (m + m) (wState R)))) := by
  have key : levelBlock (firstLevel m) (firstLevel m) (firstLevel m) s
      (levelBlock hammingLevel hammingLevel hammingLevel t (tpow (m + m) (wState R))) =
      reindex (Fin.appendEquiv m m) (Fin.appendEquiv m m) (Fin.appendEquiv m m)
        (tprod (levelBlock hammingLevel hammingLevel hammingLevel s (tpow m (wState R)))
          (levelBlock hammingLevel hammingLevel hammingLevel u (tpow m (wState R)))) := by
    funext x y z
    simp only [levelBlock_apply, reindex_apply, Fin.appendEquiv_symm_apply, tprod_apply,
      tpow_add_wState_apply]
    have ex := val_hammingLevel_add m x
    have ey := val_hammingLevel_add m y
    have ez := val_hammingLevel_add m z
    simp only [firstLevel] at ex ey ez ⊢
    by_cases hA : ((hammingLevel fun i => x (Fin.castAdd m i)),
        (hammingLevel fun i => y (Fin.castAdd m i)),
        (hammingLevel fun i => z (Fin.castAdd m i))) = s
    · simp only [hA, ite_true]
      rw [mul_ite, mul_zero]
      congr 1
      simp only [Prod.ext_iff, Fin.ext_iff] at hA ⊢
      exact propext (by omega)
    · simp only [hA, ite_false, zero_mul]
  rw [key]
  exact isRestriction_of_reindex _ _ _ _

end Cslib.Tensor

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

variable {K : Type*} [Field K]

/-- The first-half levels of a nonzero coefficient of `W^{⊗ (m + m)}` sum to `m`. -/
theorem val_firstLevel_add_of_tpow_wState_ne_zero {m : ℕ} {x y z : Fin (m + m) → Fin 2}
    (h : tpow (m + m) (wState K) x y z ≠ 0) :
    (firstLevel m x : ℕ) + firstLevel m y + firstLevel m z = m := by
  rw [tpow_add_wState_apply] at h
  exact val_hammingLevel_add_of_tpow_wState_ne_zero (left_ne_zero_of_mul h)

/-- **The first-half levels are a tight decomposition** of every block of `W^{⊗ (m + m)}`. -/
theorem isTight_firstLevel (m : ℕ) (t : Fin (m + m + 1) × Fin (m + m + 1) × Fin (m + m + 1)) :
    IsTight (firstLevel m) (firstLevel m) (firstLevel m)
      (levelBlock hammingLevel hammingLevel hammingLevel t (tpow (m + m) (wState K))) := by
  refine ⟨fun i => (i : ℤ), fun i => (i : ℤ), fun i => (i : ℤ) - m,
    fun _ _ h => Fin.ext (by simpa using h), fun _ _ h => Fin.ext (by simpa using h),
    fun _ _ h => Fin.ext (by simpa using h), fun x y z hxyz => ?_⟩
  rw [levelBlock_apply] at hxyz
  have h := val_firstLevel_add_of_tpow_wState_ne_zero (ite_ne_right_iff.mp hxyz).2
  push_cast [← h]
  ring

/-- The product of two nonzero tensors over a field is nonzero. -/
theorem tprod_ne_zero {X Y Z X' Y' Z' : Type*} {T : Tensor K X Y Z} {T' : Tensor K X' Y' Z'}
    (hT : T ≠ 0) (hT' : T' ≠ 0) : tprod T T' ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hy
  obtain ⟨x', hx'⟩ := Function.ne_iff.mp hT'
  obtain ⟨y', hy'⟩ := Function.ne_iff.mp hx'
  obtain ⟨z', hz'⟩ := Function.ne_iff.mp hy'
  intro h
  have := congrFun (congrFun (congrFun h (x, x')) (y, y')) (z, z')
  simp only [Tensor.tprod_apply, Pi.zero_apply] at this hz hz'
  exact mul_ne_zero hz hz' this

/-- **The nonzero blocks of the splitting**: for `t` summing to `m + m`, the block of
`B_{m+m}(t)` at first-half levels `s` is nonzero exactly when `s` sums to `m` and `s ≤ t`. -/
theorem levelBlock_firstLevel_ne_zero_iff (m : ℕ)
    (t : Fin (m + m + 1) × Fin (m + m + 1) × Fin (m + m + 1))
    (ht : (t.1 : ℕ) + t.2.1 + t.2.2 = m + m) (s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :
    levelBlock (firstLevel m) (firstLevel m) (firstLevel m) s
        (levelBlock hammingLevel hammingLevel hammingLevel t (tpow (m + m) (wState K))) ≠ 0 ↔
      (s.1 : ℕ) + s.2.1 + s.2.2 = m ∧ (s.1 : ℕ) ≤ t.1 ∧ (s.2.1 : ℕ) ≤ t.2.1 ∧
        (s.2.2 : ℕ) ≤ t.2.2 := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hy
    simp only [levelBlock_apply, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    obtain ⟨hs, ht', hT⟩ := hz
    subst hs
    have h := val_firstLevel_add_of_tpow_wState_ne_zero hT
    have ex := val_hammingLevel_add m x
    have ey := val_hammingLevel_add m y
    have ez := val_hammingLevel_add m z
    simp only [Prod.ext_iff, Fin.ext_iff] at ht'
    simp only
    omega
  · rintro ⟨hs, h₁, h₂, h₃⟩
    let u : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
      (⟨t.1 - s.1, by omega⟩, ⟨t.2.1 - s.2.1, by omega⟩, ⟨t.2.2 - s.2.2, by omega⟩)
    refine (isRestriction_tprod_levelBlock_firstLevel K m s u t (by simp [u]; omega)
      (by simp [u]; omega) (by simp [u]; omega)).ne_zero (tprod_ne_zero ?_ ?_)
    · exact levelBlock_tpow_wState_ne_zero K s hs
    · exact levelBlock_tpow_wState_ne_zero K u (by simp only [u]; omega)

/-- **Edge blocks**: the block `(0, j, k)` of `W^{⊗ n}`, `j + k = n`, has value at least
`C(n, j)^{ρ/3}`. -/
theorem leLogValue_levelBlock_tpow_wState_edge {n : ℕ} (ρ : ℝ) (j k : Fin (n + 1))
    (hjk : (j : ℕ) + k = n) :
    LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (0, j, k)
      (tpow n (wState K))) (ρ / 3 * Real.logb 2 (n.choose j)) := by
  have h := leLogValue_levelBlock_tpow_wState_zero_left (K := K) ρ j k hjk
  rwa [card_hammingLevel_eq] at h

/-- **Reduction to sorted triples**: a property of triples closed under rotation and under
exchange of the first two entries holds for all triples if it holds for sorted ones. -/
theorem forall_of_sorted {α : Type*} [LinearOrder α] (Q : α × α × α → Prop)
    (hrot : ∀ a b c, Q (a, b, c) → Q (b, c, a)) (hswap : ∀ a b c, Q (a, b, c) → Q (b, a, c))
    (hs : ∀ a b c, a ≤ b → b ≤ c → Q (a, b, c)) (t : α × α × α) : Q t := by
  obtain ⟨a, b, c⟩ := t
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  · exact hs a b c hab hbc
  · exact hs a b c hab hbc
  · exact hrot _ _ _ (hswap _ _ _ (hs a c b hac hbc))
  · exact hrot _ _ _ (hs c a b hac hab)
  · exact hswap _ _ _ (hs b a c hab hac)
  · exact hrot _ _ _ (hrot _ _ _ (hs b c a hbc hac))
  · exact hswap _ _ _ (hs b a c hab hac)
  · exact hrot _ _ _ (hrot _ _ _ (hswap _ _ _ (hs c b a hbc hab)))

end Cslib.Circuits.Arithmetic.MatrixMultiplication
