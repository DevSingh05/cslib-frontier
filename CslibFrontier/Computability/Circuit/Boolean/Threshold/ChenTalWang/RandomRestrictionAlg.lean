/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.StructureLemmas
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithmic random restriction and column classification for LTFs (Chen–Tal–Wang, Sections 3–4)

This module formalizes the deterministic random-restriction, split-half `#SAT`, and column
classification components of [Chen, Tal, Wang, Sections 3–4, Lemmas 3.9 & 4.1, Theorem 4.4]
[ChenTalWang2026] on native `Turing.MultiTapeTM` (with Theorem 4.5 `findGoodPartition` built atop
this module in `FindPartition.lean`):

1. **Canonical coordinate splitting and hardwiring**: `compIndices`, `splitIndexEquiv`,
   `mergeAssign`, `reindexHardwireLTFCode`, `minLTFOnComp`, and `maxLTFOnComp` split `Fin n` into a
   live coordinate subset `I` and its complement `compIndices n I`, certifying exact agreement with
   `WeightedThreshold.ForcedToConst`.
2. **Lemma 3.9 (`thrSharpSAT`)**: split-half exact `#SAT` for an `IntLTFCode` on `m` inputs via
   LSB radix sort (`BigO.RadixSort`) and a single streaming fold (`BigO.StreamFoldFinal`), running
   in `O(2 ^ ((m + 1) / 2) · poly(m, W))` native `MultiTapeTM` time and space.
3. **Lemma 4.1 (`exists_good_kSubset_totalNonForced_le`)**: specializes Kane–Williams's gate random
   restriction lemma (`WeightedThreshold.sum_card_not_forcedToConst_ltfEval_le`) to uniform
   `k`-subsets `sublistsOfLen k (List.range n)`, bounding the minimum total non-forced count across
   `gs : List IntLTFCode` by `2 ^ (n - k) · |gs| · (4 k / √n)`.
4. **Theorem 4.4 (`classifyAllColumns`)**: outputs the exact partial assignment `List (Option Bool)`
   for all `2 ^ (n - k)` columns `z ∈ allMasks (n - k)` in `BitString.equivFin` order, running in
   `O(2 ^ (n - k) · poly(n, |gs|, W))` native `MultiTapeTM` time and space, together with the
   Markov bad-column bound `countP_badColumns_le`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.compIndices`, `.splitIndexEquiv`, `.mergeAssign`,
  `.reindexHardwireLTFCode`, `.minLTFOnComp`, `.maxLTFOnComp`
* `Cslib.Circuits.Boolean.ChenTalWang.thrSharpSAT` (Lemma 3.9)
* `Cslib.Circuits.Boolean.ChenTalWang.classifyAllColumns` (Theorem 4.4)

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.thrSharpSAT_eq_thrCount`,
  `.computableInO_thrSharpSAT_box` (Lemma 3.9)
* `Cslib.Circuits.Boolean.ChenTalWang.exists_good_kSubset_totalNonForced_le` (Lemma 4.1)
* `Cslib.Circuits.Boolean.ChenTalWang.agrees_partialAssignmentOfList_classifyColumn`,
  `.countP_badColumns_le`, `.computableInO_classifyAllColumns_box` (Theorem 4.4)

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Sections 3–4, Lemmas 3.9 & 4.1, Theorem 4.4][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Cslib.Circuits.Boolean.WeightedThreshold Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Canonical coordinate partition, hardwiring, and min/max forcing LTFs -/

/-- Complement indices `[0, …, n - 1] \ I` in ascending order. -/
@[expose] def compIndices (n : ℕ) (I : List ℕ) : List ℕ :=
  (List.range n).filter fun j => !I.contains j

@[simp, scoped grind =]
theorem mem_compIndices_iff {n j : ℕ} {I : List ℕ} :
    j ∈ compIndices n I ↔ j < n ∧ j ∉ I := by
  simp [compIndices]

/-- `compIndices n I` is duplicate-free. -/
theorem nodup_compIndices (n : ℕ) (I : List ℕ) : (compIndices n I).Nodup :=
  List.nodup_range.filter _

/-- For a duplicate-free subset `I` of `[0, …, n - 1]`, `(compIndices n I).length = n - I.length`
and `I.length + (compIndices n I).length = n`. -/
theorem length_compIndices {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n) :
    (compIndices n I).length = n - I.length ∧ I.length + (compIndices n I).length = n := by
  have hcard : (I ++ compIndices n I).length = n := by
    have hnd_app : (I ++ compIndices n I).Nodup :=
      List.nodup_append.mpr ⟨hnd, nodup_compIndices n I, fun a ha b hb hab => by
        subst hab; exact (mem_compIndices_iff.mp hb).2 ha⟩
    have hset : (I ++ compIndices n I).toFinset = (List.range n).toFinset := by
      ext j; simp only [List.mem_toFinset, List.mem_append, mem_compIndices_iff, List.mem_range]
      constructor
      · rintro (hj | ⟨hj, _⟩)
        · exact hlt j hj
        · exact hj
      · intro hj; exact if hI : j ∈ I then Or.inl hI else Or.inr ⟨hj, hI⟩
    rw [← List.toFinset_card_of_nodup hnd_app, hset,
      List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  rw [List.length_append] at hcard
  omega

/-- Canonical bijection `Fin I.length ⊕ Fin (compIndices n I).length ≃ Fin n` placing live
coordinates `I` in the left summand and complement coordinates `compIndices n I` in the right. -/
@[expose] noncomputable def splitIndexEquiv (n : ℕ) (I : List ℕ) (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) : Fin I.length ⊕ Fin (compIndices n I).length ≃ Fin n :=
  Equiv.ofBijective
    (Sum.elim (fun a => ⟨I[a.val], hlt _ (List.getElem_mem a.isLt)⟩)
      (fun b => ⟨(compIndices n I)[b.val],
        (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).1⟩))
    (by
      have hinj : Function.Injective (Sum.elim
          (fun a : Fin I.length => (⟨I[a.val], hlt _ (List.getElem_mem a.isLt)⟩ : Fin n))
          (fun b : Fin (compIndices n I).length =>
            (⟨(compIndices n I)[b.val],
              (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).1⟩ : Fin n))) := by
        rintro (a₁ | b₁) (a₂ | b₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
        · exact congrArg Sum.inl (List.nodup_iff_injective_getElem.mp hnd h)
        · exact ((mem_compIndices_iff.mp (List.getElem_mem b₂.isLt)).2
            (h ▸ List.getElem_mem a₁.isLt)).elim
        · exact ((mem_compIndices_iff.mp (List.getElem_mem b₁.isLt)).2
            (h.symm ▸ List.getElem_mem a₂.isLt)).elim
        · exact congrArg Sum.inr (List.nodup_iff_injective_getElem.mp (nodup_compIndices n I) h)
      have hcard : Fintype.card (Fin I.length ⊕ Fin (compIndices n I).length) =
          Fintype.card (Fin n) := by
        simp only [Fintype.card_sum, Fintype.card_fin]
        exact (length_compIndices hnd hlt).2
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

/-- Merge a live assignment `y` on `I` and a fixed assignment `z` on `compIndices n I` into a full
input `Fin n → Bool`. -/
@[expose] noncomputable def mergeAssign (n : ℕ) (I : List ℕ) (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) : Fin n → Bool :=
  Sum.elim y z ∘ (splitIndexEquiv n I hnd hlt).symm

/-- Equivalence between split assignments `(y, z)` and full inputs `Fin n → Bool`. -/
@[expose] noncomputable def mergeAssignEquiv (n : ℕ) (I : List ℕ) (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) :
    (Fin I.length → Bool) × (Fin (compIndices n I).length → Bool) ≃ (Fin n → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin I.length) (Fin (compIndices n I).length) Bool).symm.trans
    (Equiv.arrowCongr (splitIndexEquiv n I hnd hlt) (Equiv.refl Bool))

@[simp]
theorem mergeAssignEquiv_apply (n : ℕ) (I : List ℕ) (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) :
    mergeAssignEquiv n I hnd hlt (y, z) = mergeAssign n I hnd hlt y z := rfl

/-- The `Finset (Fin n)` of live coordinates listed in `I`. -/
@[expose] def liveFinset (n : ℕ) (I : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val ∈ I

@[simp, scoped grind =]
theorem mem_liveFinset {n : ℕ} {I : List ℕ} {i : Fin n} : i ∈ liveFinset n I ↔ i.val ∈ I := by
  simp [liveFinset]

/-- Updating `mergeAssign y0 z` on `liveFinset n I` with `mergeAssign y1 z1` yields
`mergeAssign y1 z`. -/
theorem restrictUpdate_liveFinset_mergeAssign {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (y0 y1 : Fin I.length → Bool)
    (z z1 : Fin (compIndices n I).length → Bool) :
    restrictUpdate (liveFinset n I) (mergeAssign n I hnd hlt y0 z)
      (mergeAssign n I hnd hlt y1 z1) = mergeAssign n I hnd hlt y1 z := by
  funext i
  obtain ⟨u, rfl⟩ := (splitIndexEquiv n I hnd hlt).surjective i
  cases u with
  | inl a =>
    have hmem : splitIndexEquiv n I hnd hlt (Sum.inl a) ∈ liveFinset n I := by
      simp [splitIndexEquiv, List.getElem_mem a.isLt]
    simp [restrictUpdate, hmem, mergeAssign]
  | inr b =>
    have hnot : splitIndexEquiv n I hnd hlt (Sum.inr b) ∉ liveFinset n I := by
      simp [splitIndexEquiv, (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).2]
    simp [restrictUpdate, hnot, mergeAssign]

/-- Hardwire the live coordinates `I` of `L : IntLTFCode` to bits `y : List Bool` and reindex the
remaining weights onto `compIndices n I`. -/
@[expose] def reindexHardwireLTFCode (n : ℕ) (I : List ℕ) (L : IntLTFCode)
    (y : List Bool) : IntLTFCode :=
  { weights := (compIndices n I).map fun j => L.weights.getD j 0
    threshold := L.threshold - ((List.range I.length).map fun pos =>
      if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum }

@[simp, scoped grind =]
theorem weights_length_reindexHardwireLTFCode (n : ℕ) (I : List ℕ) (L : IntLTFCode)
    (y : List Bool) :
    (reindexHardwireLTFCode n I L y).weights.length = (compIndices n I).length := by
  simp [reindexHardwireLTFCode]

/-- Sum of `L`'s weighted active inputs under `mergeAssign n I hnd hlt y z` splits cleanly into
the live-coordinate sum over `I` plus the complement sum over `compIndices n I`. -/
theorem sum_weights_mergeAssign {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) :
    (∑ i : Fin n, if mergeAssign n I hnd hlt y z i then L.weights.getD i.val 0 else 0) =
      (∑ a : Fin I.length, if y a then L.weights.getD I[a.val] 0 else 0) +
      (∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0) := by
  rw [← Equiv.sum_comp (splitIndexEquiv n I hnd hlt), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mergeAssign, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mergeAssign, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    rfl

/-- Exact evaluation of `reindexHardwireLTFCode` as an LTF on `compIndices n I`. -/
theorem evalIntLTFCode_reindexHardwireLTFCode {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) (y : List Bool)
    (z : Fin (compIndices n I).length → Bool) :
    evalIntLTFCode (compIndices n I).length (reindexHardwireLTFCode n I L y) z =
      evalIntLTFCode n L (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z) := by
  have hsum_y : ((List.range I.length).map fun pos =>
      if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum =
      ∑ a : Fin I.length, if y.getD a.val false then L.weights.getD I[a.val] 0 else 0 := by
    rw [sum_map_range_eq_finset, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => by simp [List.getD_eq_getElem?_getD, a.isLt]
  have hsum_z : (∑ b : Fin (compIndices n I).length,
      if z b then (reindexHardwireLTFCode n I L y).weights.getD b.val 0 else 0) =
      ∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0 :=
    Finset.sum_congr rfl fun b _ => by
      simp [reindexHardwireLTFCode, List.getD_eq_getElem?_getD, b.isLt]
  rw [evalIntLTFCode, evalIntLTFCode, hsum_z, sum_weights_mergeAssign hnd hlt]
  simp only [reindexHardwireLTFCode, hsum_y]
  rw [decide_eq_decide]; omega

/-- Exact evaluation of `reindexHardwireLTFCode` as an `ETHR` gate on `compIndices n I`. -/
theorem evalIntETHRCode_reindexHardwireLTFCode {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) (y : List Bool)
    (z : Fin (compIndices n I).length → Bool) :
    evalIntETHRCode (compIndices n I).length (reindexHardwireLTFCode n I L y) z =
      evalIntETHRCode n L (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z) := by
  have hsum_y : ((List.range I.length).map fun pos =>
      if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum =
      ∑ a : Fin I.length, if y.getD a.val false then L.weights.getD I[a.val] 0 else 0 := by
    rw [sum_map_range_eq_finset, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => by simp [List.getD_eq_getElem?_getD, a.isLt]
  have hsum_z : (∑ b : Fin (compIndices n I).length,
      if z b then (reindexHardwireLTFCode n I L y).weights.getD b.val 0 else 0) =
      ∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0 :=
    Finset.sum_congr rfl fun b _ => by
      simp [reindexHardwireLTFCode, List.getD_eq_getElem?_getD, b.isLt]
  rw [evalIntETHRCode, evalIntETHRCode, hsum_z, sum_weights_mergeAssign hnd hlt]
  simp only [reindexHardwireLTFCode, hsum_y]
  rw [decide_eq_decide]; omega

/-- Bit-width bound on `reindexHardwireLTFCode`. -/
theorem ltfWeightBits_reindexHardwireLTFCode_le {n : ℕ} {I : List ℕ} (L : IntLTFCode)
    (y : List Bool) (hI : I.length ≤ n) :
    ltfWeightBits (reindexHardwireLTFCode n I L y) ≤ ltfWeightBits L + (n + 1).size + 2 := by
  have hw_le : ∀ w : ℤ, w ∈ L.weights → w.natAbs < 2 ^ ltfWeightBits L := fun w hw => by
    have h1 : w.natAbs.size + 1 ≤ ltfWeightBits L :=
      (le_listMax (f := fun z : ℤ => z.natAbs.size + 1) hw).trans (le_max_right _ _)
    exact (Nat.lt_size_self w.natAbs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hget_le : ∀ j : ℕ, (L.weights.getD j 0).natAbs ≤ 2 ^ ltfWeightBits L := fun j => by
    by_cases hj : j < L.weights.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact (hw_le _ (List.getElem_mem hj)).le
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      exact Nat.zero_le _
  have hthr_le : L.threshold.natAbs ≤ 2 ^ ltfWeightBits L :=
    (Nat.lt_size_self L.threshold.natAbs).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold ltfWeightBits; omega))
  have hsum_abs : (((List.range I.length).map fun pos =>
      if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum).natAbs ≤
      I.length * 2 ^ ltfWeightBits L := by
    have h1 : ∀ l : List ℤ, l.sum.natAbs ≤ (l.map Int.natAbs).sum := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.map_cons]
        exact (Int.natAbs_add_le a t.sum).trans (Nat.add_le_add_left ih _)
    refine (h1 _).trans ?_
    rw [List.map_map]
    calc _ ≤ ((List.range I.length).map fun _ => 2 ^ ltfWeightBits L).sum :=
          List.sum_le_sum fun pos _ => by
            dsimp only [Function.comp_def]; split_ifs
            · exact hget_le _
            · exact Nat.zero_le _
      _ = I.length * 2 ^ ltfWeightBits L := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  have hthr_new : (reindexHardwireLTFCode n I L y).threshold.natAbs.size + 1 ≤
      ltfWeightBits L + (n + 1).size + 2 := by
    have habs : (reindexHardwireLTFCode n I L y).threshold.natAbs ≤
        (n + 1) * 2 ^ ltfWeightBits L := by
      unfold reindexHardwireLTFCode
      have htri := Int.natAbs_sub_le L.threshold
        (((List.range I.length).map fun pos =>
          if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum)
      have hmul : I.length * 2 ^ ltfWeightBits L ≤ n * 2 ^ ltfWeightBits L :=
        Nat.mul_le_mul_right _ hI
      nlinarith
    have hsz : (reindexHardwireLTFCode n I L y).threshold.natAbs.size ≤
        (n + 1).size + ltfWeightBits L := Nat.size_le.mpr (lt_of_le_of_lt habs (by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)))
    omega
  refine max_le hthr_new (listMax_le fun w hw => ?_)
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  by_cases hj : j < L.weights.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have h1 : L.weights[j].natAbs.size + 1 ≤ ltfWeightBits L :=
      (le_listMax (f := fun z : ℤ => z.natAbs.size + 1) (List.getElem_mem hj)).trans
        (le_max_right _ _)
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; simp

/-- Complement LTF accepting iff `L` is forced to `true` across all completions on `I`. -/
@[expose] def minLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) : IntLTFCode :=
  { weights := (compIndices n I).map fun j => L.weights.getD j 0
    threshold := L.threshold - (I.map fun i => min (L.weights.getD i 0) 0).sum }

/-- Complement LTF accepting iff `L` is NOT forced to `false` (i.e. some completion on `I` makes
`L` accept). -/
@[expose] def maxLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) : IntLTFCode :=
  { weights := (compIndices n I).map fun j => L.weights.getD j 0
    threshold := L.threshold - (I.map fun i => max (L.weights.getD i 0) 0).sum }

@[simp, scoped grind =]
theorem weights_length_minLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    (minLTFOnComp n I L).weights.length = (compIndices n I).length := by
  simp [minLTFOnComp]

@[simp, scoped grind =]
theorem weights_length_maxLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    (maxLTFOnComp n I L).weights.length = (compIndices n I).length := by
  simp [maxLTFOnComp]

/-- `minLTFOnComp` accepts `z` iff every live completion `y` makes `L` accept `mergeAssign y z`. -/
theorem eval_minLTFOnComp_iff_forall {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) (z : Fin (compIndices n I).length → Bool) :
    evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = true ↔
      ∀ y : Fin I.length → Bool, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = true := by
  have hsum_z : (∑ b : Fin (compIndices n I).length,
      if z b then (minLTFOnComp n I L).weights.getD b.val 0 else 0) =
      ∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0 :=
    Finset.sum_congr rfl fun b _ => by simp [minLTFOnComp, List.getD_eq_getElem?_getD, b.isLt]
  have hmin_eq : (I.map fun i => min (L.weights.getD i 0) 0).sum =
      ∑ a : Fin I.length, min (L.weights.getD I[a.val] 0) 0 := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by simp) fun i hi _ => by simp
  rw [evalIntLTFCode, decide_eq_true_eq, hsum_z]
  simp only [evalIntLTFCode, decide_eq_true_eq, minLTFOnComp, hmin_eq,
    sum_weights_mergeAssign hnd hlt]
  constructor
  · intro h y
    have hle : (∑ a : Fin I.length, min (L.weights.getD I[a.val] 0) 0) ≤
        ∑ a : Fin I.length, if y a then L.weights.getD I[a.val] 0 else 0 :=
      Finset.sum_le_sum fun a _ => by cases y a <;> simp
    omega
  · intro hall
    have hspec := hall fun a => decide (L.weights.getD I[a.val] 0 < 0)
    have heq : (∑ a : Fin I.length, if decide (L.weights.getD I[a.val] 0 < 0) then
        L.weights.getD I[a.val] 0 else 0) =
        ∑ a : Fin I.length, min (L.weights.getD I[a.val] 0) 0 :=
      Finset.sum_congr rfl fun a _ => by
        by_cases h : L.weights.getD I[a.val] 0 < 0 <;> simp only [h, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> omega
    omega

/-- `maxLTFOnComp` accepts `z` iff some live completion `y` makes `L` accept `mergeAssign y z`. -/
theorem eval_maxLTFOnComp_iff_exists {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) (z : Fin (compIndices n I).length → Bool) :
    evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ↔
      ∃ y : Fin I.length → Bool, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = true := by
  have hsum_z : (∑ b : Fin (compIndices n I).length,
      if z b then (maxLTFOnComp n I L).weights.getD b.val 0 else 0) =
      ∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0 :=
    Finset.sum_congr rfl fun b _ => by simp [maxLTFOnComp, List.getD_eq_getElem?_getD, b.isLt]
  have hmax_eq : (I.map fun i => max (L.weights.getD i 0) 0).sum =
      ∑ a : Fin I.length, max (L.weights.getD I[a.val] 0) 0 := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by simp) fun i hi _ => by simp
  rw [evalIntLTFCode, decide_eq_true_eq, hsum_z]
  simp only [evalIntLTFCode, decide_eq_true_eq, maxLTFOnComp, hmax_eq,
    sum_weights_mergeAssign hnd hlt]
  constructor
  · intro h
    refine ⟨fun a => decide (0 < L.weights.getD I[a.val] 0), ?_⟩
    dsimp only
    have heq : (∑ a : Fin I.length, if decide (0 < L.weights.getD I[a.val] 0) then
        L.weights.getD I[a.val] 0 else 0) =
        ∑ a : Fin I.length, max (L.weights.getD I[a.val] 0) 0 :=
      Finset.sum_congr rfl fun a _ => by
        by_cases h : 0 < L.weights.getD I[a.val] 0 <;> simp only [h, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> omega
    omega
  · rintro ⟨y, hy⟩
    have hle : (∑ a : Fin I.length, if y a then L.weights.getD I[a.val] 0 else 0) ≤
        ∑ a : Fin I.length, max (L.weights.getD I[a.val] 0) 0 :=
      Finset.sum_le_sum fun a _ => by cases y a <;> simp
    omega

/-- Whenever `minLTFOnComp` accepts `z`, `maxLTFOnComp` also accepts `z`. -/
theorem eval_minLTFOnComp_imp_max (n : ℕ) (I : List ℕ) (L : IntLTFCode)
    (z : Fin (compIndices n I).length → Bool)
    (h : evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = true) :
    evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true := by
  rw [evalIntLTFCode, decide_eq_true_eq] at h ⊢
  dsimp only [minLTFOnComp, maxLTFOnComp] at h ⊢
  have hle : ∀ xs : List ℕ, (xs.map fun i => min (L.weights.getD i 0) 0).sum ≤
      (xs.map fun i => max (L.weights.getD i 0) 0).sum := fun xs => by
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have : min (L.weights.getD a 0) 0 ≤ max (L.weights.getD a 0) 0 := by omega
      omega
  have := hle I
  omega

/-- Exact characterization of `¬ ForcedToConst (evalIntLTFCode n L) (liveFinset n I)` via
`maxLTFOnComp` and `minLTFOnComp`. -/
theorem not_forcedToConst_iff {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) (y0 : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) :
    ¬ ForcedToConst (evalIntLTFCode n L) (liveFinset n I) (mergeAssign n I hnd hlt y0 z) ↔
      evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
      evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false := by
  have hall_eq : ∀ c : Bool,
      (∀ u : Fin n → Bool, evalIntLTFCode n L
          (restrictUpdate (liveFinset n I) (mergeAssign n I hnd hlt y0 z) u) = c) ↔
      ∀ y : Fin I.length → Bool, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = c := by
    intro c; constructor
    · intro h y; simpa [restrictUpdate_liveFinset_mergeAssign hnd hlt] using
        h (mergeAssign n I hnd hlt y z)
    · intro h u
      obtain ⟨⟨y1, z1⟩, rfl⟩ := (mergeAssignEquiv n I hnd hlt).surjective u
      rw [mergeAssignEquiv_apply, restrictUpdate_liveFinset_mergeAssign hnd hlt]
      exact h y1
  rw [ForcedToConst, Bool.exists_bool, hall_eq false, hall_eq true, not_or]
  have h1 : (¬ ∀ y, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = false) ↔
      evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true := by
    rw [eval_maxLTFOnComp_iff_exists hnd hlt]; push Not
    exact exists_congr fun y => by cases evalIntLTFCode n L (mergeAssign n I hnd hlt y z) <;> simp
  have h2 : (¬ ∀ y, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = true) ↔
      evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false := by
    rw [← Bool.not_eq_true, eval_minLTFOnComp_iff_forall hnd hlt]
  exact and_congr h1 h2

/-- Both `minLTFOnComp` and `maxLTFOnComp` preserve the total `L¹` weight-plus-threshold bound
`ltfAbsSum n L`. -/
theorem ltfAbsSum_minMaxLTFOnComp_le {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) :
    ltfAbsSum (compIndices n I).length (minLTFOnComp n I L) ≤ ltfAbsSum n L ∧
    ltfAbsSum (compIndices n I).length (maxLTFOnComp n I L) ≤ ltfAbsSum n L := by
  have hpart : (I.map fun i => (L.weights.getD i 0).natAbs).sum +
      ((compIndices n I).map fun j => (L.weights.getD j 0).natAbs).sum =
      ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum := by
    rw [← List.sum_append, ← List.map_append]
    have hperm : (I ++ compIndices n I).Perm (List.range n) := by
      refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun j => ?_
      · exact List.nodup_append.mpr ⟨hnd, nodup_compIndices n I, fun a ha b hb hab => by
          subst hab; exact (mem_compIndices_iff.mp hb).2 ha⟩
      · simp only [List.mem_append, mem_compIndices_iff, List.mem_range]
        exact ⟨fun h => h.elim (hlt j) And.left, fun hj =>
          if hI : j ∈ I then Or.inl hI else Or.inr ⟨hj, hI⟩⟩
    exact (hperm.map _).sum_eq
  have hsum_comp : ((List.range (compIndices n I).length).map fun k =>
      (((compIndices n I).map fun j => L.weights.getD j 0).getD k 0).natAbs).sum =
      ((compIndices n I).map fun j => (L.weights.getD j 0).natAbs).sum := by
    congr 1
    exact List.ext_getElem (by simp) fun k hk _ => by
      simp [List.getD_eq_getElem?_getD, show k < (compIndices n I).length by simpa using hk]
  have habs_map (f : ℤ → ℤ) (hf : ∀ z, (f z).natAbs ≤ z.natAbs) (xs : List ℕ) :
      ((xs.map fun i => f (L.weights.getD i 0)).sum).natAbs ≤
        (xs.map fun i => (L.weights.getD i 0).natAbs).sum := by
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf _) ih)
  have hmin := habs_map (fun z => min z 0) (fun z => by omega) I
  have hmax := habs_map (fun z => max z 0) (fun z => by omega) I
  constructor
  · unfold ltfAbsSum minLTFOnComp; dsimp only; rw [hsum_comp]
    have htri := Int.natAbs_sub_le L.threshold (I.map fun i => min (L.weights.getD i 0) 0).sum
    omega
  · unfold ltfAbsSum maxLTFOnComp; dsimp only; rw [hsum_comp]
    have htri := Int.natAbs_sub_le L.threshold (I.map fun i => max (L.weights.getD i 0) 0).sum
    omega

/-- Binary-tape encoding for an ambient input arity paired with a coordinate subset `I`. -/
abbrev encCoordSubset : (ℕ × List ℕ) ↪ List Bool :=
  encProd encUnary (encList encNat)

/-- Polynomial-time computability of `compIndices`. -/
@[fun_prop]
theorem computableInPolyTime_compIndices :
    ComputableInPolyTime (fun p : ℕ × List ℕ => compIndices p.1 p.2)
      encCoordSubset (encList encNat) := by
  let encP := encProd encUnary (encList encNat)
  have hrange : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range p.1) encP (encList encNat) :=
    ((ComputableInPolyTime.map unary_to_binary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp)
  have htest : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => !q.1.2.contains q.2)
      (encProd encP encNat) encBool :=
    bool_not.comp (ComputableInPolyTime.contains (by polytime) (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.filterWithInput hrange htest

/-- Polynomial-time computability of `reindexHardwireLTFCode`. -/
@[fun_prop]
theorem computableInPolyTime_reindexHardwireLTFCode :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (IntLTFCode × List Bool) =>
        reindexHardwireLTFCode p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encCoordSubset (encProd encIntLTFCode encBits))
      encIntLTFCode := by
  let P := (ℕ × List ℕ) × (IntLTFCode × List Bool)
  let encP := encProd (encProd encUnary (encList encNat)) (encProd encIntLTFCode encBits)
  have hcomp : ComputableInPolyTime (fun p : P => compIndices p.1.1 p.1.2) encP (encList encNat) :=
    computableInPolyTime_compIndices.comp (ComputableInPolyTime.fst _ _)
  have hgetW : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1.weights.getD q.2 0)
      (encProd encP encNat) encIntBin := by
    simpa only [List.getD_eq_getElem?_getD] using
      optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin)
        (by polytime) (ComputableInPolyTime.snd encP encNat))
        (const (encOut := encIntBin) (0 : ℤ))
  have hwts := ComputableInPolyTime.mapWithInput (encIn := encP)
    (f := fun (p : P) (j : ℕ) => p.2.1.weights.getD j 0) hcomp hgetW
  have hlenI : ComputableInPolyTime (fun p : P => p.1.2.length) encP encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (by polytime)
  have hrangeI : ComputableInPolyTime (fun p : P => List.range p.1.2.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp hlenI
  have hbit : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.getD q.2 false)
      (encProd encP encUnary) encBool :=
    bitsGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) false
  have hidxI : ComputableInPolyTime (fun q : P × ℕ => q.1.1.2.getD q.2 0)
      (encProd encP encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) 0
  have hwI : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1.weights.getD (q.1.1.2.getD q.2 0) 0)
      (encProd encP encUnary) encIntBin :=
    hgetW.comp ((ComputableInPolyTime.fst _ _).prod hidxI)
  have hterm : ComputableInPolyTime
      (fun q : P × ℕ => if q.1.2.2.getD q.2 false then
        q.1.2.1.weights.getD (q.1.1.2.getD q.2 0) 0 else 0)
      (encProd encP encUnary) encIntBin :=
    ComputableInPolyTime.ite hbit hwI (const (encOut := encIntBin) (0 : ℤ))
  have hsum : ComputableInPolyTime (fun p : P => ((List.range p.1.2.length).map fun pos =>
      if p.2.2.getD pos false then p.2.1.weights.getD (p.1.2.getD pos 0) 0 else 0).sum)
      encP encIntBin :=
    intBin_sum.comp (ComputableInPolyTime.mapWithInput (encIn := encP) hrangeI hterm)
  have hthr := intBin_sub.comp ((by polytime : ComputableInPolyTime
    (fun p : P => p.2.1.threshold) encP encIntBin).prod hsum)
  exact (hwts.prod hthr).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_minMaxLTFOnComp (isMax : Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × IntLTFCode =>
        if isMax then maxLTFOnComp p.1.1 p.1.2 p.2 else minLTFOnComp p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encNat)) encIntLTFCode) encIntLTFCode := by
  let P := (ℕ × List ℕ) × IntLTFCode
  let encP := encProd (encProd encUnary (encList encNat)) encIntLTFCode
  have hcomp : ComputableInPolyTime (fun p : P => compIndices p.1.1 p.1.2) encP (encList encNat) :=
    computableInPolyTime_compIndices.comp (ComputableInPolyTime.fst _ _)
  have hgetW : ComputableInPolyTime (fun q : P × ℕ => q.1.2.weights.getD q.2 0)
      (encProd encP encNat) encIntBin := by
    simpa only [List.getD_eq_getElem?_getD] using
      optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin)
        (by polytime) (ComputableInPolyTime.snd encP encNat))
        (const (encOut := encIntBin) (0 : ℤ))
  have hwts := ComputableInPolyTime.mapWithInput (encIn := encP)
    (f := fun (p : P) (j : ℕ) => p.2.weights.getD j 0) hcomp hgetW
  have hterm : ComputableInPolyTime
      (fun q : P × ℕ =>
        if isMax then max (q.1.2.weights.getD q.2 0) 0 else min (q.1.2.weights.getD q.2 0) 0)
      (encProd encP encNat) encIntBin := by
    cases isMax
    · exact (ComputableInPolyTime.ite (intBin_le' hgetW (const (0 : ℤ))) hgetW
        (const (0 : ℤ))).of_enc_eq fun q => congrArg encIntBin (by
          by_cases h : q.1.2.weights.getD q.2 0 ≤ 0 <;>
            simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega)
    · exact (ComputableInPolyTime.ite (intBin_le' (const (0 : ℤ)) hgetW) hgetW
        (const (0 : ℤ))).of_enc_eq fun q => congrArg encIntBin (by
          by_cases h : 0 ≤ q.1.2.weights.getD q.2 0 <;>
            simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega)
  have hsum := intBin_sum.comp (ComputableInPolyTime.mapWithInput (encIn := encP)
    (f := fun (p : P) (i : ℕ) =>
      if isMax then max (p.2.weights.getD i 0) 0 else min (p.2.weights.getD i 0) 0)
    (by polytime : ComputableInPolyTime (fun p : P => p.1.2) encP (encList encNat)) hterm)
  have hthr := intBin_sub.comp ((by polytime : ComputableInPolyTime
    (fun p : P => p.2.threshold) encP encIntBin).prod hsum)
  exact (hwts.prod hthr).of_enc_eq fun p => by cases isMax <;> rfl

/-- Polynomial-time computability of `minLTFOnComp`. -/
@[fun_prop]
theorem computableInPolyTime_minLTFOnComp :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × IntLTFCode => minLTFOnComp p.1.1 p.1.2 p.2)
      (encProd encCoordSubset encIntLTFCode) encIntLTFCode :=
  computableInPolyTime_minMaxLTFOnComp false

/-- Polynomial-time computability of `maxLTFOnComp`. -/
@[fun_prop]
theorem computableInPolyTime_maxLTFOnComp :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × IntLTFCode => maxLTFOnComp p.1.1 p.1.2 p.2)
      (encProd encCoordSubset encIntLTFCode) encIntLTFCode :=
  computableInPolyTime_minMaxLTFOnComp true

/-! ### 2. Lemma 3.9: Split-half exact `THR-#SAT` via LSB radix sort -/

/-- Weighted sum of `L` over slice `[off, off + len)` evaluated on bit-list `bs`. -/
@[expose] def ltfSliceSum (off len : ℕ) (L : IntLTFCode) (bs : List Bool) : ℤ :=
  ((List.range len).map fun j =>
    if bs.getD j false then L.weights.getD (off + j) 0 else 0).sum

/-- Exact number of accepting inputs of `L : IntLTFCode` on `Fin m → Bool`. -/
@[expose] def thrCount (m : ℕ) (L : IntLTFCode) : ℕ :=
  #{x : Fin m → Bool | evalIntLTFCode m L x = true}

/-- Absolute bound on `ltfSliceSum` relative to `ltfAbsSum m L`. -/
theorem natAbs_ltfSliceSum_le {m off len : ℕ} (hlen : off + len ≤ m) (L : IntLTFCode)
    (bs : List Bool) :
    (ltfSliceSum off len L bs).natAbs ≤
      ((List.range m).map fun i => (L.weights.getD i 0).natAbs).sum := by
  have h1 : ∀ l : List ℤ, l.sum.natAbs ≤ (l.map Int.natAbs).sum := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (Int.natAbs_add_le a t.sum).trans (Nat.add_le_add_left ih _)
  refine (h1 _).trans ?_
  rw [List.map_map, sum_map_range_eq_finset, sum_map_range_eq_finset]
  have hle : (∑ j ∈ Finset.range len,
      (if bs.getD j false then L.weights.getD (off + j) 0 else 0).natAbs) ≤
      ∑ j ∈ Finset.range len, (L.weights.getD (off + j) 0).natAbs :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  refine hle.trans ?_
  have hmap : (∑ j ∈ Finset.range len, (L.weights.getD (off + j) 0).natAbs) =
      ∑ i ∈ (Finset.range len).map ⟨(off + ·), add_right_injective off⟩,
        (L.weights.getD i 0).natAbs :=
    (Finset.sum_map (Finset.range len) ⟨(off + ·), add_right_injective off⟩
      (fun i => (L.weights.getD i 0).natAbs)).symm
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr
        (by simp only [Function.Embedding.coeFn_mk]; have := Finset.mem_range.mp hj; omega))
    (fun _ _ _ => Nat.zero_le _)

/-- Shifted non-negative half-sum keys for split-half `THR-#SAT` (`valA`, `valB ∈ [0, 2M]`). -/
@[expose] def thrValA (m M : ℕ) (L : IntLTFCode) (u : List Bool) : ℕ :=
  (ltfSliceSum 0 (m / 2) L u + (M : ℤ)).toNat

/-- Upper-half threshold query key `(L.threshold - sumB(v) + M).toNat`. -/
@[expose] def thrValB (m M : ℕ) (L : IntLTFCode) (v : List Bool) : ℕ :=
  (L.threshold - ltfSliceSum (m / 2) (m - m / 2) L v + (M : ℤ)).toNat

/-- Range and inequality equivalence for `thrValA` and `thrValB` when `ltfAbsSum m L ≤ M`. -/
theorem thrValAB_spec {m M : ℕ} {L : IntLTFCode} (hM : ltfAbsSum m L ≤ M) (u v : List Bool) :
    thrValA m M L u ≤ 2 * M ∧ thrValB m M L v ≤ 2 * M ∧
    (thrValB m M L v ≤ thrValA m M L u ↔
      L.threshold ≤ ltfSliceSum 0 (m / 2) L u + ltfSliceSum (m / 2) (m - m / 2) L v) := by
  have ha := natAbs_ltfSliceSum_le (m := m) (off := 0) (len := m / 2) (by omega) L u
  have hb := natAbs_ltfSliceSum_le (m := m) (off := m / 2) (len := m - m / 2) (by omega) L v
  unfold ltfAbsSum at hM
  have ha_z : |ltfSliceSum 0 (m / 2) L u| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast (ha.trans (by omega))
  have hb_z : |L.threshold - ltfSliceSum (m / 2) (m - m / 2) L v| ≤ (M : ℤ) := by
    have htri := Int.natAbs_sub_le L.threshold (ltfSliceSum (m / 2) (m - m / 2) L v)
    rw [← Int.natCast_natAbs]; exact_mod_cast (htri.trans (by omega))
  rw [abs_le] at ha_z hb_z
  unfold thrValA thrValB
  refine ⟨by omega, by omega, by omega⟩

/-- Express `thrCount m L` as the double count over `allMasks (m / 2)` and `allMasks (m - m / 2)`.
-/
theorem thrCount_eq_sum_masks {m M : ℕ} {L : IntLTFCode} (hM : ltfAbsSum m L ≤ M) :
    thrCount m L =
      ((allMasks (m / 2)).map fun u =>
        (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)).sum := by
  let m₁ := m / 2; let m₂ := m - m / 2
  let e : (Fin (2 ^ m₁) × Fin (2 ^ m₂)) ≃ (Fin m → Bool) :=
    ((BitString.equivFin m₁).symm.prodCongr (BitString.equivFin m₂).symm).trans
      ((Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) Bool).symm.trans
        (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by omega : m₁ + m₂ = m)))
          (Equiv.refl Bool)))
  have hev : ∀ (a : Fin (2 ^ m₁)) (b : Fin (2 ^ m₂)),
      evalIntLTFCode m L (e (a, b)) =
        decide (thrValB m M L (lowBits m₂ b.val) ≤ thrValA m M L (lowBits m₁ a.val)) := by
    intro a b
    rw [evalIntLTFCode, decide_eq_decide, (thrValAB_spec hM _ _).2.2]
    have hsum : (∑ i : Fin m, if e (a, b) i then L.weights.getD i.val 0 else 0) =
        ltfSliceSum 0 m₁ L (lowBits m₁ a.val) + ltfSliceSum m₁ m₂ L (lowBits m₂ b.val) := by
      rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr (by omega : m₁ + m₂ = m))),
        Fintype.sum_sum_type]
      unfold ltfSliceSum
      rw [sum_map_range_eq_finset, sum_map_range_eq_finset, ← Fin.sum_univ_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
      · simp [e, lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, i.isLt]
      · simp [e, lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, i.isLt]
    rw [hsum]
  rw [thrCount, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquiv e.symm
    (q := fun p : Fin (2 ^ m₁) × Fin (2 ^ m₂) =>
      decide (thrValB m M L (lowBits m₂ p.2.val) ≤ thrValA m M L (lowBits m₁ p.1.val)) = true)
    fun x => by
      have := hev (e.symm x).1 (e.symm x).2
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
      rw [this]), Fintype.card_subtype]
  have hprod : #{p : Fin (2 ^ m₁) × Fin (2 ^ m₂) |
      decide (thrValB m M L (lowBits m₂ p.2.val) ≤ thrValA m M L (lowBits m₁ p.1.val)) = true} =
      ∑ a : Fin (2 ^ m₁), #{b : Fin (2 ^ m₂) |
        decide (thrValB m M L (lowBits m₂ b.val) ≤ thrValA m M L (lowBits m₁ a.val)) = true} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [hprod, allMasks_eq (m / 2), List.map_map, sum_map_range_eq_finset,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [Function.comp_def]
  rw [allMasks_eq, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun b _ => b.val) (fun b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_def]
    exact ⟨b.isLt, hb⟩)
    (fun _ _ _ _ h => Fin.ext h) (fun j hj => by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact ⟨⟨j, hj.1⟩, by simpa using hj.2, rfl⟩)

/-- Pure counting lemma for ascending bucket scan over `t ∈ [0, 2M]`: given counts `cB t` of
`B`-records and `cA t` of `A`-records at value `t`, accumulating `seenB += cB t` then
`total += cA t * seenB` yields `(∑_{t ≤ 2M} cB t, ∑_{u} countP (valB ≤ valA u))`. -/
theorem foldl_bucket_scan (m M : ℕ) (L : IntLTFCode) (T : ℕ) :
    (List.range T).foldl (fun (st : ℕ × ℕ) (t : ℕ) =>
      let sb := st.1 + ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v = t))
      (sb, st.2 + ((allMasks (m / 2)).countP fun u => decide (thrValA m M L u = t)) * sb)) (0, 0) =
    ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T),
      ((allMasks (m / 2)).map fun u =>
        if thrValA m M L u < T then
          (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)
        else 0).sum) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    dsimp only
    have hB : ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T)) +
        ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v = T)) =
        (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T + 1) := by
      clear ih
      induction allMasks (m - m / 2) with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.countP_cons]
        by_cases h1 : thrValB m M L v < T <;> by_cases h2 : thrValB m M L v = T
        · omega
        · have h3 : thrValB m M L v < T + 1 := by omega
          simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        · rw [h2]
          simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
            Nat.lt_succ_self]
          omega
        · have h3 : ¬ thrValB m M L v < T + 1 := by omega
          simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    refine Prod.ext hB ?_
    rw [hB]
    set S := (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T + 1)
    have hstep : ∀ (xs : List (List Bool)),
        (xs.map fun u => if thrValA m M L u < T then
            (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)
          else 0).sum + (xs.countP fun u => decide (thrValA m M L u = T)) * S =
        (xs.map fun u => if thrValA m M L u < T + 1 then
            (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)
          else 0).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
        by_cases h1 : thrValA m M L u < T
        · have h2 : thrValA m M L u ≠ T := by omega
          have h3 : thrValA m M L u < T + 1 := by omega
          simp only [h1, h2, h3, ↓reduceIte, add_zero]; omega
        · by_cases h2 : thrValA m M L u = T
          · have hS : ((allMasks (m - m / 2)).countP fun v =>
                decide (thrValB m M L v ≤ thrValA m M L u)) = S := by
              rw [h2]
              exact List.countP_congr fun v _ => by simp only [decide_eq_true_eq]; omega
            rw [hS]
            simp only [h2, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
            rw [Nat.add_mul, Nat.one_mul]; omega
          · have h3 : ¬ thrValA m M L u < T + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add]; exact ihu
    exact hstep (allMasks (m / 2))

/-- Split-half records for a single `IntLTFCode`: `false` = `B`-record at `2 * valB`, `true` =
`A`-record at `2 * valA + 1`. -/
@[expose] def thrSplitRecs (m M bVal : ℕ) (L : IntLTFCode) : List (List Bool × Bool) :=
  ((allMasks (m - m / 2)).map fun v => (lowBits bVal (2 * thrValB m M L v), false)) ++
  ((allMasks (m / 2)).map fun u => (lowBits bVal (2 * thrValA m M L u + 1), true))

/-- Fold step for `thrSharpSAT`: count `B`-records (`false`) and accumulate `seenB` at `A`-records
(`true`). -/
@[expose] def thrSharpSATStep (s : ℕ × ℕ) (r : List Bool × Bool) : ℕ × ℕ :=
  if r.2 then (s.1, s.2 + s.1) else (s.1 + 1, s.2)

/-- **Lemma 3.9 algorithm (`thrSharpSAT`)**: exact `#SAT` for a single `IntLTFCode` on `m` inputs
via split-half LSB radix sort and a single scan. -/
@[expose] def thrSharpSAT (m : ℕ) (L : IntLTFCode) : ℕ :=
  let M := ltfAbsSum m L
  let bVal := (4 * M + 2).size
  ((radixSortLSB bVal (thrSplitRecs m M bVal L)).foldl thrSharpSATStep (0, 0)).2

/-- Generic bucket-fold over `List.range (2 * T)` split into even (`2 * t`) and odd (`2 * t + 1`)
buckets. -/
theorem foldl_range_two_mul {α σ : Type*} (f : σ → α → σ) (g : ℕ → List α) (T : ℕ) (init : σ) :
    ((List.range (2 * T)).flatMap g).foldl f init =
      (List.range T).foldl (fun s t => ((g (2 * t) ++ g (2 * t + 1)).foldl f s)) init := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2 * (T + 1) = 2 * T + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton,
      List.foldl_append, List.foldl_append, ih, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.foldl_append]

/-- Folding `thrSharpSATStep` over a homogeneous list of `false` (`B`) or `true` (`A`) records. -/
theorem foldl_thrSharpSATStep_const {α : Type*} (b : Bool) (l : List (α × Bool))
    (hb : ∀ r ∈ l, r.2 = b) (s : ℕ × ℕ) :
    l.foldl (fun st r => if r.2 then (st.1, st.2 + st.1) else (st.1 + 1, st.2)) s =
      if b then (s.1, s.2 + l.length * s.1) else (s.1 + l.length, s.2) := by
  induction l generalizing s with
  | nil => cases b <;> simp
  | cons r rs ih =>
    have hr : r.2 = b := hb r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.2 = b := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, hr, List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [ih hrs]; simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      exact ⟨by omega, trivial⟩
    · rw [ih hrs]; simp only [↓reduceIte, Prod.mk.injEq]; exact ⟨trivial, by nlinarith⟩

/-- **Lemma 3.9 exactness**: `thrSharpSAT m L = thrCount m L`. -/
theorem thrSharpSAT_eq_thrCount (m : ℕ) (L : IntLTFCode) :
    thrSharpSAT m L = thrCount m L := by
  let M := ltfAbsSum m L
  let bVal := (4 * M + 2).size
  have hpow : 4 * M + 2 < 2 ^ bVal := Nat.lt_size_self (4 * M + 2)
  have hrecs_key : ∀ r ∈ thrSplitRecs m M bVal L, evalBits bVal r.1 < 2 * (2 * M + 1) := by
    intro r hr
    simp only [thrSplitRecs, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨v, _, rfl⟩ | ⟨u, _, rfl⟩
    · have hv := (thrValAB_spec (M := M) le_rfl [] v).2.1
      rw [evalBits_lowBits _ _ (by omega)]; omega
    · have hu := (thrValAB_spec (M := M) le_rfl u []).1
      rw [evalBits_lowBits _ _ (by omega)]; omega
  have htrunc : radixSortLSB bVal (thrSplitRecs m M bVal L) =
      (List.range (2 * (2 * M + 1))).flatMap fun k =>
        (thrSplitRecs m M bVal L).filter fun r => evalBits bVal r.1 == k := by
    rw [radixSortLSB_eq]
    exact flatMap_range_drop_tail (by omega) _ fun k hk _ =>
      List.filter_eq_nil_iff.mpr fun r hr => by
        have := hrecs_key r hr; simp [show evalBits bVal r.1 ≠ k by omega]
  have hfold_congr : ∀ (l : List ℕ) (f₁ f₂ : (ℕ × ℕ) → ℕ → ℕ × ℕ) (init : ℕ × ℕ),
      (∀ s t, t ∈ l → f₁ s t = f₂ s t) → l.foldl f₁ init = l.foldl f₂ init := by
    intro l f₁ f₂; induction l with
    | nil => intro init _; rfl
    | cons a t ih =>
      intro init h; simp only [List.foldl_cons, h init a (List.mem_cons_self ..)]
      exact ih _ fun s x hx => h s x (List.mem_cons_of_mem _ hx)
  have hfold : ((radixSortLSB bVal (thrSplitRecs m M bVal L)).foldl thrSharpSATStep (0, 0)) =
      (List.range (2 * M + 1)).foldl (fun (st : ℕ × ℕ) (t : ℕ) =>
        let sb := st.1 + ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v = t))
        (sb, st.2 + ((allMasks (m / 2)).countP fun u => decide (thrValA m M L u = t)) * sb))
        (0, 0) := by
    rw [htrunc, foldl_range_two_mul]
    refine hfold_congr _ _ _ (0, 0) fun s t ht => ?_
    have ht_lt : t < 2 * M + 1 := List.mem_range.mp ht
    rw [List.foldl_append]
    have hfe : ((thrSplitRecs m M bVal L).filter fun r => evalBits bVal r.1 == 2 * t) =
        ((allMasks (m - m / 2)).filter fun v => decide (thrValB m M L v = t)).map
          fun v => (lowBits bVal (2 * thrValB m M L v), false) := by
      simp only [thrSplitRecs, List.filter_append, List.filter_map, Function.comp_def]
      have hnil : ((allMasks (m / 2)).filter fun u =>
          evalBits bVal (lowBits bVal (2 * thrValA m M L u + 1)) == 2 * t) = [] :=
        List.filter_eq_nil_iff.mpr fun u _ => by
          have hu := (thrValAB_spec (M := M) le_rfl u []).1
          rw [evalBits_lowBits _ _ (by omega)]; simp [show 2 * thrValA m M L u + 1 ≠ 2 * t by omega]
      rw [hnil, List.map_nil, List.append_nil]
      congr 1; refine List.filter_congr fun v _ => ?_
      have hv := (thrValAB_spec (M := M) le_rfl [] v).2.1
      rw [evalBits_lowBits _ _ (by omega), Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]; omega
    have hfo : ((thrSplitRecs m M bVal L).filter fun r => evalBits bVal r.1 == 2 * t + 1) =
        ((allMasks (m / 2)).filter fun u => decide (thrValA m M L u = t)).map
          fun u => (lowBits bVal (2 * thrValA m M L u + 1), true) := by
      simp only [thrSplitRecs, List.filter_append, List.filter_map, Function.comp_def]
      have hnil : ((allMasks (m - m / 2)).filter fun v =>
          evalBits bVal (lowBits bVal (2 * thrValB m M L v)) == 2 * t + 1) = [] :=
        List.filter_eq_nil_iff.mpr fun v _ => by
          have hv := (thrValAB_spec (M := M) le_rfl [] v).2.1
          rw [evalBits_lowBits _ _ (by omega)]; simp [show 2 * thrValB m M L v ≠ 2 * t + 1 by omega]
      rw [hnil, List.map_nil, List.nil_append]
      congr 1; refine List.filter_congr fun u _ => ?_
      have hu := (thrValAB_spec (M := M) le_rfl u []).1
      rw [evalBits_lowBits _ _ (by omega), Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]; omega
    rw [hfe, hfo]
    unfold thrSharpSATStep
    have hc1 := foldl_thrSharpSATStep_const false
      (((allMasks (m - m / 2)).filter fun v => decide (thrValB m M L v = t)).map
        fun v => (lowBits bVal (2 * thrValB m M L v), false))
      (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl) s
    have hc2 := foldl_thrSharpSATStep_const true
      (((allMasks (m / 2)).filter fun u => decide (thrValA m M L u = t)).map
        fun u => (lowBits bVal (2 * thrValA m M L u + 1), true))
      (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
      (s.1 + ((allMasks (m - m / 2)).filter fun v => decide (thrValB m M L v = t)).length, s.2)
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_map] at hc1 hc2
    rw [hc1, hc2, List.countP_eq_length_filter, List.countP_eq_length_filter]
  unfold thrSharpSAT
  dsimp only [M, bVal] at hfold ⊢
  rw [hfold, foldl_bucket_scan m M L (2 * M + 1), thrCount_eq_sum_masks (M := M) le_rfl]
  dsimp only; congr 1; refine List.map_congr_left fun u _ => ?_
  have hu := (thrValAB_spec (M := M) le_rfl u []).1
  simp [show thrValA m M L u < 2 * M + 1 by omega]

/-- Polynomial-time computability of `ltfSliceSum`. -/
@[fun_prop]
theorem computableInPolyTime_ltfSliceSum :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (IntLTFCode × List Bool) => ltfSliceSum p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encUnary) (encProd encIntLTFCode encBits)) encIntBin := by
  let P := (ℕ × ℕ) × (IntLTFCode × List Bool)
  let encP := encProd (encProd encNat encUnary) (encProd encIntLTFCode encBits)
  have hrange : ComputableInPolyTime (fun p : P => List.range p.1.2) encP (encList encUnary) :=
    ComputableInPolyTime.range.comp (by polytime)
  have hbit : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.getD q.2 false)
      (encProd encP encUnary) encBool :=
    bitsGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) false
  have hidx : ComputableInPolyTime (fun q : P × ℕ => q.1.1.1 + q.2)
      (encProd encP encUnary) encNat :=
    binary_add.comp ((by polytime : ComputableInPolyTime (fun q : P × ℕ => q.1.1.1)
      (encProd encP encUnary) encNat).prod (unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  have hgetW : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1.weights.getD (q.1.1.1 + q.2) 0)
      (encProd encP encUnary) encIntBin := by
    simpa only [List.getD_eq_getElem?_getD] using
      optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin)
        (by polytime) hidx) (const (encOut := encIntBin) (0 : ℤ))
  have hterm := ComputableInPolyTime.ite hbit hgetW (const (encOut := encIntBin) (0 : ℤ))
  exact intBin_sum.comp (ComputableInPolyTime.mapWithInput (encIn := encP) hrange hterm)

/-- Lift `ComputableInOWithOutput.listFoldl` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listFoldl_box {ι σ α : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool}
    {E N W : ι → ℕ} {dI dL : ℕ} {initFn : ι → σ} {LFn : ι → List α} {step : σ × α → σ}
    (hinit : ComputableInOWithOutput initFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hstep : ComputableInPolyTime step (encProd encS encA) encS)
    (hinit_sz : (fun x => (encS (initFn x)).length) ≼ W)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1))
    (hS_pref : ∃ c, ∀ x j, j ≤ (LFn x).length →
      (encS (((LFn x).take j).foldl (fun s a => step (s, a)) (initFn x))).length ≤
        c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (LFn x).foldl (fun s a => step (s, a)) (initFn x))
      encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dF, hfold⟩ := ComputableInOWithOutput.listFoldl (encA := encA) (encS := encS) step hstep
  obtain ⟨cA, hcA⟩ := hL_mem
  obtain ⟨cS, hcS⟩ := hS_pref
  let D := max (max (max dI dL) dF) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hpair : (fun x => (encProd encS (encList encA) (initFn x, LFn x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.width_linearPolyBox hinit_sz hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨cA, hcA⟩ hD1).add (BigOLe.const 1 _)))
  have hW_all : (fun x =>
      listMax (fun j => (encS (((LFn x).take j).foldl (fun s a => step (s, a)) (initFn x))).length)
        (List.range ((LFn x).length + 1)) +
      listMax (fun a => (encA a).length) (LFn x) + 1) ≼ W :=
    ((show (fun x => listMax (fun j => (encS (((LFn x).take j).foldl (fun s a => step (s, a))
        (initFn x))).length) (List.range ((LFn x).length + 1))) ≼ W from
      ⟨cS, fun x => listMax_le fun j hj => hcS x j (by have := List.mem_range.mp hj; omega)⟩).add
      (BigOLe.listMax_of_mem_le hcA)).add (BigOLe.const 1 W)
  have hstep_b : (fun x => linearPolyBox (E x) (N x) (W x) (max dI dL) +
      ((encProd encS (encList encA) (initFn x, LFn x)).length +
        ((LFn x).length + 1) *
          (listMax (fun j => (encS (((LFn x).take j).foldl (fun s a => step (s, a))
            (initFn x))).length) (List.range ((LFn x).length + 1)) +
           listMax (fun a => (encA a).length) (LFn x) + 1) ^ dF)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N)) hW_all (by omega)))
  exact ⟨D, (hfold.comp (computableInO_prod_box hinit hL)).weaken hstep_b hstep_b⟩

/-- Polynomial-time computability of the `B`-record and `A`-record builders for `thrSplitRecs`. -/
theorem computableInPolyTime_thrSplitRec (isA : Bool) :
    ComputableInPolyTime
      (fun q : (ℕ × IntLTFCode) × List Bool =>
        if isA then
          (lowBits (4 * ltfAbsSum q.1.1 q.1.2 + 2).size
            (2 * thrValA q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2 + 1), true)
        else
          (lowBits (4 * ltfAbsSum q.1.1 q.1.2 + 2).size
            (2 * thrValB q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2), false))
      (encProd (encProd encUnary encIntLTFCode) encBits) (encProd encBits encBool) := by
  let encIn := encProd encUnary encIntLTFCode
  have hM : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => ltfAbsSum q.1.1 q.1.2)
      (encProd encIn encBits) encNat :=
    computableInPolyTime_ltfAbsSum.comp (ComputableInPolyTime.fst _ _)
  have hb_u : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
      (4 * ltfAbsSum q.1.1 q.1.2 + 2).size) (encProd encIn encBits) encUnary :=
    binary_size.comp (binary_add.comp ((binary_mul.comp ((const 4).prod hM)).prod (const 2)))
  have hL : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.2)
      (encProd encIn encBits) encIntLTFCode := by polytime
  have hbs : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.2)
      (encProd encIn encBits) encBits := ComputableInPolyTime.snd encIn encBits
  have hm_u : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.1)
      (encProd encIn encBits) encUnary := by polytime
  cases isA
  · have hsumB : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        ltfSliceSum (q.1.1 / 2) (q.1.1 - q.1.1 / 2) q.1.2 q.2) (encProd encIn encBits) encIntBin :=
      computableInPolyTime_ltfSliceSum.comp (by
        have h1 : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.1 / 2)
            (encProd encIn encBits) encNat :=
          unary_to_binary.comp ((unary_div_const 2).comp hm_u)
        have h2 : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.1 - q.1.1 / 2)
            (encProd encIn encBits) encUnary :=
          unary_sub.comp (hm_u.prod ((unary_div_const 2).comp hm_u))
        exact (h1.prod h2).prod (hL.prod hbs))
    have hvalB : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        2 * thrValB q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2) (encProd encIn encBits) encNat :=
      binary_mul.comp ((const 2).prod (intBin_toNat.comp (intBin_add.comp
        ((intBin_sub.comp ((by polytime : ComputableInPolyTime
          (fun q : (ℕ × IntLTFCode) × List Bool => q.1.2.threshold) (encProd encIn encBits)
          encIntBin).prod hsumB)).prod (intBin_natCast.comp hM)))))
    exact ((bitsLow hb_u hvalB).prod (const false)).of_enc_eq fun _ => rfl
  · have hsumA : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        ltfSliceSum 0 (q.1.1 / 2) q.1.2 q.2) (encProd encIn encBits) encIntBin :=
      computableInPolyTime_ltfSliceSum.comp
        (((const (0 : ℕ)).prod ((unary_div_const 2).comp hm_u)).prod (hL.prod hbs))
    have hvalA : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        2 * thrValA q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2 + 1) (encProd encIn encBits) encNat :=
      binary_add.comp ((binary_mul.comp ((const 2).prod (intBin_toNat.comp (intBin_add.comp
        (hsumA.prod (intBin_natCast.comp hM)))))).prod (const 1))
    exact ((bitsLow hb_u hvalA).prod (const true)).of_enc_eq fun _ => rfl

/-- Uniform prefix state-size bound for folding `thrSharpSATStep`. -/
theorem thrSharpSATStep_foldl_bound (l : List (List Bool × Bool)) :
    (l.foldl thrSharpSATStep (0, 0)).1 ≤ l.length ∧
    (l.foldl thrSharpSATStep (0, 0)).2 ≤ l.length * l.length := by
  have hgen : ∀ (xs : List (List Bool × Bool)) (s : ℕ × ℕ),
      (xs.foldl thrSharpSATStep s).1 ≤ s.1 + xs.length ∧
      (xs.foldl thrSharpSATStep s).2 ≤ s.2 + xs.length * (s.1 + xs.length) := by
    intro xs; induction xs with
    | nil => intro s; simp
    | cons r rs ih =>
      intro s; simp only [List.foldl_cons, List.length_cons, thrSharpSATStep]
      split_ifs
      · have ⟨h1, h2⟩ := ih (s.1, s.2 + s.1); exact ⟨by omega, by nlinarith⟩
      · have ⟨h1, h2⟩ := ih (s.1 + 1, s.2); exact ⟨by omega, by nlinarith⟩
  simpa using hgen l (0, 0)

/-- Lift a `ComputableInPolyTime` function directly into a `linearPolyBox` certificate when the
encoded input length is `O(W + 1)`. -/
theorem computableInO_of_polyTime_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {E N W : ι → ℕ} {f : ι → α}
    (hf : ComputableInPolyTime f encIn encOut)
    (hE : (fun x => (encIn x).length) ≼ W) :
    ∃ d, ComputableInOWithOutput f encIn encOut
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dp, hfp⟩ := hf.exists_computableInO_pow
  exact ⟨max dp 1, hfp.weaken
    (BigOLe.pow_linearPolyBox (hE.add (BigOLe.const 1 W)) (le_max_left _ _))
    (BigOLe.pow_linearPolyBox (hE.add (BigOLe.const 1 W)) (le_max_left _ _))⟩

/-- Lift `computableInO_allMasks` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_allMasks_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dk : ℕ} {kFn : ι → ℕ}
    (hk : ComputableInOWithOutput kFn encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dk)
      (fun x => linearPolyBox (E x) (N x) (W x) dk))
    (h2k : (fun x => 2 ^ kFn x) ≼ N) (hk_le : kFn ≼ W) :
    ∃ d, ComputableInOWithOutput (fun x => allMasks (kFn x)) encIn (encList encBits)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dm, hm⟩ := computableInO_allMasks
  let D := max (max dk dm) 1
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) dk +
      2 ^ kFn x * (kFn x + 1) ^ dm) ≼ fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (BigOLe.mul_pow_linearPolyBox h2k (hk_le.add (BigOLe.const 1 W)) (by omega))
  exact ⟨D, (hm.comp hk).weaken hstep hstep⟩

/-- Folding an index-matching lookup over `List.zipWith Prod.mk xs (List.range xs.length)`
recovers `xs[idx]` whenever `idx < xs.length`. -/
theorem foldl_pickIndexed_eq {α : Type*} (xs : List α) (dflt : α) {idx : ℕ}
    (hidx : idx < xs.length) :
    (List.zipWith Prod.mk xs (List.range xs.length)).foldl
      (fun acc si => if si.2 = idx then si.1 else acc) dflt = xs[idx] := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ xs.length) (init : α),
      ((List.zipWith Prod.mk xs (List.range xs.length)).take m).foldl
        (fun acc si => if si.2 = idx then si.1 else acc) init =
      if h : idx < m then xs[idx]'(h.trans_le hm) else init := by
    intro m hm init; induction m with
    | zero => simp
    | succ m ih =>
      have hlt_len : m < (List.zipWith Prod.mk xs (List.range xs.length)).length := by
        simp; omega
      rw [List.take_succ_eq_append_getElem hlt_len, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega)]
      simp only [List.getElem_zipWith, List.getElem_range]
      by_cases h1 : m = idx
      · subst h1; simp
      · by_cases h2 : idx < m <;> simp [h1, h2, show idx < m + 1 ↔ idx < m ∨ m = idx by omega]
  have := hgen xs.length le_rfl dflt
  rw [List.take_of_length_le (by simp)] at this
  simpa [hidx] using this

/-- Generic `linearPolyBox` indexed lookup: folds `(fun acc p => if p.2 = idx then p.1 else acc)`
over an indexed stream `List (α × ℕ)`. -/
theorem computableInO_pickIndexed_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} {d₁ d₂ : ℕ}
    {idx : ι → ℕ} {xs : ι → List (α × ℕ)} (dflt : α)
    (hidx : ComputableInOWithOutput idx encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁))
    (hxs : ComputableInOWithOutput xs encIn (encList (encProd encA encNat))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂))
    (hidx_sz : (fun x => (encNat (idx x)).length) ≼ W)
    (hxs_len : (fun x => (xs x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ p ∈ xs x, (encProd encA encNat p).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (xs x).foldl (fun acc p => if p.2 = idx x then p.1 else acc) dflt)
      encIn encA
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × α) × (α × ℕ) => (q.1.1, if q.2.2 = q.1.1 then q.2.1 else q.1.2))
      (encProd (encProd encNat encA) (encProd encA encNat)) (encProd encNat encA) := by
    let encQ := encProd (encProd encNat encA) (encProd encA encNat)
    have hb : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.1) encQ encNat := by polytime
    have hacc : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.2) encQ encA := by polytime
    have hI : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.1) encQ encA := by polytime
    have hi : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.2) encQ encNat := by polytime
    exact hb.prod ((ComputableInPolyTime.ite (hi.beq hb) hI hacc).of_enc_eq fun q =>
      congrArg encA (by simp [beq_iff_eq]))
  have hinv : ∀ (b : ℕ) (l : List (α × ℕ)) (acc : α),
      l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (b, acc) =
      (b, l.foldl (fun a p => if p.2 = b then p.1 else a) acc) := by
    intro b l; induction l with
    | nil => intro acc; rfl
    | cons x t ih => intro acc; simp only [List.foldl_cons, ih]
  have hmem : ∀ (b : ℕ) (l : List (α × ℕ)) (acc : α),
      let r := l.foldl (fun a p => if p.2 = b then p.1 else a) acc
      r = acc ∨ ∃ p ∈ l, r = p.1 := by
    intro b l; induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons x t ih =>
      intro acc; dsimp only; rw [List.foldl_cons]
      rcases ih (if x.2 = b then x.1 else acc) with h | ⟨p, hp, hr⟩
      · by_cases hx : x.2 = b <;> simp only [hx, ↓reduceIte] at h ⊢
        · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
        · exact Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hr⟩
  obtain ⟨cI, hcI⟩ := hidx_sz; obtain ⟨cM, hcM⟩ := hxs_mem
  let C := 2 * cI + cM + (encA dflt).length + 4
  have hbound : ∀ x (l : List (α × ℕ)), (∀ p ∈ l, p ∈ xs x) →
      (encProd encNat encA
        (l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (idx x, dflt))).length ≤
        C * (W x + 1) := fun x l hl => by
    rw [hinv, length_encProd]; have hi := hcI x
    rcases hmem (idx x) l dflt with h0 | ⟨p, hp, hr⟩
    · rw [h0]; dsimp only [C]; nlinarith
    · rw [hr]; have hm := hcM x p (hl p hp); rw [length_encProd] at hm; dsimp only [C]; nlinarith
  obtain ⟨_, hpick⟩ := computableInO_listFoldl_box
    (computableInO_prod_box hidx (computableInO_const_box (encIn := encIn) (encA := encA)
      (N := N) (W := W) 0 dflt))
    hxs hstep
    ⟨C, fun x => by
      have := hbound x [] (fun _ h => nomatch h); simpa only [List.foldl_nil] using this⟩
    hxs_len ⟨cM, hcM⟩
    ⟨C, fun x j _ => hbound x ((xs x).take j) fun _ h => List.mem_of_mem_take h⟩
  obtain ⟨d, hfin⟩ := computableInO_comp_polyTime_box hpick (ComputableInPolyTime.snd encNat encA)
    ⟨C, fun x => hbound x (xs x) fun _ h => h⟩
  exact ⟨d, hfin.of_enc_eq fun x => congrArg encA (by rw [hinv])⟩

/-- Uniform prefix encoded-state bound for folding `thrSharpSATStep` over sorted split records. -/
theorem thrSharpSAT_prefix_enc_le (m : ℕ) (L : IntLTFCode) (j : ℕ) :
    (encProd encNat encNat (((radixSortLSB (4 * ltfAbsSum m L + 2).size
      (thrSplitRecs m (ltfAbsSum m L) (4 * ltfAbsSum m L + 2).size L)).take j).foldl
        thrSharpSATStep (0, 0))).length ≤ 40 * (m + 1) := by
  have hlen_t : ((radixSortLSB (4 * ltfAbsSum m L + 2).size
      (thrSplitRecs m (ltfAbsSum m L) (4 * ltfAbsSum m L + 2).size L)).take j).length ≤
      2 * 2 ^ ((m + 1) / 2) := by
    refine (by simp only [List.length_take]; exact Nat.min_le_right _ _ :
      ((radixSortLSB _ _).take j).length ≤ (radixSortLSB _ _).length).trans ?_
    rw [(perm_radixSortLSB _ _).length_eq]
    simp only [thrSplitRecs, List.length_append, List.length_map, length_allMasks]
    have h1 : 2 ^ (m - m / 2) ≤ 2 ^ ((m + 1) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (m / 2) ≤ 2 ^ ((m + 1) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨h1, h2⟩ := thrSharpSATStep_foldl_bound ((radixSortLSB _ _).take j)
  have h1' : ((((radixSortLSB _ _).take j).foldl thrSharpSATStep (0, 0)).1).size ≤ m + 3 :=
    Nat.size_le.mpr (lt_of_le_of_lt (h1.trans hlen_t) (by
      have hp : 2 ^ ((m + 1) / 2) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by
        rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; ring
      have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
      omega))
  have h2' : ((((radixSortLSB _ _).take j).foldl thrSharpSATStep (0, 0)).2).size ≤ 2 * m + 6 :=
    Nat.size_le.mpr (lt_of_le_of_lt (h2.trans (Nat.mul_le_mul hlen_t hlen_t)) (by
      have hsq : (2 * 2 ^ ((m + 1) / 2)) * (2 * 2 ^ ((m + 1) / 2)) =
          4 * 2 ^ (2 * ((m + 1) / 2)) := by
        rw [show 2 * ((m + 1) / 2) = (m + 1) / 2 + (m + 1) / 2 by omega, pow_add]; ring
      have hp : 2 ^ (2 * ((m + 1) / 2)) ≤ 2 ^ (2 * m + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ (2 * m + 6) = 16 * 2 ^ (2 * m + 2) := by
        rw [show 2 * m + 6 = (2 * m + 2) + 4 by omega, pow_add]; ring
      have hpos : 0 < 2 ^ (2 * m + 2) := Nat.two_pow_pos _
      omega))
  rw [length_encProd, length_encNat_eq_size, length_encNat_eq_size]
  omega

/-- Polynomial-time computability of `thrSharpSATStep`. -/
@[fun_prop]
theorem computableInPolyTime_thrSharpSATStep :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × Bool) => thrSharpSATStep q.1 q.2)
      (encProd (encProd encNat encNat) (encProd encBits encBool)) (encProd encNat encNat) := by
  let encQ := encProd (encProd encNat encNat) (encProd encBits encBool)
  have hs1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × Bool) => q.1.1)
      encQ encNat := by polytime
  have hs2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × Bool) => q.1.2)
      encQ encNat := by polytime
  have hb : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × Bool) => q.2.2)
      encQ encBool := by polytime
  exact ComputableInPolyTime.ite hb (hs1.prod (binary_add.comp (hs2.prod hs1)))
    ((binary_add.comp (hs1.prod (const 1))).prod hs2)

/-- Native `MultiTapeTM` `linearPolyBox` certificate for building the split-half record list
`thrSplitRecs` in `O(2 ^ ((m + 1) / 2) · poly(m, W))` time and space. -/
theorem computableInO_thrSplitRecs_box :
    ∃ d, ComputableInOWithOutput
      (fun p : ℕ × IntLTFCode =>
        thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2)
      (encProd encUnary encIntLTFCode) (encList (encProd encBits encBool))
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d)
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d) := by
  let encIn := encProd encUnary encIntLTFCode
  let N : ℕ × IntLTFCode → ℕ := fun p => 2 ^ ((p.1 + 1) / 2)
  let W : ℕ × IntLTFCode → ℕ := fun p => (encIn p).length + 1
  have hm_le_W : ∀ p : ℕ × IntLTFCode, p.1 ≤ W p := fun p => by
    dsimp only [W, encIn]; simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
  have hEncW : (fun p : ℕ × IntLTFCode => (encIn p).length) ≼ W :=
    BigOLe.of_le fun _ => Nat.le_succ _
  obtain ⟨_, hm1_n⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    ((unary_to_binary.comp ((unary_div_const 2).comp (ComputableInPolyTime.fst _ _))).of_enc_eq
      (g := fun p : ℕ × IntLTFCode => p.1 / 2) fun _ => rfl) hEncW
  obtain ⟨_, hm2_n⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    ((unary_to_binary.comp (unary_sub.comp ((ComputableInPolyTime.fst _ _).prod
      ((unary_div_const 2).comp (ComputableInPolyTime.fst _ _))))).of_enc_eq
      (g := fun p : ℕ × IntLTFCode => p.1 - p.1 / 2) fun _ => rfl) hEncW
  obtain ⟨_, hm1⟩ := computableInO_allMasks_box hm1_n
    (BigOLe.of_le fun p => Nat.pow_le_pow_right (by decide) (by omega))
    (BigOLe.of_le fun p => by have := hm_le_W p; omega)
  obtain ⟨_, hm2⟩ := computableInO_allMasks_box hm2_n
    (BigOLe.of_le fun p => Nat.pow_le_pow_right (by decide) (by omega))
    (BigOLe.of_le fun p => by have := hm_le_W p; omega)
  have hid_box : ComputableInOWithOutput (fun p : ℕ × IntLTFCode => p) encIn encIn
      (fun p => linearPolyBox (encIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encIn p).length (N p) (W p) 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hmask_mem (f : ℕ → ℕ) (hf : ∀ m, f m ≤ m) :
      ∃ c, ∀ p : ℕ × IntLTFCode, ∀ bs ∈ allMasks (f p.1), (encBits bs).length ≤ c * (W p + 1) :=
    ⟨1, fun p bs hbs => by
      rw [allMasks_eq, List.mem_map] at hbs
      obtain ⟨_, _, rfl⟩ := hbs
      rw [encBits_apply, length_lowBits]
      have := hm_le_W p; have := hf p.1; omega⟩
  obtain ⟨_, hB_box⟩ := computableInO_streamMapWith_box hid_box hm2
    (computableInPolyTime_thrSplitRec false) hEncW
    (BigOLe.of_le fun p => by
      rw [length_allMasks]; exact Nat.pow_le_pow_right (by decide) (by omega))
    (hmask_mem (fun m => m - m / 2) fun _ => by omega)
  obtain ⟨_, hA_box⟩ := computableInO_streamMapWith_box hid_box hm1
    (computableInPolyTime_thrSplitRec true) hEncW
    (BigOLe.of_le fun p => by
      rw [length_allMasks]; exact Nat.pow_le_pow_right (by decide) (by omega))
    (hmask_mem (fun m => m / 2) fun _ => by omega)
  exact ⟨_, (computableInO_append_box hB_box hA_box).of_enc_eq
    (g := fun p : ℕ × IntLTFCode =>
      thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2)
    fun p => congrArg (encList (encProd encBits encBool)) (by simp [thrSplitRecs])⟩

/-- **Lemma 3.9 complexity**: native `MultiTapeTM` `linearPolyBox` certificate for `thrSharpSAT`
in `O(2 ^ ((m + 1) / 2) · poly(m, W))` time and space. -/
theorem computableInO_thrSharpSAT_box :
    ∃ d, ComputableInOWithOutput (fun p : ℕ × IntLTFCode => thrSharpSAT p.1 p.2)
      (encProd encUnary encIntLTFCode) encNat
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d)
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d) := by
  let encIn := encProd encUnary encIntLTFCode
  let N : ℕ × IntLTFCode → ℕ := fun p => 2 ^ ((p.1 + 1) / 2)
  let W : ℕ × IntLTFCode → ℕ := fun p => (encIn p).length + 1
  have hm_le_W : ∀ p : ℕ × IntLTFCode, p.1 ≤ W p := fun p => by
    dsimp only [W, encIn]; simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
  have hM_sz : ∀ p : ℕ × IntLTFCode, (4 * ltfAbsSum p.1 p.2 + 2).size ≤ 2 * W p + 4 := fun p => by
    have hlt := ltfAbsSum_lt_two_pow_enc p.1 [p.2] (List.mem_cons_self ..)
    dsimp only [encArityIntLTFList] at hlt
    have hlen_l : (encProd encUnary (encList encIntLTFCode) (p.1, [p.2])).length ≤ 2 * W p := by
      dsimp only [W, encIn]; enc_len
    have h1 : 2 ^ (encProd encUnary (encList encIntLTFCode) (p.1, [p.2])).length ≤ 2 ^ (2 * W p) :=
      Nat.pow_le_pow_right (by decide) hlen_l
    have h2 : 2 ^ (2 * W p + 4) = 16 * 2 ^ (2 * W p) := by rw [pow_add]; ring
    exact Nat.size_le.mpr (by omega)
  have hEncW : (fun p : ℕ × IntLTFCode => (encIn p).length) ≼ W :=
    BigOLe.of_le fun _ => Nat.le_succ _
  obtain ⟨_, hbVal_b⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    ((unary_to_binary.comp (binary_size.comp (binary_add.comp ((binary_mul.comp
      ((const 4).prod computableInPolyTime_ltfAbsSum)).prod (const 2))))).of_enc_eq
      (g := fun p : ℕ × IntLTFCode => (4 * ltfAbsSum p.1 p.2 + 2).size) fun _ => rfl) hEncW
  obtain ⟨_, hrecs_box⟩ := computableInO_thrSplitRecs_box
  have hrecs_len : (fun p : ℕ × IntLTFCode =>
      (thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2).length) ≼ N :=
    ⟨2, fun p => by
      simp only [thrSplitRecs, List.length_append, List.length_map, length_allMasks, N]
      have h1 : 2 ^ (p.1 - p.1 / 2) ≤ 2 ^ ((p.1 + 1) / 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (p.1 / 2) ≤ 2 ^ ((p.1 + 1) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega⟩
  have hrecs_mem : ∀ p : ℕ × IntLTFCode,
      ∀ r ∈ thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2,
      (encProd encBits encBool r).length ≤ 12 * (W p + 1) := fun p r hr => by
    simp only [thrSplitRecs, List.mem_append, List.mem_map] at hr
    have hb := hM_sz p
    rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · rw [length_encProd, encBits_apply, length_lowBits]
      have := encBool_length_le_two false; dsimp only; omega
    · rw [length_encProd, encBits_apply, length_lowBits]
      have := encBool_length_le_two true; dsimp only; omega
  obtain ⟨_, _, hsort⟩ := computableInO_radixSortLSB_box hbVal_b
    (hrecs_box.of_enc_eq fun _ => rfl) (BigOLe.refl _)
    ⟨6, fun p => by dsimp only; have := hM_sz p; omega⟩ hrecs_len ⟨12, hrecs_mem⟩
  obtain ⟨_, hfold_box⟩ := computableInO_listFoldl_box
    (computableInO_const_box (encIn := encIn) (encA := encProd encNat encNat)
      (N := N) (W := W) 0 (0, 0))
    hsort computableInPolyTime_thrSharpSATStep
    (BigOLe.const ((encProd encNat encNat (0, 0)).length) W)
    (by simpa only [(perm_radixSortLSB _ _).length_eq] using hrecs_len)
    ⟨12, fun p r hr => hrecs_mem p r ((perm_radixSortLSB _ _).mem_iff.mp hr)⟩
    ⟨40, fun p j _ => (thrSharpSAT_prefix_enc_le p.1 p.2 j).trans
      (Nat.mul_le_mul_left 40 (by have := hm_le_W p; omega))⟩
  exact computableInO_comp_polyTime_box hfold_box (ComputableInPolyTime.snd encNat encNat)
    ⟨40, fun p => by
      have h := thrSharpSAT_prefix_enc_le p.1 p.2
        (radixSortLSB (4 * ltfAbsSum p.1 p.2 + 2).size
          (thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2)).length
      rw [List.take_length] at h
      exact h.trans (Nat.mul_le_mul_left 40 (by have := hm_le_W p; omega))⟩

/-! ### 3. Lemma 4.1: Uniform `k`-subset random restriction bound -/

/-- Number of complement inputs `z ∈ {0, 1}^{n - |I|}` on which `L` is NOT forced to a constant. -/
@[expose] def nonForcedCount (n : ℕ) (I : List ℕ) (L : IntLTFCode) : ℕ :=
  thrCount (compIndices n I).length (maxLTFOnComp n I L) -
  thrCount (compIndices n I).length (minLTFOnComp n I L)

/-- Total non-forced column count summed across a list of LTF gates `gs`. -/
@[expose] def totalNonForcedCount (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) : ℕ :=
  (gs.map fun L => nonForcedCount n I L).sum

/-- `thrCount (minLTFOnComp) ≤ thrCount (maxLTFOnComp)`. -/
theorem thrCount_minLTFOnComp_le_max (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    thrCount (compIndices n I).length (minLTFOnComp n I L) ≤
      thrCount (compIndices n I).length (maxLTFOnComp n I L) :=
  Finset.card_le_card fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    eval_minLTFOnComp_imp_max n I L z (Finset.mem_filter.mp hz).2⟩

/-- `nonForcedCount n I L` equals the exact count of `z` with `max = true ∧ min = false`. -/
theorem nonForcedCount_eq_card (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    nonForcedCount n I L =
      #{z : Fin (compIndices n I).length → Bool |
        evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
        evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false} := by
  let A := Finset.univ.filter fun z : Fin (compIndices n I).length → Bool =>
    evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true
  let B := Finset.univ.filter fun z : Fin (compIndices n I).length → Bool =>
    evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = true
  have hsub : B ⊆ A := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    eval_minLTFOnComp_imp_max n I L z (Finset.mem_filter.mp hz).2⟩
  have hsdiff : A \ B = Finset.univ.filter fun z : Fin (compIndices n I).length → Bool =>
      evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
      evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false := by
    ext z; simp [A, B]
  rw [nonForcedCount, thrCount, thrCount, ← Finset.card_sdiff_of_subset hsub, hsdiff]

/-- Exact bridge to `WeightedThreshold.ForcedToConst`: the full-cube count of non-forcing inputs
equals `2 ^ I.length * nonForcedCount n I L`. -/
theorem card_not_forcedToConst_eq_two_pow_mul {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) :
    #{x : Fin n → Bool | ¬ ForcedToConst (evalIntLTFCode n L) (liveFinset n I) x} =
      2 ^ I.length * nonForcedCount n I L := by
  classical
  rw [nonForcedCount_eq_card]
  have h1 : #{x : Fin n → Bool | ¬ ForcedToConst (evalIntLTFCode n L) (liveFinset n I) x} =
      #{p : (Fin I.length → Bool) × (Fin (compIndices n I).length → Bool) |
        evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) p.2 = true ∧
        evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) p.2 = false} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (mergeAssignEquiv n I hnd hlt).symm fun x => by
      obtain ⟨⟨y, z⟩, rfl⟩ := (mergeAssignEquiv n I hnd hlt).surjective x
      rw [mergeAssignEquiv_apply, not_forcedToConst_iff hnd hlt, ← mergeAssignEquiv_apply,
        Equiv.symm_apply_apply])
  rw [h1]
  have hprod : (Finset.univ.filter fun p : (Fin I.length → Bool) ×
      (Fin (compIndices n I).length → Bool) =>
        evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) p.2 = true ∧
        evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) p.2 = false) =
      (Finset.univ : Finset (Fin I.length → Bool)) ×ˢ
      (Finset.univ.filter fun z : Fin (compIndices n I).length → Bool =>
        evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
        evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false) := by
    ext ⟨y, z⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Agreement of `evalIntLTFCode n L` with `WeightedThreshold.ltfEval`. -/
theorem evalIntLTFCode_eq_ltfEval (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    evalIntLTFCode n L x =
      ltfEval (fun i : Fin n => (L.weights.getD i.val 0 : ℝ)) (L.threshold : ℝ) x := by
  rw [ltfEval_intCast, intLtfEval, evalIntLTFCode, decide_eq_decide]
  have hsum : (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) =
      ∑ i : Fin n, L.weights.getD i.val 0 * (x i).toNat :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  rw [hsum]

/-- Cardinality of `k`-subsets of `Fin n` containing a fixed `i : Fin n` is `(k / n) * n.choose k`.
-/
theorem card_kSubsets_mem_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (i : Fin n) :
    (#{ω : {S : Finset (Fin n) // S.card = k} | i ∈ ω.val} : ℝ) =
      ((k : ℝ) / (n : ℝ)) * (Fintype.card {S : Finset (Fin n) // S.card = k} : ℝ) := by
  have hcard_all : Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun S : Finset (Fin n) => S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by ext S; simp
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard_all]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hemp :
        (Finset.univ.filter fun ω : {S : Finset (Fin n) // S.card = 0} => i ∈ ω.val) = ∅ := by
      ext ⟨S, hS⟩; simp [Finset.card_eq_zero.mp hS]
    simp [hemp]
  · have hbij : #{ω : {S : Finset (Fin n) // S.card = k} | i ∈ ω.val} =
        #(((Finset.univ : Finset (Fin n)).erase i).powersetCard (k - 1)) := by
      refine Finset.card_bij (fun (ω : {S : Finset (Fin n) // S.card = k}) _ => ω.val.erase i)
        (fun ω hω => ?_) (fun ω₁ h₁ ω₂ h₂ h => ?_) (fun T hT => ?_)
      · rw [Finset.mem_filter] at hω
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase i (Finset.subset_univ _),
          by rw [Finset.card_erase_of_mem hω.2, ω.property]⟩
      · rw [Finset.mem_filter] at h₁ h₂
        exact Subtype.ext (by rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, h])
      · rw [Finset.mem_powersetCard] at hT
        have hnot : i ∉ T := fun hi => (Finset.mem_erase.mp (hT.1 hi)).1 rfl
        refine ⟨⟨insert i T, by rw [Finset.card_insert_of_notMem hnot, hT.2]; omega⟩, ?_, ?_⟩
        · simp
        · exact Finset.erase_insert hnot
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    have hmul : n * (n - 1).choose (k - 1) = k * n.choose k := by
      cases n with
      | zero => omega
      | succ n' =>
        cases k with
        | zero => omega
        | succ k' =>
          simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n' k'
    have hmul_r : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast hmul
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]; linarith

/-- Every `I ∈ sublistsOfLen k (List.range n)` is duplicate-free, length `k`, with entries `< n`.
-/
theorem sublistsOfLen_range_props {n k : ℕ} {I : List ℕ} (hI : I ∈ sublistsOfLen k (List.range n)) :
    I.length = k ∧ I.Nodup ∧ ∀ i ∈ I, i < n := by
  obtain ⟨hlen, hmem⟩ := mem_sublistsOfLen_spec hI
  exact ⟨hlen, (nodup_sublistsOfLen_toFinset List.nodup_range).1 I hI,
    fun i hi => List.mem_range.mp (hmem i hi)⟩

/-- Single-LTF **Lemma 4.1**: summing `nonForcedCount n I L` over all `k`-subsets of `List.range n`
is at most `(n.choose k) · 2 ^ (n - k) · (4 k / √n)`. -/
theorem sum_nonForcedCount_sublistsOfLen_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (L : IntLTFCode) :
    ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum ≤
      (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  classical
  let Ω := {S : Finset (Fin n) // S.card = k}
  let a : Fin n → ℝ := fun i => (L.weights.getD i.val 0 : ℝ)
  have hkw := sum_card_not_forcedToConst_ltfEval_le a (L.threshold : ℝ)
    (Subtype.val : Ω → Finset (Fin n)) (p := (k : ℝ) / (n : ℝ))
    (fun i _ => (card_kSubsets_mem_eq hn hk i).le)
  have hcard_Ω : Fintype.card Ω = n.choose k := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun S : Finset (Fin n) => S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by ext S; simp
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsupp : Real.sqrt #(ltfSupport a) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by exact_mod_cast (Finset.card_le_univ (ltfSupport a)).trans_eq (by simp))
  have hnd_map : ((sublistsOfLen k (List.range n)).map List.toFinset).Nodup :=
    (nodup_sublistsOfLen_toFinset List.nodup_range).2
  have hnd_sub : (sublistsOfLen k (List.range n)).Nodup := hnd_map.of_map _
  let fΩ : {I : List ℕ // I ∈ (sublistsOfLen k (List.range n)).toFinset} → Ω := fun I =>
    ⟨liveFinset n I.val, by
      obtain ⟨hlen, hnd, hlt⟩ := sublistsOfLen_range_props (List.mem_toFinset.mp I.property)
      calc #(liveFinset n I.val)
          = I.val.toFinset.card := Finset.card_bij (fun i _ => i.val)
              (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext h)
              (fun j hj => ⟨⟨j, hlt j (List.mem_toFinset.mp hj)⟩, by simpa using hj, rfl⟩)
        _ = I.val.length := List.toFinset_card_of_nodup hnd
        _ = k := hlen⟩
  have hfΩ_inj : Function.Injective fΩ := by
    intro I₁ I₂ h
    have h1 := List.mem_toFinset.mp I₁.property; have h2 := List.mem_toFinset.mp I₂.property
    have hfin : I₁.val.toFinset = I₂.val.toFinset := by
      ext j; simp only [List.mem_toFinset]
      have hlt1 := (sublistsOfLen_range_props h1).2.2
      have hlt2 := (sublistsOfLen_range_props h2).2.2
      constructor <;> intro hj
      · have := congrArg (fun ω : Ω => (⟨j, hlt1 j hj⟩ : Fin n) ∈ ω.val) h
        simpa [fΩ, liveFinset, hj] using this
      · have := congrArg (fun ω : Ω => (⟨j, hlt2 j hj⟩ : Fin n) ∈ ω.val) h
        simpa [fΩ, liveFinset, hj] using this
    exact Subtype.ext ((List.nodup_map_iff_inj_on hnd_sub).mp hnd_map I₁.val h1 I₂.val h2 hfin)
  have hfΩ_bij : Function.Bijective fΩ := (Fintype.bijective_iff_injective_and_card fΩ).mpr
    ⟨hfΩ_inj, by rw [Fintype.card_coe, List.toFinset_card_of_nodup hnd_sub, length_sublistsOfLen,
      List.length_range, hcard_Ω]⟩
  have hsum_eq : (2 : ℝ) ^ k *
      ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum =
      ∑ ω : Ω, (#{w : Fin n → Bool |
        ¬ ForcedToConst (ltfEval a (L.threshold : ℝ)) ω.val w} : ℝ) := by
    rw [← List.sum_toFinset _ hnd_sub, Finset.mul_sum, ← Finset.sum_coe_sort,
      ← Equiv.sum_comp (Equiv.ofBijective fΩ hfΩ_bij)]
    refine Finset.sum_congr rfl fun I _ => ?_
    obtain ⟨hlen, hnd, hlt⟩ := sublistsOfLen_range_props (List.mem_toFinset.mp I.property)
    have hfeq : ltfEval a (L.threshold : ℝ) = evalIntLTFCode n L :=
      funext fun x => (evalIntLTFCode_eq_ltfEval n L x).symm
    change (2 : ℝ) ^ k * (nonForcedCount n I.val L : ℝ) =
      (#{w : Fin n → Bool |
        ¬ ForcedToConst (ltfEval a (L.threshold : ℝ)) (liveFinset n I.val) w} : ℝ)
    rw [hfeq, card_not_forcedToConst_eq_two_pow_mul hnd hlt, hlen]; push_cast; rfl
  have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hbound : (2 : ℝ) ^ k *
      ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum ≤
      (2 : ℝ) ^ k * ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k) *
        (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)) := by
    rw [hsum_eq]
    calc _ ≤ (Fintype.card Ω : ℝ) * (2 : ℝ) ^ Fintype.card (Fin n) *
            (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt #(ltfSupport a)) := hkw
      _ ≤ (n.choose k : ℝ) * (2 : ℝ) ^ n * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
            rw [hcard_Ω, Fintype.card_fin]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsupp (by positivity)) (by positivity)
      _ = _ := by rw [← hpow]; ring
  exact le_of_mul_le_mul_left hbound (by positivity)

/-- **Lemma 4.1 (averaged over `sublistsOfLen k (List.range n)`)**: summing `totalNonForcedCount`
over all `k`-subsets of `List.range n` is at most `(n.choose k) · 2^(n - k) · |gs| · 4k / √n`. -/
theorem sum_totalNonForcedCount_sublistsOfLen_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) :
    ((sublistsOfLen k (List.range n)).map fun I => (totalNonForcedCount n I gs : ℝ)).sum ≤
      (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) * (gs.length : ℝ) *
        (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  have hswap :
      ((sublistsOfLen k (List.range n)).map fun I => (totalNonForcedCount n I gs : ℝ)).sum =
      (gs.map fun L =>
        ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum).sum := by
    induction gs with
    | nil => simp [totalNonForcedCount]
    | cons L rest ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      clear ih
      induction sublistsOfLen k (List.range n) with
      | nil => simp
      | cons I Is ihI =>
        simp only [List.map_cons, List.sum_cons, totalNonForcedCount, Nat.cast_add] at ihI ⊢
        linarith
  rw [hswap]
  calc _ ≤ (gs.map fun _ => (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) *
          (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)).sum :=
        List.sum_le_sum fun L _ => sum_nonForcedCount_sublistsOfLen_le hn hk L
    _ = _ := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; ring

/-- **Lemma 4.1 (existence of good `k`-subset)**: there exists `I ∈ sublistsOfLen k (List.range n)`
with `totalNonForcedCount n I gs ≤ 2 ^ (n - k) · |gs| · (4 k / √n)`. -/
theorem exists_good_kSubset_totalNonForced_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) :
    ∃ I ∈ sublistsOfLen k (List.range n),
      (totalNonForcedCount n I gs : ℝ) ≤
        (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  by_contra hall
  push Not at hall
  have hlen : (sublistsOfLen k (List.range n)).length = n.choose k := by
    rw [length_sublistsOfLen, List.length_range]
  have hpos : 0 < n.choose k := Nat.choose_pos hk
  have hlt : (n.choose k : ℝ) *
      ((2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)) <
      ((sublistsOfLen k (List.range n)).map fun I => (totalNonForcedCount n I gs : ℝ)).sum := by
    have h1 : ∀ (l : List (List ℕ)) (c : ℝ), l ≠ [] →
        (∀ I ∈ l, c < (totalNonForcedCount n I gs : ℝ)) →
        (l.length : ℝ) * c < (l.map fun I => (totalNonForcedCount n I gs : ℝ)).sum := by
      intro l c hne hlt'
      induction l with
      | nil => exact (hne rfl).elim
      | cons I Is ih =>
        cases Is with
        | nil => simpa using hlt' I (List.mem_cons_self ..)
        | cons I2 Is2 =>
          have hhead := hlt' I (List.mem_cons_self ..)
          have htail := ih (by simp) fun J hJ => hlt' J (List.mem_cons_of_mem _ hJ)
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons,
            List.sum_cons] at htail ⊢
          linarith
    have hne : sublistsOfLen k (List.range n) ≠ [] := fun h => by
      rw [h, List.length_nil] at hlen; omega
    simpa only [hlen] using h1 _ _ hne hall
  have hle := sum_totalNonForcedCount_sublistsOfLen_le hn hk gs
  linarith

/-! ### 4. Theorem 4.4 (`classifyAllColumns`) & Theorem 4.5 (`findGoodPartition`) -/

/-- Evaluate an `IntLTFCode` on `m` inputs given as a `List Bool` `z`. -/
@[expose] def evalIntLTFCodeBits (m : ℕ) (L : IntLTFCode) (z : List Bool) : Bool :=
  decide (L.threshold ≤ ltfSliceSum 0 m L z)

/-- `evalIntLTFCodeBits` agrees with `evalIntLTFCode` on `fun i => z.getD i.val false`. -/
theorem evalIntLTFCodeBits_eq (m : ℕ) (L : IntLTFCode) (z : List Bool) :
    evalIntLTFCodeBits m L z = evalIntLTFCode m L (fun i : Fin m => z.getD i.val false) := by
  rw [evalIntLTFCodeBits, evalIntLTFCode, ltfSliceSum, sum_map_range_eq_finset,
    ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.zero_add]

/-- Classify a single LTF `L` at column `z`: `some true` (forced 1), `some false` (forced 0), or
`none` (live/unforced). -/
@[expose] def classifyGate (n : ℕ) (I : List ℕ) (L : IntLTFCode) (z : List Bool) : Option Bool :=
  let m := n - I.length
  if evalIntLTFCodeBits m (minLTFOnComp n I L) z then some true
  else if evalIntLTFCodeBits m (maxLTFOnComp n I L) z then none
  else some false

/-- Classify all bottom gates `gs` at column `z`. -/
@[expose] def classifyColumn (n : ℕ) (I : List ℕ) (gs : List IntLTFCode)
    (z : List Bool) : List (Option Bool) :=
  gs.map fun L => classifyGate n I L z

/-- **Theorem 4.4 algorithm (`classifyAllColumns`)**: list of partial assignments across all
`2 ^ (n - I.length)` columns in `BitString.equivFin (n - I.length)` order. -/
@[expose] def classifyAllColumns (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) :
    List (List (Option Bool)) :=
  (allMasks (n - I.length)).map fun z => classifyColumn n I gs z

@[simp, scoped grind =]
theorem length_classifyColumn (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (z : List Bool) :
    (classifyColumn n I gs z).length = gs.length := by
  simp [classifyColumn]

@[simp, scoped grind =]
theorem length_classifyAllColumns (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) :
    (classifyAllColumns n I gs).length = 2 ^ (n - I.length) := by
  simp [classifyAllColumns, length_allMasks]

/-- Every completion `y` on live coordinates `I` produces a bottom-gate evaluation vector agreeing
with `partialAssignmentOfList (classifyColumn n I gs z)`. -/
theorem agrees_partialAssignmentOfList_classifyColumn {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (gs : List IntLTFCode) (z : List Bool) (y : Fin I.length → Bool) :
    let m := (compIndices n I).length
    let zFn : Fin m → Bool := fun b => z.getD b.val false
    (partialAssignmentOfList (m := gs.length) (classifyColumn n I gs z)).Agrees
      (fun j : Fin gs.length => evalIntLTFCode n gs[j.val] (mergeAssign n I hnd hlt y zFn)) := by
  intro m zFn j b hjb
  have hm : n - I.length = m := (length_compIndices hnd hlt).1.symm
  have hget : partialAssignmentOfList (m := gs.length) (classifyColumn n I gs z) j =
      classifyGate n I gs[j.val] z := by
    simp [partialAssignmentOfList, classifyColumn, List.getD_eq_getElem?_getD, j.isLt]
  rw [hget] at hjb
  dsimp only [classifyGate] at hjb
  rw [hm, evalIntLTFCodeBits_eq, evalIntLTFCodeBits_eq] at hjb
  split_ifs at hjb with hmin hmax
  · cases hjb
    exact (eval_minLTFOnComp_iff_forall hnd hlt gs[j.val] zFn).mp hmin y
  · cases hjb
    have hnot := mt (eval_maxLTFOnComp_iff_exists hnd hlt gs[j.val] zFn).mpr hmax
    push Not at hnot
    exact Bool.eq_false_iff.mpr (hnot y)

/-- Number of free coordinates of `partialAssignmentOfList (classifyColumn n I gs z)` equals the
number of unforced gates at column `z`. -/
theorem card_free_partialAssignmentOfList_classifyColumn {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (gs : List IntLTFCode) (z : List Bool) :
    #(partialAssignmentOfList (m := gs.length) (classifyColumn n I gs z)).free =
      gs.countP fun L =>
        evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L)
          (fun b => z.getD b.val false) &&
        !evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L)
          (fun b => z.getD b.val false) := by
  have hm : n - I.length = (compIndices n I).length := (length_compIndices hnd hlt).1.symm
  rw [PartialAssignment.free, Finset.card_filter]
  have hlist : (gs.countP fun L =>
      evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L)
        (fun b => z.getD b.val false) &&
      !evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L)
        (fun b => z.getD b.val false)) =
      ∑ j : Fin gs.length,
        if (evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I gs[j.val])
            (fun b => z.getD b.val false) &&
          !evalIntLTFCode (compIndices n I).length (minLTFOnComp n I gs[j.val])
            (fun b => z.getD b.val false)) = true then 1 else 0 := by
    have hmap : ∀ (l : List IntLTFCode) (p : IntLTFCode → Bool),
        l.countP p = ∑ j : Fin l.length, if p l[j.val] = true then 1 else 0 := by
      intro l p; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.countP_cons, ih]
        change _ = ∑ j : Fin (t.length + 1), if p (a :: t)[j.val] = true then 1 else 0
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        by_cases h : p a = true <;> simp only [h, ↓reduceIte] <;> exact Nat.add_comm _ _
    exact hmap gs _
  rw [hlist]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hget : partialAssignmentOfList (m := gs.length) (classifyColumn n I gs z) j =
      classifyGate n I gs[j.val] z := by
    simp [partialAssignmentOfList, classifyColumn, List.getD_eq_getElem?_getD, j.isLt]
  rw [hget]
  simp only [classifyGate, hm, evalIntLTFCodeBits_eq]
  cases evalIntLTFCode (compIndices n I).length (minLTFOnComp n I gs[j.val])
      (fun b => z.getD b.val false) <;>
    cases evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I gs[j.val])
      (fun b => z.getD b.val false) <;>
    simp

/-- Summing `#(free)` across `classifyAllColumns n I gs` equals `totalNonForcedCount n I gs`. -/
theorem sum_card_free_classifyAllColumns_eq {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (gs : List IntLTFCode) :
    ((classifyAllColumns n I gs).map fun ρ =>
        #(partialAssignmentOfList (m := gs.length) ρ).free).sum =
      totalNonForcedCount n I gs := by
  have hm : n - I.length = (compIndices n I).length := (length_compIndices hnd hlt).1.symm
  rw [classifyAllColumns, List.map_map]
  have hcongr : ((allMasks (n - I.length)).map fun z =>
      #(partialAssignmentOfList (m := gs.length) (classifyColumn n I gs z)).free).sum =
      (gs.map fun L =>
        (allMasks (compIndices n I).length).countP fun z =>
          evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L)
            (fun b => z.getD b.val false) &&
          !evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L)
            (fun b => z.getD b.val false)).sum := by
    rw [hm]
    have h1 : ∀ z ∈ allMasks (compIndices n I).length,
        #(partialAssignmentOfList (m := gs.length) (classifyColumn n I gs z)).free =
          gs.countP fun L =>
            evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L)
              (fun b => z.getD b.val false) &&
            !evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L)
              (fun b => z.getD b.val false) :=
      fun z _ => card_free_partialAssignmentOfList_classifyColumn hnd hlt gs z
    rw [List.map_congr_left h1]
    have hswap : ∀ (zs : List (List Bool)) (ls : List IntLTFCode)
        (p : List Bool → IntLTFCode → Bool),
        (zs.map fun z => ls.countP (p z)).sum = (ls.map fun L => zs.countP fun z => p z L).sum := by
      intro zs ls p; induction ls with
      | nil => simp
      | cons a t ihl =>
        simp only [List.map_cons, List.sum_cons, ← ihl]
        clear ihl; induction zs with
        | nil => simp
        | cons z zs' ihz =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.countP_cons, List.countP_cons]
          omega
    exact hswap _ gs _
  simp only [Function.comp_def]
  rw [hcongr, totalNonForcedCount]
  congr 1; refine List.map_congr_left fun L _ => ?_
  rw [nonForcedCount_eq_card, allMasks_eq, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun idx hidx => (BitString.equivFin (compIndices n I).length).symm
      ⟨idx, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hidx)).1⟩)
    (fun idx hidx => by
      have h := (List.mem_filter.mp (List.mem_toFinset.mp hidx)).2
      simp only [Function.comp_def, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hfn : (fun b : Fin (compIndices n I).length =>
          (lowBits (compIndices n I).length idx).getD b.val false) =
          (BitString.equivFin (compIndices n I).length).symm
            ⟨idx, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hidx)).1⟩ := by
        funext b
        let k : Fin (2 ^ (compIndices n I).length) :=
          ⟨idx, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hidx)).1⟩
        change (lowBits (compIndices n I).length k.val).getD b.val false =
          (BitString.equivFin (compIndices n I).length).symm k b
        simp [lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, b.isLt]
      rw [hfn] at h; simpa using h)
    (fun i₁ h₁ i₂ h₂ heq => by
      have hinj := (BitString.equivFin (compIndices n I).length).symm.injective heq
      simpa using congrArg Fin.val hinj)
    (fun z hz => by
      let idx := (BitString.equivFin (compIndices n I).length) z
      refine ⟨idx.val, ?_, by simp [idx]⟩
      have hfn : (fun b : Fin (compIndices n I).length =>
          (lowBits (compIndices n I).length idx.val).getD b.val false) = z := by
        funext b
        simp [lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, b.isLt, idx]
      rw [Finset.mem_filter] at hz
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_def,
        Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨idx.isLt, by rw [hfn]; exact hz.2⟩)

/-- Markov bad-column bound for `classifyAllColumns`: the number of columns with strictly more than
`T` free gates times `(T + 1)` is at most `totalNonForcedCount n I gs`. -/
theorem countP_badColumns_le {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (gs : List IntLTFCode) (T : ℕ) :
    ((classifyAllColumns n I gs).countP fun ρ =>
        decide (T < #(partialAssignmentOfList (m := gs.length) ρ).free)) * (T + 1) ≤
      totalNonForcedCount n I gs := by
  rw [← sum_card_free_classifyAllColumns_eq hnd hlt gs]
  have hmarkov : ∀ (l : List (List (Option Bool))) (f : List (Option Bool) → ℕ),
      (l.countP fun ρ => decide (T < f ρ)) * (T + 1) ≤ (l.map f).sum := by
    intro l f; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
      split_ifs with h <;> nlinarith
  exact hmarkov _ _

/-- Polynomial-time computability of `classifyColumn`. -/
@[fun_prop]
theorem computableInPolyTime_classifyColumn :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × List IntLTFCode) × List Bool =>
        classifyColumn p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd encCoordSubset (encList encIntLTFCode)) encBits)
      (encList (encSilentOption encBool)) := by
  let P := ((ℕ × List ℕ) × List IntLTFCode) × List Bool
  let encP := encProd (encProd (encProd encUnary (encList encNat)) (encList encIntLTFCode)) encBits
  have hn_u : ComputableInPolyTime (fun q : P × IntLTFCode => q.1.1.1.1)
      (encProd encP encIntLTFCode) encUnary := by polytime
  have hI_l : ComputableInPolyTime (fun q : P × IntLTFCode => q.1.1.1.2)
      (encProd encP encIntLTFCode) (encList encNat) := by polytime
  have hm_u : ComputableInPolyTime (fun q : P × IntLTFCode => q.1.1.1.1 - q.1.1.1.2.length)
      (encProd encP encIntLTFCode) encUnary :=
    unary_sub.comp (hn_u.prod ((ComputableInPolyTime.length_list encNat).comp hI_l))
  have hmin : ComputableInPolyTime
      (fun q : P × IntLTFCode => minLTFOnComp q.1.1.1.1 q.1.1.1.2 q.2)
      (encProd encP encIntLTFCode) encIntLTFCode :=
    computableInPolyTime_minLTFOnComp.comp
      ((hn_u.prod hI_l).prod (ComputableInPolyTime.snd encP encIntLTFCode))
  have hmax : ComputableInPolyTime
      (fun q : P × IntLTFCode => maxLTFOnComp q.1.1.1.1 q.1.1.1.2 q.2)
      (encProd encP encIntLTFCode) encIntLTFCode :=
    computableInPolyTime_maxLTFOnComp.comp
      ((hn_u.prod hI_l).prod (ComputableInPolyTime.snd encP encIntLTFCode))
  have hev (g : P × IntLTFCode → IntLTFCode)
      (hg : ComputableInPolyTime g (encProd encP encIntLTFCode) encIntLTFCode) :
      ComputableInPolyTime
        (fun q : P × IntLTFCode => evalIntLTFCodeBits (q.1.1.1.1 - q.1.1.1.2.length) (g q) q.1.2)
        (encProd encP encIntLTFCode) encBool :=
    intBin_le.comp (((by polytime : ComputableInPolyTime (fun L : IntLTFCode => L.threshold)
      encIntLTFCode encIntBin).comp hg).prod
      (computableInPolyTime_ltfSliceSum.comp (((const (0 : ℕ)).prod hm_u).prod
        (hg.prod (by polytime : ComputableInPolyTime (fun q : P × IntLTFCode => q.1.2)
          (encProd encP encIntLTFCode) encBits)))))
  have hgate : ComputableInPolyTime
      (fun q : P × IntLTFCode => classifyGate q.1.1.1.1 q.1.1.1.2 q.2 q.1.2)
      (encProd encP encIntLTFCode) (encSilentOption encBool) :=
    ((of_finite (encIn := encProd encBool encBool) (encOut := encSilentOption encBool)
      fun b : Bool × Bool => if b.1 then some true else if b.2 then none else some false).comp
      ((hev _ hmin).prod (hev _ hmax))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWithInput (encIn := encP)
    (by polytime : ComputableInPolyTime (fun p : P => p.1.2) encP (encList encIntLTFCode)) hgate

/-- **Theorem 4.4 complexity**: native `MultiTapeTM` `linearPolyBox` certificate for
`classifyAllColumns` in `O(2 ^ (n - I.length) · poly(encLen))` time and space. -/
theorem computableInO_classifyAllColumns_box :
    ∃ d, ComputableInOWithOutput
      (fun p : (ℕ × List ℕ) × List IntLTFCode => classifyAllColumns p.1.1 p.1.2 p.2)
      (encProd encCoordSubset (encList encIntLTFCode))
      (encList (encList (encSilentOption encBool)))
      (fun p => linearPolyBox
        (encProd encCoordSubset (encList encIntLTFCode) p).length
        (2 ^ (p.1.1 - p.1.2.length))
        ((encProd encCoordSubset (encList encIntLTFCode) p).length + 1) d)
      (fun p => linearPolyBox
        (encProd encCoordSubset (encList encIntLTFCode) p).length
        (2 ^ (p.1.1 - p.1.2.length))
        ((encProd encCoordSubset (encList encIntLTFCode) p).length + 1)
        d) := by
  let P := (ℕ × List ℕ) × List IntLTFCode
  let encIn := encProd (encProd encUnary (encList encNat)) (encList encIntLTFCode)
  let N : P → ℕ := fun p => 2 ^ (p.1.1 - p.1.2.length)
  let W : P → ℕ := fun p => (encIn p).length + 1
  have hn_le_W : ∀ p : P, p.1.1 ≤ W p := fun p => by
    dsimp only [W, encIn]; simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
  have hEncW : (fun p : P => (encIn p).length) ≼ W := BigOLe.of_le fun _ => Nat.le_succ _
  have hm_pt : ComputableInPolyTime (fun p : P => p.1.1 - p.1.2.length) encIn encNat :=
    (unary_to_binary.comp (unary_sub.comp ((by polytime : ComputableInPolyTime
      (fun p : P => p.1.1) encIn encUnary).prod
      ((ComputableInPolyTime.length_list encNat).comp
        (by polytime : ComputableInPolyTime
          (fun p : P => p.1.2) encIn (encList encNat)))))).of_enc_eq fun _ => rfl
  obtain ⟨_, hmp⟩ := computableInO_of_polyTime_box
    (E := fun p => (encIn p).length) (N := N) hm_pt hEncW
  obtain ⟨_, hmasks⟩ := computableInO_allMasks_box hmp (BigOLe.refl N)
    (BigOLe.of_le fun p => by have := hn_le_W p; omega)
  have hid_box : ComputableInOWithOutput (fun p : P => p) encIn encIn
      (fun p => linearPolyBox (encIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encIn p).length (N p) (W p) 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  exact computableInO_streamMapWith_box hid_box hmasks
    computableInPolyTime_classifyColumn hEncW
    (BigOLe.of_le fun p => by rw [length_allMasks])
    ⟨1, fun p bs hbs => by
      rw [allMasks_eq, List.mem_map] at hbs; obtain ⟨_, _, rfl⟩ := hbs
      rw [encBits_apply, length_lowBits]; have := hn_le_W p; omega⟩


end Cslib.Circuits.Boolean.ChenTalWang
