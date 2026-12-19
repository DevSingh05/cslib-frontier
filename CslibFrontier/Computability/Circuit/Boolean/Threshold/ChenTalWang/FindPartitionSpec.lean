/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.RandomRestrictionAlg
import Mathlib.Tactic.Ring

/-!
# Specification of the deterministic good-partition finder (Chen–Tal–Wang, Theorem 4.5)

This module defines `findGoodPartition n k gs` and proves its exactness and Markov bad-column
bound for [Chen, Tal, Wang, Section 4, Theorem 4.5][ChenTalWang2026]. The companion module
`ChenTalWang.FindPartition` proves the native `Turing.MultiTapeTM` `linearPolyBox` time and
space certificate `computableInO_findGoodPartition_box`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.FindPartState`, `.encFindPartState`
* `Cslib.Circuits.Boolean.ChenTalWang.findPartKey`, `.findPartFoldStep`, `.findPartAllRecs`
* `Cslib.Circuits.Boolean.ChenTalWang.findGoodPartition`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.findGoodPartition_mem_sublistsOfLen`
* `Cslib.Circuits.Boolean.ChenTalWang.totalNonForcedCount_findGoodPartition_le_min`
* `Cslib.Circuits.Boolean.ChenTalWang.totalNonForcedCount_findGoodPartition_le`
* `Cslib.Circuits.Boolean.ChenTalWang.countP_badColumns_findGoodPartition_le`

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 4, Theorem 4.5][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. State, sort keys, and batched record generators -/

/-- Streaming fold state for batched split-half partition selection (`findGoodPartition`). -/
structure FindPartState where
  /-- Number of `B`-records seen in the current `(iIdx, gIdx, isMin)` block. -/
  seenB : ℕ
  /-- Accumulated `THR-#SAT` count in the current `(iIdx, gIdx, isMin)` block. -/
  curCnt : ℕ
  /-- Accumulated `totalNonForcedCount` for the current subset `iIdx`. -/
  curIScore : ℕ
  /-- Index of the best subset seen so far. -/
  bestI : ℕ
  /-- Score of the best subset seen so far. -/
  bestScore : ℕ
  /-- Whether at least one subset has been completed. -/
  hasBest : Bool
  deriving DecidableEq

/-- Binary encoding of `FindPartState`. -/
enc_structure encFindPartState : FindPartState where
  seenB : encNat, curCnt : encNat, curIScore : encNat, bestI : encNat,
  bestScore : encNat, hasBest : encBool

/-- Bit-vector sort key ordering lexicographically by `(iIdx, gIdx, isMin, valKey)`. -/
@[expose] def findPartKey (bVal bG bI valKey : ℕ) (isMin : Bool) (gIdx iIdx : ℕ) : List Bool :=
  lowBits bVal valKey ++ [isMin] ++ lowBits bG gIdx ++ lowBits bI iIdx

/-- Exact `evalBits` value of `findPartKey`. -/
theorem evalBits_findPartKey {bVal bG bI valKey gIdx iIdx : ℕ} (isMin : Bool)
    (hv : valKey < 2 ^ bVal) (hg : gIdx < 2 ^ bG) (hi : iIdx < 2 ^ bI) :
    evalBits (bVal + 1 + bG + bI) (findPartKey bVal bG bI valKey isMin gIdx iIdx) =
      valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx)) := by
  unfold findPartKey
  rw [List.append_assoc, List.append_assoc,
    show bVal + 1 + bG + bI = bVal + (1 + (bG + bI)) by omega,
    evalBits_append _ (length_lowBits bVal valKey), evalBits_lowBits bVal valKey hv,
    List.singleton_append, show 1 + (bG + bI) = (bG + bI) + 1 by omega, evalBits_cons,
    evalBits_append _ (length_lowBits bG gIdx), evalBits_lowBits bG gIdx hg,
    evalBits_lowBits bI iIdx hi]
  ring

/-- Equality test on `evalBits` of `findPartKey` decomposes coordinatewise. -/
theorem findPartKey_beq_iff {bVal bG bI v1 v2 g1 g2 i1 i2 : ℕ} {b1 b2 : Bool}
    (hv1 : v1 < 2 ^ bVal) (hv2 : v2 < 2 ^ bVal) (hg1 : g1 < 2 ^ bG) (hg2 : g2 < 2 ^ bG)
    (hi1 : i1 < 2 ^ bI) (hi2 : i2 < 2 ^ bI) :
    (evalBits (bVal + 1 + bG + bI) (findPartKey bVal bG bI v1 b1 g1 i1) ==
      v2 + 2 ^ bVal * (b2.toNat + 2 * (g2 + 2 ^ bG * i2))) =
    (decide (v1 = v2) && decide (b1 = b2) && decide (g1 = g2) && decide (i1 = i2)) := by
  rw [evalBits_findPartKey b1 hv1 hg1 hi1, Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hV : v1 = v2 := by
      have hm := congrArg (· % 2 ^ bVal) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hm
      exact hm
    have hq1 : b1.toNat + 2 * (g1 + 2 ^ bG * i1) = b2.toNat + 2 * (g2 + 2 ^ bG * i2) :=
      Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos bVal) (by omega)
    have hB : b1 = b2 := by cases b1 <;> cases b2 <;> simp at hq1 ⊢ <;> omega
    have hq2 : g1 + 2 ^ bG * i1 = g2 + 2 ^ bG * i2 := by subst hB; omega
    have hG : g1 = g2 := by
      have hm := congrArg (· % 2 ^ bG) hq2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg1, Nat.mod_eq_of_lt hg2] at hm
      exact hm
    exact ⟨⟨⟨hV, hB⟩, hG⟩, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos bG) (by omega)⟩
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

/-- Streaming fold step for `findGoodPartition` (`tag`: 0 = B-rec, 1 = A-rec, 2 = end MAX,
3 = end MIN, 4 = end subset). -/
@[expose] def findPartFoldStep (s : FindPartState) : List Bool × (ℕ × ℕ) → FindPartState
  | (_, (tag, idx)) =>
    if tag = 0 then { s with seenB := s.seenB + 1 }
    else if tag = 1 then { s with curCnt := s.curCnt + s.seenB }
    else if tag = 2 then { s with seenB := 0, curCnt := 0, curIScore := s.curIScore + s.curCnt }
    else if tag = 3 then { s with seenB := 0, curCnt := 0, curIScore := s.curIScore - s.curCnt }
    else if tag = 4 then
      if !s.hasBest || s.curIScore < s.bestScore then
        { s with curIScore := 0, bestI := idx, bestScore := s.curIScore, hasBest := true }
      else { s with curIScore := 0 }
    else s

/-- Indexed `(subset, gate)` pairs for `findGoodPartition`. -/
@[expose] def findPartSubGate (subs : List (List ℕ)) (gs : List IntLTFCode) :
    List ((List ℕ × ℕ) × (IntLTFCode × ℕ)) :=
  (List.zipWith Prod.mk subs (List.range subs.length)).flatMap fun si =>
    (List.zipWith Prod.mk gs (List.range gs.length)).map fun gi => (si, gi)

/-- Batched `B`-records (`tag = 0`) across all `(I, g)` and upper-half masks `v`. -/
@[expose] def findPartRecsB (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let m := n - k
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  ((findPartSubGate subs gs).flatMap fun sg => (allMasks (m - m / 2)).map fun v => (sg, v)).flatMap
    fun (((I, iIdx), (g, gIdx)), v) =>
      [ (findPartKey bVal bG bI (2 * thrValB m M (maxLTFOnComp n I g) v) false gIdx iIdx,
          (0, iIdx)),
        (findPartKey bVal bG bI (2 * thrValB m M (minLTFOnComp n I g) v) true gIdx iIdx,
          (0, iIdx)) ]

/-- Batched `A`-records (`tag = 1`) across all `(I, g)` and lower-half masks `u`. -/
@[expose] def findPartRecsA (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let m := n - k
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  ((findPartSubGate subs gs).flatMap fun sg => (allMasks (m / 2)).map fun u => (sg, u)).flatMap
    fun (((I, iIdx), (g, gIdx)), u) =>
      [ (findPartKey bVal bG bI (2 * thrValA m M (maxLTFOnComp n I g) u + 1) false gIdx iIdx,
          (1, iIdx)),
        (findPartKey bVal bG bI (2 * thrValA m M (minLTFOnComp n I g) u + 1) true gIdx iIdx,
          (1, iIdx)) ]

/-- End-of-gate MAX/MIN sentinels (`tag = 2`, `tag = 3`) at `valKey = 4 * M + 2`. -/
@[expose] def findPartGateSent (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  (findPartSubGate subs gs).flatMap fun ((_, iIdx), (_, gIdx)) =>
    [ (findPartKey bVal bG bI (4 * M + 2) false gIdx iIdx, (2, iIdx)),
      (findPartKey bVal bG bI (4 * M + 2) true gIdx iIdx, (3, iIdx)) ]

/-- End-of-subset sentinels (`tag = 4`) at `(gIdx = gs.length, isMin = false, valKey = 0)`. -/
@[expose] def findPartSubSent (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  (List.zipWith Prod.mk subs (List.range subs.length)).map fun si =>
    (findPartKey bVal bG bI 0 false gs.length si.2, (4, si.2))

/-- All sentinel-tagged records emitted by `findGoodPartition n k gs`. -/
@[expose] def findPartAllRecs (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  findPartRecsB n k gs ++ findPartRecsA n k gs ++ findPartGateSent n k gs ++ findPartSubSent n k gs

/-- **Theorem 4.5 algorithm (`findGoodPartition`)**: deterministically finds the `k`-subset of
`List.range n` minimizing `totalNonForcedCount n I gs` via one batched LSB radix sort and one
streaming fold. -/
@[expose] def findGoodPartition (n k : ℕ) (gs : List IntLTFCode) : List ℕ :=
  let subs := sublistsOfLen k (List.range n)
  let M := andEthrBase n gs
  let bTot := (4 * M + 3).size + 1 + (gs.length + 1).size + (subs.length + 1).size
  let sorted := radixSortLSB bTot (findPartAllRecs n k gs)
  let st := sorted.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
  let subsIdx := List.zipWith Prod.mk subs (List.range subs.length)
  subsIdx.foldl (fun acc si => if si.2 = st.bestI then si.1 else acc) []

/-! ### 2. Exactness of the batched radix sort and streaming fold -/

/-- Filtering `List.zipWith Prod.mk xs (List.range xs.length)` by index `idx` returns
`[(xs[idx], idx)]` when `idx < xs.length` and `[]` otherwise. -/
theorem filter_zipWith_range {α : Type*} (xs : List α) (idx : ℕ) :
    (List.zipWith Prod.mk xs (List.range xs.length)).filter (fun p => decide (p.2 = idx)) =
      if h : idx < xs.length then [(xs[idx], idx)] else [] := by
  have hfin : List.zipWith Prod.mk xs (List.range xs.length) =
      (List.finRange xs.length).map fun j => (xs[j.val], j.val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hfin, List.filter_map]
  have hf : ((List.finRange xs.length).filter fun j : Fin xs.length => decide (j.val = idx)) =
      if h : idx < xs.length then [⟨idx, h⟩] else [] := by
    by_cases h : idx < xs.length
    · rw [dite_eq_left h]
      have hnd :=
        (List.nodup_finRange xs.length).filter (fun j : Fin xs.length => decide (j.val = idx))
      have hmem : ∀ x : Fin xs.length, x ∈ ((List.finRange xs.length).filter
          fun j : Fin xs.length => decide (j.val = idx)) ↔ x = ⟨idx, h⟩ := fun x => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Fin.ext_iff]
      have hlen : ((List.finRange xs.length).filter
          fun j : Fin xs.length => decide (j.val = idx)).length = 1 := by
        rw [← List.toFinset_card_of_nodup hnd]
        have : ((List.finRange xs.length).filter
            fun j : Fin xs.length => decide (j.val = idx)).toFinset = {⟨idx, h⟩} := by
          ext x; simp only [List.mem_toFinset, Finset.mem_singleton]; exact hmem x
        rw [this, Finset.card_singleton]
      rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
      rw [ha]; congr 1; exact (hmem a).mp (by simp [ha])
    · rw [dite_eq_right h, List.filter_eq_nil_iff]
      intro j _; simp [show j.val ≠ idx by omega]
  change (((List.finRange xs.length).filter fun j : Fin xs.length => decide (j.val = idx)).map
    fun j => (xs[j.val], j.val)) = _
  rw [hf]; split_ifs <;> simp

/-- Decompose `List.range (2 ^ (bVal + 1 + bG + bI))` into nested `(iIdx, gIdx, isMin, valKey)`. -/
theorem range_pow_split4 {α : Type*} (bVal bG bI : ℕ) (f : ℕ → List α) :
    (List.range (2 ^ (bVal + 1 + bG + bI))).flatMap f =
      (List.range (2 ^ bI)).flatMap fun iIdx =>
      (List.range (2 ^ bG)).flatMap fun gIdx =>
      [false, true].flatMap fun isMin =>
      (List.range (2 ^ bVal)).flatMap fun valKey =>
        f (valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) := by
  have hmul : ∀ (A B : ℕ) (h : ℕ → List α),
      (List.range (A * B)).flatMap h =
        (List.range B).flatMap fun q => (List.range A).flatMap fun r => h (r + A * q) := by
    intro A B h; induction B with
    | zero => simp
    | succ B ih =>
      rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, List.range_succ,
        List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
      congr 1; refine List.flatMap_congr fun r _ => by rw [Nat.add_comm]
  have hpow : 2 ^ (bVal + 1 + bG + bI) = 2 ^ bVal * (2 * (2 ^ bG * 2 ^ bI)) := by
    rw [pow_add, pow_add, pow_add, pow_one]; ring
  rw [hpow, hmul (2 ^ bVal) _ f]
  rw [hmul 2 (2 ^ bG * 2 ^ bI) fun x =>
    (List.range (2 ^ bVal)).flatMap fun r => f (r + 2 ^ bVal * x)]
  rw [hmul (2 ^ bG) (2 ^ bI) fun y => (List.range 2).flatMap fun b =>
    (List.range (2 ^ bVal)).flatMap fun r => f (r + 2 ^ bVal * (b + 2 * y))]
  refine List.flatMap_congr fun iIdx _ => List.flatMap_congr fun gIdx _ => ?_
  rw [show List.range 2 = [0, 1] by decide]
  rfl

private theorem sum_flatMap_eq {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private theorem sum_map_eq_filter {α : Type*} (l : List α) (f : α → ℕ) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = false → f x = 0) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hpa : p a
    · simp [hp a (List.mem_cons_self ..) hpa, ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]
    · simp [ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]

/-- Every entry `(a, i)` of `List.zipWith Prod.mk xs (List.range xs.length)` satisfies `a ∈ xs`
and `i < xs.length`. -/
theorem zipWith_range_mem_lt {α : Type*} {xs : List α} {p : α × ℕ}
    (hp : p ∈ List.zipWith Prod.mk xs (List.range xs.length)) :
    p.1 ∈ xs ∧ p.2 < xs.length := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zipWith, List.length_range, min_self] at hj
  simp only [List.getElem_zipWith, List.getElem_range]
  exact ⟨List.getElem_mem hj, hj⟩

/-- Exact filter count for one `(false, true)` MAX/MIN `findPartKey` record pair. -/
theorem filter_findPartKey_pair_length {bVal bG bI vMax vMin valKey g' gIdx i' iIdx : ℕ}
    {isMin : Bool} {p1 p2 : ℕ × ℕ}
    (hvMax : vMax < 2 ^ bVal) (hvMin : vMin < 2 ^ bVal) (hv : valKey < 2 ^ bVal)
    (hg' : g' < 2 ^ bG) (hg : gIdx < 2 ^ bG) (hi' : i' < 2 ^ bI) (hi : iIdx < 2 ^ bI) :
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    ([ (findPartKey bVal bG bI vMax false g' i', p1),
       (findPartKey bVal bG bI vMin true g' i', p2) ].filter
        fun r => evalBits (bVal + 1 + bG + bI) r.1 == key).length =
      if i' = iIdx ∧ g' = gIdx ∧ (if isMin then vMin else vMax) = valKey then 1 else 0 := by
  intro key
  simp only [List.filter_cons, List.filter_nil, key]
  rw [findPartKey_beq_iff hvMax hv hg' hg hi' hi, findPartKey_beq_iff hvMin hv hg' hg hi' hi]
  cases isMin <;> simp only [Bool.false_eq_true, Bool.true_eq_false, decide_false, decide_true,
    Bool.and_false, Bool.and_true, ↓reduceIte]
  · by_cases hc : i' = iIdx ∧ g' = gIdx ∧ vMax = valKey
    · obtain ⟨rfl, rfl, rfl⟩ := hc; simp
    · have hne : (decide (vMax = valKey) && decide (g' = gIdx) && decide (i' = iIdx)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hc ⟨h.2, h.1.2, h.1.1⟩
      simp only [hc, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  · by_cases hc : i' = iIdx ∧ g' = gIdx ∧ vMin = valKey
    · obtain ⟨rfl, rfl, rfl⟩ := hc; simp
    · have hne : (decide (vMin = valKey) && decide (g' = gIdx) && decide (i' = iIdx)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hc ⟨h.2, h.1.2, h.1.1⟩
      simp only [hc, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]

/-- Collapsing an indicator sum over `(I, i') ∈ subs`, `(L, g') ∈ gs`, and `v ∈ masks` to
`masks.countP` at `(subs[iIdx], gs[gIdx])` when `valKey` matches parity `rem`. -/
theorem sum_findPartRecs_indicator (subs : List (List ℕ)) (gs : List IntLTFCode)
    (masks : List (List Bool)) (f : List ℕ → IntLTFCode → List Bool → ℕ)
    (iIdx gIdx valKey rem : ℕ) (hrem : rem < 2) :
    (((findPartSubGate subs gs).flatMap fun sg => masks.map fun v => (sg, v)).map
      fun (((I', i'), (L', g')), v) =>
        if i' = iIdx ∧ g' = gIdx ∧ 2 * f I' L' v + rem = valKey then 1 else 0).sum =
      if h : iIdx < subs.length ∧ gIdx < gs.length ∧ valKey % 2 = rem then
        masks.countP fun v => decide (f subs[iIdx] gs[gIdx] v = valKey / 2)
      else 0 := by
  rw [List.map_flatMap, sum_flatMap_eq, findPartSubGate, List.map_flatMap, sum_flatMap_eq]
  simp only [List.map_map, Function.comp_def]
  rw [sum_map_eq_filter (List.zipWith Prod.mk subs (List.range subs.length)) _
    (fun si => decide (si.2 = iIdx)) (fun si _ hne => by
      have hne' : si.2 ≠ iIdx := by simpa using hne
      rw [List.sum_eq_zero]; intro _ h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rw [List.sum_eq_zero]; intro _ h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp [hne']),
    filter_zipWith_range]
  by_cases hi_lt : iIdx < subs.length
  · rw [dite_eq_left hi_lt]; simp only [List.map_singleton, List.sum_singleton]
    rw [sum_map_eq_filter (List.zipWith Prod.mk gs (List.range gs.length)) _
      (fun gi => decide (gi.2 = gIdx)) (fun gi _ hne => by
        have hne' : gi.2 ≠ gIdx := by simpa using hne
        rw [List.sum_eq_zero]; intro _ h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp [hne']),
      filter_zipWith_range]
    by_cases hg_lt : gIdx < gs.length
    · rw [dite_eq_left hg_lt]; simp only [List.map_singleton, List.sum_singleton, true_and]
      by_cases hpar : valKey % 2 = rem
      · rw [dite_eq_left ⟨hi_lt, hg_lt, hpar⟩, List.countP_eq_length_filter]
        induction masks with
        | nil => simp
        | cons v vs ihv =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ihv]
          have hiff : (2 * f subs[iIdx] gs[gIdx] v + rem = valKey) ↔
              (f subs[iIdx] gs[gIdx] v = valKey / 2) := by omega
          by_cases hv2 : f subs[iIdx] gs[gIdx] v = valKey / 2
          · simp only [hiff]; simp only [hv2, ↓reduceIte, decide_true, List.length_cons]; omega
          · simp only [hiff]; simp only [hv2, ↓reduceIte, decide_false, Bool.false_eq_true,
              Nat.zero_add]
      · rw [dite_eq_right (fun h => hpar h.2.2), List.sum_eq_zero]
        intro _ h; obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
        have : 2 * f subs[iIdx] gs[gIdx] v + rem ≠ valKey := by omega
        simp [this]
    · rw [dite_eq_right hg_lt, dite_eq_right (fun h => hg_lt h.2.1)]; rfl
  · rw [dite_eq_right hi_lt, dite_eq_right (fun h => hi_lt h.1)]; rfl

/-- Exact filtering of `findPartRecsB` at bucket `(iIdx, gIdx, isMin, valKey)`. -/
theorem filter_findPartRecsB (n k : ℕ) (gs : List IntLTFCode)
    (iIdx gIdx valKey : ℕ) (isMin : Bool)
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    let flt := (findPartRecsB n k gs).filter fun r => evalBits (bVal + 1 + bG + bI) r.1 == key
    (∀ key' tag idx, (key', (tag, idx)) ∈ flt → tag = 0) ∧
    flt.length = if h : iIdx < subs.length ∧ gIdx < gs.length ∧ valKey % 2 = 0 then
      let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
                else maxLTFOnComp n subs[iIdx] gs[gIdx]
      (allMasks ((n - k) - (n - k) / 2)).countP fun v =>
        decide (thrValB (n - k) M L' v = valKey / 2)
    else 0 := by
  intro subs M bVal bG bI key flt
  have h2bV : 4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size := Nat.lt_size_self _
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  constructor
  · intro key' tag idx hr
    have hr' := (List.mem_filter.mp hr).1
    simp only [findPartRecsB, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr'
    obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _, h | h⟩ := hr' <;> cases h <;> rfl
  · have hstep : ∀ sg ∈ findPartSubGate subs gs, ∀ v ∈ allMasks ((n - k) - (n - k) / 2),
        let I' := sg.1.1; let i' := sg.1.2; let L' := sg.2.1; let g' := sg.2.2
        (([ (findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size
              (2 * thrValB (n - k) (andEthrBase n gs) (maxLTFOnComp n I' L') v) false g' i',
              (0, i')),
            (findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size
              (2 * thrValB (n - k) (andEthrBase n gs) (minLTFOnComp n I' L') v) true g' i',
              (0, i')) ]
          ).filter fun r => evalBits (bVal + 1 + bG + bI) r.1 == key).length =
        if i' = iIdx ∧ g' = gIdx ∧
            2 * thrValB (n - k) M
              (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') v + 0 =
              valKey then 1 else 0 := by
      intro sg hsg v _
      obtain ⟨si, hsi, hsg'⟩ := List.mem_flatMap.mp hsg
      obtain ⟨gi, hgi, rfl⟩ := List.mem_map.mp hsg'
      obtain ⟨hI', hi'⟩ := zipWith_range_mem_lt hsi
      obtain ⟨hL', hg'⟩ := zipWith_range_mem_lt hgi
      obtain ⟨hl', hnd', hlt'⟩ := sublistsOfLen_range_props hI'
      have hcm' : (compIndices n si.1).length = n - k := by
        rw [(length_compIndices hnd' hlt').1, hl']
      have hM' : ltfAbsSum n gi.1 < andEthrBase n gs := by
        have := le_listMax (f := ltfAbsSum n) hL'; unfold andEthrBase; omega
      have habs := ltfAbsSum_minMaxLTFOnComp_le hnd' hlt' gi.1
      have hmax_v := (thrValAB_spec (M := andEthrBase n gs) (hcm' ▸ habs.2.trans hM'.le) [] v).2.1
      have hmin_v := (thrValAB_spec (M := andEthrBase n gs) (hcm' ▸ habs.1.trans hM'.le) [] v).2.1
      dsimp only [key, bVal, bG, bI, M, subs] at hi' ⊢
      rw [filter_findPartKey_pair_length (by omega) (by omega) hv (by omega) hg (by omega) hi]
      cases isMin <;> rfl
    dsimp only [flt, findPartRecsB]
    rw [List.filter_flatMap, List.length_flatMap,
      List.map_congr_left (g := fun (((I', i'), (L', g')), v) =>
        if i' = iIdx ∧ g' = gIdx ∧
          2 * thrValB (n - k) M
            (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') v + 0 =
            valKey then 1 else 0) (fun q hq => by
        obtain ⟨sg, hsg, hq'⟩ := List.mem_flatMap.mp hq
        obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hq'
        exact hstep sg hsg v hv')]
    exact sum_findPartRecs_indicator subs gs (allMasks ((n - k) - (n - k) / 2))
      (fun I' L' v => thrValB (n - k) M
        (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') v)
      iIdx gIdx valKey 0 (by decide)

/-- Exact filtering of `findPartRecsA` at bucket `(iIdx, gIdx, isMin, valKey)`. -/
theorem filter_findPartRecsA (n k : ℕ) (gs : List IntLTFCode)
    (iIdx gIdx valKey : ℕ) (isMin : Bool)
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    let flt := (findPartRecsA n k gs).filter fun r => evalBits (bVal + 1 + bG + bI) r.1 == key
    (∀ key' tag idx, (key', (tag, idx)) ∈ flt → tag = 1) ∧
    flt.length = if h : iIdx < subs.length ∧ gIdx < gs.length ∧ valKey % 2 = 1 then
      let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
                else maxLTFOnComp n subs[iIdx] gs[gIdx]
      (allMasks ((n - k) / 2)).countP fun u => decide (thrValA (n - k) M L' u = valKey / 2)
    else 0 := by
  intro subs M bVal bG bI key flt
  have h2bV : 4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size := Nat.lt_size_self _
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  constructor
  · intro key' tag idx hr
    have hr' := (List.mem_filter.mp hr).1
    simp only [findPartRecsA, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr'
    obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _, h | h⟩ := hr' <;> cases h <;> rfl
  · have hstep : ∀ sg ∈ findPartSubGate subs gs, ∀ u ∈ allMasks ((n - k) / 2),
        let I' := sg.1.1; let i' := sg.1.2; let L' := sg.2.1; let g' := sg.2.2
        (([ (findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size
              (2 * thrValA (n - k) (andEthrBase n gs) (maxLTFOnComp n I' L') u + 1) false g' i',
              (1, i')),
            (findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size
              (2 * thrValA (n - k) (andEthrBase n gs) (minLTFOnComp n I' L') u + 1) true g' i',
              (1, i')) ]
          ).filter fun r => evalBits (bVal + 1 + bG + bI) r.1 == key).length =
        if i' = iIdx ∧ g' = gIdx ∧
            2 * thrValA (n - k) M
              (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') u + 1 =
              valKey then 1 else 0 := by
      intro sg hsg u _
      obtain ⟨si, hsi, hsg'⟩ := List.mem_flatMap.mp hsg
      obtain ⟨gi, hgi, rfl⟩ := List.mem_map.mp hsg'
      obtain ⟨hI', hi'⟩ := zipWith_range_mem_lt hsi
      obtain ⟨hL', hg'⟩ := zipWith_range_mem_lt hgi
      obtain ⟨hl', hnd', hlt'⟩ := sublistsOfLen_range_props hI'
      have hcm' : (compIndices n si.1).length = n - k := by
        rw [(length_compIndices hnd' hlt').1, hl']
      have hM' : ltfAbsSum n gi.1 < andEthrBase n gs := by
        have := le_listMax (f := ltfAbsSum n) hL'; unfold andEthrBase; omega
      have habs := ltfAbsSum_minMaxLTFOnComp_le hnd' hlt' gi.1
      have hmax_u := (thrValAB_spec (M := andEthrBase n gs) (hcm' ▸ habs.2.trans hM'.le) u []).1
      have hmin_u := (thrValAB_spec (M := andEthrBase n gs) (hcm' ▸ habs.1.trans hM'.le) u []).1
      dsimp only [key, bVal, bG, bI, M, subs] at hi' ⊢
      rw [filter_findPartKey_pair_length (by omega) (by omega) hv (by omega) hg (by omega) hi]
      cases isMin <;> rfl
    dsimp only [flt, findPartRecsA]
    rw [List.filter_flatMap, List.length_flatMap,
      List.map_congr_left (g := fun (((I', i'), (L', g')), u) =>
        if i' = iIdx ∧ g' = gIdx ∧
          2 * thrValA (n - k) M
            (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') u + 1 =
            valKey then 1 else 0) (fun q hq => by
        obtain ⟨sg, hsg, hq'⟩ := List.mem_flatMap.mp hq
        obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hq'
        exact hstep sg hsg u hu')]
    exact sum_findPartRecs_indicator subs gs (allMasks ((n - k) / 2))
      (fun I' L' u => thrValA (n - k) M
        (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') u)
      iIdx gIdx valKey 1 (by decide)

/-- Restricting `l.flatMap f` to elements satisfying `p` whenever `f x = []` for `p x = false`. -/
theorem flatMap_eq_filter_flatMap {α β : Type} (l : List α) (f : α → List β) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = false → f x = []) : l.flatMap f = (l.filter p).flatMap f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases hpa : p a
    · simp [hp a (List.mem_cons_self ..) hpa, ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]
    · simp [ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]

/-- Filtering a single gate-sentinel pair at bucket `(iIdx, gIdx, isMin, valKey)`. -/
theorem filter_findPartGateSent_pair {bVal bG bI M i' g' iIdx gIdx valKey : ℕ} {isMin : Bool}
    (hM : 4 * M + 2 < 2 ^ bVal) (hv : valKey < 2 ^ bVal)
    (hg' : g' < 2 ^ bG) (hg : gIdx < 2 ^ bG) (hi' : i' < 2 ^ bI) (hi : iIdx < 2 ^ bI) :
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    ([ (findPartKey bVal bG bI (4 * M + 2) false g' i', (2, i')),
       (findPartKey bVal bG bI (4 * M + 2) true g' i', (3, i')) ].filter
      fun r => evalBits (bVal + 1 + bG + bI) r.1 == key) =
    if i' = iIdx ∧ g' = gIdx ∧ valKey = 4 * M + 2 then
      [(findPartKey bVal bG bI (4 * M + 2) isMin gIdx iIdx, (if isMin then 3 else 2, iIdx))]
    else [] := by
  intro key
  dsimp only [key]
  simp only [List.filter_cons, List.filter_nil]
  rw [findPartKey_beq_iff hM hv hg' hg hi' hi, findPartKey_beq_iff hM hv hg' hg hi' hi]
  cases isMin <;> by_cases hc : i' = iIdx ∧ g' = gIdx ∧ valKey = 4 * M + 2
  · obtain ⟨rfl, rfl, rfl⟩ := hc; simp
  · simp only [hc, Bool.true_eq_false, decide_true, decide_false, Bool.and_true,
      Bool.and_false, Bool.false_and, ↓reduceIte]
    have hne : (decide (4 * M + 2 = valKey) && decide (g' = gIdx) && decide (i' = iIdx)) =
        false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hc ⟨h.2, h.1.2, h.1.1.symm⟩
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨rfl, rfl, rfl⟩ := hc; simp
  · simp only [hc, Bool.false_eq_true, decide_true, decide_false, Bool.and_true,
      Bool.and_false, Bool.false_and, ↓reduceIte]
    have hne : (decide (4 * M + 2 = valKey) && decide (g' = gIdx) && decide (i' = iIdx)) =
        false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hc ⟨h.2, h.1.2, h.1.1.symm⟩
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

/-- Exact filtering of `findPartGateSent` at bucket `(iIdx, gIdx, isMin, valKey)`. -/
theorem filter_findPartGateSent (n k : ℕ) (gs : List IntLTFCode)
    (iIdx gIdx valKey : ℕ) (isMin : Bool)
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    (findPartGateSent n k gs).filter (fun r => evalBits (bVal + 1 + bG + bI) r.1 == key) =
      if iIdx < subs.length ∧ gIdx < gs.length ∧ valKey = 4 * M + 2 then
        [(findPartKey bVal bG bI (4 * M + 2) isMin gIdx iIdx, (if isMin then 3 else 2, iIdx))]
      else [] := by
  intro subs M bVal bG bI key
  have h2bV : 4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size := Nat.lt_size_self _
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  dsimp only [findPartGateSent, findPartSubGate]
  rw [List.filter_flatMap, List.flatMap_assoc]
  have hcongr : List.flatMap (fun si => List.flatMap (fun x =>
      List.filter (fun r => evalBits (bVal + 1 + bG + bI) r.1 == key)
        (match x with
        | ((_, i'), (_, g')) =>
          [(findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size (4 * andEthrBase n gs + 2)
              false g' i', (2, i')),
           (findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size (4 * andEthrBase n gs + 2)
              true g' i', (3, i'))]))
      (List.map (fun gi => (si, gi)) (List.zipWith Prod.mk gs (List.range gs.length))))
      (List.zipWith Prod.mk subs (List.range subs.length)) =
    List.flatMap (fun si => List.flatMap (fun gi =>
      if si.2 = iIdx ∧ gi.2 = gIdx ∧ valKey = 4 * M + 2 then
        [(findPartKey bVal bG bI (4 * M + 2) isMin gIdx iIdx, (if isMin then 3 else 2, iIdx))]
      else []) (List.zipWith Prod.mk gs (List.range gs.length)))
      (List.zipWith Prod.mk subs (List.range subs.length)) :=
    List.flatMap_congr fun si hsi => by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun gi hgi => by
        rcases si with ⟨_, i'⟩; rcases gi with ⟨_, g'⟩
        have hi' := (zipWith_range_mem_lt hsi).2
        have hg' := (zipWith_range_mem_lt hgi).2
        dsimp only [subs, M, bVal, bG, bI] at hi' hg' ⊢
        exact filter_findPartGateSent_pair (by omega) hv (by omega) hg (by omega) hi
  rw [hcongr]
  rw [flatMap_eq_filter_flatMap (List.zipWith Prod.mk subs (List.range subs.length)) _
    (fun si => decide (si.2 = iIdx)) (fun si _ hne => by
      have hne' : si.2 ≠ iIdx := by simpa using hne
      rw [List.flatMap_eq_nil_iff]; intro gi _; simp [hne']), filter_zipWith_range]
  by_cases hi_lt : iIdx < subs.length
  · rw [dite_eq_left hi_lt]; simp only [List.flatMap_singleton]
    rw [flatMap_eq_filter_flatMap (List.zipWith Prod.mk gs (List.range gs.length)) _
      (fun gi => decide (gi.2 = gIdx)) (fun gi _ hne => by
        have hne' : gi.2 ≠ gIdx := by simpa using hne
        simp [hne']), filter_zipWith_range]
    by_cases hg_lt : gIdx < gs.length
    · rw [dite_eq_left hg_lt]; simp only [List.flatMap_singleton, hi_lt, hg_lt, true_and]
    · rw [dite_eq_right hg_lt]
      simp only [List.flatMap_nil, hg_lt, false_and, and_false, ↓reduceIte]
  · rw [dite_eq_right hi_lt]; simp only [List.flatMap_nil, hi_lt, false_and, ↓reduceIte]

/-- Exact filtering of `findPartSubSent` at bucket `(iIdx, gIdx, isMin, valKey)`. -/
theorem filter_findPartSubSent (n k : ℕ) (gs : List IntLTFCode)
    (iIdx gIdx valKey : ℕ) (isMin : Bool)
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    (findPartSubSent n k gs).filter (fun r => evalBits (bVal + 1 + bG + bI) r.1 == key) =
      if iIdx < subs.length ∧ gIdx = gs.length ∧ isMin = false ∧ valKey = 0 then
        [(findPartKey bVal bG bI 0 false gs.length iIdx, (4, iIdx))]
      else [] := by
  intro subs M bVal bG bI key
  have h2bV : 4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size := Nat.lt_size_self _
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  dsimp only [findPartSubSent]
  rw [List.filter_map]
  have hcongr : ((List.zipWith Prod.mk subs (List.range subs.length)).filter fun si =>
      evalBits (bVal + 1 + bG + bI) (findPartKey bVal bG bI 0 false gs.length si.2) == key) =
      if gIdx = gs.length ∧ isMin = false ∧ valKey = 0 then
        (List.zipWith Prod.mk subs (List.range subs.length)).filter fun si => decide (si.2 = iIdx)
      else [] := by
    by_cases hcond : gIdx = gs.length ∧ isMin = false ∧ valKey = 0
    · rw [ite_eq_left hcond]
      refine List.filter_congr fun si hsi => ?_
      have hi' := (zipWith_range_mem_lt hsi).2
      dsimp only [key, bVal, bG, bI, M, subs] at hi' ⊢
      rw [findPartKey_beq_iff (by omega) hv (by omega) hg (by omega) hi]
      obtain ⟨rfl, rfl, rfl⟩ := hcond; simp
    · rw [ite_eq_right hcond, List.filter_eq_nil_iff]
      intro si hsi
      have hi' := (zipWith_range_mem_lt hsi).2
      dsimp only [key, bVal, bG, bI, M, subs] at hi' ⊢
      rw [findPartKey_beq_iff (by omega) hv (by omega) hg (by omega) hi]
      cases isMin <;> simp only [Bool.false_eq_true, decide_false, decide_true, Bool.and_false,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] <;> tauto
  change ((List.zipWith Prod.mk subs (List.range subs.length)).filter fun si =>
      evalBits (bVal + 1 + bG + bI)
        (findPartKey bVal bG bI 0 false gs.length si.2) == key).map _ = _
  rw [hcongr]
  by_cases hcond : gIdx = gs.length ∧ isMin = false ∧ valKey = 0
  · rw [ite_eq_left hcond, filter_zipWith_range]
    by_cases hi_lt : iIdx < subs.length
    · rw [dite_eq_left hi_lt, ite_eq_left ⟨hi_lt, hcond⟩]
      dsimp only [bVal, bG, bI, M, subs]; rfl
    · rw [dite_eq_right hi_lt, ite_eq_right (fun h => hi_lt h.1)]; rfl
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2)]; rfl

/-- Folding a homogeneous block of tag-0 (`B`) or tag-1 (`A`) records in `FindPartState`. -/
theorem foldl_findPart_constTag (tag : ℕ) (htag : tag = 0 ∨ tag = 1)
    (l : List (List Bool × (ℕ × ℕ)))
    (hl : ∀ key' tag' idx, (key', (tag', idx)) ∈ l → tag' = tag) (s : FindPartState) :
    l.foldl findPartFoldStep s =
      if tag = 0 then { s with seenB := s.seenB + l.length }
      else { s with curCnt := s.curCnt + l.length * s.seenB } := by
  induction l generalizing s with
  | nil => rcases htag with rfl | rfl <;> simp
  | cons r rs ih =>
    rcases r with ⟨key', tag', idx⟩
    have hr := hl key' tag' idx (List.mem_cons_self ..)
    have hrs : ∀ k' t' i', (k', (t', i')) ∈ rs → t' = tag :=
      fun k' t' i' hx => hl k' t' i' (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.length_cons]
    rcases htag with rfl | rfl
    · simp only [findPartFoldStep, hr, ↓reduceIte]
      rw [ih hrs]; simp; omega
    · simp only [findPartFoldStep, hr, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [ih hrs]; simp; ring

/-- Every bucket of `findPartAllRecs` with `4 * M + 3 ≤ valKey < 2 ^ bVal` and valid
`(iIdx, gIdx)` is empty. -/
theorem filter_findPartAllRecs_valKey_ge (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx valKey : ℕ} (isMin : Bool)
    (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (hvk1 : 4 * andEthrBase n gs + 3 ≤ valKey)
    (hvk2 : valKey < 2 ^ (4 * andEthrBase n gs + 3).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    ((findPartAllRecs n k gs).filter fun r =>
      evalBits (bVal + 1 + bG + bI) r.1 ==
        valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) = [] := by
  intro subs M bVal bG bI
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  obtain ⟨hlI, hndI, hltI⟩ := sublistsOfLen_range_props (List.getElem_mem hi)
  have hcm : (compIndices n subs[iIdx]).length = n - k := by
    rw [(length_compIndices hndI hltI).1, hlI]
  let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx] else maxLTFOnComp n subs[iIdx] gs[gIdx]
  have hML' : ltfAbsSum (n - k) L' ≤ M := by
    rw [← hcm]
    have habs := ltfAbsSum_minMaxLTFOnComp_le hndI hltI gs[gIdx]
    have hM' : ltfAbsSum n gs[gIdx] < M := by
      have := le_listMax (f := ltfAbsSum n) (List.getElem_mem hg); unfold M andEthrBase; omega
    dsimp only [L']; split_ifs
    · exact habs.1.trans hM'.le
    · exact habs.2.trans hM'.le
  simp only [findPartAllRecs, List.filter_append]
  dsimp only [subs, M, bVal, bG, bI] at hML' hvk1 hvk2 ⊢
  let pred : List Bool × (ℕ × ℕ) → Bool := fun r =>
    evalBits ((4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
      ((sublistsOfLen k (List.range n)).length + 1).size) r.1 ==
      valKey + 2 ^ (4 * andEthrBase n gs + 3).size *
        (isMin.toNat + 2 * (gIdx + 2 ^ (gs.length + 1).size * iIdx))
  have hB := (filter_findPartRecsB n k gs iIdx gIdx valKey isMin hvk2 (by omega) (by omega)).2
  have hA := (filter_findPartRecsA n k gs iIdx gIdx valKey isMin hvk2 (by omega) (by omega)).2
  have hG := filter_findPartGateSent n k gs iIdx gIdx valKey isMin hvk2 (by omega) (by omega)
  have hS := filter_findPartSubSent n k gs iIdx gIdx valKey isMin hvk2 (by omega) (by omega)
  dsimp only at hB hA hG hS
  have hB0 : ((findPartRecsB n k gs).filter pred).length = 0 := by
    dsimp only [pred]; rw [hB]
    by_cases hc : iIdx < (sublistsOfLen k (List.range n)).length ∧ gIdx < gs.length ∧
        valKey % 2 = 0
    · rw [dite_eq_left hc, List.countP_eq_zero]; intro v _
      have hv := (thrValAB_spec hML' [] v).2.1; dsimp only [L', subs] at hv
      have hne : thrValB (n - k) (andEthrBase n gs) (if isMin then
          minLTFOnComp n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]
        else maxLTFOnComp n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]) v ≠ valKey / 2 := by
        omega
      simp [hne]
    · rw [dite_eq_right hc]
  have hA0 : ((findPartRecsA n k gs).filter pred).length = 0 := by
    dsimp only [pred]; rw [hA]
    by_cases hc : iIdx < (sublistsOfLen k (List.range n)).length ∧ gIdx < gs.length ∧
        valKey % 2 = 1
    · rw [dite_eq_left hc, List.countP_eq_zero]; intro u _
      have hu := (thrValAB_spec hML' u []).1; dsimp only [L', subs] at hu
      have hne : thrValA (n - k) (andEthrBase n gs) (if isMin then
          minLTFOnComp n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]
        else maxLTFOnComp n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]) u ≠ valKey / 2 := by
        omega
      simp [hne]
    · rw [dite_eq_right hc]
  dsimp only [pred] at hB0 hA0
  rw [List.length_eq_zero_iff.mp hB0, List.length_eq_zero_iff.mp hA0, hG, hS]
  simp [show valKey ≠ 4 * andEthrBase n gs + 2 by omega, show valKey ≠ 0 by omega]

/-- Prefix bucket scan for one `(iIdx, gIdx, isMin)` half-gate block over value buckets
`0, …, 2 * T - 1`. -/
theorem foldl_findPart_halfGate_scan (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (isMin : Bool) (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0)
    (T : ℕ) (hT : T ≤ 2 * andEthrBase n gs + 1) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
              else maxLTFOnComp n subs[iIdx] gs[gIdx]
    let p := (List.range T).foldl (fun (st : ℕ × ℕ) (t : ℕ) =>
      let sb := st.1 + ((allMasks ((n - k) - (n - k) / 2)).countP fun v =>
        decide (thrValB (n - k) M L' v = t))
      (sb, st.2 + ((allMasks ((n - k) / 2)).countP fun u =>
        decide (thrValA (n - k) M L' u = t)) * sb)) (0, 0)
    ((List.range T).foldl (fun s t =>
      (((findPartAllRecs n k gs).filter fun r =>
          evalBits (bVal + 1 + bG + bI) r.1 ==
            2 * t + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) ++
       ((findPartAllRecs n k gs).filter fun r =>
          evalBits (bVal + 1 + bG + bI) r.1 ==
            (2 * t + 1) + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx)))).foldl
        findPartFoldStep s) s0) = { s0 with seenB := p.1, curCnt := p.2 } := by
  intro subs M bVal bG bI L' p
  have h2bV : 4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size := Nat.lt_size_self _
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  dsimp only [p]
  induction T with
  | zero => cases s0; dsimp only at hsB hsC; simp [hsB, hsC]
  | succ T ih =>
    have hih := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hih,
      List.foldl_append]
    dsimp only [subs, M, bVal, bG, bI, L'] at *
    have hBe := filter_findPartRecsB n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hAe := filter_findPartRecsA n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hGe := filter_findPartGateSent n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hSe := filter_findPartSubSent n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hBo := filter_findPartRecsB n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    have hAo := filter_findPartRecsA n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    have hGo := filter_findPartGateSent n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    have hSo := filter_findPartSubSent n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    dsimp only at hBe hAe hGe hSe hBo hAo hGo hSo
    have hAe0 : (findPartRecsA n k gs).filter _ = [] :=
      List.length_eq_zero_iff.mp (by rw [hAe.2]; simp)
    have hBo0 : (findPartRecsB n k gs).filter _ = [] :=
      List.length_eq_zero_iff.mp (by rw [hBo.2]; simp)
    simp only [findPartAllRecs, List.filter_append, hAe0, hBo0, hGe, hSe, hGo, hSo,
      show 2 * T ≠ 4 * andEthrBase n gs + 2 by omega,
      show 2 * T + 1 ≠ 4 * andEthrBase n gs + 2 by omega,
      show gIdx ≠ gs.length by omega, show 2 * T + 1 ≠ 0 by omega,
      false_and, and_false, ↓reduceIte, List.append_nil, List.nil_append]
    rw [foldl_findPart_constTag 0 (Or.inl rfl) _ hBe.1,
      foldl_findPart_constTag 1 (Or.inr rfl) _ hAo.1]
    simp only [↓reduceIte, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide, hBe.2, hAo.2, hi, hg,
      true_and, Nat.mul_mod_right, Nat.mul_add_mod,
      Nat.mul_div_right _ (by decide : 0 < 2), show (2 * T + 1) / 2 = T by omega,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Folding one `(iIdx, gIdx, isMin)` half-gate block updates `curIScore` by `± thrCount` and
resets `(seenB, curCnt) = (0, 0)`. -/
theorem foldl_findPart_halfGate (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (isMin : Bool) (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
              else maxLTFOnComp n subs[iIdx] gs[gIdx]
    ((List.range (2 ^ bVal)).flatMap fun valKey =>
      (findPartAllRecs n k gs).filter fun r =>
        evalBits (bVal + 1 + bG + bI) r.1 ==
          valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))).foldl
      findPartFoldStep s0 =
    { s0 with
      curIScore := if isMin then s0.curIScore - thrCount (n - k) L'
                   else s0.curIScore + thrCount (n - k) L' } := by
  intro subs M bVal bG bI L'
  have h2bV : 4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size := Nat.lt_size_self _
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  obtain ⟨hlI, hndI, hltI⟩ := sublistsOfLen_range_props (List.getElem_mem hi)
  have hcm : (compIndices n subs[iIdx]).length = n - k := by
    rw [(length_compIndices hndI hltI).1, hlI]
  have hML' : ltfAbsSum (n - k) L' ≤ M := by
    rw [← hcm]
    have habs := ltfAbsSum_minMaxLTFOnComp_le hndI hltI gs[gIdx]
    have hM' : ltfAbsSum n gs[gIdx] < M := by
      have := le_listMax (f := ltfAbsSum n) (List.getElem_mem hg); unfold M andEthrBase; omega
    dsimp only [L']; split_ifs
    · exact habs.1.trans hM'.le
    · exact habs.2.trans hM'.le
  rw [flatMap_range_drop_tail (N := 4 * M + 3) (by omega) _
      (fun vk h1 h2 => filter_findPartAllRecs_valKey_ge n k gs isMin hi hg h1 h2),
    show List.range (4 * M + 3) = List.range (2 * (2 * M + 1) + 1) by congr 1; omega,
    List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
    foldl_range_two_mul]
  have hdata := foldl_findPart_halfGate_scan n k gs hi hg isMin s0 hsB hsC (2 * M + 1) le_rfl
  dsimp only at hdata
  rw [foldl_bucket_scan (n - k) M L' (2 * M + 1)] at hdata
  have hcnt : ((allMasks ((n - k) / 2)).map fun u =>
      if thrValA (n - k) M L' u < 2 * M + 1 then
        (allMasks ((n - k) - (n - k) / 2)).countP fun v =>
          decide (thrValB (n - k) M L' v ≤ thrValA (n - k) M L' u)
      else 0).sum = thrCount (n - k) L' := by
    rw [thrCount_eq_sum_masks hML']
    congr 1; refine List.map_congr_left fun u _ => ?_
    have hu := (thrValAB_spec hML' u []).1; simp [show thrValA (n - k) M L' u < 2 * M + 1 by omega]
  dsimp only [subs, M, bVal, bG, bI, L'] at hdata hcnt hML' ⊢
  rw [hdata, hcnt]
  have hBs := (filter_findPartRecsB n k gs iIdx gIdx (4 * andEthrBase n gs + 2) isMin
    (by omega) (by omega) (by omega)).2
  have hAs := (filter_findPartRecsA n k gs iIdx gIdx (4 * andEthrBase n gs + 2) isMin
    (by omega) (by omega) (by omega)).2
  have hGs := filter_findPartGateSent n k gs iIdx gIdx (4 * andEthrBase n gs + 2) isMin
    (by omega) (by omega) (by omega)
  have hSs := filter_findPartSubSent n k gs iIdx gIdx (4 * andEthrBase n gs + 2) isMin
    (by omega) (by omega) (by omega)
  dsimp only at hBs hAs hGs hSs
  have hBs0 : (findPartRecsB n k gs).filter _ = [] := List.length_eq_zero_iff.mp (by
    rw [hBs]
    rw [dite_eq_left ⟨hi, hg, by omega⟩, List.countP_eq_zero]; intro v _
    have hv := (thrValAB_spec hML' [] v).2.1
    have hne : thrValB (n - k) (andEthrBase n gs) (if isMin then
        minLTFOnComp n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]
      else maxLTFOnComp n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]) v ≠
      (4 * andEthrBase n gs + 2) / 2 := by omega
    simp only [hne, decide_false, Bool.false_eq_true, not_false_eq_true])
  have hAs0 : (findPartRecsA n k gs).filter _ = [] :=
    List.length_eq_zero_iff.mp (by rw [hAs, dite_eq_right (by omega)])
  rw [show 2 * (2 * andEthrBase n gs + 1) = 4 * andEthrBase n gs + 2 by omega]
  simp only [findPartAllRecs, List.filter_append, hBs0, hAs0, hGs, hSs, hi, hg, true_and,
    show 4 * andEthrBase n gs + 2 ≠ 0 by omega, and_false, ↓reduceIte, List.nil_append,
    List.append_nil, List.foldl_cons, List.foldl_nil, findPartFoldStep]
  cases isMin <;> cases s0 <;> (dsimp only at hsB hsC; simp [hsB, hsC])

/-- Folding one `(iIdx, gIdx)` gate pair adds `nonForcedCount n subs[iIdx] gs[gIdx]` to `curIScore`.
-/
theorem foldl_findPart_gatePair (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    ([false, true].flatMap fun isMin =>
      (List.range (2 ^ bVal)).flatMap fun valKey =>
        (findPartAllRecs n k gs).filter fun r =>
          evalBits (bVal + 1 + bG + bI) r.1 ==
            valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))).foldl
      findPartFoldStep s0 =
    { s0 with curIScore := s0.curIScore + nonForcedCount n subs[iIdx] gs[gIdx] } := by
  intro subs M bVal bG bI
  obtain ⟨hlI, hndI, hltI⟩ := sublistsOfLen_range_props (List.getElem_mem hi)
  have hcm : (compIndices n subs[iIdx]).length = n - k := by
    rw [(length_compIndices hndI hltI).1, hlI]
  rw [List.flatMap_cons, List.flatMap_singleton, List.foldl_append]
  have hF := foldl_findPart_halfGate n k gs hi hg false s0 hsB hsC
  have hT := foldl_findPart_halfGate n k gs hi hg true
    { s0 with curIScore := s0.curIScore + thrCount (n - k) (maxLTFOnComp n subs[iIdx] gs[gIdx]) }
    hsB hsC
  simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
  dsimp only [subs, M, bVal, bG, bI] at hF hT ⊢
  rw [hF, hT]
  have hle := thrCount_minLTFOnComp_le_max n subs[iIdx] gs[gIdx]
  rw [hcm] at hle
  unfold nonForcedCount; rw [hcm]; dsimp only [subs] at hle
  cases s0; simp only [FindPartState.mk.injEq, true_and, and_true]; omega

/-- Empty-bucket helper for `findPartAllRecs` whenever either `iIdx ≥ subs.length` or
`gIdx > gs.length` or (`gIdx = gs.length` and `(isMin, valKey) ≠ (false, 0)`). -/
theorem filter_findPartAllRecs_eq_nil (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx valKey : ℕ} {isMin : Bool}
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size)
    (hbad : (sublistsOfLen k (List.range n)).length ≤ iIdx ∨ gs.length < gIdx ∨
      (gIdx = gs.length ∧ (isMin = true ∨ valKey ≠ 0))) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    (findPartAllRecs n k gs).filter (fun r =>
      evalBits (bVal + 1 + bG + bI) r.1 ==
        valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) = [] := by
  intro subs M bVal bG bI
  dsimp only [subs, M, bVal, bG, bI, findPartAllRecs]
  rw [List.filter_append, List.filter_append, List.filter_append]
  have hB := (filter_findPartRecsB n k gs iIdx gIdx valKey isMin hv hg hi).2
  have hA := (filter_findPartRecsA n k gs iIdx gIdx valKey isMin hv hg hi).2
  have hG := filter_findPartGateSent n k gs iIdx gIdx valKey isMin hv hg hi
  have hS := filter_findPartSubSent n k gs iIdx gIdx valKey isMin hv hg hi
  dsimp only at hB hA hG hS
  have hno : ¬ (iIdx < (sublistsOfLen k (List.range n)).length ∧ gIdx < gs.length) := by omega
  have hB0 : (findPartRecsB n k gs).filter _ = [] := List.length_eq_zero_iff.mp (by
    rw [hB, dite_eq_right fun h => hno ⟨h.1, h.2.1⟩])
  have hA0 : (findPartRecsA n k gs).filter _ = [] := List.length_eq_zero_iff.mp (by
    rw [hA, dite_eq_right fun h => hno ⟨h.1, h.2.1⟩])
  have hnoS : ¬ (iIdx < (sublistsOfLen k (List.range n)).length ∧ gIdx = gs.length ∧
      isMin = false ∧ valKey = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    rcases hbad with hbad | hbad | ⟨_, rfl | hne⟩ <;> [omega; omega; cases h3; exact hne h4]
  rw [hB0, hA0, hG, hS, ite_eq_right (fun h => hno ⟨h.1, h.2.1⟩), ite_eq_right hnoS]; rfl

/-- Folding one complete subset `iIdx < subs.length` updates `(bestI, bestScore, hasBest)` with
`totalNonForcedCount n subs[iIdx] gs` and resets `(seenB, curCnt, curIScore) = (0, 0, 0)`. -/
theorem foldl_findPart_subset (n k : ℕ) (gs : List IntLTFCode)
    {iIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length)
    (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0) (hsI : s0.curIScore = 0) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let score := totalNonForcedCount n subs[iIdx] gs
    ((List.range (2 ^ bG)).flatMap fun gIdx =>
      [false, true].flatMap fun isMin =>
      (List.range (2 ^ bVal)).flatMap fun valKey =>
        (findPartAllRecs n k gs).filter fun r =>
          evalBits (bVal + 1 + bG + bI) r.1 ==
            valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))).foldl
      findPartFoldStep s0 =
    if !s0.hasBest || score < s0.bestScore then
      ⟨0, 0, 0, iIdx, score, true⟩
    else ⟨0, 0, 0, s0.bestI, s0.bestScore, s0.hasBest⟩ := by
  intro subs M bVal bG bI score
  dsimp only [subs, M, bVal, bG, bI, score]
  have h2bV : 4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size := Nat.lt_size_self _
  have h2bG : gs.length + 1 < 2 ^ (gs.length + 1).size := Nat.lt_size_self _
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  have hdropG : ∀ gIdx, gs.length + 1 ≤ gIdx → gIdx < 2 ^ (gs.length + 1).size →
      ([false, true].flatMap fun isMin =>
        (List.range (2 ^ (4 * andEthrBase n gs + 3).size)).flatMap fun valKey =>
        (findPartAllRecs n k gs).filter fun r =>
          evalBits ((4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
            ((sublistsOfLen k (List.range n)).length + 1).size) r.1 ==
            valKey + 2 ^ (4 * andEthrBase n gs + 3).size *
              (isMin.toNat + 2 * (gIdx + 2 ^ (gs.length + 1).size * iIdx))) = [] := by
    intro gIdx hg1 hg2
    rw [List.flatMap_eq_nil_iff]; intro isMin _
    rw [List.flatMap_eq_nil_iff]; intro vk hvk
    exact filter_findPartAllRecs_eq_nil n k gs (List.mem_range.mp hvk) hg2 (by omega)
      (Or.inr (Or.inl (by omega)))
  rw [flatMap_range_drop_tail (N := gs.length + 1) (by omega) _ hdropG,
    List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
  have hgates : ∀ G ≤ gs.length,
      ((List.range G).flatMap fun gIdx => [false, true].flatMap fun isMin =>
        (List.range (2 ^ (4 * andEthrBase n gs + 3).size)).flatMap fun valKey =>
          (findPartAllRecs n k gs).filter fun r =>
            evalBits ((4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
              ((sublistsOfLen k (List.range n)).length + 1).size) r.1 ==
              valKey + 2 ^ (4 * andEthrBase n gs + 3).size *
                (isMin.toNat + 2 * (gIdx + 2 ^ (gs.length + 1).size * iIdx))).foldl
        findPartFoldStep s0 =
      { s0 with curIScore := ((gs.take G).map fun L => nonForcedCount n subs[iIdx] L).sum } := by
    intro G hG; induction G with
    | zero => cases s0; dsimp only at hsI; simp [hsI]
    | succ G ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
        ih (by omega)]
      have hgp := foldl_findPart_gatePair n k gs hi (by omega : G < gs.length)
        { s0 with curIScore := ((gs.take G).map fun L => nonForcedCount n subs[iIdx] L).sum }
        hsB hsC
      dsimp only at hgp
      rw [hgp, List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
  rw [hgates gs.length le_rfl, List.take_length]
  have hsub_blk : ([false, true].flatMap fun isMin =>
      (List.range (2 ^ (4 * andEthrBase n gs + 3).size)).flatMap fun valKey =>
      (findPartAllRecs n k gs).filter fun r =>
        evalBits ((4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
          ((sublistsOfLen k (List.range n)).length + 1).size) r.1 ==
          valKey + 2 ^ (4 * andEthrBase n gs + 3).size *
            (isMin.toNat + 2 * (gs.length + 2 ^ (gs.length + 1).size * iIdx))) =
      [(findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
          ((sublistsOfLen k (List.range n)).length + 1).size 0 false gs.length iIdx,
        (4, iIdx))] := by
    rw [List.flatMap_cons, List.flatMap_singleton,
      List.flatMap_eq_nil_iff.mpr fun vk hvk =>
        filter_findPartAllRecs_eq_nil n k gs (List.mem_range.mp hvk) (by omega) (by omega)
          (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)),
      List.append_nil, flatMap_range_drop_tail (N := 1) (by omega) _ fun vk h1 h2 =>
        filter_findPartAllRecs_eq_nil n k gs h2 (by omega) (by omega)
          (Or.inr (Or.inr ⟨rfl, Or.inr (by omega)⟩))]
    simp only [List.range_one, List.flatMap_singleton, findPartAllRecs, List.filter_append]
    have hB := (filter_findPartRecsB n k gs iIdx gs.length 0 false
      (by omega) (by omega) (by omega)).2
    have hA := (filter_findPartRecsA n k gs iIdx gs.length 0 false
      (by omega) (by omega) (by omega)).2
    have hG := filter_findPartGateSent n k gs iIdx gs.length 0 false
      (by omega) (by omega) (by omega)
    have hS := filter_findPartSubSent n k gs iIdx gs.length 0 false
      (by omega) (by omega) (by omega)
    dsimp only at hB hA hG hS
    have hB0 : (findPartRecsB n k gs).filter _ = [] := List.length_eq_zero_iff.mp (by rw [hB]; simp)
    have hA0 : (findPartRecsA n k gs).filter _ = [] := List.length_eq_zero_iff.mp (by rw [hA]; simp)
    rw [hB0, hA0, hG, hS]
    simp only [hi, lt_self_iff_false, false_and, and_false, and_true, ↓reduceIte,
      List.nil_append, List.append_nil]
  rw [hsub_blk, List.foldl_cons, List.foldl_nil, findPartFoldStep]
  cases s0; dsimp only [totalNonForcedCount, subs] at hsB hsC ⊢
  simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, hsB, hsC,
    Bool.or_eq_true, Bool.not_eq_true']
  exact if_congr (or_congr_right decide_eq_true_iff.symm) rfl rfl

/-- Loop invariant for folding `findPartFoldStep` across the first `T` subset buckets of
`findPartAllRecs n k gs`. -/
theorem findGoodPartition_foldl_inv (n k : ℕ) (gs : List IntLTFCode)
    (T : ℕ) (hT : T ≤ (sublistsOfLen k (List.range n)).length) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let st := ((List.range T).flatMap fun iIdx => (List.range (2 ^ bG)).flatMap fun gIdx =>
      [false, true].flatMap fun isMin => (List.range (2 ^ bVal)).flatMap fun valKey =>
        (findPartAllRecs n k gs).filter fun r =>
          evalBits (bVal + 1 + bG + bI) r.1 ==
            valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))).foldl
      findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
    st.seenB = 0 ∧ st.curCnt = 0 ∧ st.curIScore = 0 ∧
    (T = 0 → st.hasBest = false) ∧
    (0 < T → st.hasBest = true ∧ st.bestI < T ∧
      st.bestScore = totalNonForcedCount n (subs.getD st.bestI []) gs ∧
      ∀ j, j < T → st.bestScore ≤ totalNonForcedCount n (subs.getD j []) gs) := by
  intro subs M bVal bG bI
  have hgetD : ∀ j (hj : j < subs.length), subs.getD j [] = subs[j] := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  induction T with
  | zero => simp
  | succ T ih =>
    dsimp only
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
    obtain ⟨hB, hC, hI, h0, hpos⟩ := ih (by omega)
    have hsub := foldl_findPart_subset n k gs
      (by omega : T < (sublistsOfLen k (List.range n)).length) _ hB hC hI
    dsimp only at hsub
    rw [hsub]
    rcases Nat.eq_zero_or_pos T with rfl | hTp
    · rw [h0 rfl, Bool.not_false, Bool.true_or, ite_eq_left rfl]
      refine ⟨rfl, rfl, rfl, by omega, fun _ => ⟨rfl, Nat.zero_lt_one, ?_, fun j hj => ?_⟩⟩
      · exact (hgetD 0 (by dsimp only [subs]; omega)).symm ▸ rfl
      · have hj0 : j = 0 := by omega
        subst hj0; exact (hgetD 0 (by dsimp only [subs]; omega)).symm ▸ le_rfl
    · obtain ⟨hHB, hBI, hBS, hMin⟩ := hpos hTp
      rw [hHB, Bool.not_true, Bool.false_or]
      set stT := ((List.range T).flatMap fun iIdx => (List.range (2 ^ bG)).flatMap fun gIdx =>
        [false, true].flatMap fun isMin => (List.range (2 ^ bVal)).flatMap fun valKey =>
          (findPartAllRecs n k gs).filter fun r =>
            evalBits (bVal + 1 + bG + bI) r.1 ==
              valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))).foldl
        findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
      by_cases hlt :
          totalNonForcedCount n (sublistsOfLen k (List.range n))[T] gs < stT.bestScore
      · rw [decide_eq_true hlt, ite_eq_left rfl]
        refine ⟨rfl, rfl, rfl, by omega, fun _ => ⟨rfl, Nat.lt_succ_self T, ?_, fun j hj => ?_⟩⟩
        · exact (hgetD T (by dsimp only [subs]; omega)).symm ▸ rfl
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjT | hjlt
          · rw [hjT, hgetD T (by dsimp only [subs]; omega)]
          · exact hlt.le.trans (hMin j hjlt)
      · rw [decide_eq_false hlt, ite_eq_right (by decide)]
        refine ⟨rfl, rfl, rfl, by omega,
          fun _ => ⟨rfl, Nat.lt_succ_of_lt hBI, hBS, fun j hj => ?_⟩⟩
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjT | hjlt
        · rw [hjT, hgetD T (by dsimp only [subs]; omega)]; dsimp only [subs]; omega
        · exact hMin j hjlt

/-- Exact argmin specification of the main fold in `findGoodPartition`. -/
theorem findGoodPartition_spec {n k : ℕ} (hk : k ≤ n) (gs : List IntLTFCode) :
    findGoodPartition n k gs ∈ sublistsOfLen k (List.range n) ∧
    ∀ I ∈ sublistsOfLen k (List.range n),
      totalNonForcedCount n (findGoodPartition n k gs) gs ≤ totalNonForcedCount n I gs := by
  let subs := sublistsOfLen k (List.range n)
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  have h2bI : (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size := Nat.lt_size_self _
  have hsubs_pos : 0 < subs.length := by
    rw [length_sublistsOfLen, List.length_range]; exact Nat.choose_pos hk
  have hdropI : ∀ iIdx, subs.length ≤ iIdx → iIdx < 2 ^ bI →
      ((List.range (2 ^ bG)).flatMap fun gIdx => [false, true].flatMap fun isMin =>
        (List.range (2 ^ bVal)).flatMap fun valKey =>
          (findPartAllRecs n k gs).filter fun r =>
            evalBits (bVal + 1 + bG + bI) r.1 ==
              valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) = [] := by
    intro iIdx hi1 hi2
    rw [List.flatMap_eq_nil_iff]; intro gIdx hg
    rw [List.flatMap_eq_nil_iff]; intro isMin _
    rw [List.flatMap_eq_nil_iff]; intro vk hvk
    exact filter_findPartAllRecs_eq_nil n k gs (List.mem_range.mp hvk) (List.mem_range.mp hg) hi2
      (Or.inl hi1)
  have hgetD : ∀ j (hj : j < subs.length), subs.getD j [] = subs[j] := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hst :
      let st := (radixSortLSB (bVal + 1 + bG + bI) (findPartAllRecs n k gs)).foldl
        findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩;
      st.bestI < subs.length ∧
      st.bestScore = totalNonForcedCount n (subs.getD st.bestI []) gs ∧
      ∀ j, j < subs.length → st.bestScore ≤ totalNonForcedCount n (subs.getD j []) gs := by
    rw [radixSortLSB_eq, range_pow_split4,
      flatMap_range_drop_tail (N := subs.length) (by dsimp only [bI, subs]; omega) _ hdropI]
    obtain ⟨_, _, _, _, hpos⟩ := findGoodPartition_foldl_inv n k gs subs.length le_rfl
    obtain ⟨_, hBI, hBS, hMin⟩ := hpos hsubs_pos
    exact ⟨hBI, hBS, hMin⟩
  unfold findGoodPartition
  obtain ⟨hBI, hBS, hMin⟩ := hst
  dsimp only [subs, M, bVal, bG, bI] at hBI hBS hMin hgetD ⊢
  rw [foldl_pickIndexed_eq (sublistsOfLen k (List.range n)) [] hBI]
  refine ⟨List.getElem_mem hBI, fun I hI => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hI
  have h1 := hMin j hj
  rw [hgetD _ hBI] at hBS; rw [hgetD _ hj] at h1
  omega

/-- `findGoodPartition n k gs` belongs to `sublistsOfLen k (List.range n)` whenever `k ≤ n`. -/
theorem findGoodPartition_mem_sublistsOfLen {n k : ℕ} (hk : k ≤ n) (gs : List IntLTFCode) :
    findGoodPartition n k gs ∈ sublistsOfLen k (List.range n) :=
  (findGoodPartition_spec hk gs).1

/-- `findGoodPartition n k gs` achieves the exact minimum of `totalNonForcedCount` over all
`k`-subsets of `List.range n`. -/
theorem totalNonForcedCount_findGoodPartition_le_min {n k : ℕ} (hk : k ≤ n)
    (gs : List IntLTFCode) {I : List ℕ} (hI : I ∈ sublistsOfLen k (List.range n)) :
    totalNonForcedCount n (findGoodPartition n k gs) gs ≤ totalNonForcedCount n I gs :=
  (findGoodPartition_spec hk gs).2 I hI

/-- **Theorem 4.5 non-forcing bound**: combining argmin exactness with Lemma 4.1 gives
`totalNonForcedCount n (findGoodPartition n k gs) gs ≤ 2 ^ (n - k) · |gs| · (4 k / √n)`. -/
theorem totalNonForcedCount_findGoodPartition_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) :
    (totalNonForcedCount n (findGoodPartition n k gs) gs : ℝ) ≤
      (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  obtain ⟨I, hI, hle⟩ := exists_good_kSubset_totalNonForced_le hn hk gs
  exact (Nat.cast_le.mpr (totalNonForcedCount_findGoodPartition_le_min hk gs hI)).trans hle

/-- **Theorem 4.5 Markov bad-column bound**: for `findGoodPartition n k gs`, the number of columns
with strictly more than `T` free bottom gates times `(T + 1)` is at most
`2 ^ (n - k) · |gs| · (4 k / √n)`. -/
theorem countP_badColumns_findGoodPartition_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) (T : ℕ) :
    (((classifyAllColumns n (findGoodPartition n k gs) gs).countP fun ρ =>
        decide (T < #(partialAssignmentOfList (m := gs.length) ρ).free)) : ℝ) * ((T + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  obtain ⟨_, hnd, hlt⟩ := sublistsOfLen_range_props (findGoodPartition_mem_sublistsOfLen hk gs)
  have hmk : (((classifyAllColumns n (findGoodPartition n k gs) gs).countP fun ρ =>
      decide (T < #(partialAssignmentOfList (m := gs.length) ρ).free)) : ℝ) *
      ((T + 1 : ℕ) : ℝ) ≤
      (totalNonForcedCount n (findGoodPartition n k gs) gs : ℝ) := by
    exact_mod_cast countP_badColumns_le hnd hlt gs T
  exact hmk.trans (totalNonForcedCount_findGoodPartition_le hn hk gs)

end Cslib.Circuits.Boolean.ChenTalWang
