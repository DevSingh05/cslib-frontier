/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import CslibFrontier.Algorithms.Lean.EditDistance.Unit
public import CslibFrontier.Computability.Complexity.FineGrained.Web.OVCommon
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Ring

/-!
# Edit-distance gadgets and universal unit-cost `EditScript` lemmas

This module provides the foundational layer for the Orthogonal Vectors to unit-cost Edit Distance
reduction (`CslibFrontier.Computability.Complexity.FineGrained.Web.OVToEditDistance`), inspired by
[Backurs and Indyk][BackursIndyk2015]:

1. **Universal unit-cost `EditScript` lemmas**: target-boundary splitting (`exists_split_tgt`),
   alphabet-filtering monotonicity (`editDist_unit_filter_le`), LCS–edit-distance duality
   (`length_le_editDist_unit_add_lcsLength`), symbol-count bounds
   (`count_le_editDist_unit_add_count`, `count_le_editDist_unit_add_count_right`), and
   disjoint-alphabet exactness (`editDist_unit_eq_max_of_disjoint`).
2. **Decision problem and binary encoding**: `EditDistInstance`, `EditDistFin12`, and
   `encEditDistFin12` over `Fin 12`.
3. **Coordinate, vector, and normalized gadgets over `Fin 12`**: `cgA`, `cgB`, `vgA`, `vgB`,
   `nvgA`, `nvgB`, `dummyB`, `padBlock`, `wrapBlock`, together with exact completeness and
   soundness thresholds separating orthogonal (`≤ 11 * d + 6`) from non-orthogonal (`≥ 11 * d + 7`)
   vector pairs.

## References

* [A. Backurs and P. Indyk, *Edit Distance Cannot Be Computed in Strongly Subquadratic Time
  (unless SETH is false)*][BackursIndyk2015]
-/

public section

namespace Cslib.Complexity

open Cslib.Algorithms.Lean.EditDistance Turing.MultiTapeTM
open scoped List

/-! ### 1. Universal unit-cost `EditScript` and `editDist` lemmas -/

section EditScriptLemmas

variable {α : Type*}

private theorem tgt_eq_filterMap (s : EditScript α) :
    s.tgt = s.filterMap (fun o => o.tgt.head?) := by
  induction s with
  | nil => simp
  | cons o s ih => cases o <;> simp [List.filterMap_cons, EditOp.tgt, ih]

/-- Splitting an edit script at a chosen target boundary `s.tgt = u ++ v` produces two scripts
whose targets are `u` and `v`, whose sources concatenate to `s.src`, and whose costs sum to
`s.cost C`. -/
theorem exists_split_tgt (C : Costs α) (s : EditScript α) {u v : List α}
    (htgt : s.tgt = u ++ v) :
    ∃ s₁ s₂ : EditScript α,
      s₁ ++ s₂ = s ∧ s₁.tgt = u ∧ s₂.tgt = v ∧
      s₁.src ++ s₂.src = s.src ∧ s₁.cost C + s₂.cost C = s.cost C := by
  have hs : s.filterMap (fun o => o.tgt.head?) = u ++ v := by rw [← tgt_eq_filterMap, htgt]
  obtain ⟨s₁, s₂, hs₁₂, hu, hv⟩ := List.filterMap_eq_append_iff.mp hs
  rw [← tgt_eq_filterMap] at hu hv
  refine ⟨s₁, s₂, hs₁₂.symm, hu, hv, ?_, ?_⟩
  · rw [← EditScript.src_append, hs₁₂]
  · rw [← EditScript.cost_append, hs₁₂]

/-- Restrict an edit operation to symbols satisfying a predicate `P`. -/
@[expose] def filterEditOp (P : α → Bool) : EditOp α → Option (EditOp α)
  | .del a => if P a then some (.del a) else none
  | .ins b => if P b then some (.ins b) else none
  | .sub a b =>
    match P a, P b with
    | true, true => some (.sub a b)
    | true, false => some (.del a)
    | false, true => some (.ins b)
    | false, false => none

/-- Restrict an edit script to symbols satisfying `P`, dropping operations on excluded letters. -/
@[expose] def filterEditScript (P : α → Bool) (s : EditScript α) : EditScript α :=
  s.filterMap (filterEditOp P)

private theorem filterEditScript_spec [DecidableEq α] (P : α → Bool) (s : EditScript α) :
    (filterEditScript P s).src = s.src.filter P ∧
    (filterEditScript P s).tgt = s.tgt.filter P ∧
    (filterEditScript P s).cost Costs.unit ≤ s.cost Costs.unit := by
  induction s with
  | nil => simp [filterEditScript]
  | cons o s ih =>
    obtain ⟨hsrc, htgt, hcost⟩ := ih
    unfold filterEditScript at hsrc htgt hcost ⊢
    cases o with
    | del a =>
      cases hPa : P a <;>
        simp only [List.filterMap_cons, filterEditOp, hPa, Bool.false_eq_true, ↓reduceIte,
          EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src, EditOp.tgt,
          EditOp.cost, Costs.unit_del, List.filter_cons, List.nil_append, List.singleton_append,
          hsrc, htgt, true_and] <;> omega
    | ins b =>
      cases hPb : P b <;>
        simp only [List.filterMap_cons, filterEditOp, hPb, Bool.false_eq_true, ↓reduceIte,
          EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src, EditOp.tgt,
          EditOp.cost, Costs.unit_ins, List.filter_cons, List.nil_append, List.singleton_append,
          hsrc, htgt, true_and] <;> omega
    | sub a b =>
      cases hPa : P a <;> cases hPb : P b
      · dsimp only [List.filterMap_cons, filterEditOp]
        rw [hPa, hPb]
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, List.filter_cons, hPa, hPb, Bool.false_eq_true, ↓reduceIte,
          List.singleton_append, hsrc, htgt, true_and]
        omega
      · have hab : a ≠ b := fun h => by subst h; rw [hPa] at hPb; cases hPb
        dsimp only [List.filterMap_cons, filterEditOp]
        rw [hPa, hPb]
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_ins, Costs.unit_sub, List.filter_cons, hPa, hPb,
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append, hsrc, htgt,
          true_and]
        rw [ite_eq_right hab]; omega
      · have hab : a ≠ b := fun h => by subst h; rw [hPa] at hPb; cases hPb
        dsimp only [List.filterMap_cons, filterEditOp]
        rw [hPa, hPb]
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_del, Costs.unit_sub, List.filter_cons, hPa, hPb,
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append, hsrc, htgt,
          true_and]
        rw [ite_eq_right hab]; omega
      · dsimp only [List.filterMap_cons, filterEditOp]
        rw [hPa, hPb]
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, List.filter_cons, hPa, hPb, ↓reduceIte, List.singleton_append,
          hsrc, htgt, true_and]
        omega

/-- Unit-cost edit distance from `[]` to `y` equals `y.length`. -/
@[simp] theorem editDist_unit_nil_left [DecidableEq α] (y : List α) :
    editDist Costs.unit [] y = y.length := by
  rw [editDist_nil_left]
  simp only [Costs.unit, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

/-- Unit-cost edit distance from `x` to `[]` equals `x.length`. -/
@[simp] theorem editDist_unit_nil_right [DecidableEq α] (x : List α) :
    editDist Costs.unit x [] = x.length := by
  rw [editDist_nil_right]
  simp only [Costs.unit, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

/-- If `a ++ b = List.replicate m c ++ rest`, then `a` contains at least `min m a.length` copies
of `c`. -/
theorem min_le_count_of_append_eq_replicate_prefix [DecidableEq α] {m : ℕ} {c : α}
    {a b rest : List α} (h : a ++ b = List.replicate m c ++ rest) :
    min m a.length ≤ a.count c := by
  set k := min m a.length
  have ht := congrArg (List.take k) h
  rw [List.take_append_of_le_length (Nat.min_le_right _ _),
    List.take_append_of_le_length (by rw [List.length_replicate]; exact Nat.min_le_left _ _),
    List.take_replicate, Nat.min_eq_left (Nat.min_le_left _ _)] at ht
  have hc := (List.take_sublist k a).count_le c
  rwa [ht, List.count_replicate_self] at hc

/-- If `a ++ b = rest ++ List.replicate m c`, then `b` contains at least `min m b.length` copies
of `c`. -/
theorem min_le_count_of_append_eq_replicate_suffix [DecidableEq α] {m : ℕ} {c : α}
    {a b rest : List α} (h : a ++ b = rest ++ List.replicate m c) :
    min m b.length ≤ b.count c := by
  set k := min m b.length
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at hlen
  have hL : (a ++ b).drop (a.length + b.length - k) = b.drop (b.length - k) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]; congr 1; omega
  have hR : (rest ++ List.replicate m c).drop (a.length + b.length - k) = List.replicate k c := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_replicate]
    congr 1; omega
  have hdrop : b.drop (b.length - k) = List.replicate k c :=
    hL.symm.trans ((congrArg (List.drop _) h).trans hR)
  have hc := (List.drop_sublist (b.length - k) b).count_le c
  rwa [hdrop, List.count_replicate_self] at hc

/-- Filtering out guard symbols `g₁, g₂` from the middle factor `Z` recovers `B` whenever the
outer factors `l, r` lie inside the respective guard blocks of length `m`. -/
theorem filter_eq_of_replicate_wrap [DecidableEq α] {g₁ g₂ : α} {m : ℕ} {B l Z r : List α}
    (hB1 : g₁ ∉ B) (hB2 : g₂ ∉ B)
    (heq : l ++ Z ++ r = List.replicate m g₁ ++ B ++ List.replicate m g₂)
    (hl : l.length ≤ m) (hr : r.length ≤ m) :
    Z.filter (fun c => decide (c ≠ g₁ ∧ c ≠ g₂)) = B := by
  have hl_rep : l = List.replicate l.length g₁ := by
    have hL : (l ++ Z ++ r).take l.length = l := by rw [List.append_assoc, List.take_left]
    have hR : (List.replicate m g₁ ++ B ++ List.replicate m g₂).take l.length =
        List.replicate l.length g₁ := by
      rw [List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_replicate]; exact hl),
        List.take_replicate, Nat.min_eq_left hl]
    exact hL.symm.trans ((congrArg (List.take l.length) heq).trans hR)
  have hr_rep : r = List.replicate r.length g₂ := by
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_replicate] at hlen
    have hL : (l ++ Z ++ r).drop (l.length + Z.length) = r := by
      rw [← List.length_append, List.drop_left]
    have hR : (List.replicate m g₁ ++ B ++ List.replicate m g₂).drop (l.length + Z.length) =
        List.replicate r.length g₂ := by
      rw [List.drop_append,
        List.drop_eq_nil_of_le (by rw [List.length_append, List.length_replicate]; omega),
        List.nil_append, List.length_append, List.length_replicate, List.drop_replicate]
      congr 1; omega
    exact hL.symm.trans ((congrArg (List.drop (l.length + Z.length)) heq).trans hR)
  set P : α → Bool := fun c => decide (c ≠ g₁ ∧ c ≠ g₂)
  have hPg1 : P g₁ = false := by simp [P]
  have hPg2 : P g₂ = false := by simp [P]
  have hBf : B.filter P = B := List.filter_eq_self.mpr fun x hx => by
    simp only [P, decide_eq_true_eq]; exact ⟨fun h => hB1 (h ▸ hx), fun h => hB2 (h ▸ hx)⟩
  have hf := congrArg (List.filter P) heq
  rw [List.filter_append, List.filter_append, hl_rep, hr_rep] at hf
  simpa only [List.filter_append, List.filter_replicate, hPg1, hPg2, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_nil, hBf] using hf

/-- Filtering both words by any predicate `P` does not increase unit-cost edit distance. -/
theorem editDist_unit_filter_le [DecidableEq α] (P : α → Bool) (x y : List α) :
    editDist Costs.unit (x.filter P) (y.filter P) ≤ editDist Costs.unit x y := by
  set s := optScript Costs.unit x y
  obtain ⟨hsrc, htgt, hcost⟩ := filterEditScript_spec P s
  have h1 : (filterEditScript P s).src = x.filter P := by rw [hsrc, src_optScript]
  have h2 : (filterEditScript P s).tgt = y.filter P := by rw [htgt, tgt_optScript]
  calc editDist Costs.unit (x.filter P) (y.filter P)
      ≤ (filterEditScript P s).cost Costs.unit := by
        rw [← h1, ← h2]; exact editDist_le_cost _ _
    _ ≤ s.cost Costs.unit := hcost
    _ = editDist Costs.unit x y := cost_optScript _ _ _

private theorem exists_common_sublist_cost_unit [DecidableEq α] (s : EditScript α) :
    ∃ w : List α, w <+ s.src ∧ w <+ s.tgt ∧
      max s.src.length s.tgt.length ≤ s.cost Costs.unit + w.length := by
  induction s with
  | nil => exact ⟨[], List.nil_sublist _, List.nil_sublist _, by simp⟩
  | cons o s ih =>
    obtain ⟨w, hws, hwt, hlen⟩ := ih
    cases o with
    | del a =>
      refine ⟨w, ?_, ?_, ?_⟩
      · simpa only [EditScript.src_cons, EditOp.src, List.singleton_append] using hws.cons a
      · simpa only [EditScript.tgt_cons, EditOp.tgt, List.nil_append] using hwt
      · simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_del, List.length_append, List.length_singleton,
          List.length_nil]; omega
    | ins b =>
      refine ⟨w, ?_, ?_, ?_⟩
      · simpa only [EditScript.src_cons, EditOp.src, List.nil_append] using hws
      · simpa only [EditScript.tgt_cons, EditOp.tgt, List.singleton_append] using hwt.cons b
      · simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_ins, List.length_append, List.length_singleton,
          List.length_nil]; omega
    | sub a b =>
      by_cases hab : a = b
      · subst hab
        refine ⟨a :: w, ?_, ?_, ?_⟩
        · simpa only [EditScript.src_cons, EditOp.src, List.singleton_append] using hws.cons_cons a
        · simpa only [EditScript.tgt_cons, EditOp.tgt, List.singleton_append] using hwt.cons_cons a
        · simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
            EditOp.tgt, EditOp.cost, Costs.unit_sub, ↓reduceIte, List.length_append,
            List.length_cons, List.length_nil]; omega
      · refine ⟨w, ?_, ?_, ?_⟩
        · simpa only [EditScript.src_cons, EditOp.src, List.singleton_append] using hws.cons a
        · simpa only [EditScript.tgt_cons, EditOp.tgt, List.singleton_append] using hwt.cons b
        · simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
            EditOp.tgt, EditOp.cost, Costs.unit_sub, List.length_append, List.length_singleton]
          rw [ite_eq_right hab]; omega

/-- Under unit costs, `max |x| |y| ≤ editDist Costs.unit x y + lcsLength x y`. -/
theorem length_le_editDist_unit_add_lcsLength [DecidableEq α] (x y : List α) :
    max x.length y.length ≤ editDist Costs.unit x y + lcsLength x y := by
  set s := optScript Costs.unit x y
  obtain ⟨w, hws, hwt, hlen⟩ := exists_common_sublist_cost_unit s
  rw [src_optScript] at hws hlen
  rw [tgt_optScript] at hwt hlen
  rw [cost_optScript] at hlen
  have hw := length_le_lcsLength hws hwt
  omega

/-- Under unit costs, `editDist Costs.unit x y ≤ max |x| |y|`. -/
theorem editDist_unit_le_max_length [DecidableEq α] (x y : List α) :
    editDist Costs.unit x y ≤ max x.length y.length := by
  induction x generalizing y with
  | nil =>
    rw [editDist_nil_left]
    simp only [Costs.unit, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
      List.length_nil, Nat.zero_max, le_refl]
  | cons a x ih =>
    cases y with
    | nil =>
      rw [editDist_nil_right]
      simp only [Costs.unit, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
        List.length_nil, Nat.max_zero, le_refl]
    | cons b y =>
      have h1 := editDist_cons_cons_le Costs.unit a b x y
      have h2 := ih y
      simp only [Costs.unit_sub, List.length_cons] at h1 ⊢
      split_ifs at h1 <;> omega

/-- Under unit costs, any symbol's count changes by at most the script cost. -/
theorem count_le_cost_unit_add_count [DecidableEq α] (s : EditScript α) (c : α) :
    s.src.count c ≤ s.cost Costs.unit + s.tgt.count c ∧
    s.tgt.count c ≤ s.cost Costs.unit + s.src.count c := by
  induction s with
  | nil => simp
  | cons o s ih =>
    cases o with
    | del a =>
      by_cases hac : a = c <;>
        simp [EditOp.src, EditOp.tgt, EditOp.cost, hac] <;> omega
    | ins b =>
      by_cases hbc : b = c <;>
        simp [EditOp.src, EditOp.tgt, EditOp.cost, hbc] <;> omega
    | sub a b =>
      by_cases hab : a = b
      · subst hab; by_cases hac : a = c <;>
          simp [EditOp.src, EditOp.tgt, EditOp.cost, hac] <;> omega
      · by_cases hac : a = c
        · subst hac
          have hbc : b ≠ a := fun h => hab h.symm
          simp [EditOp.src, EditOp.tgt, EditOp.cost, hab, hbc]
          omega
        · by_cases hbc : b = c <;>
            simp [EditOp.src, EditOp.tgt, EditOp.cost, hab, hac, hbc] <;> omega

/-- Under unit costs, `x.count c ≤ editDist Costs.unit x y + y.count c`. -/
theorem count_le_editDist_unit_add_count [DecidableEq α] (c : α) (x y : List α) :
    x.count c ≤ editDist Costs.unit x y + y.count c := by
  have h := (count_le_cost_unit_add_count (optScript Costs.unit x y) c).1
  rwa [src_optScript, tgt_optScript, cost_optScript] at h

/-- Under unit costs, `y.count c ≤ editDist Costs.unit x y + x.count c`. -/
theorem count_le_editDist_unit_add_count_right [DecidableEq α] (c : α) (x y : List α) :
    y.count c ≤ editDist Costs.unit x y + x.count c := by
  have h := (count_le_cost_unit_add_count (optScript Costs.unit x y) c).2
  rwa [src_optScript, tgt_optScript, cost_optScript] at h

/-- Two words over disjoint alphabets have unit-cost edit distance equal to `max |x| |y|`. -/
theorem editDist_unit_eq_max_of_disjoint [DecidableEq α] {x y : List α}
    (hdisj : ∀ c, c ∈ x → c ∉ y) :
    editDist Costs.unit x y = max x.length y.length := by
  have hlcs : lcsLength x y = 0 := by
    obtain ⟨hx, hy, hlen⟩ := lcs_spec x y
    cases h : lcs x y with
    | nil => simpa [h] using hlen.symm
    | cons c cs =>
      exact absurd (hy.subset (h ▸ List.mem_cons_self))
        (hdisj c (hx.subset (h ▸ List.mem_cons_self)))
  have hlo := length_le_editDist_unit_add_lcsLength x y
  have hhi := editDist_unit_le_max_length x y
  omega

end EditScriptLemmas

/-! ### 2. Decision problem `EditDistFin12` and binary encoding `encEditDistFin12` -/

/-- An instance of the edit distance threshold decision problem over alphabet `α`. -/
@[ext]
structure EditDistInstance (α : Type*) where
  /-- The source string. -/
  fst : List α
  /-- The target string. -/
  snd : List α
  /-- The upper threshold on `editDist Costs.unit fst snd`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unit-cost Levenshtein edit distance threshold problem over the fixed 12-symbol alphabet
`Fin 12`: `{inst | editDist Costs.unit inst.fst inst.snd ≤ inst.target}`. -/
def EditDistFin12 : Set (EditDistInstance (Fin 12)) :=
  {inst | editDist Costs.unit inst.fst inst.snd ≤ inst.target}

/-- Membership in `EditDistFin12` unfolds directly to the edit-distance threshold inequality. -/
@[simp, scoped grind =]
theorem mem_EditDistFin12_iff (inst : EditDistInstance (Fin 12)) :
    inst ∈ EditDistFin12 ↔ editDist Costs.unit inst.fst inst.snd ≤ inst.target :=
  Iff.rfl

/-- Binary encoding of `EditDistInstance (Fin 12)` using `encFinEnum (Fin 12)` and `encNat`. -/
enc_structure encEditDistFin12 : EditDistInstance (Fin 12) where
  fst : (encList (encFinEnum (Fin 12))),
  snd : (encList (encFinEnum (Fin 12))),
  target : encNat

/-- Exact bit-length formula for `encEditDistFin12`. -/
theorem length_encEditDistFin12_eq (inst : EditDistInstance (Fin 12)) :
    (encEditDistFin12 inst).length =
      2 * (encList (encFinEnum (Fin 12)) inst.fst).length +
        2 * (encList (encFinEnum (Fin 12)) inst.snd).length +
        2 + inst.target.size := by
  rw [encEditDistFin12_apply, encEditDistFin12Fields, length_encProd, length_encProd,
    length_encNat_eq_size]
  ring

/-- The combined string length is bounded by the encoded length of `EditDistInstance (Fin 12)`. -/
theorem length_fst_add_snd_le_encEditDistFin12 (inst : EditDistInstance (Fin 12)) :
    inst.fst.length + inst.snd.length ≤ (encEditDistFin12 inst).length := by
  rw [length_encEditDistFin12_eq]
  have h1 := length_le_length_encList (encFinEnum (Fin 12)) inst.fst
  have h2 := length_le_length_encList (encFinEnum (Fin 12)) inst.snd
  omega

/-- Every encoded `EditDistInstance (Fin 12)` has length at least `2`. -/
theorem two_le_length_encEditDistFin12 (inst : EditDistInstance (Fin 12)) :
    2 ≤ (encEditDistFin12 inst).length := by
  rw [length_encEditDistFin12_eq]; omega

/-! ### 3. Coordinate, vector, and normalized gadgets over `Fin 12` -/

namespace EditDistReduction

/-- Length `L_v(d) = 11 * d + 7` of each normalized vector gadget at dimension `d`. -/
@[expose, scoped grind =] def vecLen (d : ℕ) : ℕ := 11 * d + 7

/-- Coordinate gadget for vectors from `p.left`. -/
@[expose] def cgA : Bool → List (Fin 12)
  | false => [0, 1]
  | true => [0, 0]

/-- Coordinate gadget for vectors from `p.right`. -/
@[expose] def cgB : Bool → List (Fin 12)
  | false => [0, 2]
  | true => [2, 1]

/-- Vector core concatenating `[3, 3]` separators with per-coordinate gadgets `cg`. -/
@[expose] def vgCore (cg : Bool → List (Fin 12)) : List Bool → List (Fin 12)
  | [] => [3, 3]
  | b :: bs => [3, 3] ++ cg b ++ vgCore cg bs

/-- Left vector core `vgA`. -/
abbrev vgA (u : List Bool) : List (Fin 12) := vgCore cgA u

/-- Right vector core `vgB`. -/
abbrev vgB (v : List Bool) : List (Fin 12) := vgCore cgB v

/-- Normalized left vector gadget of length `11 * d + 7`. -/
@[expose] def nvgA (d : ℕ) (u : List Bool) : List (Fin 12) :=
  List.replicate (5 * d + 3) 4 ++ List.replicate (d + 1) 7 ++ vgA (OV.padVec d u) ++
    List.replicate (d + 1) 8

/-- Normalized right vector gadget of length `11 * d + 7`. -/
@[expose] def nvgB (d : ℕ) (v : List Bool) : List (Fin 12) :=
  List.replicate (d + 1) 7 ++ vgB (OV.padVec d v) ++ List.replicate (d + 1) 8 ++
    List.replicate (5 * d + 3) 4

/-- Dummy block of length `11 * d + 7` disjoint from every `nvgA`. -/
@[expose] def dummyB (d : ℕ) : List (Fin 12) := List.replicate (vecLen d) 6

/-- Padding block `5^(L_v) ++ 9^(3 L_v)` used to flank `fst`. -/
@[expose] def padBlock (d : ℕ) : List (Fin 12) :=
  List.replicate (vecLen d) 5 ++ List.replicate (3 * vecLen d) 9

/-- Outer wrapper `5^(L_v) ++ 10^(L_v) ++ B ++ 11^(L_v)` around a normalized gadget `B`. -/
@[expose] def wrapBlock (d : ℕ) (B : List (Fin 12)) : List (Fin 12) :=
  List.replicate (vecLen d) 5 ++ List.replicate (vecLen d) 10 ++ B ++ List.replicate (vecLen d) 11

@[simp, scoped grind =] theorem cgA_length (a : Bool) : (cgA a).length = 2 := by cases a <;> rfl
@[simp, scoped grind =] theorem cgB_length (b : Bool) : (cgB b).length = 2 := by cases b <;> rfl

@[simp, scoped grind =]
theorem vgCore_length {cg : Bool → List (Fin 12)} (h : ∀ b, (cg b).length = 2) (bs : List Bool) :
    (vgCore cg bs).length = 4 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [vgCore, List.length_append, List.length_cons, List.length_nil, h, ih]; omega

@[simp, scoped grind =]
theorem nvgA_length (d : ℕ) (u : List Bool) : (nvgA d u).length = vecLen d := by
  simp only [nvgA, vecLen, List.length_append, List.length_replicate, vgCore_length cgA_length,
    OV.padVec_length]
  omega

@[simp, scoped grind =]
theorem nvgB_length (d : ℕ) (v : List Bool) : (nvgB d v).length = vecLen d := by
  simp only [nvgB, vecLen, List.length_append, List.length_replicate, vgCore_length cgB_length,
    OV.padVec_length]
  omega

@[simp, scoped grind =]
theorem dummyB_length (d : ℕ) : (dummyB d).length = vecLen d := List.length_replicate

@[simp, scoped grind =]
theorem padBlock_length (d : ℕ) : (padBlock d).length = 4 * vecLen d := by
  simp only [padBlock, List.length_append, List.length_replicate]; omega

@[simp, scoped grind =]
theorem wrapBlock_length (d : ℕ) {B : List (Fin 12)} (hB : B.length = vecLen d) :
    (wrapBlock d B).length = 4 * vecLen d := by
  simp only [wrapBlock, List.length_append, List.length_replicate, hB]; omega

/-- Every symbol of `vgA u` lies in `{0, 1, 3}`. -/
theorem vgA_mem_vals (u : List Bool) {c : Fin 12} (hc : c ∈ vgA u) :
    c = 0 ∨ c = 1 ∨ c = 3 := by
  induction u with
  | nil =>
    simp only [vgCore, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  | cons a u ih =>
    simp only [vgCore, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl) | h) | h
    · right; right; rfl
    · right; right; rfl
    · cases a <;> simp only [cgA, List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> simp
    · exact ih h

/-- Every symbol of `vgB v` lies in `{0, 1, 2, 3}`. -/
theorem vgB_mem_vals (v : List Bool) {c : Fin 12} (hc : c ∈ vgB v) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  induction v with
  | nil =>
    simp only [vgCore, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  | cons b v ih =>
    simp only [vgCore, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl) | h) | h
    · right; right; right; rfl
    · right; right; right; rfl
    · cases b <;> simp only [cgB, List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> simp
    · exact ih h

private theorem editDist_cg (a b : Bool) :
    editDist Costs.unit (cgA a) (cgB b) = if a = true ∧ b = true then 2 else 1 := by
  cases a <;> cases b <;> decide

/-- Completeness for vector cores: orthogonal equal-length vectors have `editDist ≤ d`. -/
theorem editDist_vg_le_of_orthogonal {u v : List Bool} (hlen : u.length = v.length)
    (horth : OV.Orthogonal u v) :
    editDist Costs.unit (vgA u) (vgB v) ≤ u.length := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [vgCore, editDist_unit_self]
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      have h0 : ¬(a = true ∧ b = true) := by
        have := horth 0; simp only [List.getD_cons_zero] at this
        cases a <;> cases b <;> simp_all
      have horth' : OV.Orthogonal u v := fun i => by simpa using horth (i + 1)
      have hstep := editDist_append_le Costs.unit ([3, 3] ++ cgA a) (vgA u)
        ([3, 3] ++ cgB b) (vgB v)
      have hhead := editDist_append_le Costs.unit [3, 3] (cgA a) [3, 3] (cgB b)
      have hcg : editDist Costs.unit (cgA a) (cgB b) = 1 := by rw [editDist_cg, ite_eq_right h0]
      have h3 : editDist Costs.unit ([3, 3] : List (Fin 12)) [3, 3] = 0 := editDist_unit_self _
      have hih := ih hlen' horth'
      change editDist Costs.unit ([3, 3] ++ cgA a ++ vgA u) ([3, 3] ++ cgB b ++ vgB v) ≤
        (a :: u).length
      rw [List.length_cons]
      omega

/-- Compressed right core obtained by deleting the `vgA`-absent symbol `2`. -/
private def vgB' : List Bool → List (Fin 12)
  | [] => [3, 3]
  | b :: bs => [3, 3, if b then 1 else 0] ++ vgB' bs

private theorem filter_ne_two_vgB (v : List Bool) : (vgB v).filter (· ≠ 2) = vgB' v := by
  have hF : (([3, 3] ++ cgB false).filter (· ≠ 2)) = [3, 3, 0] := by decide
  have hT : (([3, 3] ++ cgB true).filter (· ≠ 2)) = [3, 3, 1] := by decide
  induction v with
  | nil => decide
  | cons b v ih =>
    cases b <;>
      simp only [vgCore, vgB', List.filter_append, hF, hT, ih, Bool.false_eq_true, ↓reduceIte]

private theorem vgB'_length (v : List Bool) : (vgB' v).length = 3 * v.length + 2 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    simp only [vgB', List.length_append, List.length_cons, List.length_nil, ih]; omega

private theorem vgB'_count_three (v : List Bool) : (vgB' v).count 3 = 2 * v.length + 2 := by
  induction v with
  | nil => decide
  | cons b v ih =>
    have h0 : ([3, 3, (0 : Fin 12)] : List (Fin 12)).count 3 = 2 := by decide
    have h1 : ([3, 3, (1 : Fin 12)] : List (Fin 12)).count 3 = 2 := by decide
    cases b <;>
      simp only [vgB', List.count_append, h0, h1, ih, List.length_cons, Bool.false_eq_true,
        ↓reduceIte] <;> omega

private theorem vgA_count_three (u : List Bool) : (vgA u).count 3 = 2 * u.length + 2 := by
  induction u with
  | nil => decide
  | cons a u ih =>
    have h3 : ([3, 3] : List (Fin 12)).count 3 = 2 := by decide
    have hF : (cgA false).count 3 = 0 := by decide
    have hT : (cgA true).count 3 = 0 := by decide
    cases a <;>
      simp only [vgCore, List.count_append, h3, hF, hT, ih, List.length_cons] <;> omega

private theorem vgB'_head_three (v : List Bool) : ∃ rest, vgB' v = 3 :: rest := by
  cases v <;> exact ⟨_, rfl⟩

private theorem vgA_head_three_three (u : List Bool) :
    ∃ rest, vgA u = 3 :: 3 :: rest ∧ rest.count 3 = 2 * u.length := by
  cases u with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a u =>
    refine ⟨cgA a ++ vgA u, rfl, ?_⟩
    have h := vgA_count_three (a :: u)
    have h3 : ([3, 3] : List (Fin 12)).count 3 = 2 := by decide
    change ([3, 3] ++ cgA a ++ vgA u).count 3 = 2 * (a :: u).length + 2 at h
    rw [List.append_assoc, List.count_append, h3, List.length_cons] at h
    rw [List.length_cons]
    omega

private theorem orthogonal_of_vgB'_sublist_vgA {u v : List Bool} (hlen : u.length = v.length)
    (hsub : vgB' v <+ vgA u) : OV.Orthogonal u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => intro i; left; simp
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      simp only [vgB', vgCore, List.cons_append, List.nil_append] at hsub
      have h1 : (if b then (1 : Fin 12) else 0) :: vgB' v <+ cgA a ++ vgA u :=
        (hsub.of_cons_cons).of_cons_cons
      have htail : vgB' v <+ vgA u := by
        obtain ⟨rest, hrest⟩ := vgB'_head_three v
        have hsub2 : 3 :: rest <+ cgA a ++ vgA u := hrest ▸ List.sublist_of_cons_sublist h1
        rw [hrest]
        cases a <;>
          exact ((hsub2.of_cons_of_ne (by decide)).of_cons_of_ne (by decide))
      have hih := ih hlen' htail
      have h0 : a = false ∨ b = false := by
        cases a <;> cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          simp only [cgA, ↓reduceIte, List.cons_append, List.nil_append] at h1
          have h2 : (1 : Fin 12) :: vgB' v <+ vgA u :=
            (h1.of_cons_of_ne (by decide)).of_cons_of_ne (by decide)
          obtain ⟨rest, hrest, hcnt⟩ := vgA_head_three_three u
          rw [hrest] at h2
          have h3 : vgB' v <+ rest :=
            List.sublist_of_cons_sublist ((h2.of_cons_of_ne (by decide)).of_cons_of_ne (by decide))
          have hc := h3.count_le 3
          rw [vgB'_count_three, hcnt] at hc
          omega
      intro i
      cases i with
      | zero => simpa using h0
      | succ i => simpa using hih i

/-- Soundness for vector cores: non-orthogonal equal-length vectors have `d + 1 ≤ editDist`. -/
theorem editDist_vg_ge_of_not_orthogonal {u v : List Bool} (hlen : u.length = v.length)
    (hno : ¬OV.Orthogonal u v) :
    u.length + 1 ≤ editDist Costs.unit (vgA u) (vgB v) := by
  have hlcs_eq : lcsLength (vgA u) (vgB v) = lcsLength (vgA u) (vgB' v) := by
    apply le_antisymm
    · refine lcsLength_le_of_forall_sublist fun w hwu hwv => ?_
      have hw2 : w.filter (· ≠ 2) = w := List.filter_eq_self.mpr fun c hc => by
        simp only [ne_eq]
        rcases vgA_mem_vals u (hwu.subset hc) with rfl | rfl | rfl <;> decide
      have hwB' : w <+ vgB' v := by
        rw [← hw2, ← filter_ne_two_vgB]; exact hwv.filter _
      exact length_le_lcsLength hwu hwB'
    · rw [← filter_ne_two_vgB]; exact lcsLength_mono_right List.filter_sublist
  have hlt : lcsLength (vgA u) (vgB' v) < (vgB' v).length := by
    have hle := lcsLength_le_right (vgA u) (vgB' v)
    by_contra hge
    have heq : lcsLength (vgA u) (vgB' v) = (vgB' v).length := by omega
    obtain ⟨h1, h2, h3⟩ := lcs_spec (vgA u) (vgB' v)
    have hsub : vgB' v <+ vgA u := (List.Sublist.eq_of_length h2 (h3.trans heq)) ▸ h1
    exact hno (orthogonal_of_vgB'_sublist_vgA hlen hsub)
  have hbound := length_le_editDist_unit_add_lcsLength (vgA u) (vgB v)
  rw [vgCore_length cgA_length, vgCore_length cgB_length, hlcs_eq] at hbound
  rw [vgB'_length] at hlt
  omega

/-- Completeness for normalized vector gadgets: orthogonal pairs achieve `vecLen d - 1`. -/
theorem editDist_nvg_le_of_orthogonal {d : ℕ} {u v : List Bool} (hu : u.length ≤ d)
    (horth : OV.Orthogonal u v) :
    editDist Costs.unit (nvgA d u) (nvgB d v) ≤ vecLen d - 1 := by
  have horth' : OV.Orthogonal (OV.padVec d u) (OV.padVec d v) :=
    (OV.orthogonal_padVec_iff hu).mpr horth
  have hvg := editDist_vg_le_of_orthogonal (by simp) horth'
  rw [OV.padVec_length] at hvg
  set r4 := List.replicate (5 * d + 3) (4 : Fin 12)
  set r7 := List.replicate (d + 1) (7 : Fin 12)
  set r8 := List.replicate (d + 1) (8 : Fin 12)
  set midA := r7 ++ vgA (OV.padVec d u) ++ r8
  set midB := r7 ++ vgB (OV.padVec d v) ++ r8
  have hmid : editDist Costs.unit midA midB ≤ d := by
    have h1 := editDist_append_le Costs.unit (r7 ++ vgA (OV.padVec d u)) r8
      (r7 ++ vgB (OV.padVec d v)) r8
    have h2 := editDist_append_le Costs.unit r7 (vgA (OV.padVec d u)) r7 (vgB (OV.padVec d v))
    rw [editDist_unit_self] at h1 h2
    dsimp only [midA, midB]
    omega
  have hnvgA : nvgA d u = r4 ++ midA := by simp [nvgA, r4, midA, r7, r8, List.append_assoc]
  have hnvgB : nvgB d v = midB ++ r4 := rfl
  have h1 := editDist_append_le Costs.unit r4 midA [] (midB ++ r4)
  have h2 := editDist_append_le Costs.unit midA [] midB r4
  rw [List.nil_append] at h1; rw [List.append_nil] at h2
  have hdel : editDist Costs.unit r4 [] = 5 * d + 3 := by simp [r4, editDist_nil_right]
  have hins : editDist Costs.unit [] r4 = 5 * d + 3 := by simp [r4, editDist_nil_left]
  rw [hnvgA, hnvgB]; simp only [vecLen]; omega

private theorem nvgMidA_no_four (d : ℕ) (u : List Bool) :
    ∀ c ∈ List.replicate (d + 1) (7 : Fin 12) ++ vgA (OV.padVec d u) ++ List.replicate (d + 1) 8,
      c ≠ 4 := by
  intro c hc
  simp only [List.mem_append, List.mem_replicate] at hc
  rcases hc with (⟨_, rfl⟩ | h) | ⟨_, rfl⟩
  · decide
  · rcases vgA_mem_vals _ h with rfl | rfl | rfl <;> decide
  · decide

private theorem nvgMidB_no_four (d : ℕ) (v : List Bool) :
    ∀ c ∈ List.replicate (d + 1) (7 : Fin 12) ++ vgB (OV.padVec d v) ++ List.replicate (d + 1) 8,
      c ≠ 4 := by
  intro c hc
  simp only [List.mem_append, List.mem_replicate] at hc
  rcases hc with (⟨_, rfl⟩ | h) | ⟨_, rfl⟩
  · decide
  · rcases vgB_mem_vals _ h with rfl | rfl | rfl | rfl <;> decide
  · decide

private theorem nvg_middle_lower {d : ℕ} {u v : List Bool}
    (hno : ¬OV.Orthogonal (OV.padVec d u) (OV.padVec d v))
    {s₁ s₂a s₂b : EditScript (Fin 12)}
    (hs₁_src : s₁.src = List.replicate (5 * d + 3) 4)
    (hs₂_src : s₂a.src ++ s₂b.src =
      List.replicate (d + 1) 7 ++ vgA (OV.padVec d u) ++ List.replicate (d + 1) 8)
    (hs_tgt : s₁.tgt ++ s₂a.tgt =
      List.replicate (d + 1) 7 ++ vgB (OV.padVec d v) ++ List.replicate (d + 1) 8)
    (hs₂b_tgt : s₂b.tgt = List.replicate (5 * d + 3) 4) :
    vecLen d ≤ s₁.cost Costs.unit + s₂a.cost Costs.unit + s₂b.cost Costs.unit := by
  have hc1 : max (5 * d + 3) s₁.tgt.length ≤ s₁.cost Costs.unit := by
    have hdisj := editDist_unit_eq_max_of_disjoint (x := s₁.src) (y := s₁.tgt) fun c hc ht =>
      nvgMidB_no_four d v c (hs_tgt ▸ List.mem_append_left _ ht)
        (List.eq_of_mem_replicate (hs₁_src ▸ hc))
    have := editDist_le_cost Costs.unit s₁; rwa [hdisj, hs₁_src, List.length_replicate] at this
  have hc2b : max s₂b.src.length (5 * d + 3) ≤ s₂b.cost Costs.unit := by
    have hdisj := editDist_unit_eq_max_of_disjoint (x := s₂b.src) (y := s₂b.tgt) fun c hc ht =>
      nvgMidA_no_four d u c (hs₂_src ▸ List.mem_append_right _ hc)
        (List.eq_of_mem_replicate (hs₂b_tgt ▸ ht))
    have := editDist_le_cost Costs.unit s₂b; rwa [hdisj, hs₂b_tgt, List.length_replicate] at this
  have hlenA : s₂a.src.length + s₂b.src.length = 6 * d + 4 := by
    have := congrArg List.length hs₂_src
    simp only [List.length_append, List.length_replicate, vgCore_length cgA_length,
      OV.padVec_length] at this; omega
  have hlenB : s₁.tgt.length + s₂a.tgt.length = 6 * d + 4 := by
    have := congrArg List.length hs_tgt
    simp only [List.length_append, List.length_replicate, vgCore_length cgB_length,
      OV.padVec_length] at this; omega
  by_cases hp : d + 1 ≤ s₁.tgt.length
  · have h7t : s₂a.tgt.count 7 = 0 := by
      rw [List.count_eq_zero]; intro hmem
      have hd := congrArg (List.drop s₁.tgt.length) hs_tgt
      rw [List.drop_left, List.append_assoc, List.drop_append,
        List.drop_eq_nil_of_le (by rw [List.length_replicate]; omega), List.nil_append] at hd
      have hm := List.mem_of_mem_drop (hd ▸ hmem)
      simp only [List.mem_append, List.mem_replicate] at hm
      rcases hm with hv | ⟨_, h78⟩
      · rcases vgB_mem_vals _ hv with h | h | h | h <;> simp at h
      · exact absurd h78 (by decide)
    have h7s := min_le_count_of_append_eq_replicate_prefix
      (by simpa only [List.append_assoc] using hs₂_src)
    have hc2a := (count_le_cost_unit_add_count s₂a 7).1
    simp only [vecLen]; omega
  · by_cases hq : d + 1 ≤ s₂b.src.length
    · have h8s : s₂a.src.count 8 = 0 := by
        rw [List.count_eq_zero]; intro hmem
        have hpreL : (List.replicate (d + 1) (7 : Fin 12) ++ vgA (OV.padVec d u)).length =
            5 * d + 3 := by
          simp only [List.length_append, List.length_replicate, vgCore_length cgA_length,
            OV.padVec_length]; omega
        have ht := congrArg (List.take s₂a.src.length) hs₂_src
        rw [List.take_left, List.take_append_of_le_length (by omega)] at ht
        have hm := List.mem_of_mem_take (ht ▸ hmem)
        simp only [List.mem_append, List.mem_replicate] at hm
        rcases hm with ⟨_, h87⟩ | hu
        · exact absurd h87 (by decide)
        · rcases vgA_mem_vals _ hu with h | h | h <;> simp at h
      have h8t := min_le_count_of_append_eq_replicate_suffix hs_tgt
      have hc2a := (count_le_cost_unit_add_count s₂a 8).2
      simp only [vecLen]; omega
    · have hfiltA := filter_eq_of_replicate_wrap (g₁ := (7 : Fin 12)) (g₂ := 8) (m := d + 1)
        (l := []) (Z := s₂a.src) (r := s₂b.src)
        (fun h => by rcases vgA_mem_vals _ h with h | h | h <;> simp at h)
        (fun h => by rcases vgA_mem_vals _ h with h | h | h <;> simp at h)
        (by simpa only [List.nil_append] using hs₂_src) (by simp) (by omega)
      have hfiltB := filter_eq_of_replicate_wrap (g₁ := (7 : Fin 12)) (g₂ := 8) (m := d + 1)
        (l := s₁.tgt) (Z := s₂a.tgt) (r := [])
        (fun h => by rcases vgB_mem_vals _ h with h | h | h | h <;> simp at h)
        (fun h => by rcases vgB_mem_vals _ h with h | h | h | h <;> simp at h)
        (by simpa only [List.append_nil] using hs_tgt) (by omega) (by simp)
      have hvg := editDist_vg_ge_of_not_orthogonal (by simp) hno
      rw [OV.padVec_length] at hvg
      have hle := (editDist_unit_filter_le (fun c : Fin 12 => decide (c ≠ 7 ∧ c ≠ 8))
        s₂a.src s₂a.tgt).trans (editDist_le_cost Costs.unit s₂a)
      rw [hfiltA, hfiltB] at hle; simp only [vecLen]; omega

/-- Soundness for normalized vector gadgets: non-orthogonal pairs incur cost ≥ `vecLen d`. -/
theorem editDist_nvg_ge_of_not_orthogonal {d : ℕ} {u v : List Bool} (hu : u.length ≤ d)
    (hno : ¬OV.Orthogonal u v) :
    vecLen d ≤ editDist Costs.unit (nvgA d u) (nvgB d v) := by
  have hno' : ¬OV.Orthogonal (OV.padVec d u) (OV.padVec d v) :=
    fun h => hno ((OV.orthogonal_padVec_iff hu).mp h)
  set s := optScript Costs.unit (nvgA d u) (nvgB d v)
  set midA := List.replicate (d + 1) (7 : Fin 12) ++ vgA (OV.padVec d u) ++ List.replicate (d + 1) 8
  set midB := List.replicate (d + 1) (7 : Fin 12) ++ vgB (OV.padVec d v) ++ List.replicate (d + 1) 8
  have hsrc : s.src = List.replicate (5 * d + 3) 4 ++ midA := by
    rw [src_optScript]; simp [nvgA, midA, List.append_assoc]
  obtain ⟨s₁, s₂, -, hs₁_src, hs₂_src, hstgt, hscost⟩ := s.exists_split_src Costs.unit hsrc
  rw [tgt_optScript] at hstgt; rw [cost_optScript] at hscost
  have htgt' : s₁.tgt ++ s₂.tgt = midB ++ List.replicate (5 * d + 3) 4 := hstgt
  by_cases hcross : midB.length < s₁.tgt.length
  · have hlenB : midB.length = 6 * d + 4 := by
      simp only [midB, List.length_append, List.length_replicate, vgCore_length cgB_length,
        OV.padVec_length]; omega
    have hlenA : midA.length = 6 * d + 4 := by
      simp only [midA, List.length_append, List.length_replicate, vgCore_length cgA_length,
        OV.padVec_length]; omega
    have hs₂_tgt_four : ∀ c ∈ s₂.tgt, c = 4 := fun c hc => by
      have hd := congrArg (List.drop s₁.tgt.length) htgt'
      rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hcross.le, List.nil_append] at hd
      exact List.eq_of_mem_replicate (List.mem_of_mem_drop (hd ▸ hc))
    have hc2 : 6 * d + 4 ≤ s₂.cost Costs.unit := by
      have hdisj := editDist_unit_eq_max_of_disjoint (x := s₂.src) (y := s₂.tgt) fun c hc ht =>
        nvgMidA_no_four d u c (show c ∈ midA from hs₂_src ▸ hc) (hs₂_tgt_four c ht)
      have := editDist_le_cost Costs.unit s₂; rw [hdisj, hs₂_src, hlenA] at this; omega
    have hc1 : 6 * d + 4 ≤ s₁.cost Costs.unit := by
      have ht := congrArg (List.take midB.length) htgt'
      rw [List.take_left, List.take_append_of_le_length hcross.le] at ht
      have hsub := (List.take_sublist midB.length s₁.tgt).filter (· ≠ 4)
      rw [ht, List.filter_eq_self.mpr fun c hc => by simpa using nvgMidB_no_four d v c hc] at hsub
      have hle := (editDist_unit_filter_le (· ≠ 4) s₁.src s₁.tgt).trans
        (editDist_le_cost Costs.unit s₁)
      rw [show s₁.src.filter (· ≠ 4) = [] by rw [hs₁_src]; simp, editDist_unit_nil_left] at hle
      have := hsub.length_le; omega
    simp only [vecLen]; omega
  · have hle : s₁.tgt.length ≤ midB.length := not_lt.mp hcross
    have hsplit_tgt : s₂.tgt = midB.drop s₁.tgt.length ++ List.replicate (5 * d + 3) 4 := by
      have hd := congrArg (List.drop s₁.tgt.length) htgt'
      rw [List.drop_left, List.drop_append, Nat.sub_eq_zero_of_le hle, List.drop_zero] at hd
      exact hd
    obtain ⟨s₂a, s₂b, -, hs₂a_tgt, hs₂b_tgt, hs₂_src', hs₂_cost⟩ :=
      exists_split_tgt Costs.unit s₂ hsplit_tgt
    have hs_tgt : s₁.tgt ++ s₂a.tgt = midB := by
      have ht := congrArg (List.take s₁.tgt.length) htgt'
      rw [List.take_left, List.take_append_of_le_length hle] at ht
      rw [hs₂a_tgt]; conv_lhs => arg 1; rw [ht]
      exact List.take_append_drop _ _
    have hlow := nvg_middle_lower hno' hs₁_src (hs₂_src'.trans hs₂_src) hs_tgt hs₂b_tgt
    omega

/-- Every normalized left gadget has edit distance `vecLen d` from `dummyB d`. -/
theorem editDist_nvg_dummy (d : ℕ) (u : List Bool) :
    editDist Costs.unit (nvgA d u) (dummyB d) = vecLen d := by
  have h := editDist_unit_eq_max_of_disjoint (x := nvgA d u) (y := dummyB d) fun c hc hd => by
    have h6 : c = 6 := List.eq_of_mem_replicate hd
    subst h6
    simp only [nvgA, List.mem_append, List.mem_replicate] at hc
    rcases hc with ((⟨_, h⟩ | ⟨_, h⟩) | h) | ⟨_, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rcases vgA_mem_vals _ h with h | h | h <;> exact absurd h (by decide)
    · exact absurd h (by decide)
  rw [h, nvgA_length, dummyB_length, max_self]

end EditDistReduction

end Cslib.Complexity
