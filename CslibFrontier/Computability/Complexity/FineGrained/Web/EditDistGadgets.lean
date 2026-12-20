/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import CslibFrontier.Computability.Complexity.FineGrained.Web.OVCommon
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching
import Mathlib.Tactic.Ring

/-!
# Edit-distance gadgets over `Fin 12` for `OV → Edit Distance`

This module provides an original 12-symbol gadget construction over `Fin 12` for the Orthogonal
Vectors to unit-cost Levenshtein Edit Distance reduction
(`CslibFrontier.Computability.Complexity.FineGrained.Web.OVToEditDistance`), motivated by
[Backurs and Indyk][BackursIndyk2015] (not a verbatim formalization of their alphabet-reduction
or exact gadget parameters; see `#3037` and `#18763`):

1. **Guard-block list helpers**: `min_le_count_of_append_eq_replicate_prefix`,
   `filter_eq_of_replicate_wrap`, `filter_infix_of_both_guards`.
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

/-! ### 1. Guard-block list helpers -/

section GuardHelpers

variable {α : Type*}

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

private theorem min_le_count_of_append_eq_replicate_suffix [DecidableEq α] {m : ℕ} {c : α}
    {a b rest : List α} (h : a ++ b = rest ++ List.replicate m c) :
    min m b.length ≤ b.count c := by
  set k := min m b.length
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at hlen
  have hL : (a ++ b).drop (a.length + b.length - k) = b.drop (b.length - k) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1
    omega
  have hR : (rest ++ List.replicate m c).drop (a.length + b.length - k) = List.replicate k c := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_replicate]
    congr 1
    omega
  have hc := (List.drop_sublist (b.length - k) b).count_le c
  rwa [hL.symm.trans ((congrArg (List.drop _) h).trans hR), List.count_replicate_self] at hc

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
      congr 1
      omega
    exact hL.symm.trans ((congrArg (List.drop (l.length + Z.length)) heq).trans hR)
  set P : α → Bool := fun c => decide (c ≠ g₁ ∧ c ≠ g₂)
  have hPg1 : P g₁ = false := by simp [P]
  have hPg2 : P g₂ = false := by simp [P]
  have hBf : B.filter P = B := List.filter_eq_self.mpr fun x hx => by
    simp only [P, decide_eq_true_eq]
    exact ⟨fun h => hB1 (h ▸ hx), fun h => hB2 (h ▸ hx)⟩
  have hf := congrArg (List.filter P) heq
  rw [List.filter_append, List.filter_append, hl_rep, hr_rep] at hf
  simpa only [List.filter_append, List.filter_replicate, hPg1, hPg2, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_nil, hBf] using hf

/-- If an infix `Z` of `g₁^m ++ B ++ g₂^m` contains both distinct guards `g₁, g₂` (neither in `B`),
filtering out `g₁, g₂` from `Z` recovers `B`. -/
theorem filter_infix_of_both_guards [DecidableEq α] (g₁ g₂ : α) (m : ℕ) (hg : g₁ ≠ g₂)
    {B l Z r : List α} (hB1 : g₁ ∉ B) (hB2 : g₂ ∉ B)
    (heq : l ++ Z ++ r = List.replicate m g₁ ++ B ++ List.replicate m g₂)
    (h1 : g₁ ∈ Z) (h2 : g₂ ∈ Z) :
    Z.filter (fun c => decide (c ≠ g₁ ∧ c ≠ g₂)) = B := by
  have hl_lt : l.length < m := by
    by_contra hge
    push Not at hge
    have hL : (l ++ Z ++ r).drop m = l.drop m ++ Z ++ r := by
      rw [List.append_assoc, List.drop_append, Nat.sub_eq_zero_of_le hge, List.drop_zero,
        List.append_assoc]
    have hR : (List.replicate m g₁ ++ B ++ List.replicate m g₂).drop m =
        B ++ List.replicate m g₂ := by
      rw [List.append_assoc, List.drop_left' List.length_replicate]
    have hmem : g₁ ∈ B ++ List.replicate m g₂ := by
      rw [← hR, ← heq, hL]
      exact List.mem_append_left r (List.mem_append_right _ h1)
    rcases List.mem_append.mp hmem with h | h
    · exact hB1 h
    · exact hg (List.eq_of_mem_replicate h)
  have hlr_gt : m + B.length < l.length + Z.length := by
    by_contra hle
    push Not at hle
    have hL : (l ++ Z ++ r).take (m + B.length) =
        l ++ Z ++ r.take (m + B.length - (l.length + Z.length)) := by
      rw [List.take_append, List.length_append,
        List.take_of_length_le (by rw [List.length_append]; omega)]
    have hR : (List.replicate m g₁ ++ B ++ List.replicate m g₂).take (m + B.length) =
        List.replicate m g₁ ++ B := by
      have hlen : (List.replicate m g₁ ++ B).length = m + B.length := by
        rw [List.length_append, List.length_replicate]
      rw [← hlen, List.take_left]
    have hmem : g₂ ∈ List.replicate m g₁ ++ B := by
      rw [← hR, ← heq, hL]
      exact List.mem_append_left _ (List.mem_append_right l h2)
    rcases List.mem_append.mp hmem with h | h
    · exact hg (List.eq_of_mem_replicate h).symm
    · exact hB2 h
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_replicate] at hlen
  exact filter_eq_of_replicate_wrap hB1 hB2 heq hl_lt.le (by omega)

/-- An infix `Z` with fewer than `m` occurrences of separator `c` inside a `c^m`-separated flatMap
either contains no non-`c` symbols or projects (after dropping `c`) to an infix of a single block
`B ∈ Bs`. -/
theorem infix_sep_flatMap [DecidableEq α] (c : α) (m : ℕ) (Bs : List (List α))
    (hBs : ∀ B ∈ Bs, c ∉ B) {l Z r : List α}
    (heq : l ++ Z ++ r = Bs.flatMap (fun B => List.replicate m c ++ B) ++ List.replicate m c)
    (hcnt : Z.count c < m) :
    Z.filter (· ≠ c) = [] ∨ ∃ B ∈ Bs, ∃ l' r', l' ++ Z.filter (· ≠ c) ++ r' = B := by
  induction Bs generalizing l r with
  | nil =>
    left
    rw [List.flatMap_nil, List.nil_append] at heq
    exact List.filter_eq_nil_iff.mpr fun x hx => by
      have hm : x ∈ List.replicate m c := heq ▸ List.mem_append_left r (List.mem_append_right l hx)
      simp [List.eq_of_mem_replicate hm]
  | cons B Bs ih =>
    rw [List.flatMap_cons, List.append_assoc (List.replicate m c ++ B)] at heq
    set rest := Bs.flatMap (fun B => List.replicate m c ++ B) ++ List.replicate m c
    have hdropR : (List.replicate m c ++ B ++ rest).drop (m + B.length) = rest := by
      rw [show m + B.length = (List.replicate m c ++ B).length by simp, List.drop_left]
    by_cases hge : m + B.length ≤ l.length
    · refine (ih (fun B' h => hBs B' (List.mem_cons_of_mem B h))
        (l := l.drop (m + B.length)) (r := r) ?_).imp_right fun ⟨B', hB', h⟩ =>
          ⟨B', List.mem_cons_of_mem B hB', h⟩
      have hL : (l ++ Z ++ r).drop (m + B.length) = l.drop (m + B.length) ++ Z ++ r := by
        rw [List.append_assoc, List.drop_append, Nat.sub_eq_zero_of_le hge, List.drop_zero,
          List.append_assoc]
      exact hL.symm.trans ((congrArg (List.drop _) heq).trans hdropR)
    · obtain ⟨rest', hrest'⟩ : ∃ r', rest = List.replicate m c ++ r' := by
        cases Bs with
        | nil => exact ⟨[], by simp [rest]⟩
        | cons B' Bs' =>
        exact ⟨B' ++ Bs'.flatMap (fun B => List.replicate m c ++ B) ++ List.replicate m c,
          by simp [rest, List.append_assoc]⟩
      by_cases hcross : m + B.length + m ≤ l.length + Z.length
      · exfalso
        have hL : (l ++ Z ++ r).drop (m + B.length) = Z.drop (m + B.length - l.length) ++ r := by
          rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
            List.nil_append, List.drop_append,
            show m + B.length - l.length - Z.length = 0 by omega, List.drop_zero]
        have hmc := min_le_count_of_append_eq_replicate_prefix
          (hL.symm.trans ((congrArg (List.drop _) heq).trans (hdropR.trans hrest')))
        have hdrop_cnt := (List.drop_sublist (m + B.length - l.length) Z).count_le c
        rw [List.length_drop] at hmc
        omega
      · right
        refine ⟨B, List.mem_cons_self, ?_⟩
        have hL : (l ++ Z ++ r).take (m + B.length + m) =
            l ++ Z ++ r.take (m + B.length + m - (l.length + Z.length)) := by
          rw [List.take_append, List.length_append,
            List.take_of_length_le (by rw [List.length_append]; omega)]
        have hpre : (List.replicate m c ++ B ++ rest).take (m + B.length + m) =
            List.replicate m c ++ B ++ List.replicate m c := by
          rw [hrest', ← List.append_assoc (List.replicate m c ++ B),
            ← show (List.replicate m c ++ B ++ List.replicate m c).length = m + B.length + m by
              simp only [List.length_append, List.length_replicate],
            List.take_left]
        have hf := congrArg (List.filter (· ≠ c))
          (hL.symm.trans ((congrArg (List.take _) heq).trans hpre))
        have hBf : B.filter (· ≠ c) = B := List.filter_eq_self.mpr fun x hx =>
          decide_eq_true fun h => hBs B List.mem_cons_self (h ▸ hx)
        simp only [List.filter_append, List.filter_replicate, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, hBf] at hf
        exact ⟨l.filter (· ≠ c),
          (r.take (m + B.length + m - (l.length + Z.length))).filter (· ≠ c), hf⟩

end GuardHelpers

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
@[simp]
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

/-! ### 3. Coordinate, vector, and normalized gadgets over `Fin 12` -/

namespace EditDistReduction

/-- Length `L_v(d) = 11 * d + 7` of each normalized vector gadget at dimension `d`. -/
@[expose] def vecLen (d : ℕ) : ℕ := 11 * d + 7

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

@[simp] theorem cgA_length (a : Bool) : (cgA a).length = 2 := by cases a <;> rfl
@[simp] theorem cgB_length (b : Bool) : (cgB b).length = 2 := by cases b <;> rfl

theorem vgCore_length {cg : Bool → List (Fin 12)} (h : ∀ b, (cg b).length = 2) (bs : List Bool) :
    (vgCore cg bs).length = 4 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [vgCore, List.length_append, List.length_cons, List.length_nil, h, ih]
    omega

@[simp] theorem nvgA_length (d : ℕ) (u : List Bool) : (nvgA d u).length = vecLen d := by
  simp only [nvgA, vecLen, List.length_append, List.length_replicate, vgCore_length cgA_length,
    OV.padVec_length]
  omega

@[simp] theorem nvgB_length (d : ℕ) (v : List Bool) : (nvgB d v).length = vecLen d := by
  simp only [nvgB, vecLen, List.length_append, List.length_replicate, vgCore_length cgB_length,
    OV.padVec_length]
  omega

@[simp] theorem dummyB_length (d : ℕ) : (dummyB d).length = vecLen d := List.length_replicate

@[simp] theorem padBlock_length (d : ℕ) : (padBlock d).length = 4 * vecLen d := by
  simp only [padBlock, List.length_append, List.length_replicate]
  omega

theorem wrapBlock_length (d : ℕ) {B : List (Fin 12)} (hB : B.length = vecLen d) :
    (wrapBlock d B).length = 4 * vecLen d := by
  simp only [wrapBlock, List.length_append, List.length_replicate, hB]
  omega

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
        have := horth 0
        simp only [List.getD_cons_zero] at this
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
    simp only [vgB', List.length_append, List.length_cons, List.length_nil, ih]
    omega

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

private theorem orthogonal_of_vgB'_sublist_vgA {u v : List Bool} (hlen : u.length = v.length)
    (hsub : vgB' v <+ vgA u) : OV.Orthogonal u v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => exact fun _ => Or.inl (by simp)
    | cons _ _ => simp at hlen
  | cons a u ih => cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [vgB', vgCore, List.cons_append, List.nil_append] at hsub
      have h1 : (if b then (1 : Fin 12) else 0) :: vgB' v <+ cgA a ++ vgA u :=
        hsub.of_cons_cons.of_cons_cons
      have htail : vgB' v <+ vgA u := by
        obtain ⟨rest, hrest⟩ : ∃ rest, vgB' v = 3 :: rest := by cases v <;> exact ⟨_, rfl⟩
        have h2 : 3 :: rest <+ cgA a ++ vgA u := hrest ▸ List.sublist_of_cons_sublist h1
        rw [hrest]
        cases a <;> exact (h2.of_cons_of_ne (by decide)).of_cons_of_ne (by decide)
      have hih := ih (by simpa using hlen) htail
      have h0 : a = false ∨ b = false := by
        cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | exfalso
        simp only [cgA, ↓reduceIte, List.cons_append, List.nil_append] at h1
        have h2 : (1 : Fin 12) :: vgB' v <+ vgA u :=
          (h1.of_cons_of_ne (by decide)).of_cons_of_ne (by decide)
        have hdrop : vgA u = 3 :: 3 :: (vgA u).drop 2 := by cases u <;> rfl
        have h3 := List.sublist_of_cons_sublist
          (((hdrop ▸ h2).of_cons_of_ne (by decide)).of_cons_of_ne (by decide))
        have hcnt := congrArg (List.count (3 : Fin 12)) hdrop
        rw [vgA_count_three, List.count_cons_self, List.count_cons_self] at hcnt
        have hc := h3.count_le 3
        rw [vgB'_count_three] at hc
        simp only [List.length_cons] at hlen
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
        rw [← hw2, ← filter_ne_two_vgB]
        exact hwv.filter _
      exact length_le_lcsLength hwu hwB'
    · rw [← filter_ne_two_vgB]
      exact lcsLength_mono_right List.filter_sublist
  have hlt : lcsLength (vgA u) (vgB' v) < (vgB' v).length := by
    have hle := lcsLength_le_right (vgA u) (vgB' v)
    by_contra hge
    obtain ⟨h1, h2, h3⟩ := lcs_spec (vgA u) (vgB' v)
    exact hno (orthogonal_of_vgB'_sublist_vgA hlen
      ((List.Sublist.eq_of_length h2 (by omega)) ▸ h1))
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
  rw [List.nil_append] at h1
  rw [List.append_nil] at h2
  have hdel : editDist Costs.unit r4 [] = 5 * d + 3 := by simp [r4]
  have hins : editDist Costs.unit [] r4 = 5 * d + 3 := by simp [r4]
  rw [hnvgA, hnvgB]
  simp only [vecLen]
  omega

private abbrev nvgMid (cg : Bool → List (Fin 12)) (d : ℕ) (u : List Bool) : List (Fin 12) :=
  List.replicate (d + 1) 7 ++ vgCore cg (OV.padVec d u) ++ List.replicate (d + 1) 8

private theorem nvgMid_length {cg : Bool → List (Fin 12)} (hcg : ∀ b, (cg b).length = 2)
    (d : ℕ) (u : List Bool) : (nvgMid cg d u).length = 6 * d + 4 := by
  simp only [nvgMid, List.length_append, List.length_replicate, vgCore_length hcg, OV.padVec_length]
  omega

private theorem nvgMid_no_four {cg : Bool → List (Fin 12)}
    (hcg : ∀ u c, c ∈ vgCore cg u → c ≠ 4) (d : ℕ) (u : List Bool) :
    ∀ c ∈ nvgMid cg d u, c ≠ 4 := by
  intro c hc
  simp only [nvgMid, List.mem_append, List.mem_replicate] at hc
  rcases hc with (⟨_, rfl⟩ | h) | ⟨_, rfl⟩
  · decide
  · exact hcg _ c h
  · decide

private theorem cost_ge_max_of_disjoint {s : EditScript (Fin 12)}
    (hdisj : ∀ c, c ∈ s.src → c ∉ s.tgt) :
    max s.src.length s.tgt.length ≤ s.cost Costs.unit := by
  have h := editDist_le_cost Costs.unit s
  rwa [editDist_unit_eq_max_of_disjoint hdisj] at h

private theorem vgA_ne_four (u : List Bool) (c : Fin 12) (h : c ∈ vgA u) : c ≠ 4 := by
  rcases vgA_mem_vals u h with rfl | rfl | rfl <;> decide

private theorem vgB_ne_four (v : List Bool) (c : Fin 12) (h : c ∈ vgB v) : c ≠ 4 := by
  rcases vgB_mem_vals v h with rfl | rfl | rfl | rfl <;> decide

private theorem nvg_middle_lower {d : ℕ} {u v : List Bool}
    (hno : ¬OV.Orthogonal (OV.padVec d u) (OV.padVec d v))
    {s₁ s₂a s₂b : EditScript (Fin 12)}
    (hs₁_src : s₁.src = List.replicate (5 * d + 3) 4)
    (hs₂_src : s₂a.src ++ s₂b.src = nvgMid cgA d u)
    (hs_tgt : s₁.tgt ++ s₂a.tgt = nvgMid cgB d v)
    (hs₂b_tgt : s₂b.tgt = List.replicate (5 * d + 3) 4) :
    vecLen d ≤ s₁.cost Costs.unit + s₂a.cost Costs.unit + s₂b.cost Costs.unit := by
  simp only [vecLen]
  have hc1 : max (5 * d + 3) s₁.tgt.length ≤ s₁.cost Costs.unit := by
    simpa only [hs₁_src, List.length_replicate] using cost_ge_max_of_disjoint (s := s₁)
      fun c hc ht => nvgMid_no_four vgB_ne_four d v c (hs_tgt ▸ List.mem_append_left _ ht)
        (List.eq_of_mem_replicate (hs₁_src ▸ hc))
  have hc2b : max s₂b.src.length (5 * d + 3) ≤ s₂b.cost Costs.unit := by
    simpa only [hs₂b_tgt, List.length_replicate] using cost_ge_max_of_disjoint (s := s₂b)
      fun c hc ht => nvgMid_no_four vgA_ne_four d u c (hs₂_src ▸ List.mem_append_right _ hc)
        (List.eq_of_mem_replicate (hs₂b_tgt ▸ ht))
  have hlenA : s₂a.src.length + s₂b.src.length = 6 * d + 4 := by
    simpa only [List.length_append, nvgMid_length cgA_length] using congrArg List.length hs₂_src
  have hlenB : s₁.tgt.length + s₂a.tgt.length = 6 * d + 4 := by
    simpa only [List.length_append, nvgMid_length cgB_length] using congrArg List.length hs_tgt
  have hA78 : ∀ c ∈ vgA (OV.padVec d u), c ≠ 7 ∧ c ≠ 8 := fun c h => by
    rcases vgA_mem_vals _ h with rfl | rfl | rfl <;> decide
  have hB78 : ∀ c ∈ vgB (OV.padVec d v), c ≠ 7 ∧ c ≠ 8 := fun c h => by
    rcases vgB_mem_vals _ h with rfl | rfl | rfl | rfl <;> decide
  by_cases hp : d + 1 ≤ s₁.tgt.length
  · have h7t : s₂a.tgt.count 7 = 0 := List.count_eq_zero.mpr fun hmem => by
      have hd := congrArg (List.drop s₁.tgt.length) hs_tgt
      rw [List.drop_left, nvgMid, List.append_assoc, List.drop_append,
        List.drop_eq_nil_of_le (List.length_replicate.symm ▸ hp), List.nil_append] at hd
      rcases List.mem_append.mp (List.mem_of_mem_drop (hd ▸ hmem)) with hv | h8
      · exact (hB78 _ hv).1 rfl
      · exact absurd (List.eq_of_mem_replicate h8) (by decide)
    have h7s := min_le_count_of_append_eq_replicate_prefix
      (by simpa only [nvgMid, List.append_assoc] using hs₂_src)
    have hc2a := (count_sub_le_editDist_unit (7 : Fin 12) s₂a.src s₂a.tgt).trans
      (editDist_le_cost Costs.unit s₂a)
    omega
  · by_cases hq : d + 1 ≤ s₂b.src.length
    · have h8s : s₂a.src.count 8 = 0 := List.count_eq_zero.mpr fun hmem => by
        have ht := congrArg (List.take s₂a.src.length) hs₂_src
        rw [List.take_left, nvgMid, List.take_append_of_le_length
          (by simp only [List.length_append, List.length_replicate, vgCore_length cgA_length,
            OV.padVec_length]; omega)] at ht
        rcases List.mem_append.mp (List.mem_of_mem_take (ht ▸ hmem)) with h7 | hu
        · exact absurd (List.eq_of_mem_replicate h7) (by decide)
        · exact (hA78 _ hu).2 rfl
      have h8t := min_le_count_of_append_eq_replicate_suffix hs_tgt
      have hc2a := (count_sub_le_editDist_unit (8 : Fin 12) s₂a.tgt s₂a.src).trans
        ((editDist_unit_comm s₂a.tgt s₂a.src).le.trans (editDist_le_cost Costs.unit s₂a))
      omega
    · have hfiltA := filter_eq_of_replicate_wrap (l := []) (fun h => (hA78 _ h).1 rfl)
        (fun h => (hA78 _ h).2 rfl) (by simpa only [nvgMid, List.nil_append] using hs₂_src)
        (by simp) (by omega)
      have hfiltB := filter_eq_of_replicate_wrap (r := []) (fun h => (hB78 _ h).1 rfl)
        (fun h => (hB78 _ h).2 rfl) (by simpa only [nvgMid, List.append_nil] using hs_tgt)
        (by omega) (by simp)
      have hvg := editDist_vg_ge_of_not_orthogonal (by simp) hno
      have hle := (editDist_unit_filter_le (fun c : Fin 12 => decide (c ≠ 7 ∧ c ≠ 8))
        s₂a.src s₂a.tgt).trans (editDist_le_cost Costs.unit s₂a)
      rw [hfiltA, hfiltB] at hle
      rw [OV.padVec_length] at hvg
      omega

/-- Soundness for normalized vector gadgets: non-orthogonal pairs incur cost ≥ `vecLen d`. -/
theorem editDist_nvg_ge_of_not_orthogonal {d : ℕ} {u v : List Bool} (hu : u.length ≤ d)
    (hno : ¬OV.Orthogonal u v) :
    vecLen d ≤ editDist Costs.unit (nvgA d u) (nvgB d v) := by
  have hno' : ¬OV.Orthogonal (OV.padVec d u) (OV.padVec d v) :=
    fun h => hno ((OV.orthogonal_padVec_iff hu).mp h)
  set s := optScript Costs.unit (nvgA d u) (nvgB d v)
  obtain ⟨s₁, s₂, -, hs₁_src, hs₂_src, hstgt, hscost⟩ := s.exists_split_src Costs.unit
    ((src_optScript _ _ _).trans (by simp only [nvgA, nvgMid, List.append_assoc]) :
      s.src = List.replicate (5 * d + 3) 4 ++ nvgMid cgA d u)
  have hstgt : s₁.tgt ++ s₂.tgt = nvgMid cgB d v ++ List.replicate (5 * d + 3) 4 :=
    hstgt.trans (tgt_optScript _ _ _)
  rw [cost_optScript] at hscost
  by_cases hcross : (nvgMid cgB d v).length < s₁.tgt.length
  · have hlenB := nvgMid_length cgB_length d v
    have hlenA := nvgMid_length cgA_length d u
    have hc2 : 6 * d + 4 ≤ s₂.cost Costs.unit := by
      have h := cost_ge_max_of_disjoint (s := s₂) fun c hc ht => by
        have hd := congrArg (List.drop s₁.tgt.length) hstgt
        rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hcross.le,
          List.nil_append] at hd
        exact nvgMid_no_four vgA_ne_four d u c (hs₂_src ▸ hc)
          (List.eq_of_mem_replicate (List.mem_of_mem_drop (hd ▸ ht)))
      rw [hs₂_src, hlenA] at h
      omega
    have hc1 : 6 * d + 4 ≤ s₁.cost Costs.unit := by
      have ht := congrArg (List.take (nvgMid cgB d v).length) hstgt
      rw [List.take_left, List.take_append_of_le_length hcross.le] at ht
      have hsub := (List.take_sublist (nvgMid cgB d v).length s₁.tgt).filter (· ≠ 4)
      rw [ht, List.filter_eq_self.mpr fun c hc => by
        simpa using nvgMid_no_four vgB_ne_four d v c hc] at hsub
      have hle := (editDist_unit_filter_le (· ≠ 4) s₁.src s₁.tgt).trans
        (editDist_le_cost Costs.unit s₁)
      rw [show s₁.src.filter (· ≠ 4) = [] by rw [hs₁_src]; simp, editDist_unit_nil_left] at hle
      have := hsub.length_le
      omega
    simp only [vecLen]
    omega
  · have hle : s₁.tgt.length ≤ (nvgMid cgB d v).length := not_lt.mp hcross
    obtain ⟨s₂a, s₂b, -, hs₂a_tgt, hs₂b_tgt, hs₂_src', hs₂_cost⟩ :=
      s₂.exists_split_tgt Costs.unit (by
        have hd := congrArg (List.drop s₁.tgt.length) hstgt
        rwa [List.drop_left, List.drop_append, Nat.sub_eq_zero_of_le hle, List.drop_zero] at hd)
    have hs_tgt : s₁.tgt ++ s₂a.tgt = nvgMid cgB d v := by
      have ht := congrArg (List.take s₁.tgt.length) hstgt
      rw [List.take_left, List.take_append_of_le_length hle] at ht
      exact (congrArg (· ++ s₂a.tgt) ht).trans (hs₂a_tgt ▸ List.take_append_drop _ _)
    have := nvg_middle_lower hno' hs₁_src (hs₂_src'.trans hs₂_src) hs_tgt hs₂b_tgt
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
