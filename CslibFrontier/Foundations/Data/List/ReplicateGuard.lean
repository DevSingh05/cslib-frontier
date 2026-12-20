/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Guard-block and repeated-separator list lemmas

Generic `[DecidableEq α]` list lemmas for decomposing factors inside repeated-symbol guard blocks
`List.replicate m g₁ ++ B ++ List.replicate m g₂` and `List.replicate m c`-separated `List.flatMap`
concatenations.

## Main definitions

* `Cslib.ForMathlib.List.sepFlatMap`: concatenate a separator `sep` before each image `f x` and
  once after the last element (`xs.flatMap (fun x => sep ++ f x) ++ sep`).

## Main results

* `Cslib.ForMathlib.List.sepFlatMap_length`, `.mem_sepFlatMap`, `.filter_sepFlatMap`,
  `.count_sepFlatMap`: length, membership, filtering, and multiplicity laws for `sepFlatMap`.
* `Cslib.ForMathlib.List.min_le_count_of_append_eq_replicate_prefix`,
  `Cslib.ForMathlib.List.min_le_count_of_append_eq_replicate_suffix`: lower bounds on symbol
  multiplicity in a prefix or suffix aligned with a `List.replicate m c` block.
* `Cslib.ForMathlib.List.not_mem_of_append_eq_replicate_prefix`: once a prefix covers
  `List.replicate m c` and `c ∉ rest`, the remaining suffix is `c`-free.
* `Cslib.ForMathlib.List.filter_eq_of_replicate_wrap`,
  `Cslib.ForMathlib.List.filter_infix_of_both_guards`: filtering out distinct guard symbols
  `g₁, g₂` from a factor spanning `B` recovers `B`.
* `Cslib.ForMathlib.List.infix_sep_flatMap`: an infix with fewer than `m` copies of a fresh
  separator `c` inside a `c^m`-separated `flatMap` projects to either `[]` or an infix of a single
  block.
-/

public section

namespace Cslib.ForMathlib.List

variable {α β : Type*}

/-- Concatenate separator `sep` before each image `f x` and once after the last element:
`xs.flatMap (fun x => sep ++ f x) ++ sep`. -/
@[expose] def sepFlatMap (sep : List α) (f : β → List α) (xs : List β) : List α :=
  xs.flatMap (fun x => sep ++ f x) ++ sep

@[simp] theorem sepFlatMap_nil (sep : List α) (f : β → List α) :
    sepFlatMap sep f [] = sep := rfl

@[simp] theorem sepFlatMap_cons (sep : List α) (f : β → List α) (x : β) (xs : List β) :
    sepFlatMap sep f (x :: xs) = sep ++ f x ++ sepFlatMap sep f xs := by
  simp [sepFlatMap, List.append_assoc]

/-- Length of `sepFlatMap sep f xs` when every mapped block `f x` has length `k`. -/
theorem sepFlatMap_length (sep : List α) {f : β → List α} {k : ℕ} {xs : List β}
    (hf : ∀ x ∈ xs, (f x).length = k) :
    (sepFlatMap sep f xs).length = (sep.length + k) * xs.length + sep.length := by
  simp only [sepFlatMap, List.length_append, List.length_flatMap]
  have h : (xs.map fun x => sep.length + (f x).length) =
      List.replicate xs.length (sep.length + k) :=
    List.ext_getElem (by simp) fun i hi _ => by simp [hf _ (List.getElem_mem _)]
  rw [h, List.sum_replicate_nat, Nat.mul_comm]

/-- Membership characterization for `sepFlatMap sep f xs`. -/
theorem mem_sepFlatMap {sep : List α} {f : β → List α} {xs : List β} {c : α} :
    c ∈ sepFlatMap sep f xs ↔ c ∈ sep ∨ ∃ x ∈ xs, c ∈ f x := by
  simp only [sepFlatMap, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨x, hx, h | h⟩ | h)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, h⟩
    · exact Or.inl h
  · rintro (h | ⟨x, hx, h⟩)
    · exact Or.inr h
    · exact Or.inl ⟨x, hx, Or.inr h⟩

/-- Filtering commutes with `sepFlatMap`. -/
theorem filter_sepFlatMap (p : α → Bool) (sep : List α) (f : β → List α) (xs : List β) :
    (sepFlatMap sep f xs).filter p = sepFlatMap (sep.filter p) (fun x => (f x).filter p) xs := by
  simp [sepFlatMap, List.filter_append, List.filter_flatMap]

/-- Multiplicity of `c` in `sepFlatMap sep f xs` when `c` does not occur in any block `f x`. -/
theorem count_sepFlatMap [DecidableEq α] (c : α) (sep : List α) {f : β → List α} {xs : List β}
    (hf : ∀ x ∈ xs, (f x).count c = 0) :
    (sepFlatMap sep f xs).count c = sep.count c * xs.length + sep.count c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sepFlatMap_cons, List.count_append, hf x List.mem_cons_self,
      ih fun y hy => hf y (List.mem_cons_of_mem x hy), List.length_cons, Nat.mul_succ]
    omega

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
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_replicate] at hr
  simpa only [List.length_reverse, List.count_reverse] using
    min_le_count_of_append_eq_replicate_prefix hr

/-- If `a ++ b = List.replicate m c ++ rest` with `m ≤ a.length` and `c ∉ rest`, then `c ∉ b`. -/
theorem not_mem_of_append_eq_replicate_prefix {m : ℕ} {c : α} {a b rest : List α}
    (h : a ++ b = List.replicate m c ++ rest) (hm : m ≤ a.length) (hrest : c ∉ rest) :
    c ∉ b := fun hmem => by
  have hd := congrArg (List.drop a.length) h
  rw [List.drop_left, List.drop_append,
    List.drop_eq_nil_of_le (List.length_replicate.symm ▸ hm), List.nil_append] at hd
  exact hrest (List.mem_of_mem_drop (hd ▸ hmem))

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

end Cslib.ForMathlib.List
