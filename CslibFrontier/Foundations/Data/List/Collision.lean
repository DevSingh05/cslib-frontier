/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Function

/-!
# First-pair collision search on a list

Computable search for a pair of distinct list elements having equal image under a function `f`.
When `Cslib.ForMathlib.List.findCollision f xs` returns `some (a, b)`, both elements belong to
`xs`, differ, and satisfy `f a = f b`. It returns `none` if and only if `f` is injective on
`{x | x ∈ xs}`.

## Main definitions

* `Cslib.ForMathlib.List.findCollision`: computable first-pair collision finder on a list.

## Main results

* `Cslib.ForMathlib.List.findCollision_some`: any returned pair is a genuine collision of distinct
  list elements.
* `Cslib.ForMathlib.List.findCollision_eq_none_iff`: returning `none` is equivalent to
  `Set.InjOn f {x | x ∈ xs}`.
-/

public section

namespace Cslib.ForMathlib.List

variable {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]

/-- Computable first-pair collision finder: scans `xs` for distinct elements `a ≠ b` with
`f a = f b`. -/
@[expose] def findCollision (f : α → β) : List α → Option (α × α)
  | [] => none
  | x :: xs =>
    match xs.find? (fun y => decide (y ≠ x ∧ f y = f x)) with
    | some y => some (x, y)
    | none => findCollision f xs

/-- Any pair returned by `Cslib.ForMathlib.List.findCollision f xs` is a genuine collision of
distinct elements. -/
theorem findCollision_some {f : α → β} {xs : List α} {a b : α}
    (h : findCollision f xs = some (a, b)) :
    a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ f a = f b := by
  induction xs with
  | nil => exact nomatch h
  | cons x xs ih =>
    cases hfind : xs.find? (fun y => decide (y ≠ x ∧ f y = f x)) with
    | some y =>
      simp only [findCollision, hfind, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem x (List.mem_of_find?_eq_some hfind),
        hpred.1.symm, hpred.2.symm⟩
    | none =>
      simp only [findCollision, hfind] at h
      obtain ⟨ha, hb, hne, heq⟩ := ih h
      exact ⟨List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, hne, heq⟩

/-- `Cslib.ForMathlib.List.findCollision f xs` returns `none` if and only if `f` is injective on
`{x | x ∈ xs}`. -/
theorem findCollision_eq_none_iff {f : α → β} {xs : List α} :
    findCollision f xs = none ↔ Set.InjOn f {x | x ∈ xs} := by
  refine ⟨?_, fun hinj => ?_⟩
  · induction xs with
    | nil => exact fun _ _ ha => False.elim (List.not_mem_nil ha)
    | cons x xs ih =>
      intro h a ha b hb hfab
      cases hfind : xs.find? (fun y => decide (y ≠ x ∧ f y = f x)) with
      | some _ => simp only [findCollision, hfind, reduceCtorEq] at h
      | none =>
        simp only [findCollision, hfind] at h
        have hnone := List.find?_eq_none.mp hfind
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact Decidable.byContradiction fun hne =>
            hnone b hb' (decide_eq_true ⟨Ne.symm hne, hfab.symm⟩)
        · exact Decidable.byContradiction fun hne => hnone a ha' (decide_eq_true ⟨hne, hfab⟩)
        · exact ih h ha' hb' hfab
  · cases h : findCollision f xs with
    | none => rfl
    | some _ =>
      obtain ⟨ha, hb, hne, heq⟩ := findCollision_some h
      exact (hne (hinj ha hb heq)).elim

private example :
    findCollision (fun n : ℕ => n % 3) [] = none ∧
    findCollision (fun n : ℕ => n % 3) [0, 1, 2] = none ∧
    findCollision (fun n : ℕ => n % 3) [1, 1, 2] = none ∧
    findCollision (fun n : ℕ => n % 3) [1, 2, 4] = some (1, 4) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Cslib.ForMathlib.List
