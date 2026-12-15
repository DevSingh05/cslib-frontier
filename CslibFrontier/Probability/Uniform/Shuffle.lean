/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform list shuffling

Defines uniform index-permutation shuffling of a finite list (`permuteList`, `shuffleListComp`,
`shuffleList`) together with length, membership, and permutation-invariance laws.

## Main definitions

* `Cslib.Probability.permuteList`: permute a list `xs` by `π : Equiv.Perm (Fin xs.length)`.
* `Cslib.Probability.shuffleListComp`, `Cslib.Probability.shuffleList`: uniformly shuffle a list
  in `ProbComp` and as a `PMF`.

## Main results

* `Cslib.Probability.shuffleList_perm`: `shuffleList` is invariant under `List.Perm`.
* `Cslib.Probability.shuffleList_mem_support`: every supported shuffled list is a permutation of
  `xs`.
-/

public section

namespace Cslib.Probability

open Cslib

/-- Permute a list `xs` by a permutation `π` of its indices. -/
@[expose] def permuteList.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) : List α :=
  List.ofFn fun i : Fin xs.length => xs[π i]

/-- Uniformly shuffle a list `xs` in `ProbComp`. -/
@[expose] noncomputable def shuffleListComp {α : Type} (xs : List α) : ProbComp (List α) := do
  let π ← ProbComp.uniform (Equiv.Perm (Fin xs.length))
  return permuteList xs π

/-- Uniformly shuffle a list `xs` as a `PMF`. -/
@[expose] noncomputable def shuffleList {α : Type} (xs : List α) : PMF (List α) :=
  ProbComp.eval (shuffleListComp xs)

/-- `permuteList xs π` is a permutation of `xs`. -/
theorem permuteList_perm.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) :
    (permuteList xs π).Perm xs := by
  simpa [permuteList, Function.comp_def, List.get_eq_getElem] using π.ofFn_comp_perm xs.get

/-- `permuteList` preserves list length. -/
@[simp] theorem permuteList_length.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) :
    (permuteList xs π).length = xs.length :=
  (permuteList_perm xs π).length_eq

/-- Element membership is invariant under `permuteList`. -/
@[simp] theorem mem_permuteList_iff.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) (a : α) :
    a ∈ permuteList xs π ↔ a ∈ xs :=
  (permuteList_perm xs π).mem_iff

/-- `shuffleList` is the uniform-permutation pushforward of `permuteList`. -/
theorem shuffleList_eq_map {α : Type} (xs : List α) :
    shuffleList xs = (PMF.uniformOfFintype (Equiv.Perm (Fin xs.length))).map (permuteList xs) := by
  simp only [shuffleList, shuffleListComp, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  rfl

private theorem perm_exists_equiv.{u} {α : Type u} {xs ys : List α} (h : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, ys[e i] = xs[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => nomatch i⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := Fin.cases 0 (fun i => (e i).succ)
      invFun := Fin.cases 0 (fun j => (e.symm j).succ)
      left_inv := fun i => by cases i using Fin.cases <;> simp
      right_inv := fun j => by cases j using Fin.cases <;> simp
    }, fun i => by cases i using Fin.cases with
      | zero => rfl
      | succ i => exact he i⟩
  | swap x y l =>
    let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    refine ⟨Equiv.swap i0 i1, fun ⟨k, hk⟩ => ?_⟩
    rcases k with _ | _ | k
    · simp [i0, i1, Equiv.swap_apply_left]
    · simp [i0, i1, Equiv.swap_apply_right]
    · have hne0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i0 := by simp [i0]
      have hne1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i1 := by simp [i1]
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁
    obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (h₂ (e₁ i)).trans (h₁ i)⟩

/-- Uniformly shuffling two permutations of the same list yields the same `PMF`. -/
theorem shuffleList_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    shuffleList xs = shuffleList ys := by
  obtain ⟨e, he⟩ := perm_exists_equiv h
  have hlen : xs.length = ys.length := h.length_eq
  let f : Fin xs.length ≃ Fin ys.length := finCongr hlen
  let σe : Equiv.Perm (Fin ys.length) ≃ Equiv.Perm (Fin xs.length) :=
    { toFun := fun π => f.trans (π.trans e.symm)
      invFun := fun σ => f.symm.trans (σ.trans e)
      left_inv := fun π => by ext i; simp
      right_inv := fun σ => by ext i; simp }
  rw [shuffleList_eq_map, shuffleList_eq_map]
  symm
  relabel_uniform σe with π
  refine List.ext_getElem (by simp [permuteList, hlen]) fun i hi₁ hi₂ => ?_
  simp only [permuteList, List.getElem_ofFn, σe, f, Equiv.coe_fn_mk, Equiv.trans_apply,
    finCongr_apply]
  have hi' : i < ys.length := by
    rw [permuteList_length] at hi₁
    exact hi₁
  have h1 := he (e.symm (π ⟨i, hi'⟩))
  simpa only [Equiv.apply_symm_apply, Fin.cast_mk] using h1

/-- Every list in the support of `shuffleList xs` is a permutation of `xs`. -/
theorem shuffleList_mem_support {α : Type} {xs ys : List α}
    (h : ys ∈ (shuffleList xs).support) :
    ys.Perm xs := by
  rw [shuffleList_eq_map, PMF.mem_support_map_iff] at h
  obtain ⟨π, -, rfl⟩ := h
  exact permuteList_perm xs π

end Cslib.Probability
