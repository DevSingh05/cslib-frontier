/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
import Mathlib.Data.Set.Finite.List
import Mathlib.Basic.Finite.Prod

/-!
# The external bounded step property

A language `L` has the *external bounded step* (EBS) property [Ehrenfeucht, Păun, and Rozenberg,
Section 2.4][EhrenfeuchtPaunRozenberg1997] if there is a constant `p` such that every `x ∈ L`
with `|x| > p` is `x = uyv` for some `y ∈ L` and `0 < |uv| ≤ p`.

## Main results

* `Cslib.IsContextualLanguage.hasExternalBoundedStep`: every external contextual language with
  choice has the EBS property.
* `Cslib.isContextualLanguage_external_iff_hasExternalBoundedStep`: over a finite alphabet, a
  language is an external contextual language with arbitrary choice (`ECC`) iff it has the EBS
  property (Lemma 2.1).
* `Cslib.Language.not_isContextualLanguage_external_abPlusA`,
  `Cslib.Language.not_isContextualLanguage_external_twoB`: `ab⁺a ∉ ECC` (Corollary 2.2) and
  `a*ba*ba* ∉ ECC` (Corollary 2.5).
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- The *external bounded step* property of a language. -/
def HasExternalBoundedStep (L : Language T) : Prop :=
  ∃ p : ℕ, ∀ x ∈ L, p < x.length →
    ∃ y ∈ L, ∃ u v : List T, x = u ++ y ++ v ∧ 0 < (u ++ v).length ∧ (u ++ v).length ≤ p

private theorem le_sum_of_mem' {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- **Lemma 2.1, "only if" part** [EhrenfeuchtPaunRozenberg1997]: every external contextual
language with choice has the EBS property. -/
theorem IsContextualLanguage.hasExternalBoundedStep {F : Language T → Prop} {L : Language T}
    (h : IsContextualLanguage .external F L) : HasExternalBoundedStep L := by
  obtain ⟨G, -, rfl⟩ := h
  set p := (G.axioms.map List.length).sum +
    (G.rules.map fun r => (r.context.left ++ r.context.right).length).sum with hp
  refine ⟨p, fun x hx => ?_⟩
  refine G.language_ind (P := fun x => p < x.length → ∃ y ∈ G.language .external,
    ∃ u v : List T, x = u ++ y ++ v ∧ 0 < (u ++ v).length ∧ (u ++ v).length ≤ p) ?_ ?_ hx
  · intro a ha hlen
    have := le_sum_of_mem' (List.mem_map_of_mem (f := List.length) ha)
    omega
  · intro u v hu hstep ih hlen
    obtain ⟨r, hr, -, rfl⟩ := hstep
    have hc := le_sum_of_mem'
      (List.mem_map_of_mem (f := fun r : ContextualRule T =>
        (r.context.left ++ r.context.right).length) hr)
    by_cases he : (r.context.left ++ r.context.right).length = 0
    · obtain ⟨hl, hr'⟩ : r.context.left = [] ∧ r.context.right = [] := by simpa using he
      have hv : r.context.adjoin u = u := by simp [WordContext.adjoin, hl, hr']
      rw [hv] at hlen ⊢
      exact ih hlen
    · exact ⟨u, hu, r.context.left, r.context.right, rfl, by omega, by omega⟩

/-- **Lemma 2.1** [EhrenfeuchtPaunRozenberg1997]: over a finite alphabet, a language is an
external contextual language with arbitrary choice iff it has the EBS property. -/
theorem isContextualLanguage_external_iff_hasExternalBoundedStep [Finite T] {L : Language T} :
    IsContextualLanguage .external (fun _ => True) L ↔ HasExternalBoundedStep L := by
  classical
  refine ⟨IsContextualLanguage.hasExternalBoundedStep, fun ⟨p, hp⟩ => ?_⟩
  -- Axioms: the words of `L` of length at most `p`.
  have hB : {x : List T | x ∈ L ∧ x.length ≤ p}.Finite :=
    (Set.finite_coe_iff.mp (List.finite_length_le T p)).subset fun _ hx => hx.2
  -- Contexts: all `u$v` with `0 < |uv| ≤ p`.
  have hC : {c : WordContext T | 0 < (c.left ++ c.right).length ∧
      (c.left ++ c.right).length ≤ p}.Finite := by
    have : Finite {l : List T | l.length ≤ p} := (List.finite_length_le T p).to_subtype
    let f : {c : WordContext T | 0 < (c.left ++ c.right).length ∧
        (c.left ++ c.right).length ≤ p} →
        {l : List T | l.length ≤ p} × {l : List T | l.length ≤ p} := fun c =>
      (⟨c.val.left, by
          have := c.property.2
          simp only [List.length_append] at this
          change _ ≤ p
          omega⟩,
        ⟨c.val.right, by
          have := c.property.2
          simp only [List.length_append] at this
          change _ ≤ p
          omega⟩)
    have hinj : Function.Injective f := by
      rintro ⟨⟨l₁, r₁⟩, _⟩ ⟨⟨l₂, r₂⟩, _⟩ h
      simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have := Finite.of_injective f hinj
    exact Set.toFinite _
  let G : ContextualGrammar T :=
    ⟨hB.toFinset.toList, hC.toFinset.toList.map fun c => ⟨{x | c.adjoin x ∈ L}, c⟩⟩
  refine ⟨G, fun _ _ => trivial, ?_⟩
  ext x
  constructor
  · intro hx
    refine G.language_ind (fun a ha => ?_) (fun u v _ hstep _ => ?_) hx
    · simp only [G, Finset.mem_toList, Set.Finite.mem_toFinset] at ha
      exact ha.1
    · obtain ⟨r, hr, hu, rfl⟩ := hstep
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
      exact hu
  · intro hx
    induction hlen : x.length using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases hxp : x.length ≤ p
      · exact G.mem_language_of_mem_axioms
          (by simp only [G, Finset.mem_toList, Set.Finite.mem_toFinset]; exact ⟨hx, hxp⟩)
      · obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp x hx (by omega)
        have hyl : y.length < n := by
          rw [← hlen]
          simp only [List.length_append] at hpos ⊢
          omega
        have hyG := ih _ hyl y hy rfl
        refine G.mem_language_of_step hyG ⟨⟨{x | (⟨u, v⟩ : WordContext T).adjoin x ∈ L}, ⟨u, v⟩⟩,
          List.mem_map.mpr ⟨⟨u, v⟩, ?_, rfl⟩, ?_, rfl⟩
        · simp only [Finset.mem_toList, Set.Finite.mem_toFinset]
          exact ⟨hpos, hle⟩
        · exact hx

namespace Language

/-- If every word of `L` contains `c` equally often, and `L` contains arbitrarily long words
beginning and ending with `c`, then `L` lacks the EBS property. -/
theorem not_hasExternalBoundedStep_of_count [DecidableEq T] {L : _root_.Language T} {c : T}
    {k : ℕ} (hcount : ∀ y ∈ L, y.count c = k)
    (hlong : ∀ N, ∃ x ∈ L, N < x.length ∧ x.head? = some c ∧ x.getLast? = some c) :
    ¬ HasExternalBoundedStep L := by
  rintro ⟨p, hp⟩
  obtain ⟨x, hx, hlen, hhead, hlast⟩ := hlong p
  obtain ⟨y, hy, u, v, rfl, hpos, -⟩ := hp x hx hlen
  have hc := hcount _ hx
  rw [List.count_append, List.count_append, hcount y hy] at hc
  have hu : u = [] := by
    rcases u with _ | ⟨d, u⟩
    · rfl
    · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.count_cons_self] at hc
      omega
  have hv : v = [] := by
    by_contra hv
    rw [List.getLast?_append_of_ne_nil _ hv] at hlast
    have := List.count_pos_iff.mpr (List.mem_of_getLast? hlast)
    omega
  subst hu hv
  simp at hpos

/-- `ab⁺a`, for letters `a ≠ b`. -/
def abPlusA (a b : T) : _root_.Language T := {w | ∃ n, w = a :: List.replicate (n + 1) b ++ [a]}

/-- `a*ba*ba*`. -/
def twoB (a b : T) : _root_.Language T :=
  {w | ∃ i j k, w = List.replicate i a ++ b :: List.replicate j a ++ b :: List.replicate k a}

/-- **Corollary 2.2** [EhrenfeuchtPaunRozenberg1997]: `ab⁺a` is not an external contextual
language with choice (it lacks the EBS property). -/
theorem not_isContextualLanguage_external_abPlusA {F : _root_.Language T → Prop} {a b : T}
    (hab : a ≠ b) : ¬ IsContextualLanguage .external F (abPlusA a b) := by
  classical
  intro h
  refine not_hasExternalBoundedStep_of_count (c := a) (k := 2) ?_ ?_ h.hasExternalBoundedStep
  · rintro _ ⟨n, rfl⟩
    simp [List.count_replicate, Ne.symm hab]
  · intro N
    refine ⟨_, ⟨N, rfl⟩, by simp only [List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]; omega, rfl, ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

/-- **Corollary 2.5** [EhrenfeuchtPaunRozenberg1997]: `a*ba*ba*` is not an external contextual
language with choice. The Handbook derives this from Lemma 2.6; we use the EBS property. -/
theorem not_isContextualLanguage_external_twoB {F : _root_.Language T → Prop} {a b : T}
    (hab : a ≠ b) : ¬ IsContextualLanguage .external F (twoB a b) := by
  classical
  intro h
  refine not_hasExternalBoundedStep_of_count (c := b) (k := 2) ?_ ?_ h.hasExternalBoundedStep
  · rintro _ ⟨i, j, k, rfl⟩
    simp [List.count_replicate, hab]
  · intro N
    refine ⟨b :: List.replicate N a ++ [b], ⟨0, N, 0, by simp⟩, by
      simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
      omega, rfl, ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

end Language

end Cslib
