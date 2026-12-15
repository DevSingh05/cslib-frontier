/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
import Mathlib.Data.Set.Finite.List

/-!
# Factor-minimal words of external contextual languages

For a language `L`, `Min₀(L)` [Ehrenfeucht, Păun, and Rozenberg, Section 2.4]
[EhrenfeuchtPaunRozenberg1997] is the set of words of `L` none of whose proper factors (subwords)
belongs to `L`.

## Main results

* `Cslib.ContextualGrammar.mem_axioms_or_exists_properFactor`: every word of an external
  contextual language is an axiom or has a proper factor in the language.
* `Cslib.IsContextualLanguage.finite_minZero`: `Min₀(L)` is finite for every external contextual
  language `L` with choice (Lemma 2.6, case `i = 0`).
* `Cslib.Language.not_isContextualLanguage_external_twoB_of_minZero`: `a*ba*ba* ∉ ECC`, because
  `Min₀(a*ba*ba*) ⊇ ba*b` is infinite (Corollary 2.5).
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- `Min₀(L)`: the words of `L` without a proper factor in `L`. -/
def Language.minZero (L : _root_.Language T) : _root_.Language T :=
  {x | x ∈ L ∧ ∀ y ∈ L, y <:+: x → y = x}

namespace ContextualGrammar

/-- Every word generated externally is an axiom or has a proper factor that is also generated. -/
theorem mem_axioms_or_exists_properFactor (G : ContextualGrammar T) {w : List T}
    (hw : w ∈ G.language .external) :
    w ∈ G.axioms ∨ ∃ y ∈ G.language .external, y <:+: w ∧ y ≠ w := by
  refine G.language_ind (P := fun w => w ∈ G.axioms ∨
    ∃ y ∈ G.language .external, y <:+: w ∧ y ≠ w) (fun a ha => .inl ha) ?_ hw
  rintro u v hu ⟨r, hr, -, rfl⟩ ih
  by_cases he : r.context.left ++ r.context.right = []
  · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
    have : r.context.adjoin u = u := by simp [WordContext.adjoin, hl, hr']
    rw [this]
    exact ih
  · refine .inr ⟨u, hu, ⟨r.context.left, r.context.right, rfl⟩, fun h => he ?_⟩
    have := congrArg List.length h
    simp only [WordContext.adjoin, List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by simp only [List.length_append]; omega)

end ContextualGrammar

/-- **Lemma 2.6, case `i = 0`** [EhrenfeuchtPaunRozenberg1997]: for every external contextual
language with choice, the set `Min₀(L)` of words without a proper factor in `L` is finite; it
is contained in the set of axioms of any generating grammar. -/
theorem IsContextualLanguage.finite_minZero {F : _root_.Language T → Prop}
    {L : _root_.Language T} (hL : IsContextualLanguage .external F L) :
    Set.Finite (α := List T) (Language.minZero L) := by
  obtain ⟨G, -, rfl⟩ := hL
  refine (List.finite_toSet G.axioms).subset fun x ⟨hx, hmin⟩ => ?_
  rcases G.mem_axioms_or_exists_properFactor hx with hax | ⟨y, hy, hyx, hne⟩
  · exact hax
  · exact absurd (hmin y hy hyx) hne

namespace Language

/-- For `a ≠ b`, the words `baⁿb` have no proper factor in `a*ba*ba*`, so `Min₀(a*ba*ba*)` is
infinite. -/
theorem infinite_minZero_twoB {a b : T} (hab : a ≠ b) :
    Set.Infinite (α := List T) (minZero (twoB a b)) := by
  classical
  let f : ℕ → List T := fun n => b :: List.replicate n a ++ [b]
  have hcount : ∀ y ∈ twoB a b, y.count b = 2 := by
    rintro _ ⟨i, j, k, rfl⟩
    simp [List.count_replicate, hab]
  have hmem : ∀ n, f n ∈ minZero (twoB a b) := by
    intro n
    have hfn : f n ∈ twoB a b := ⟨0, n, 0, by simp [f]⟩
    refine ⟨hfn, fun y hy ⟨s, t, hst⟩ => ?_⟩
    have h2 := hcount _ hfn
    rw [← hst, List.count_append, List.count_append, hcount y hy] at h2
    have hs : s = [] := by
      rcases s with _ | ⟨d, s⟩
      · rfl
      · have : d = b := by
          have := congrArg List.head? hst
          simpa [f] using this
        subst this
        simp only [List.count_cons_self] at h2
        omega
    have ht : t = [] := by
      by_contra ht
      obtain ⟨t', e, rfl⟩ : ∃ t' e, t = t' ++ [e] := by
        rcases List.eq_nil_or_concat t with h | ⟨t', e, h⟩
        · exact absurd h ht
        · exact ⟨t', e, by rw [h, List.concat_eq_append]⟩
      have : e = b := by
        have h3 : (s ++ y ++ t') ++ [e] = (b :: List.replicate n a) ++ [b] := by
          simpa only [List.append_assoc] using hst
        exact List.head_eq_of_cons_eq (List.append_inj' h3 rfl).2
      subst this
      simp only [List.count_append, List.count_singleton_self] at h2
      omega
    simpa [hs, ht] using hst
  refine Set.infinite_of_injective_forall_mem (f := f) (fun n k hnk => ?_) hmem
  simpa [f] using congrArg List.length hnk

/-- **Corollary 2.5** via **Lemma 2.6** [EhrenfeuchtPaunRozenberg1997]: for `a ≠ b`,
`a*ba*ba*` is not an external contextual language with any choice, because `Min₀(a*ba*ba*)`
contains all the words `baⁿb`. -/
theorem not_isContextualLanguage_external_twoB_of_minZero {F : _root_.Language T → Prop}
    {a b : T} (hab : a ≠ b) : ¬ IsContextualLanguage .external F (twoB a b) :=
  fun h => infinite_minZero_twoB hab h.finite_minZero

end Language

end Cslib
