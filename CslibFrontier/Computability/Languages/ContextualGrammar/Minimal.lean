/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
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

end Cslib
