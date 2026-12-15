/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
public import CslibFrontier.Computability.Languages.ScatteredSubword
import Mathlib.Data.Set.Finite.Basic

/-!
# External contextual languages under shuffle

By [Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3, Figure 2][EhrenfeuchtPaunRozenberg1997], none
of the contextual language families is closed under shuffle. For the external families: `{aa}`
and `b⁺` are external contextual languages without choice, but their shuffle `b*ab*ab*` with at
least one `b` contains the words `abᴺa`, which cannot be shortened by removing a bounded prefix and
suffix without losing an `a`.

## Main results

* `Cslib.Language.not_isContextualLanguage_external_shuffle`: `EC` and `ECC` are not closed
  under shuffle.
-/

@[expose] public section

namespace Cslib.Language

variable {T : Type*}

/-- **Theorem 2.3, Figure 2** (shuffle, `EC`, `ECC`) [EhrenfeuchtPaunRozenberg1997]: for
letters `a ≠ b`, the languages `{aa}` and `b⁺` are external contextual languages without choice,
but their shuffle is not an external contextual language with any choice. -/
theorem not_isContextualLanguage_external_shuffle {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (· = ⊤) ({[a, a]} : _root_.Language T) ∧
      IsContextualLanguage .external (· = ⊤) (positivePower b) ∧
      ∀ F : _root_.Language T → Prop, ¬ IsContextualLanguage .external F
        (shuffle {[a, a]} (positivePower b)) := by
  classical
  refine ⟨IsContextualLanguage.of_finite (Set.finite_singleton _),
    isContextualLanguage_withoutChoice_positivePower b .external, fun F hF => ?_⟩
  refine not_hasExternalBoundedStep_of_count (c := a) (k := 2) ?_ ?_ hF.hasExternalBoundedStep
  · rintro w ⟨u, hu, v, ⟨n, rfl⟩, hw⟩
    rw [show u = [a, a] from hu] at hw
    rw [hw.perm.count_eq]
    simp [List.count_replicate, hab.symm]
  · intro N
    refine ⟨a :: List.replicate (N + 1) b ++ [a],
      ⟨[a, a], rfl, List.replicate (N + 1) b, ⟨N, rfl⟩, ?_⟩, ?_, rfl, ?_⟩
    · exact .cons_left a (IsShuffle.append_right [a] _)
    · simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil]
      omega
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]
      rfl

end Cslib.Language
