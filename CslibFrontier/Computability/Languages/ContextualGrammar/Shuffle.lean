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
* `Cslib.Language.not_isContextualLanguage_external_balancedPower_mul`: `EC` is not closed under
  concatenation.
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

/-- **Theorem 2.3, Figure 2** (concatenation, `EC`) [EhrenfeuchtPaunRozenberg1997]: for
distinct letters `a, b, c`, the languages `{aⁿbⁿ | n ≥ 1}` and `{c}` are external contextual
languages without choice, but their concatenation is not an external contextual language with
any choice: removing a bounded prefix and suffix from `aᵖ⁺¹bᵖ⁺¹c` cannot keep it in the
language. -/
theorem not_isContextualLanguage_external_balancedPower_mul {a b c : T} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    IsContextualLanguage .external (· = ⊤) (balancedPower a b) ∧
      IsContextualLanguage .external (· = ⊤) ({[c]} : _root_.Language T) ∧
      ∀ F : _root_.Language T → Prop, ¬ IsContextualLanguage .external F
        (balancedPower a b * {[c]}) := by
  classical
  refine ⟨isContextualLanguage_external_withoutChoice_balancedPower a b,
    IsContextualLanguage.of_finite (Set.finite_singleton _), fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := hF.hasExternalBoundedStep
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, z, hz, rfl⟩, u, v, hx, hpos, hle⟩ :=
    hp (List.replicate (p + 1) a ++ List.replicate (p + 1) b ++ [c])
      ⟨_, ⟨p, rfl⟩, [c], rfl, rfl⟩ (by simp; omega)
  rw [show z = [c] from hz] at hx
  have hv : v = [] := by
    by_contra hv
    have hc := congrArg (List.count c) hx
    have hlast : v.getLast? = some c := by
      have := congrArg List.getLast? hx
      rw [List.getLast?_append_of_ne_nil _ hv] at this
      simpa using this.symm
    have := List.count_pos_iff.mpr (List.mem_of_getLast? hlast)
    simp [List.count_replicate, hac, hbc] at hc
    omega
  subst hv
  rw [List.append_nil] at hx
  beta_reduce at hx
  simp only [List.append_nil] at hpos hle
  have hu : u = List.replicate u.length a := by
    have := congrArg (List.take u.length) hx
    rw [List.take_left' rfl,
      List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega), List.take_replicate] at this
    rw [Nat.min_eq_left (by omega)] at this
    exact this.symm
  have ha := congrArg (List.count a) hx
  have hb := congrArg (List.count b) hx
  rw [hu] at ha hb
  simp [List.count_replicate, hab, hab.symm] at ha hb
  omega

end Cslib.Language
