/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Emptiness and finiteness of contextual languages

[Ehrenfeucht, Păun, and Rozenberg, Section 2.7][EhrenfeuchtPaunRozenberg1997] decide emptiness
and finiteness of contextual languages by simple syntactic criteria.

## Main results

* `Cslib.ContextualGrammar.language_nonempty_iff`: a contextual grammar generates a nonempty
  language iff it has an axiom (Lemma 2.14).
* `Cslib.ContextualGrammar.language_withoutChoice_infinite_iff`: a contextual grammar without
  choice generates an infinite language, in either mode, iff it has an axiom and a nonempty
  context (Lemma 2.15).
-/

@[expose] public section

namespace Cslib

namespace ContextualGrammar

variable {T : Type*}

/-- **Lemma 2.14** [EhrenfeuchtPaunRozenberg1997]: the language of a contextual grammar is
nonempty iff the grammar has an axiom. -/
theorem language_nonempty_iff (G : ContextualGrammar T) (m : ContextualMode) :
    (G.language m).Nonempty ↔ G.axioms ≠ [] := by
  constructor
  · rintro ⟨w, a, ha, -⟩
    exact List.ne_nil_of_mem ha
  · intro h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨a, G.mem_language_of_mem_axioms ha⟩

/-- **Lemma 2.15** (`IC`, `EC`) [EhrenfeuchtPaunRozenberg1997]: a contextual grammar without
choice generates an infinite language, in either derivation mode, iff it has an axiom and a
nonempty context. -/
theorem language_withoutChoice_infinite_iff (B : List (List T)) (C : List (WordContext T))
    (m : ContextualMode) :
    ((withoutChoice B C).language m).Infinite ↔
      B ≠ [] ∧ ∃ c ∈ C, c.left ++ c.right ≠ [] := by
  set G := withoutChoice B C with hGdef
  constructor
  · intro hinf
    refine ⟨fun hB => ?_, ?_⟩
    · have : ¬ (G.language m).Nonempty := by
        rw [language_nonempty_iff]
        simpa [hGdef, withoutChoice] using hB
      exact this hinf.nonempty
    · by_contra hcon
      push Not at hcon
      refine hinf ((List.finite_toSet B).subset fun w hw => ?_)
      rcases G.mem_axioms_or_exists_context hw with hax | ⟨r, hr, hne, -⟩
      · exact hax
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
        exact absurd (hcon c hc) hne
  · rintro ⟨hB, c, hc, hne⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hB
    have hr : ContextualRule.unrestricted c ∈ G.rules := List.mem_map_of_mem hc
    have hstep : ∀ u, G.Step m u (c.adjoin u) := by
      intro u
      have hext : G.ExternalStep u (c.adjoin u) := ⟨_, hr, trivial, rfl⟩
      cases m
      exacts [hext, hext.internalStep]
    let f : ℕ → List T := fun n => c.adjoin^[n] a
    have hmem : ∀ n, f n ∈ G.language m := by
      intro n
      induction n with
      | zero => exact G.mem_language_of_mem_axioms ha
      | succ n ih =>
        simp only [f, Function.iterate_succ_apply']
        exact G.mem_language_of_step ih (hstep _)
    have hlen : ∀ n, (f n).length = a.length + n * (c.left ++ c.right).length := by
      intro n
      induction n with
      | zero => simp [f]
      | succ n ih =>
        simp only [f, Function.iterate_succ_apply'] at ih ⊢
        simp only [WordContext.adjoin, List.length_append] at ih ⊢
        rw [ih, Nat.succ_mul]
        omega
    have hpos := List.length_pos_iff.mpr hne
    refine Set.infinite_of_injective_forall_mem (f := f) (fun n k hnk => ?_) hmem
    have := congrArg List.length hnk
    rw [hlen, hlen] at this
    exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

end ContextualGrammar

end Cslib
