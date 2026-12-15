/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep

/-!
# The mix property of contextual languages without choice

A language `L` has the *mix property* [Ehrenfeucht, Păun, and Rozenberg, Section 2.4]
[EhrenfeuchtPaunRozenberg1997] if there is a constant `p` such that whenever some word of `L` has
more than `p` occurrences of `a` and some word of `L` has more than `p` occurrences of `b`, then
`L` contains, for each `n`, a word with at least `n` occurrences of both `a` and `b`.

## Main results

* `Cslib.IsContextualLanguage.hasMixProperty`: every contextual language without choice, in
  either mode, has the mix property (Lemma 2.3).
* `Cslib.Language.not_hasMixProperty_plusUnion`: `a⁺ ∪ b⁺` lacks the mix property, which gives
  Corollary 2.3 again.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- The *mix property* of a language. -/
def HasMixProperty [DecidableEq T] (L : _root_.Language T) : Prop :=
  ∃ p : ℕ, ∀ a b : T, ∀ x ∈ L, ∀ y ∈ L, p < x.count a → p < y.count b →
    ∀ n, ∃ z ∈ L, n ≤ z.count a ∧ n ≤ z.count b

private theorem le_sum_of_mem'' {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

namespace ContextualGrammar

variable [DecidableEq T]

private theorem count_adjoin (c : WordContext T) (a : T) (x : List T) :
    (c.adjoin x).count a = x.count a + (c.left ++ c.right).count a := by
  simp only [WordContext.adjoin, List.count_append]
  omega

/-- A generated word with more occurrences of `a` than the total length of the axioms was
derived using a context containing `a`. -/
theorem count_le_or_exists_context (G : ContextualGrammar T) {m : ContextualMode} (a : T)
    {w : List T} (hw : w ∈ G.language m) :
    w.count a ≤ (G.axioms.map List.length).sum ∨
      ∃ r ∈ G.rules, a ∈ r.context.left ++ r.context.right := by
  refine G.language_ind (P := fun w => w.count a ≤ (G.axioms.map List.length).sum ∨
      ∃ r ∈ G.rules, a ∈ r.context.left ++ r.context.right) ?_ ?_ hw
  · intro x hx
    have := le_sum_of_mem'' (List.mem_map_of_mem (f := List.length) hx)
    exact .inl ((List.count_le_length).trans this)
  · intro u v _ hstep ih
    have key : ∀ r ∈ G.rules, ∀ p x s, u = p ++ x ++ s → v = p ++ r.context.adjoin x ++ s →
        (v.count a ≤ (G.axioms.map List.length).sum ∨
          ∃ r ∈ G.rules, a ∈ r.context.left ++ r.context.right) := by
      intro r hr p x s hu hv
      by_cases ha : a ∈ r.context.left ++ r.context.right
      · exact .inr ⟨r, hr, ha⟩
      · rcases ih with ih | ih
        · left
          have h0 := List.count_eq_zero.mpr ha
          rw [hv]
          rw [hu] at ih
          simp only [List.count_append, count_adjoin] at ih h0 ⊢
          omega
        · exact .inr ih
    cases m with
    | external =>
      obtain ⟨r, hr, -, rfl⟩ := hstep
      exact key r hr [] u [] (by simp) (by simp)
    | internal =>
      obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := G.internalStep_iff.mp hstep
      exact key r hr p x s rfl rfl

end ContextualGrammar

/-- **Lemma 2.3** [EhrenfeuchtPaunRozenberg1997]: every contextual language without choice
(`EC ∪ IC`) has the mix property. -/
theorem IsContextualLanguage.hasMixProperty [DecidableEq T] {m : ContextualMode}
    {L : _root_.Language T} (hL : IsContextualLanguage m (· = ⊤) L) : HasMixProperty L := by
  obtain ⟨G, hG, rfl⟩ := hL
  refine ⟨(G.axioms.map List.length).sum, fun a b x hx y hy hxa hyb n => ?_⟩
  obtain ⟨ra, hra, ha⟩ := (G.count_le_or_exists_context a hx).resolve_left (by omega)
  obtain ⟨rb, hrb, hb⟩ := (G.count_le_or_exists_context b hy).resolve_left (by omega)
  have hstep : ∀ r ∈ G.rules, ∀ u, G.Step m u (r.context.adjoin u) := by
    intro r hr u
    have hext : G.ExternalStep u (r.context.adjoin u) := ⟨r, hr, by rw [hG r hr]; trivial, rfl⟩
    cases m
    exacts [hext, hext.internalStep]
  have hca := List.count_pos_iff.mpr ha
  have hcb := List.count_pos_iff.mpr hb
  induction n with
  | zero => exact ⟨x, hx, Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨z, hz, h1, h2⟩ := ih
    refine ⟨rb.context.adjoin (ra.context.adjoin z),
      G.mem_language_of_step (G.mem_language_of_step hz (hstep ra hra z)) (hstep rb hrb _), ?_, ?_⟩
    · simp only [ContextualGrammar.count_adjoin]
      omega
    · simp only [ContextualGrammar.count_adjoin]
      omega

namespace Language

/-- For `a ≠ b`, `a⁺ ∪ b⁺` lacks the mix property. -/
theorem not_hasMixProperty_plusUnion [DecidableEq T] {a b : T} (hab : a ≠ b) :
    ¬ HasMixProperty (plusUnion a b) := by
  rintro ⟨p, hp⟩
  obtain ⟨z, ⟨k, hz | hz⟩, h1, h2⟩ := hp a b (List.replicate (p + 1) a) ⟨p, .inl rfl⟩
    (List.replicate (p + 1) b) ⟨p, .inr rfl⟩ (by simp) (by simp) 1 <;>
    · subst hz
      simp [List.count_replicate, hab, hab.symm] at h1 h2

/-- **Corollary 2.3** via **Lemma 2.3** [EhrenfeuchtPaunRozenberg1997]: `a⁺ ∪ b⁺` is not a
contextual language without choice, because it lacks the mix property. -/
theorem not_isContextualLanguage_withoutChoice_plusUnion_of_mix (m : ContextualMode) {a b : T}
    (hab : a ≠ b) : ¬ IsContextualLanguage m (· = ⊤) (plusUnion a b) := by
  classical
  exact fun h => not_hasMixProperty_plusUnion hab h.hasMixProperty

end Language

end Cslib
