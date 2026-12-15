/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.RegularIntersection
public import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.Lattice

/-!
# Contextual grammars with one-sided contexts

Section 4.2 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997] considers
grammars whose contexts are all of the form `$v` (right contexts). An external grammar of this kind
with regular selectors generates a regular language: a finite automaton reads the axiom and then the
adjoined contexts from left to right, tracking the left quotients of all selectors by the prefix
read so far, which decides whether the next context may be adjoined.

## Main results

* `Cslib.ContextualGrammar.isRegular_language_external_of_isRightSided`: `rECC(REG) ⊆ REG`
  (Theorem 4.3, item 4).
* `Cslib.Language.abPlusA_isRegular_not_mem_rightSided`: the inclusion is strict.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace ContextualGrammar

/-- All contexts of the grammar are right contexts `$v`. -/
def IsRightSided (G : ContextualGrammar T) : Prop :=
  ∀ r ∈ G.rules, r.context.left = []

open Automata Acceptor in
/-- **Theorem 4.3, item 4** (`rECC(REG) ⊆ REG`) [EhrenfeuchtPaunRozenberg1997]: an external
contextual grammar with regular selectors and right contexts only generates a regular language.
The automaton's states pair the left quotients of all selectors by the prefix read so far with
the part of the current axiom or context that remains to be read. -/
theorem isRegular_language_external_of_isRightSided (G : ContextualGrammar T)
    (hG : G.IsRightSided) (hreg : G.HasSelectorFamily _root_.Language.IsRegular) :
    (G.language .external).IsRegular := by
  classical
  let n := G.rules.length
  let D : Fin n → _root_.Language T := fun i => (G.rules.get i).selector
  let W : List (List T) :=
    [] :: (G.axioms ++ G.rules.map fun r => r.context.right).flatMap List.tails
  let S : Set ((Fin n → _root_.Language T) × List T) :=
    {p | (∀ i, p.1 i ∈ Set.range (D i).leftQuotient) ∧ p.2 ∈ W}
  have hS : S.Finite := by
    refine ((Set.Finite.pi (t := fun i => Set.range (D i).leftQuotient) fun i =>
      (hreg _ (List.get_mem _ _)).finite_range_leftQuotient).prod (List.finite_toSet W)).subset ?_
    rintro ⟨f, s⟩ ⟨hf, hs⟩
    exact ⟨fun i _ => hf i, hs⟩
  have : Finite S := hS.to_subtype
  have hnil : ([] : List T) ∈ W := List.mem_cons_self
  have hWtail : ∀ c s, c :: s ∈ W → s ∈ W := by
    intro c s h
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (List.cons_ne_nil _ _)
    obtain ⟨x, hx, hs⟩ := List.mem_flatMap.mp h
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx,
      (List.mem_tails _ _).mpr ((List.suffix_cons c s).trans ((List.mem_tails _ _).mp hs))⟩)
  have hWword : ∀ x ∈ G.axioms ++ G.rules.map fun r => r.context.right, x ∈ W := fun x hx =>
    List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨x, hx, (List.mem_tails _ _).mpr (List.suffix_refl x)⟩)
  let mk : ∀ (u s : List T), s ∈ W → S := fun u s hs =>
    ⟨(fun i => (D i).leftQuotient u, s), fun i => ⟨u, rfl⟩, hs⟩
  let na : NA.FinAcc S T :=
    { Tr := fun p c p' => (∀ i, p'.val.1 i = (p.val.1 i).leftQuotient [c]) ∧
        (p.val.2 = c :: p'.val.2 ∨
          (p.val.2 = [] ∧ ∃ i, [] ∈ p.val.1 i ∧ (G.rules.get i).context.right = c :: p'.val.2))
      start := {p | (∀ i, p.val.1 i = D i) ∧ p.val.2 ∈ G.axioms}
      accept := {p | p.val.2 = []} }
  -- Soundness: a run keeps track of the quotients, and the word read so far followed by the
  -- pending part is in the language.
  have hsound : ∀ (p p' : S) (w u : List T), na.MTr p w p' →
      (∀ i, p.val.1 i = (D i).leftQuotient u) → u ++ p.val.2 ∈ G.language .external →
      u ++ w ++ p'.val.2 ∈ G.language .external := by
    intro p p' w u h
    induction h generalizing u with
    | refl => intro _ hm; simpa using hm
    | @stepL p₁ c p₂ w p₃ htr _ ih =>
      intro hf hm
      obtain ⟨hq, hcase⟩ := htr
      have hf' : ∀ i, p₂.val.1 i = (D i).leftQuotient (u ++ [c]) := by
        intro i
        rw [hq i, hf i, _root_.Language.leftQuotient_append]
      have hm' : u ++ [c] ++ p₂.val.2 ∈ G.language .external := by
        rcases hcase with h | ⟨h0, i, hi, hright⟩
        · rw [h] at hm
          simpa using hm
        · rw [h0, List.append_nil] at hm
          rw [hf i] at hi
          have hu : u ∈ D i := by simpa using hi
          have := G.mem_language_of_step hm ⟨G.rules.get i, List.get_mem _ _, hu, rfl⟩
          rw [WordContext.adjoin, hG _ (List.get_mem _ _), hright] at this
          simpa using this
      simpa using ih (u ++ [c]) hf' hm'
  -- Reading the pending part of a state.
  have hread : ∀ (s u : List T) (hs : s ∈ W), na.MTr (mk u s hs) s (mk (u ++ s) [] hnil) := by
    intro s
    induction s with
    | nil =>
      intro u hs
      rw [LTS.MTr.nil_iff]
      exact Subtype.ext (by simp [mk])
    | cons c s ih =>
      intro u hs
      have h := ih (u ++ [c]) (hWtail c s hs)
      rw [show u ++ [c] ++ s = u ++ c :: s by simp] at h
      refine .stepL ⟨fun i => ?_, .inl rfl⟩ h
      exact _root_.Language.leftQuotient_append _ _ _
  -- Adjoining a right context.
  have hctx : ∀ (i : Fin n) (u : List T), u ∈ D i →
      na.MTr (mk u [] hnil) (G.rules.get i).context.right
        (mk (u ++ (G.rules.get i).context.right) [] hnil) := by
    intro i u hu
    have hmem : (G.rules.get i).context.right ∈ W :=
      hWword _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ _)))
    generalize hv : (G.rules.get i).context.right = v at hmem
    cases v with
    | nil =>
      rw [LTS.MTr.nil_iff]
      exact Subtype.ext (by simp [mk])
    | cons c s =>
      have h := hread s (u ++ [c]) (hWtail c s hmem)
      rw [show u ++ [c] ++ s = u ++ c :: s by simp] at h
      refine .stepL ⟨fun j => ?_, .inr ⟨rfl, i, ?_, hv⟩⟩ h
      · exact _root_.Language.leftQuotient_append _ _ _
      · simpa [mk] using hu
  have hcomplete : ∀ w ∈ G.language .external, ∃ p ∈ na.start, na.MTr p w (mk w [] hnil) := by
    intro w hw
    refine G.language_ind (P := fun w => ∃ p ∈ na.start, na.MTr p w (mk w [] hnil))
      (fun a ha => ?_) (fun u v _ hstep ih => ?_) hw
    · have has : a ∈ W := hWword a (List.mem_append_left _ ha)
      exact ⟨mk [] a has, ⟨fun i => rfl, ha⟩, hread a [] has⟩
    · obtain ⟨p, hp, hrun⟩ := ih
      obtain ⟨r, hr, hsel, rfl⟩ := hstep
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨p, hp, ?_⟩
      have h := LTS.MTr.comp (lts := na.toLTS) hrun (hctx i u hsel)
      rwa [WordContext.adjoin, hG _ hr, List.nil_append]
  convert Language.IsRegular.of_nfa na using 1
  ext w
  constructor
  · intro hw
    obtain ⟨p, hp, hrun⟩ := hcomplete w hw
    exact ⟨p, hp, mk w [] hnil, rfl, hrun⟩
  · rintro ⟨p, ⟨hp₁, hp₂⟩, p', hp', hrun⟩
    have h := hsound p p' w [] hrun (fun i => hp₁ i) (G.mem_language_of_mem_axioms hp₂)
    rw [show p'.val.2 = [] from hp'] at h
    simpa using h

end ContextualGrammar

namespace Language

/-- **Theorem 4.3, item 4** (strictness of `rECC(REG) ⊂ REG`) [EhrenfeuchtPaunRozenberg1997]:
for `a ≠ b`, the regular language `ab⁺a` is not generated by any external contextual grammar, in
particular not by one with right contexts only. -/
theorem abPlusA_isRegular_not_mem_rightSided {a b : T} (hab : a ≠ b) :
    (abPlusA a b).IsRegular ∧
      ¬ ∃ G : ContextualGrammar T, G.IsRightSided ∧ G.language .external = abPlusA a b :=
  ⟨isRegular_abPlusA a b, fun ⟨G, _, hG⟩ =>
    not_isContextualLanguage_external_abPlusA hab (F := fun _ => True) ⟨G, fun _ _ => trivial, hG⟩⟩

end Language

end Cslib
