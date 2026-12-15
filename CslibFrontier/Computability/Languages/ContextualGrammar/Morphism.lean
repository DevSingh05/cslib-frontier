/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Contextual languages under morphisms

The closure table of [Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3, Figure 2]
[EhrenfeuchtPaunRozenberg1997] lists the families `IC`, `EC`, `ECC` (and `TC`) as closed under
λ-free morphisms.

## Main results

* `Cslib.HasExternalBoundedStep.flatMap`: the EBS property is preserved by nonerasing morphisms
  on a finite alphabet.
* `Cslib.IsContextualLanguage.external_flatMap`: over finite alphabets, `ECC` is closed under
  nonerasing morphisms.
* `Cslib.IsContextualLanguage.external_withoutChoice_flatMap`: `EC` is closed under arbitrary
  morphisms (Lemma 2.13).
* `Cslib.Language.not_isContextualLanguage_internal_withoutChoice_flatMap`: in contrast with the
  table, `IC` is *not* closed under nonerasing morphisms: `a⁺ ∈ IC`, but its image `(bc)⁺` under
  `a ↦ bc` is not in `IC`, since inserting a nonempty context between `b` and `c` must keep the
  word in `(bc)⁺`. (The construction in the proof of Lemma 2.13 only works for external
  derivations, where contexts are always adjoined at letter boundaries of the image.)
-/

@[expose] public section

namespace Cslib

variable {T U : Type*}

/-- The image of a language under the morphism extending `h : T → List U`. -/
def Language.flatMapImage (L : _root_.Language T) (h : T → List U) : _root_.Language U :=
  {w | ∃ x ∈ L, x.flatMap h = w}

private theorem le_sum_of_mem'' {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

private theorem length_le_length_flatMap {h : T → List U} (hne : ∀ a, h a ≠ []) (x : List T) :
    x.length ≤ (x.flatMap h).length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have := List.length_pos_iff.mpr (hne a)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem length_flatMap_le {h : T → List U} {M : ℕ} (hM : ∀ a, (h a).length ≤ M)
    (x : List T) : (x.flatMap h).length ≤ M * x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have := hM a
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- Nonerasing morphisms on a finite alphabet preserve the external bounded step property. -/
theorem HasExternalBoundedStep.flatMap [Finite T] {L : _root_.Language T}
    (hL : HasExternalBoundedStep L) (h : T → List U) (hne : ∀ a, h a ≠ []) :
    HasExternalBoundedStep (Language.flatMapImage L h) := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun a => (h a).length).bddAbove
  have hM' : ∀ a, (h a).length ≤ M := fun a => hM ⟨a, rfl⟩
  obtain ⟨p, hp⟩ := hL
  refine ⟨M * p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hlen
  have hxlen : p < x.length := by
    by_contra hcon
    have := length_flatMap_le hM' x
    have := Nat.mul_le_mul_left M (Nat.le_of_not_lt hcon)
    omega
  obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp x hx hxlen
  refine ⟨y.flatMap h, ⟨y, hy, rfl⟩, u.flatMap h, v.flatMap h, by simp, ?_, ?_⟩
  · have := length_le_length_flatMap hne (u ++ v)
    rw [List.flatMap_append] at this
    omega
  · have := length_flatMap_le hM' (u ++ v)
    rw [List.flatMap_append] at this
    have := Nat.mul_le_mul_left M hle
    omega

/-- **Theorem 2.3, Figure 2** (λ-free morphisms, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over
finite alphabets, external contextual languages with arbitrary choice are closed under nonerasing
morphisms. The proof goes through the EBS characterization (Lemma 2.1). -/
theorem IsContextualLanguage.external_flatMap [Finite T] [Finite U] {L : _root_.Language T}
    (hL : IsContextualLanguage .external (fun _ => True) L) (h : T → List U)
    (hne : ∀ a, h a ≠ []) :
    IsContextualLanguage .external (fun _ => True) (Language.flatMapImage L h) :=
  isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    ((isContextualLanguage_external_iff_hasExternalBoundedStep.mp hL).flatMap h hne)

/-- The image of a contextual grammar without choice under the morphism extending
`h : T → List U`: map every axiom and both sides of every context. -/
def ContextualGrammar.flatMap (G : ContextualGrammar T) (h : T → List U) :
    ContextualGrammar U :=
  ⟨G.axioms.map (·.flatMap h),
    G.rules.map fun r => ⟨⊤, ⟨r.context.left.flatMap h, r.context.right.flatMap h⟩⟩⟩

theorem ContextualGrammar.hasSelectorFamily_flatMap (G : ContextualGrammar T) (h : T → List U) :
    (G.flatMap h).HasSelectorFamily (· = ⊤) := by
  intro r hr
  obtain ⟨r', -, rfl⟩ := List.mem_map.mp hr
  rfl

/-- For a grammar without choice, the external language of the image grammar is the image of
the external language. -/
theorem ContextualGrammar.language_external_flatMap {G : ContextualGrammar T}
    (hG : G.HasSelectorFamily (· = ⊤)) (h : T → List U) :
    (G.flatMap h).language .external = Language.flatMapImage (G.language .external) h := by
  ext w
  constructor
  · intro hw
    refine (G.flatMap h).language_ind
      (P := fun w => ∃ x ∈ G.language .external, x.flatMap h = w) ?_ ?_ hw
    · intro a' ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      exact ⟨a, G.mem_language_of_mem_axioms ha, rfl⟩
    · rintro u v - ⟨r', hr', -, rfl⟩ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      refine ⟨r.context.adjoin x, G.mem_language_of_step hx
        ⟨r, hr, by rw [hG r hr]; trivial, rfl⟩, ?_⟩
      simp [WordContext.adjoin, List.flatMap_append]
  · rintro ⟨x, hx, rfl⟩
    refine G.language_ind (P := fun x => x.flatMap h ∈ (G.flatMap h).language .external)
      (fun a ha => (G.flatMap h).mem_language_of_mem_axioms (List.mem_map_of_mem ha)) ?_ hx
    rintro u v - ⟨r, hr, -, rfl⟩ ih
    refine (G.flatMap h).mem_language_of_step ih ⟨_, List.mem_map_of_mem hr, trivial, ?_⟩
    simp [WordContext.adjoin, List.flatMap_append]

/-- **Theorem 2.3, Figure 2** (morphisms, `EC`) and **Lemma 2.13** (for morphisms)
[EhrenfeuchtPaunRozenberg1997]: external contextual languages without choice are closed under
arbitrary (even erasing) morphisms. -/
theorem IsContextualLanguage.external_withoutChoice_flatMap {L : _root_.Language T}
    (hL : IsContextualLanguage .external (· = ⊤) L) (h : T → List U) :
    IsContextualLanguage .external (· = ⊤) (Language.flatMapImage L h) := by
  obtain ⟨G, hG, rfl⟩ := hL
  exact ⟨G.flatMap h, G.hasSelectorFamily_flatMap h, G.language_external_flatMap hG h⟩

namespace Language

/-- `(bc)⁺`. -/
def positivePowerPair (b c : T) : _root_.Language T :=
  {w | ∃ n, w = (List.replicate (n + 1) [b, c]).flatten}

theorem flatMapImage_positivePower (a b c : T) :
    flatMapImage (positivePower a) (fun _ => [b, c]) = positivePowerPair b c := by
  ext w
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simp [List.flatMap_replicate]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate (n + 1) a, ⟨n, rfl⟩, by simp [List.flatMap_replicate]⟩

private theorem mem_positivePowerPair {b c : T} {w : List T} (hw : w ∈ positivePowerPair b c) :
    ∃ w', w = b :: c :: w' := by
  obtain ⟨n, rfl⟩ := hw
  exact ⟨(List.replicate n [b, c]).flatten, by simp [List.replicate_succ]⟩

/-- For `b ≠ c`, the language `(bc)⁺` is not an internal contextual language without choice:
inserting a nonempty context `w` both in front of `bc` and between `b` and `c` must keep the word
in `(bc)⁺`, so `w` would start with both `b` and `c`. -/
theorem not_isContextualLanguage_internal_withoutChoice_positivePowerPair {b c : T}
    (hbc : b ≠ c) : ¬ IsContextualLanguage .internal (· = ⊤) (positivePowerPair b c) := by
  rintro ⟨G, hG, hL⟩
  set N := (G.axioms.map List.length).sum with hN
  have hlong : (List.replicate (N + 1) [b, c]).flatten ∈ G.language .internal := by
    rw [hL]
    exact ⟨N, rfl⟩
  rcases G.mem_axioms_or_exists_context hlong with hax | ⟨r, hr, hne, -⟩
  · have := le_sum_of_mem'' (List.mem_map_of_mem (f := List.length) hax)
    have hl : ((List.replicate (N + 1) [b, c]).flatten).length = 2 * (N + 1) := by
      induction N + 1 with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]; omega
    omega
  have hbase : [b, c] ∈ G.language .internal := by
    rw [hL]
    exact ⟨0, by simp⟩
  -- Insert the context of `r` around the empty factor at position `i` of `bc`.
  have hins : ∀ p s, p ++ s = [b, c] →
      p ++ (r.context.left ++ r.context.right) ++ s ∈ positivePowerPair b c := by
    intro p s hps
    rw [← hL]
    refine G.mem_language_of_step hbase ((G.internalStep_iff).mpr
      ⟨p, [], s, by simp [hps], r, hr, by rw [hG r hr]; trivial, ?_⟩)
    simp [WordContext.adjoin]
  obtain ⟨d, w, hdw⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨w₁, h₁⟩ := mem_positivePowerPair (hins [] [b, c] rfl)
  obtain ⟨w₂, h₂⟩ := mem_positivePowerPair (hins [b] [c] rfl)
  rw [hdw] at h₁ h₂
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h₁ h₂
  exact hbc (h₁.1.symm.trans h₂.2.1)

/-- **Erratum to Theorem 2.3, Figure 2** [EhrenfeuchtPaunRozenberg1997]: the family `IC` of
internal contextual languages without choice is *not* closed under (λ-free) morphisms, although
the table lists it as closed: `a⁺ ∈ IC`, but its image under `a ↦ bc` (for `b ≠ c`) is not. -/
theorem not_isContextualLanguage_internal_withoutChoice_flatMap (a : T) {b c : T}
    (hbc : b ≠ c) :
    IsContextualLanguage .internal (· = ⊤) (positivePower a) ∧
      ¬ IsContextualLanguage .internal (· = ⊤)
        (flatMapImage (positivePower a) (fun _ => [b, c])) := by
  refine ⟨isContextualLanguage_withoutChoice_positivePower a .internal, ?_⟩
  rw [flatMapImage_positivePower]
  exact not_isContextualLanguage_internal_withoutChoice_positivePowerPair hbc

end Language

end Cslib
