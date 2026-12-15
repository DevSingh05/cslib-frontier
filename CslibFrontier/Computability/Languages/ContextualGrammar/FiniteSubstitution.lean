/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.Shuffle
import Mathlib.Data.Set.Finite.Lattice

/-!
# External contextual languages with choice under finite substitution

Lemma 2.13 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997] states closure of
the contextual families under finite substitution. For `ECC` this follows from the EBS
characterization (Lemma 2.1): if every letter is replaced by words of length at most `M`, the EBS
constant `p` becomes `M · p`.

## Main results

* `Cslib.HasExternalBoundedStep.substImage`: finite substitutions on a finite alphabet preserve
  the external bounded step property.
* `Cslib.IsContextualLanguage.external_substImage`: `ECC` is closed under finite (even erasing)
  substitution.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

private theorem forall₂_append_left {R : T → List T → Prop} {u v : List T}
    {ws : List (List T)} (h : List.Forall₂ R (u ++ v) ws) :
    ∃ wu wv, ws = wu ++ wv ∧ List.Forall₂ R u wu ∧ List.Forall₂ R v wv := by
  induction u generalizing ws with
  | nil => exact ⟨[], ws, rfl, .nil, h⟩
  | cons a u ih =>
    cases h with
    | cons hab hrest =>
      obtain ⟨wu, wv, rfl, hu, hv⟩ := ih hrest
      exact ⟨_ :: wu, wv, rfl, .cons hab hu, hv⟩

private theorem length_flatten_le {σ : T → _root_.Language T} {M : ℕ}
    (hM : ∀ t, ∀ w ∈ σ t, w.length ≤ M) {x : List T} {ws : List (List T)}
    (h : List.Forall₂ (fun t u => u ∈ σ t) x ws) : ws.flatten.length ≤ M * x.length := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    have := hM _ _ hab
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- Finite substitutions on a finite alphabet preserve the external bounded step property. A
reduction step whose removed letters are all replaced by the empty word is repeated on the shorter
preimage. -/
theorem HasExternalBoundedStep.substImage [Finite T] {L : _root_.Language T}
    (hL : HasExternalBoundedStep L) (σ : T → _root_.Language T) (hσ : ∀ t, (σ t).Finite) :
    HasExternalBoundedStep (Language.substImage L σ) := by
  obtain ⟨M, hM⟩ := ((Set.finite_iUnion hσ).image List.length).bddAbove
  have hM' : ∀ t, ∀ w ∈ σ t, w.length ≤ M :=
    fun t w hw => hM ⟨w, Set.mem_iUnion.mpr ⟨t, hw⟩, rfl⟩
  obtain ⟨p, hp⟩ := hL
  refine ⟨M * p, ?_⟩
  suffices key : ∀ n, ∀ x ∈ L, x.length = n → ∀ ws : List (List T),
      List.Forall₂ (fun t u => u ∈ σ t) x ws → M * p < ws.flatten.length →
      ∃ y ∈ Language.substImage L σ, ∃ u v : List T, ws.flatten = u ++ y ++ v ∧
        0 < (u ++ v).length ∧ (u ++ v).length ≤ M * p by
    rintro _ ⟨x, hx, ws, hws, rfl⟩ hlen
    exact key _ x hx rfl ws hws hlen
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn ws hws hlen
  have hxlen : p < x.length := by
    by_contra hcon
    have := length_flatten_le hM' hws
    have := Nat.mul_le_mul_left M (Nat.le_of_not_lt hcon)
    omega
  obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp x hx hxlen
  obtain ⟨wuy, wv, rfl, huy, hv⟩ := forall₂_append_left hws
  obtain ⟨wu, wy, rfl, hu, hy'⟩ := forall₂_append_left huy
  have hlu := length_flatten_le hM' hu
  have hlv := length_flatten_le hM' hv
  simp only [List.flatten_append] at hlen ⊢
  by_cases hz : (wu.flatten ++ wv.flatten).length = 0
  · rw [List.length_append] at hz
    have h1 : wu.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : wv.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [h1, h2, List.nil_append, List.append_nil] at hlen ⊢
    simp only [List.length_append] at hpos hn
    exact ih y.length (by omega) y hy rfl wy hy' hlen
  · refine ⟨wy.flatten, ⟨y, hy, wy, hy', rfl⟩, wu.flatten, wv.flatten, rfl, by omega, ?_⟩
    have := Nat.mul_le_mul_left M hle
    simp only [List.length_append, Nat.mul_add] at this ⊢
    omega

/-- **Lemma 2.13** (finite substitution, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over a finite
alphabet, external contextual languages with arbitrary choice are closed under finite (even
erasing) substitution. The proof goes through the EBS characterization (Lemma 2.1). -/
theorem IsContextualLanguage.external_substImage [Finite T] {L : _root_.Language T}
    (hL : IsContextualLanguage .external (fun _ => True) L) (σ : T → _root_.Language T)
    (hσ : ∀ t, (σ t).Finite) :
    IsContextualLanguage .external (fun _ => True) (Language.substImage L σ) :=
  isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    ((isContextualLanguage_external_iff_hasExternalBoundedStep.mp hL).substImage σ hσ)

end Cslib
