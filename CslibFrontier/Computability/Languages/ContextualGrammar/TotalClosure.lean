/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.Total

/-!
# Closure of total contextual languages under the regular operations and mirror image

The `TC` column of Figure 2 [Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3]
[EhrenfeuchtPaunRozenberg1997] records closure of `TC` under union, concatenation, Kleene closure
and mirror image. Each follows from the IBS characterization (Lemma 2.2): a word of the result
that is long enough has a long enough piece from which a bounded part can be deleted, or, for the
Kleene closure, a short nonempty factor that can be deleted outright.

## Main results

* `Cslib.IsTotalContextualLanguage.add`: `TC` is closed under union.
* `Cslib.IsTotalContextualLanguage.mul`: `TC` is closed under concatenation.
* `Cslib.IsTotalContextualLanguage.kstar`: `TC` is closed under Kleene closure.
* `Cslib.IsTotalContextualLanguage.reverse`: `TC` is closed under mirror image.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- The IBS property is preserved by union. -/
theorem HasInternalBoundedStep.add {L₁ L₂ : _root_.Language T} (h₁ : HasInternalBoundedStep L₁)
    (h₂ : HasInternalBoundedStep L₂) : HasInternalBoundedStep (L₁ + L₂) := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p + q, fun x hx hlen => ?_⟩
  rcases (_root_.Language.mem_add _ _ _).mp hx with hx | hx
  · obtain ⟨x₁, u, x₂, v, x₃, rfl, hy, hpos, hle⟩ := hp _ hx (by omega)
    exact ⟨x₁, u, x₂, v, x₃, rfl, (_root_.Language.mem_add _ _ _).mpr (.inl hy), hpos,
      by omega⟩
  · obtain ⟨x₁, u, x₂, v, x₃, rfl, hy, hpos, hle⟩ := hq _ hx (by omega)
    exact ⟨x₁, u, x₂, v, x₃, rfl, (_root_.Language.mem_add _ _ _).mpr (.inr hy), hpos,
      by omega⟩

/-- The IBS property is preserved by concatenation. -/
theorem HasInternalBoundedStep.mul {L₁ L₂ : _root_.Language T} (h₁ : HasInternalBoundedStep L₁)
    (h₂ : HasInternalBoundedStep L₂) : HasInternalBoundedStep (L₁ * L₂) := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p + q, fun z hz hlen => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := _root_.Language.mem_mul.mp hz
  rw [List.length_append] at hlen
  by_cases hxl : p < x.length
  · obtain ⟨x₁, u, x₂, v, x₃, rfl, hx', hpos, hle⟩ := hp x hx hxl
    exact ⟨x₁, u, x₂, v, x₃ ++ y, by simp,
      _root_.Language.mem_mul.mpr ⟨_, hx', y, hy, by simp⟩, hpos, by omega⟩
  · obtain ⟨y₁, u, y₂, v, y₃, rfl, hy', hpos, hle⟩ := hq y hy (by omega)
    exact ⟨x ++ y₁, u, y₂, v, y₃, by simp,
      _root_.Language.mem_mul.mpr ⟨x, hx, _, hy', by simp⟩, hpos, by omega⟩

/-- The IBS property is preserved by Kleene closure. -/
theorem HasInternalBoundedStep.kstar {L : _root_.Language T} (h : HasInternalBoundedStep L) :
    HasInternalBoundedStep (KStar.kstar L) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun z hz hlen => ?_⟩
  obtain ⟨l, rfl, hl⟩ := _root_.Language.mem_kstar.mp hz
  by_cases hlong : ∃ y ∈ l, p < y.length
  · obtain ⟨y, hyl, hy⟩ := hlong
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hyl
    obtain ⟨y₁, u, y₂, v, y₃, rfl, hy', hpos, hle⟩ := hp _ (hl _ hyl) hy
    refine ⟨s.flatten ++ y₁, u, y₂, v, y₃ ++ t.flatten, by simp, ?_, hpos, hle⟩
    refine _root_.Language.mem_kstar.mpr ⟨s ++ (y₁ ++ y₂ ++ y₃) :: t, by simp, ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hl _ (List.mem_append_left _ hw)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact hy'
      · exact hl _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  · simp only [not_exists, not_and, not_lt] at hlong
    obtain ⟨y, hyl, hy⟩ : ∃ y ∈ l, y ≠ [] := by
      by_contra hcon
      simp only [not_exists, not_and, ne_eq, not_not] at hcon
      rw [List.flatten_eq_nil_iff.mpr hcon] at hlen
      simp at hlen
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hyl
    refine ⟨s.flatten, y, [], [], t.flatten, by simp, ?_, ?_, ?_⟩
    · refine _root_.Language.mem_kstar.mpr ⟨s ++ t, by simp, fun w hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact hl _ (List.mem_append_left _ hw)
      · exact hl _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    · simpa using List.length_pos_iff.mpr hy
    · simpa using hlong y hyl

/-- The IBS property is preserved by mirror image. -/
theorem HasInternalBoundedStep.reverse {L : _root_.Language T} (h : HasInternalBoundedStep L) :
    HasInternalBoundedStep L.reverse := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun z hz hlen => ?_⟩
  obtain ⟨x₁, u, x₂, v, x₃, hx, hy, hpos, hle⟩ := hp z.reverse hz (by simpa using hlen)
  refine ⟨x₃.reverse, v.reverse, x₂.reverse, u.reverse, x₁.reverse, ?_, ?_, ?_, ?_⟩
  · rw [← List.reverse_reverse z, hx]
    simp
  · change (x₃.reverse ++ x₂.reverse ++ x₁.reverse).reverse ∈ L
    simpa using hy
  · simp only [List.length_append, List.length_reverse] at hpos ⊢
    omega
  · simp only [List.length_append, List.length_reverse] at hle ⊢
    omega

variable [Finite T]

/-- **Theorem 2.3** (Figure 2, union, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.add {L₁ L₂ : _root_.Language T}
    (h₁ : IsTotalContextualLanguage L₁) (h₂ : IsTotalContextualLanguage L₂) :
    IsTotalContextualLanguage (L₁ + L₂) :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr
    (h₁.hasInternalBoundedStep.add h₂.hasInternalBoundedStep)

/-- **Theorem 2.3** (Figure 2, concatenation, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.mul {L₁ L₂ : _root_.Language T}
    (h₁ : IsTotalContextualLanguage L₁) (h₂ : IsTotalContextualLanguage L₂) :
    IsTotalContextualLanguage (L₁ * L₂) :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr
    (h₁.hasInternalBoundedStep.mul h₂.hasInternalBoundedStep)

/-- **Theorem 2.3** (Figure 2, Kleene closure, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.kstar {L : _root_.Language T}
    (h : IsTotalContextualLanguage L) : IsTotalContextualLanguage (KStar.kstar L) :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr h.hasInternalBoundedStep.kstar

/-- **Theorem 2.3** (Figure 2, mirror image, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.reverse {L : _root_.Language T}
    (h : IsTotalContextualLanguage L) : IsTotalContextualLanguage L.reverse :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr h.hasInternalBoundedStep.reverse

end Cslib
