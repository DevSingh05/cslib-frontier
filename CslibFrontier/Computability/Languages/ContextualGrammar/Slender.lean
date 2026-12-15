/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
import Mathlib.Data.Set.Finite.Basic

/-!
# Internal contextual languages without choice are not slender

A language is `k`-slender if it has at most `k` words of every length, and slender if it is
`k`-slender for some `k`. Lemma 2.7 of [Ehrenfeucht, Păun, and Rozenberg]
[EhrenfeuchtPaunRozenberg1997]: an infinite language of `IC` that uses at least two letters is not
slender.

## Main results

* `Cslib.Language.IsSlender`: slender languages.
* `Cslib.IsContextualLanguage.not_isSlender_internal_withoutChoice`: Lemma 2.7.
* `Cslib.ContextualGrammar.IsDeterministic.isSlender_external`: languages generated externally
  by deterministic grammars are slender (Theorem 4.1).

## Proof

The printed proof distinguishes four cases on the shape of the contexts. Here a single nonempty
context `u$v` is used, inserted as `y = uv` around the empty factor. Let `c` be the first letter of
`y` and start from a word of the language that contains a letter other than `c`. Inserting `y`
right after the leading block of `c`s lengthens that block by a fixed amount `t ≥ 1`, while
inserting `y` at the end does not change it. With `j` insertions of the first kind and `n - j` of
the second, `j = 0, …, n`, we get `n + 1` words of the same length with leading blocks of
different lengths.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- A language is *slender* if, for some `k`, it has at most `k` words of every length. -/
def Language.IsSlender (L : _root_.Language T) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, ∀ s : Finset (List T), (∀ w ∈ s, w ∈ L ∧ w.length = n) → s.card ≤ k

private theorem replicate_or_block (c : T) (w : List T) :
    (∃ ρ, w = List.replicate ρ c) ∨
      ∃ ρ e rest, e ≠ c ∧ w = List.replicate ρ c ++ e :: rest := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons d w ih =>
    by_cases hd : d = c
    · subst hd
      rcases ih with ⟨ρ, rfl⟩ | ⟨ρ, e, rest, he, rfl⟩
      · exact .inl ⟨ρ + 1, rfl⟩
      · exact .inr ⟨ρ + 1, e, rest, he, rfl⟩
    · exact .inr ⟨0, d, w, hd, rfl⟩

private theorem block_inj {c e e' : T} {ρ ρ' : ℕ} {rest rest' : List T} (he : e ≠ c)
    (he' : e' ≠ c)
    (h : List.replicate ρ c ++ e :: rest = List.replicate ρ' c ++ e' :: rest') : ρ = ρ' := by
  induction ρ generalizing ρ' with
  | zero =>
    cases ρ' with
    | zero => rfl
    | succ ρ' =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq] at h
      exact absurd h.1 he
  | succ ρ ih =>
    cases ρ' with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq] at h
      exact absurd h.1.symm he'
    | succ ρ' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      rw [ih h]

/-- If every rule of a grammar has an empty context, its language consists of axioms. -/
private theorem language_subset_axioms {G : ContextualGrammar T} {m : ContextualMode}
    (h : ∀ r ∈ G.rules, r.context.left ++ r.context.right = []) {w : List T}
    (hw : w ∈ G.language m) : w ∈ G.axioms := by
  refine G.language_ind (P := fun w => w ∈ G.axioms) (fun a ha => ha) ?_ hw
  intro u v _ hstep ih
  have hadj : ∀ r ∈ G.rules, ∀ x, r.context.adjoin x = x := by
    intro r hr x
    obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp (h r hr)
    simp [WordContext.adjoin, hl, hr']
  cases m with
  | external =>
    obtain ⟨r, hr, -, rfl⟩ := hstep
    rwa [hadj r hr]
  | internal =>
    obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := G.internalStep_iff.mp hstep
    rwa [hadj r hr]

/-- **Lemma 2.7** [EhrenfeuchtPaunRozenberg1997]: an infinite internal contextual language
without choice in which two distinct letters occur is not slender. -/
theorem IsContextualLanguage.not_isSlender_internal_withoutChoice {L : _root_.Language T}
    (hL : IsContextualLanguage .internal (· = ⊤) L) (hinf : Set.Infinite (α := List T) L)
    {a b : T} (hab : a ≠ b) (ha : ∃ w ∈ L, a ∈ w) (hb : ∃ w ∈ L, b ∈ w) :
    ¬ Language.IsSlender L := by
  classical
  obtain ⟨G, hG, rfl⟩ := hL
  -- a rule with a nonempty context, inserted around the empty factor
  obtain ⟨r, hr, hne⟩ : ∃ r ∈ G.rules, r.context.left ++ r.context.right ≠ [] := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    exact hinf ((List.finite_toSet G.axioms).subset fun w hw => language_subset_axioms hcon hw)
  set y := r.context.left ++ r.context.right with hy
  have ins : ∀ p s, p ++ s ∈ G.language .internal → p ++ y ++ s ∈ G.language .internal := by
    intro p s h
    refine G.mem_language_of_step (m := .internal) h
      (G.internalStep_iff.mpr ⟨p, [], s, by simp, r, hr, by rw [hG r hr]; trivial, ?_⟩)
    simp [WordContext.adjoin, hy]
  obtain ⟨c, y', hcy⟩ : ∃ c y', y = c :: y' := by
    rcases hy' : y with _ | ⟨c, y'⟩
    · exact absurd hy' hne
    · exact ⟨c, y', rfl⟩
  -- the shape of a word with a leading block of `ρ` letters `c`
  let Blk : ℕ → List T → Prop := fun ρ w => ∃ e rest, e ≠ c ∧ w = List.replicate ρ c ++ e :: rest
  -- inserting `y` right after the leading block lengthens it by `t`
  obtain ⟨t, ht, hfront⟩ : ∃ t, 1 ≤ t ∧ ∀ ρ w, Blk ρ w → w ∈ G.language .internal →
      ∃ w', Blk (ρ + t) w' ∧ w' ∈ G.language .internal ∧ w'.length = w.length + y.length := by
    rcases replicate_or_block c y' with ⟨ρy, hρy⟩ | ⟨ρy, ey, resty, hey, hρy⟩
    · refine ⟨ρy + 1, by omega, fun ρ w ⟨e, rest, he, hw⟩ hwL => ?_⟩
      refine ⟨List.replicate ρ c ++ y ++ e :: rest, ⟨e, rest, he, ?_⟩, ins _ _ (hw ▸ hwL), ?_⟩
      · rw [hcy, hρy, ← List.replicate_succ, List.append_assoc, ← List.append_assoc
          (List.replicate ρ c), List.replicate_append_replicate]
      · simp only [hw, List.length_append, List.length_replicate, List.length_cons]
        omega
    · refine ⟨ρy + 1, by omega, fun ρ w ⟨e, rest, he, hw⟩ hwL => ?_⟩
      refine ⟨List.replicate ρ c ++ y ++ e :: rest, ⟨ey, resty ++ e :: rest, hey, ?_⟩,
        ins _ _ (hw ▸ hwL), ?_⟩
      · rw [hcy, hρy, ← List.cons_append, ← List.replicate_succ]
        simp only [List.append_assoc, List.cons_append]
        rw [← List.append_assoc (List.replicate ρ c), List.replicate_append_replicate]
      · simp only [hw, List.length_append, List.length_replicate, List.length_cons]
        omega
  -- inserting `y` at the end keeps the leading block
  have hback : ∀ ρ w, Blk ρ w → w ∈ G.language .internal →
      Blk ρ (w ++ y) ∧ w ++ y ∈ G.language .internal := by
    intro ρ w ⟨e, rest, he, hw⟩ hwL
    refine ⟨⟨e, rest ++ y, he, by simp [hw]⟩, ?_⟩
    simpa using ins w [] (by simpa using hwL)
  -- a starting word with a letter other than `c`
  obtain ⟨ρ₀, z, hz, hzL⟩ : ∃ ρ₀ z, Blk ρ₀ z ∧ z ∈ G.language .internal := by
    obtain ⟨d, hdc, w, hwL, hdw⟩ : ∃ d, d ≠ c ∧ ∃ w ∈ G.language .internal, d ∈ w := by
      by_cases hac : a = c
      · exact ⟨b, fun h => hab (hac.trans h.symm), hb⟩
      · exact ⟨a, hac, ha⟩
    rcases replicate_or_block c w with ⟨ρ, rfl⟩ | ⟨ρ, e, rest, he, rfl⟩
    · exact absurd (List.eq_of_mem_replicate hdw) hdc
    · exact ⟨ρ, _, ⟨e, rest, he, rfl⟩, hwL⟩
  have hiter_front : ∀ j, ∃ w, Blk (ρ₀ + j * t) w ∧ w ∈ G.language .internal ∧
      w.length = z.length + j * y.length := by
    intro j
    induction j with
    | zero => exact ⟨z, by simpa using hz, hzL, by simp⟩
    | succ j ih =>
      obtain ⟨w, hw, hwL, hwlen⟩ := ih
      obtain ⟨w', hw', hw'L, hw'len⟩ := hfront _ w hw hwL
      refine ⟨w', by rwa [Nat.succ_mul, ← Nat.add_assoc], hw'L, by rw [hw'len, hwlen,
        Nat.succ_mul, Nat.add_assoc]⟩
  have hiter_back : ∀ i ρ w, Blk ρ w → w ∈ G.language .internal →
      ∃ w', Blk ρ w' ∧ w' ∈ G.language .internal ∧ w'.length = w.length + i * y.length := by
    intro i
    induction i with
    | zero => exact fun ρ w hw hwL => ⟨w, hw, hwL, by simp⟩
    | succ i ih =>
      intro ρ w hw hwL
      obtain ⟨w', hw', hw'L, hw'len⟩ := ih ρ w hw hwL
      obtain ⟨hb', hbL⟩ := hback ρ w' hw' hw'L
      exact ⟨w' ++ y, hb', hbL, by simp [hw'len, Nat.succ_mul, Nat.add_assoc]⟩
  have hfam : ∀ n j, j ≤ n → ∃ w, Blk (ρ₀ + j * t) w ∧ w ∈ G.language .internal ∧
      w.length = z.length + n * y.length := by
    intro n j hj
    obtain ⟨w, hw, hwL, hwlen⟩ := hiter_front j
    obtain ⟨w', hw', hw'L, hw'len⟩ := hiter_back (n - j) _ w hw hwL
    refine ⟨w', hw', hw'L, ?_⟩
    rw [hw'len, hwlen, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hj]
  rintro ⟨k, hk⟩
  let f : ℕ → List T := fun j =>
    if hj : j ≤ k then Classical.choose (hfam k j hj) else []
  have hf : ∀ j, j ≤ k → Blk (ρ₀ + j * t) (f j) ∧ f j ∈ G.language .internal ∧
      (f j).length = z.length + k * y.length := by
    intro j hj
    simp only [f, hj, ↓reduceDIte]
    exact Classical.choose_spec (hfam k j hj)
  have hinj : Set.InjOn f (Finset.range (k + 1) : Set ℕ) := by
    intro j hj j' hj' hjj
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    obtain ⟨⟨e, rest, he, hfe⟩, -⟩ := hf j (by omega)
    obtain ⟨⟨e', rest', he', hfe'⟩, -⟩ := hf j' (by omega)
    have := block_inj he he' (hfe.symm.trans (hjj.trans hfe'))
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < t) (by omega : j * t = j' * t)
    exact this
  have hcard := hk (z.length + k * y.length) ((Finset.range (k + 1)).image f) (by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have := hf j (by simp at hj; omega)
    exact ⟨this.2.1, this.2.2⟩)
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  omega

/-- A contextual grammar is *deterministic* if at most one context can be adjoined to any word:
whenever a word is in the selectors of two rules, their contexts coincide. -/
def ContextualGrammar.IsDeterministic (G : ContextualGrammar T) : Prop :=
  ∀ r₁ ∈ G.rules, ∀ r₂ ∈ G.rules, ∀ x, x ∈ r₁.selector → x ∈ r₂.selector →
    r₁.context = r₂.context

private theorem eq_of_externalDerives_of_length_eq {G : ContextualGrammar T} {u v : List T}
    (h : Relation.ReflTransGen G.ExternalStep u v) (hlen : u.length = v.length) : u = v := by
  induction h with
  | refl => rfl
  | @tail w v hprev hstep ih =>
    obtain ⟨r, -, -, rfl⟩ := hstep
    have h1 := ContextualGrammar.length_le_of_derives (m := .external) G hprev
    simp only [WordContext.adjoin, List.length_append] at hlen
    rw [ih (by omega)]
    have hl : r.context.left = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr : r.context.right = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [WordContext.adjoin, hl, hr]

/-- **Theorem 4.1** [EhrenfeuchtPaunRozenberg1997]: every language generated externally by a
deterministic contextual grammar (`DECC`) is slender: each axiom derives a single chain of words
of nondecreasing length, which contains at most one word of each length. -/
theorem ContextualGrammar.IsDeterministic.isSlender_external {G : ContextualGrammar T}
    (hG : G.IsDeterministic) : Language.IsSlender (G.language .external) := by
  classical
  have hU : Relator.RightUnique G.ExternalStep := by
    rintro w v₁ v₂ ⟨r₁, hr₁, hw₁, rfl⟩ ⟨r₂, hr₂, hw₂, rfl⟩
    rw [hG r₁ hr₁ r₂ hr₂ w hw₁ hw₂]
  refine ⟨G.axioms.toFinset.card, fun n s hs => ?_⟩
  have hax : ∀ w ∈ s, ∃ a ∈ G.axioms, Relation.ReflTransGen G.ExternalStep a w :=
    fun w hw => (hs w hw).1
  choose! f hf using hax
  refine Finset.card_le_card_of_injOn f (fun w hw => List.mem_toFinset.mpr (hf w hw).1) ?_
  intro w hw w' hw' hww
  have h1 := (hf w hw).2
  have h2 := (hf w' hw').2
  rw [hww] at h1
  have hlen : w.length = w'.length := ((hs w hw).2).trans (hs w' hw').2.symm
  rcases Relation.ReflTransGen.total_of_right_unique hU h1 h2 with h | h
  · exact eq_of_externalDerives_of_length_eq h hlen
  · exact (eq_of_externalDerives_of_length_eq h hlen.symm).symm

end Cslib
