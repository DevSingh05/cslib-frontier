/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.OneSided

/-!
# Internal one-sided contextual languages without choice are context-free

Theorem 4.3, item 3 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997] states,
without proof, that `rIC = rlIC ⊂ CF ∩ IC`. An internal grammar without choice and with right
contexts `$v` inserts a context word `v` at any position of the current word. Starting from an
axiom `a₁ ⋯ aₙ`, the words obtained are exactly the words `x₀a₁x₁ ⋯ aₙxₙ` in which every `xᵢ`
is obtained from the empty word. Those form the language of the nonterminal `X` with the rules
`X → λ` and `X → X v₁ X ⋯ vₖ X` for every context word `v = v₁ ⋯ vₖ`.

## Main results

* `Cslib.ContextualGrammar.isContextFree_language_internal_withoutChoice_of_isRightSided`:
  `rIC ⊆ CF`.
* `Cslib.ContextualGrammar.isContextFree_language_internal_withoutChoice_of_oneSided`:
  `rlIC ⊆ CF`, using `rlIC = rIC`.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace ContextualGrammar

variable {B : List (List T)} {cs : List (WordContext T)}

/-- Internal derivations are compatible with adding a prefix and a suffix. -/
theorem Derives.internal_append {G : ContextualGrammar T} {u w : List T}
    (h : G.Derives .internal u w) (p s : List T) :
    G.Derives .internal (p ++ u ++ s) (p ++ w ++ s) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    obtain ⟨p', x, s', rfl, r, hr, hx, rfl⟩ := (internalStep_iff G).mp hstep
    exact (internalStep_iff G).mpr ⟨p ++ p', x, s' ++ s, by simp, r, hr, hx, by simp⟩

/-- In an internal grammar without choice, a right context `$v` inserts `v` at any position. -/
theorem derives_internal_withoutChoice_insert {c : WordContext T} (hc : c ∈ cs)
    (hl : c.left = []) (y z : List T) :
    (withoutChoice B cs).Derives .internal (y ++ z) (y ++ c.right ++ z) :=
  Relation.ReflTransGen.single ((internalStep_iff _).mpr
    ⟨y, [], z, by simp, ContextualRule.unrestricted c, List.mem_map_of_mem hc, trivial, by
      simp [ContextualRule.unrestricted, WordContext.adjoin, hl]⟩)

/-- The padding `X a₁ X a₂ ⋯ X aₙ X` of a word, with `X` the nonterminal `false`. -/
private def pad (w : List T) : List (Symbol T Bool) :=
  .nonterminal false :: w.flatMap fun a => [.terminal a, .nonterminal false]

private theorem pad_append (y z : List T) :
    pad (y ++ z) = pad y ++ z.flatMap fun a => [.terminal a, .nonterminal false] := by
  simp [pad]

private theorem pad_cons (a : T) (w : List T) :
    pad (a :: w) = .nonterminal false :: .terminal a :: pad w := by
  simp [pad]

private theorem exists_pad_eq_concat (y : List T) :
    ∃ pre, pad y = pre ++ [.nonterminal false] := by
  induction y with
  | nil => exact ⟨[], rfl⟩
  | cons a y ih =>
    obtain ⟨pre, hpre⟩ := ih
    exact ⟨.nonterminal false :: .terminal a :: pre, by rw [pad_cons, hpre]; rfl⟩

/-- **Theorem 4.3, item 3** (`rIC ⊆ CF`) [EhrenfeuchtPaunRozenberg1997]: an internal grammar
without choice and with right contexts only generates a context-free language. -/
theorem isContextFree_language_internal_withoutChoice_of_isRightSided
    (hcs : ∀ c ∈ cs, c.left = []) :
    ((withoutChoice B cs).language .internal).IsContextFree := by
  classical
  set G := withoutChoice B cs
  let rulesList : List (ContextFreeRule T Bool) :=
    ⟨false, []⟩ :: (cs.map fun c => ⟨false, pad c.right⟩) ++ B.map fun w => ⟨true, pad w⟩
  let g : ContextFreeGrammar T := ⟨Bool, true, rulesList.toFinset⟩
  have hnil : (⟨false, []⟩ : ContextFreeRule T Bool) ∈ g.rules :=
    List.mem_toFinset.mpr (by simp [rulesList])
  have hctx : ∀ c ∈ cs, (⟨false, pad c.right⟩ : ContextFreeRule T Bool) ∈ g.rules := by
    intro c hc
    refine List.mem_toFinset.mpr ?_
    simp only [rulesList, List.mem_cons, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨c, hc, rfl⟩)
  have hax : ∀ w ∈ B, (⟨true, pad w⟩ : ContextFreeRule T Bool) ∈ g.rules := by
    intro w hw
    refine List.mem_toFinset.mpr ?_
    simp only [rulesList, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr ⟨w, hw, rfl⟩
  have hstep (r : ContextFreeRule T Bool) (hr : r ∈ g.rules) (p s : List (Symbol T Bool)) :
      g.Derives (p ++ [.nonterminal r.input] ++ s) (p ++ r.output ++ s) :=
    Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p s⟩
  refine ⟨g, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · -- Soundness: evaluate `X` as the words derived from `λ`, and the start symbol as `L`.
    let Sem : Bool → _root_.Language T := fun b =>
      if b then G.language .internal else {x | G.Derives .internal [] x}
    let evalSym : Symbol T Bool → _root_.Language T
      | .terminal t => {[t]}
      | .nonterminal b => Sem b
    let eval (u : List (Symbol T Bool)) : _root_.Language T := (u.map evalSym).prod
    have heval_term (x : List T) : eval (x.map Symbol.terminal) = {x} := by
      induction x with
      | nil => rfl
      | cons t xs ih =>
        change ({[t]} : _root_.Language T) * eval (xs.map Symbol.terminal) = {t :: xs}
        rw [ih, _root_.Language.mul_def]
        exact Set.image2_singleton
    have hpad : ∀ (u z : List T), z ∈ eval (pad u) → G.Derives .internal u z := by
      intro u
      induction u with
      | nil =>
        intro z hz
        have hz' : z ∈ Sem false * 1 := hz
        rw [mul_one] at hz'
        exact hz'
      | cons a u ih =>
        intro z hz
        rw [pad_cons] at hz
        change z ∈ Sem false * ({[a]} * eval (pad u)) at hz
        obtain ⟨x₀, hx₀, _, ⟨_, rfl, z', hz', rfl⟩, rfl⟩ := hz
        have h1 := (ih z' hz').internal_append [a] []
        have h2 := (show G.Derives .internal [] x₀ from hx₀).internal_append [] (a :: z')
        simp only [List.nil_append, List.append_nil, List.singleton_append] at h1 h2
        exact h1.trans h2
    have hrule : ∀ r ∈ g.rules, eval r.output ≤ Sem r.input := by
      intro r hr
      have hr' := List.mem_toFinset.mp hr
      simp only [rulesList, List.mem_cons, List.mem_append, List.mem_map] at hr'
      rcases hr' with (rfl | ⟨c, hc, rfl⟩) | ⟨u, hu, rfl⟩
      · rintro _ rfl
        exact Relation.ReflTransGen.refl
      · intro z hz
        have hv := derives_internal_withoutChoice_insert (B := B) hc (hcs c hc) [] []
        simp only [List.nil_append, List.append_nil] at hv
        exact hv.trans (hpad _ z hz)
      · intro z hz
        exact ⟨u, hu, hpad u z hz⟩
    have hsound {u v} (h : g.Derives u v) : eval v ≤ eval u := by
      induction h with
      | refl => exact le_rfl
      | tail _ hp ih =>
        obtain ⟨r, hr, hrw⟩ := hp
        obtain ⟨pre, suf, rfl, rfl⟩ := hrw.exists_parts
        refine le_trans ?_ ih
        simp only [eval, List.map_append, List.prod_append, List.map_singleton, List.prod_cons,
          List.prod_nil, mul_one]
        exact Set.image2_subset (Set.image2_subset le_rfl (hrule r hr)) le_rfl
    intro hder
    have hmem : w ∈ eval [Symbol.nonterminal g.initial] :=
      hsound hder (heval_term w ▸ Set.mem_singleton w)
    simpa [eval, evalSym, Sem, g] using hmem
  · -- Completeness: the start symbol derives the padding of every word of `L`.
    intro hw
    have herase : ∀ u : List T, g.Derives (pad u) (u.map Symbol.terminal) := by
      intro u
      induction u with
      | nil => simpa [pad] using hstep _ hnil [] []
      | cons a u ih =>
        rw [pad_cons]
        have h1 := hstep _ hnil [] (.terminal a :: pad u)
        simp only [List.nil_append] at h1
        exact h1.trans (by simpa using ih.append_left [Symbol.terminal a])
    have hpadder : g.Derives [.nonterminal true] (pad w) := by
      refine G.language_ind (P := fun w => g.Derives [.nonterminal true] (pad w))
        (fun a ha => ?_) (fun u v _ hst ih => ?_) hw
      · simpa using hstep _ (hax a ha) [] []
      · obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := (internalStep_iff G).mp hst
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
        obtain ⟨pre, hpre⟩ := exists_pad_eq_concat (p ++ x)
        have h1 := hstep _ (hctx c hc) pre
          (s.flatMap fun a => [.terminal a, .nonterminal false])
        refine ih.trans ?_
        have e1 : pad (p ++ x ++ s) = pre ++ [.nonterminal false] ++
            s.flatMap fun a => [.terminal a, .nonterminal false] := by
          rw [pad_append, hpre]
        have e2 : pad (p ++ (ContextualRule.unrestricted c).context.adjoin x ++ s) =
            pre ++ pad c.right ++ s.flatMap fun a => [.terminal a, .nonterminal false] := by
          simp only [ContextualRule.unrestricted, WordContext.adjoin, hcs c hc, List.nil_append]
          rw [← List.append_assoc p x c.right, pad_append (p ++ x ++ c.right) s,
            pad_append (p ++ x) c.right, hpre]
          simp [pad]
        rw [e1, e2]
        exact h1
    exact hpadder.trans (herase w)

/-- **Theorem 4.3, item 3** (`rlIC ⊆ CF`) [EhrenfeuchtPaunRozenberg1997]: an internal grammar
without choice whose contexts are one-sided generates a context-free language. -/
theorem isContextFree_language_internal_withoutChoice_of_oneSided
    (hcs : ∀ c ∈ cs, c.left = [] ∨ c.right = []) :
    ((withoutChoice B cs).language .internal).IsContextFree := by
  rw [← language_internal_withoutChoice_rightSided hcs]
  refine isContextFree_language_internal_withoutChoice_of_isRightSided fun c hc => ?_
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  rfl

end ContextualGrammar

end Cslib
