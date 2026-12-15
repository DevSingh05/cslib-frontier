/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Computability.Languages.ContextFreePumping

/-!
# `k`-grammars

A `k`-grammar [Dassow, Păun, and Salomaa, Definition 2.10][DassowPaunSalomaa1997] is a
context-free grammar used in a partially parallel mode: apart from the first step, which rewrites
the axiom as usual, every derivation step rewrites exactly `k` occurrences of nonterminals in
parallel, each by some production (not necessarily the same one).

## Main definitions

* `ContextFreeGrammar.KRewrites`: rewriting exactly `n` nonterminal occurrences in parallel.
* `ContextFreeGrammar.KProduces`, `ContextFreeGrammar.kLanguage`: the derivation step and the
  language `L_k(G)` of a `k`-grammar.
* `ContextFreeGrammar.g12`: the grammar `G₁₂` of Example 2.12.

## Main results

* `ContextFreeGrammar.kLanguage_one`: a `1`-grammar generates its context-free language.
* `ContextFreeGrammar.kLanguage_g12_three`: as a `3`-grammar, `G₁₂` generates
  `{aⁿbⁿcⁿ | n ≥ 1}` (Example 2.12).
* `Cslib.Language.not_isContextFree_anbncn`, `Cslib.Language.not_isContextFree_kLanguage_g12_three`:
  `{aⁿbⁿcⁿ | n ≥ 1}` is not context-free, so neither is `L₃(G₁₂)`.
-/

@[expose] public section

namespace ContextFreeGrammar

variable {T : Type*}

section KGrammar

variable (g : ContextFreeGrammar T)

/-- `g.KRewrites n u v`: `v` arises from `u` by rewriting exactly `n` occurrences of nonterminals
in parallel, each by some production of `g`. -/
inductive KRewrites : ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | nil : KRewrites 0 [] []
  | cons {n : ℕ} (s : Symbol T g.NT) {u v : List (Symbol T g.NT)} :
      KRewrites n u v → KRewrites n (s :: u) (s :: v)
  | rule {n : ℕ} {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {u v : List (Symbol T g.NT)} :
      KRewrites n u v → KRewrites (n + 1) (.nonterminal r.input :: u) (r.output ++ v)

/-- One derivation step of `g` as a `k`-grammar (Definition 2.10): the axiom is rewritten by a
single production, and otherwise exactly `k` nonterminal occurrences are rewritten in parallel. -/
def KProduces (k : ℕ) (u v : List (Symbol T g.NT)) : Prop :=
  (u = [.nonterminal g.initial] ∧ ∃ r ∈ g.rules, r.input = g.initial ∧ v = r.output) ∨
    g.KRewrites k u v

/-- The language `L_k(G)` of `g` as a `k`-grammar. -/
def kLanguage (k : ℕ) : Language T :=
  {w | Relation.ReflTransGen (g.KProduces k) [.nonterminal g.initial] (w.map .terminal)}

/-- The number of nonterminal occurrences in a sentential form. -/
def ntCount {N : Type*} (u : List (Symbol T N)) : ℕ :=
  u.countP fun s => match s with
    | .terminal _ => false
    | .nonterminal _ => true

variable {g}

@[simp] theorem ntCount_nil {N : Type*} : ntCount ([] : List (Symbol T N)) = 0 := rfl

@[simp] theorem ntCount_cons_terminal {N : Type*} (a : T) (u : List (Symbol T N)) :
    ntCount (.terminal a :: u) = ntCount u := by
  simp [ntCount]

@[simp] theorem ntCount_cons_nonterminal {N : Type*} (A : N) (u : List (Symbol T N)) :
    ntCount (.nonterminal A :: u) = ntCount u + 1 := by
  simp [ntCount]

@[simp] theorem ntCount_append {N : Type*} (u v : List (Symbol T N)) :
    ntCount (u ++ v) = ntCount u + ntCount v := by
  simp [ntCount, List.countP_append]

@[simp] theorem ntCount_replicate_terminal {N : Type*} (n : ℕ) (a : T) :
    ntCount (List.replicate n (Symbol.terminal a : Symbol T N)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, ntCount_cons_terminal, ih]

@[simp] theorem ntCount_map_terminal {N : Type*} (w : List T) :
    ntCount (w.map (Symbol.terminal : T → Symbol T N)) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, ntCount_cons_terminal, ih]

namespace KRewrites

theorem refl : ∀ u : List (Symbol T g.NT), g.KRewrites 0 u u
  | [] => .nil
  | s :: u => .cons s (refl u)

theorem eq_of_eq_zero {n : ℕ} {u v : List (Symbol T g.NT)} (h : g.KRewrites n u v)
    (hn : n = 0) : u = v := by
  induction h with
  | nil => rfl
  | cons s _ ih => rw [ih hn]
  | rule _ _ _ => omega

theorem le_ntCount {n : ℕ} {u v : List (Symbol T g.NT)} (h : g.KRewrites n u v) :
    n ≤ ntCount u := by
  induction h with
  | nil => exact le_rfl
  | cons s _ ih =>
    cases s with
    | terminal a => rw [ntCount_cons_terminal]; exact ih
    | nonterminal A => rw [ntCount_cons_nonterminal]; omega
  | rule _ _ ih => rw [ntCount_cons_nonterminal]; omega

theorem append_left {n : ℕ} {u v : List (Symbol T g.NT)} (h : g.KRewrites n u v) :
    ∀ t : List (Symbol T g.NT), g.KRewrites n (t ++ u) (t ++ v)
  | [] => h
  | s :: t => .cons s (append_left h t)

theorem of_replicate_terminal {n : ℕ} {a : T} {u v : List (Symbol T g.NT)} (m : ℕ)
    (h : g.KRewrites n (List.replicate m (.terminal a) ++ u) v) :
    ∃ v', v = List.replicate m (.terminal a) ++ v' ∧ g.KRewrites n u v' := by
  induction m generalizing v with
  | zero => exact ⟨v, rfl, h⟩
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append] at h
    cases h with
    | cons _ h =>
      obtain ⟨v', rfl, h'⟩ := ih h
      exact ⟨v', rfl, h'⟩

theorem of_nonterminal_cons {n : ℕ} {A : g.NT} {u v : List (Symbol T g.NT)}
    (h : g.KRewrites n (.nonterminal A :: u) v) :
    (∃ v', v = .nonterminal A :: v' ∧ g.KRewrites n u v') ∨
      ∃ r ∈ g.rules, ∃ m v', r.input = A ∧ n = m + 1 ∧ v = r.output ++ v' ∧
        g.KRewrites m u v' := by
  cases h with
  | cons _ h => exact .inl ⟨_, rfl, h⟩
  | rule hr h => exact .inr ⟨_, hr, _, _, rfl, rfl, rfl, h⟩

end KRewrites

private theorem produces_of_kRewrites {n : ℕ} {u v : List (Symbol T g.NT)}
    (h : g.KRewrites n u v) : n = 1 → g.Produces u v := by
    induction h with
    | nil => intro hn; omega
    | cons s _ ih =>
      intro hn
      obtain ⟨r, hr, hrw⟩ := ih hn
      exact ⟨r, hr, hrw.cons s⟩
    | rule hr h _ =>
      intro hn
      rw [h.eq_of_eq_zero (by omega)]
      exact ⟨_, hr, .head _⟩

/-- With `k = 1`, rewriting one nonterminal occurrence is an ordinary context-free step. -/
theorem kRewrites_one_iff {u v : List (Symbol T g.NT)} :
    g.KRewrites 1 u v ↔ g.Produces u v := by
  constructor
  · exact fun h => produces_of_kRewrites h rfl
  · rintro ⟨r, hr, hrw⟩
    induction hrw with
    | head s => exact .rule hr (KRewrites.refl s)
    | cons x _ ih => exact .cons x ih

theorem kProduces_one_iff {u v : List (Symbol T g.NT)} :
    g.KProduces 1 u v ↔ g.Produces u v := by
  rw [KProduces, kRewrites_one_iff]
  constructor
  · rintro (⟨rfl, r, hr, hin, rfl⟩ | h)
    · refine ⟨r, hr, ?_⟩
      have h := ContextFreeRule.Rewrites.head (r := r) []
      rwa [List.append_nil, hin] at h
    · exact h
  · exact .inr

private theorem rtg_mono {α : Type*} {r p : α → α → Prop} (hrp : ∀ a b, r a b → p a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hrp _ _ hs)

/-- A `1`-grammar generates exactly its context-free language. -/
theorem kLanguage_one : g.kLanguage 1 = g.language := by
  ext w
  change Relation.ReflTransGen _ _ _ ↔ Relation.ReflTransGen _ _ _
  constructor
  · exact rtg_mono fun _ _ h => kProduces_one_iff.mp h
  · exact rtg_mono fun _ _ h => kProduces_one_iff.mpr h

end KGrammar

/-! ### Example 2.12 -/

/-- The nonterminals `S, A, B, C` of the grammar `G₁₂`. -/
inductive G12NT
  | S
  | A
  | B
  | C
  deriving DecidableEq

section Example

variable [DecidableEq T] (a b c : T)

/-- The grammar `G₁₂` of Example 2.12: `S → ABC`, `A → aA | a`, `B → bB | b`, `C → cC | c`. -/
abbrev g12 : ContextFreeGrammar T where
  NT := G12NT
  initial := .S
  rules := {⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩,
    ⟨.A, [.terminal a, .nonterminal .A]⟩, ⟨.A, [.terminal a]⟩,
    ⟨.B, [.terminal b, .nonterminal .B]⟩, ⟨.B, [.terminal b]⟩,
    ⟨.C, [.terminal c, .nonterminal .C]⟩, ⟨.C, [.terminal c]⟩}

variable {a b c}

theorem g12_rules : (g12 a b c).rules = ({⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩,
    ⟨.A, [.terminal a, .nonterminal .A]⟩, ⟨.A, [.terminal a]⟩,
    ⟨.B, [.terminal b, .nonterminal .B]⟩, ⟨.B, [.terminal b]⟩,
    ⟨.C, [.terminal c, .nonterminal .C]⟩, ⟨.C, [.terminal c]⟩} :
      Finset (ContextFreeRule T G12NT)) := rfl

private theorem g12_rule_A {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.A) :
    r.output = [.terminal a, .nonterminal .A] ∨ r.output = [.terminal a] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem g12_rule_B {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.B) :
    r.output = [.terminal b, .nonterminal .B] ∨ r.output = [.terminal b] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem g12_rule_C {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.C) :
    r.output = [.terminal c, .nonterminal .C] ∨ r.output = [.terminal c] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem g12_rule_S {r : ContextFreeRule T (g12 a b c).NT} (hr : r ∈ (g12 a b c).rules)
    (hin : r.input = G12NT.S) :
    r.output = [.nonterminal .A, .nonterminal .B, .nonterminal .C] := by
  rw [g12_rules] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- The sentential form `aⁿAbⁿBcⁿC`. -/
private def form (a b c : T) (n : ℕ) : List (Symbol T (g12 a b c).NT) :=
  List.replicate n (.terminal a) ++ .nonterminal G12NT.A ::
    (List.replicate n (.terminal b) ++ .nonterminal G12NT.B ::
      (List.replicate n (.terminal c) ++ [.nonterminal G12NT.C]))

/-- The forms reachable in `G₁₂` as a `3`-grammar: the axiom, `aⁿAbⁿBcⁿC`, the words
`aⁿ⁺¹bⁿ⁺¹cⁿ⁺¹`, and blocked forms (one or two nonterminals, none of them `S`). -/
private def Reach (a b c : T) (w : List (Symbol T (g12 a b c).NT)) : Prop :=
  w = [.nonterminal G12NT.S] ∨ (∃ n, w = form a b c n) ∨
    (∃ n, w = (List.replicate (n + 1) a ++ List.replicate (n + 1) b ++
      List.replicate (n + 1) c).map .terminal) ∨
    (0 < ntCount w ∧ ntCount w < 3 ∧ .nonterminal G12NT.S ∉ w)

private theorem reach_step {u v : List (Symbol T (g12 a b c).NT)} (hu : Reach a b c u)
    (h : (g12 a b c).KProduces 3 u v) : Reach a b c v := by
  rcases h with ⟨rfl, r, hr, hin, rfl⟩ | h
  · exact .inr (.inl ⟨0, by rw [g12_rule_S hr hin]; rfl⟩)
  rcases hu with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨-, hlt, -⟩
  · have := h.le_ntCount
    simp at this
  · obtain ⟨v₁, rfl, h₁⟩ := KRewrites.of_replicate_terminal n h
    rcases KRewrites.of_nonterminal_cons h₁ with ⟨v₂, rfl, h₂⟩ |
        ⟨rA, hrA, m, v₂, hinA, hm, rfl, h₂⟩
    · have := h₂.le_ntCount
      simp at this
    obtain rfl : m = 2 := by omega
    obtain ⟨v₃, rfl, h₃⟩ := KRewrites.of_replicate_terminal n h₂
    rcases KRewrites.of_nonterminal_cons h₃ with ⟨v₄, rfl, h₄⟩ |
        ⟨rB, hrB, m, v₄, hinB, hm, rfl, h₄⟩
    · have := h₄.le_ntCount
      simp at this
    obtain rfl : m = 1 := by omega
    obtain ⟨v₅, rfl, h₅⟩ := KRewrites.of_replicate_terminal n h₄
    rcases KRewrites.of_nonterminal_cons h₅ with ⟨v₆, rfl, h₆⟩ |
        ⟨rC, hrC, m, v₆, hinC, hm, rfl, h₆⟩
    · have := h₆.le_ntCount
      simp at this
    obtain rfl : m = 0 := by omega
    obtain rfl := (h₆.eq_of_eq_zero rfl).symm
    rcases g12_rule_A hrA hinA with hA | hA <;> rcases g12_rule_B hrB hinB with hB | hB <;>
      rcases g12_rule_C hrC hinC with hC | hC <;> rw [hA, hB, hC]
    · exact .inr (.inl ⟨n + 1, by simp [form, List.replicate_succ']⟩)
    all_goals first
      | (refine .inr (.inr (.inl ⟨n, ?_⟩)); simp [List.replicate_succ']; done)
      | (refine .inr (.inr (.inr ⟨?_, ?_, ?_⟩)) <;> simp)
  · have := h.le_ntCount
    simp at this
  · have := h.le_ntCount
    omega

private theorem reach_of_derives {w : List (Symbol T (g12 a b c).NT)}
    (h : Relation.ReflTransGen ((g12 a b c).KProduces 3) [.nonterminal G12NT.S] w) :
    Reach a b c w := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hstep ih => exact reach_step ih hstep

private theorem derives_form (n : ℕ) :
    Relation.ReflTransGen ((g12 a b c).KProduces 3) [.nonterminal G12NT.S] (form a b c n) := by
  induction n with
  | zero => exact .single (.inl ⟨rfl, ⟨.S, [.nonterminal .A, .nonterminal .B, .nonterminal .C]⟩,
      by rw [g12_rules]; simp, rfl, rfl⟩)
  | succ n ih =>
    refine ih.tail (.inr ?_)
    have hA : (⟨.A, [.terminal a, .nonterminal .A]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
        (g12 a b c).rules := by rw [g12_rules]; simp
    have hB : (⟨.B, [.terminal b, .nonterminal .B]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
        (g12 a b c).rules := by rw [g12_rules]; simp
    have hC : (⟨.C, [.terminal c, .nonterminal .C]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
        (g12 a b c).rules := by rw [g12_rules]; simp
    have h := (KRewrites.rule hA ((KRewrites.rule hB ((KRewrites.rule hC
      KRewrites.nil).append_left (List.replicate n (.terminal c)))).append_left
        (List.replicate n (.terminal b)))).append_left (List.replicate n (.terminal a))
    convert h using 1 <;> simp [form, List.replicate_succ']

private theorem derives_word (n : ℕ) :
    Relation.ReflTransGen ((g12 a b c).KProduces 3) [.nonterminal G12NT.S]
      ((List.replicate (n + 1) a ++ List.replicate (n + 1) b ++
        List.replicate (n + 1) c).map .terminal) := by
  refine (derives_form n).tail (.inr ?_)
  have hA : (⟨.A, [.terminal a]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
      (g12 a b c).rules := by rw [g12_rules]; simp
  have hB : (⟨.B, [.terminal b]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
      (g12 a b c).rules := by rw [g12_rules]; simp
  have hC : (⟨.C, [.terminal c]⟩ : ContextFreeRule T (g12 a b c).NT) ∈
      (g12 a b c).rules := by rw [g12_rules]; simp
  have h := (KRewrites.rule hA ((KRewrites.rule hB ((KRewrites.rule hC
    KRewrites.nil).append_left (List.replicate n (.terminal c)))).append_left
      (List.replicate n (.terminal b)))).append_left (List.replicate n (.terminal a))
  convert h using 1 <;> simp [form, List.replicate_succ']

/-- **Example 2.12** [DassowPaunSalomaa1997]: as a `3`-grammar, `G₁₂` generates
`{aⁿbⁿcⁿ | n ≥ 1}`. -/
theorem kLanguage_g12_three :
    (g12 a b c).kLanguage 3 = {w | ∃ n, w = List.replicate (n + 1) a ++
      List.replicate (n + 1) b ++ List.replicate (n + 1) c} := by
  ext w
  constructor
  · intro hw
    rcases reach_of_derives hw with h | ⟨n, h⟩ | ⟨n, h⟩ | ⟨hpos, -, -⟩
    · have := congrArg ntCount h
      simp at this
    · have := congrArg ntCount h
      simp [form] at this
    · exact ⟨n, (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h)⟩
    · simp at hpos
  · rintro ⟨n, rfl⟩
    exact derives_word n

end Example

end ContextFreeGrammar

namespace Cslib.Language

variable {T : Type*}

private theorem getElem?_eq_of_eq_append {u s z w : List T} (hw : w = u ++ s ++ z) {k : ℕ}
    (hk : k < s.length) : w[u.length + k]? = s[k]? := by
  rw [hw, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- For distinct letters, `{aⁿbⁿcⁿ | n ≥ 1}` is not context-free. -/
theorem not_isContextFree_anbncn {a b c : T} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ¬ Language.IsContextFree ({w | ∃ n, w = List.replicate (n + 1) a ++
      List.replicate (n + 1) b ++ List.replicate (n + 1) c} : _root_.Language T) := by
  classical
  intro hcf
  obtain ⟨p, hp1, hpump⟩ := hcf.pumping_lemma
  set w := List.replicate p a ++ List.replicate p b ++ List.replicate p c with hwdef
  have hmem : w ∈ ({w | ∃ n, w = List.replicate (n + 1) a ++ List.replicate (n + 1) b ++
      List.replicate (n + 1) c} : _root_.Language T) := ⟨p - 1, by rw [Nat.sub_add_cancel hp1]⟩
  obtain ⟨u, v, x, y, z, hw, hvxy, hvy, hk⟩ :=
    hpump w hmem (by simp only [w, List.length_append, List.length_replicate]; omega)
  obtain ⟨m, hm⟩ := hk 0
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at hm
  -- Letter counts before and after pumping down.
  have hcount : ∀ d, (v ++ y).count d + (u ++ x ++ z).count d = w.count d := by
    intro d
    rw [hw]
    simp only [List.count_append]
    omega
  have hca := hcount a
  have hcc := hcount c
  rw [hm] at hca hcc
  simp only [w, List.count_append, List.count_replicate, beq_iff_eq, hab.symm, hac.symm, hac,
    hbc, ite_true, ite_false] at hca hcc
  have hlen := congrArg List.length hw
  have hlen0 := congrArg List.length hm
  simp only [w, List.length_append, List.length_replicate] at hlen hlen0
  have hvy_pos : 0 < v.length + y.length := by
    have := List.length_pos_of_ne_nil hvy
    simpa only [List.length_append] using this
  -- Both `a` and `c` occur in `v ++ x ++ y`.
  have hmem_s : ∀ d, 0 < (v ++ y).count d → d ∈ v ++ x ++ y := by
    intro d hd
    rcases List.mem_append.mp (List.count_pos_iff.mp hd) with h | h <;> simp [h]
  have ha := hmem_s a (by rw [List.count_append]; omega)
  have hc := hmem_s c (by rw [List.count_append]; omega)
  obtain ⟨k₁, hk₁, hka⟩ := List.getElem_of_mem ha
  obtain ⟨k₂, hk₂, hkc⟩ := List.getElem_of_mem hc
  have hw' : w = u ++ (v ++ x ++ y) ++ z := by rw [hw]; simp only [List.append_assoc]
  have h₁ := getElem?_eq_of_eq_append hw' hk₁
  have h₂ := getElem?_eq_of_eq_append hw' hk₂
  rw [List.getElem?_eq_getElem hk₁, hka] at h₁
  rw [List.getElem?_eq_getElem hk₂, hkc] at h₂
  -- `a` occurs only before position `p`, and `c` only from position `2p` on.
  have hpos₁ : u.length + k₁ < p := by
    by_contra hge
    have : (w.drop p)[u.length + k₁ - p]? = some a := by
      rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega), h₁]
    have hmemd := List.mem_of_getElem? this
    rw [hwdef, List.append_assoc, List.drop_left' (by simp)] at hmemd
    simp only [List.mem_append, List.mem_replicate] at hmemd
    rcases hmemd with ⟨-, h⟩ | ⟨-, h⟩
    exacts [hab h, hac h]
  have hpos₂ : 2 * p ≤ u.length + k₂ := by
    by_contra hlt
    have : (w.take (2 * p))[u.length + k₂]? = some c := by
      rw [List.getElem?_take_of_lt (by omega), h₂]
    have hmemt := List.mem_of_getElem? this
    rw [hwdef, List.take_left' (by simp; omega)] at hmemt
    simp only [List.mem_append, List.mem_replicate] at hmemt
    rcases hmemt with ⟨-, h⟩ | ⟨-, h⟩
    exacts [hac h.symm, hbc h.symm]
  simp only [List.length_append] at hvxy hk₂
  omega

/-- **Example 2.12** [DassowPaunSalomaa1997]: for distinct letters, the language of `G₁₂` as a
`3`-grammar is not context-free. -/
theorem not_isContextFree_kLanguage_g12_three [DecidableEq T] {a b c : T} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ¬ ((ContextFreeGrammar.g12 a b c).kLanguage 3).IsContextFree := by
  rw [ContextFreeGrammar.kLanguage_g12_three]
  exact not_isContextFree_anbncn hab hac hbc

end Cslib.Language
