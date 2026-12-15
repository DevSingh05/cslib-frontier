/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.OmegaCodes
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Uniformly synchronous codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §4] define synchronization of codes
for noisy channels. For the noiseless channel and finite messages (η = *), their definitions
specialize as follows:

* `K` is *uniformly synchronous with delay `n`* (Definition 4.2) if, whenever a product `w` of
  `n` codewords occurs inside a message `u w v ∈ K*`, also `u w ∈ K*` and `w v ∈ K*`; a decoder
  that has seen `w` can cut the message after `u` and after `w`.
* A pair `(x, y)` of messages is *synchronizing* (Definition 4.3) if `u x y v ∈ K*` always
  implies `u x ∈ K*` and `y v ∈ K*`; the message can be cut between `x` and `y`.

This file proves, for the noiseless channel:

* Theorem 4.3: `K` is uniformly synchronous for some delay if and only if, for some `n`, every
  pair of products of `n` codewords is synchronizing (`exists_isUniformlySynchronous_iff`).
* Theorem 4.4: a uniformly synchronous code with delay `n` has deciphering delay `n`
  (`IsUniformlySynchronous.hasDecipheringDelay`); in particular it is an ω-code
  (`IsUniformlySynchronous.isOmegaCode`).
* Uniform synchronization is invariant under reversal (`IsUniformlySynchronous.reverse`), so a
  uniformly synchronous code is also a (−ω)-code (`IsUniformlySynchronous.isNegOmegaCode`), as
  used in the proof of Theorem 4.6.
* Corollary 6.1: a finite code of nonempty words is circular (condition (C_circular),
  `IsCircularCode`) if and only if it is uniformly synchronous
  (`isCircularCode_iff_exists_isUniformlySynchronous`). The direction from uniform
  synchronization to circularity holds for arbitrary codes
  (`IsUniformlySynchronous.isCircularCode`); circular codes of nonempty words are codes
  (`IsCircularCode.isUniquelyDecodable`).
* Example 4.2, noiseless part: `{0001, 01011}` is uniformly synchronous with delay `1`
  (`isUniformlySynchronous_example42`).
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory
open scoped Computability

variable {α : Type*}

/-- `K` is *uniformly synchronous with delay `n`* [JurgensenKonstantinidis1997, Definition 4.2,
for the noiseless channel and η = *]: if a product `w` of `n` codewords occurs in a message
`u w v ∈ K*`, then `u w ∈ K*` and `w v ∈ K*`. -/
def IsUniformlySynchronous (K : Language α) (n : ℕ) : Prop :=
  ∀ L : List (List α), L.length = n → (∀ w ∈ L, w ∈ K) → ∀ u v : List α,
    u ++ L.flatten ++ v ∈ K∗ → u ++ L.flatten ∈ K∗ ∧ L.flatten ++ v ∈ K∗

/-- A pair `(x, y)` of messages over `K` is *synchronizing* [JurgensenKonstantinidis1997,
Definition 4.3, for the noiseless channel and η = *] if `u x y v ∈ K*` implies `u x ∈ K*` and
`y v ∈ K*`. -/
def IsSynchronizingPair (K : Language α) (x y : List α) : Prop :=
  x ∈ K∗ ∧ y ∈ K∗ ∧ ∀ u v : List α, u ++ x ++ y ++ v ∈ K∗ → u ++ x ∈ K∗ ∧ y ++ v ∈ K∗

private theorem append_mem_kstar {K : Language α} {x y : List α} (hx : x ∈ K∗) (hy : y ∈ K∗) :
    x ++ y ∈ K∗ := by
  obtain ⟨L₁, rfl, h₁⟩ := Language.mem_kstar.mp hx
  obtain ⟨L₂, rfl, h₂⟩ := Language.mem_kstar.mp hy
  rw [← List.flatten_append]
  exact Language.join_mem_kstar fun w hw => (List.mem_append.mp hw).elim (h₁ w) (h₂ w)

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, noiseless channel, η = *: `K` is uniformly
synchronous for some delay if and only if, for some `n`, every pair `(x, y)` of products of `n`
codewords is synchronizing. -/
theorem exists_isUniformlySynchronous_iff (K : Language α) :
    (∃ n, IsUniformlySynchronous K n) ↔ ∃ n, ∀ L₁ L₂ : List (List α), L₁.length = n →
      L₂.length = n → (∀ w ∈ L₁, w ∈ K) → (∀ w ∈ L₂, w ∈ K) →
        IsSynchronizingPair K L₁.flatten L₂.flatten := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, fun L₁ L₂ h₁ h₂ hK₁ hK₂ => ⟨Language.join_mem_kstar hK₁,
      Language.join_mem_kstar hK₂, fun u v huv => ⟨?_, ?_⟩⟩⟩
    · exact (h L₁ h₁ hK₁ u (L₂.flatten ++ v) (by simpa only [List.append_assoc] using huv)).1
    · exact (h L₂ h₂ hK₂ (u ++ L₁.flatten) v huv).2
  · rintro ⟨n, h⟩
    refine ⟨n + n, fun L hL hLK u v huv => ?_⟩
    have hK₁ : ∀ w ∈ L.take n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_take hw)
    have hK₂ : ∀ w ∈ L.drop n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_drop hw)
    obtain ⟨hx, hy, hs⟩ := h _ _ (by simp [hL]) (by simp [hL]) hK₁ hK₂
    rw [← List.take_append_drop n L, List.flatten_append] at huv ⊢
    obtain ⟨hux, hyv⟩ := hs u v (by simpa only [List.append_assoc] using huv)
    exact ⟨by simpa only [List.append_assoc] using append_mem_kstar hux hy,
      by simpa only [List.append_assoc] using append_mem_kstar hx hyv⟩

/-- **[JurgensenKonstantinidis1997, Theorem 4.4]**, noiseless channel, η = *: a code that is
uniformly synchronous with delay `n` has deciphering delay `n`. If `u v` is a prefix of `u' w`
with `v` a product of `n` codewords, synchronization at `v` splits the message `u' w` after `u`,
and unique decodability gives `u = u'`. -/
theorem IsUniformlySynchronous.hasDecipheringDelay {K : Language α} {n : ℕ}
    (hK : IsUniquelyDecodable K) (h : IsUniformlySynchronous K n) : HasDecipheringDelay K n := by
  intro u hu u' hu' v w hv hvK hwK ⟨t, ht⟩
  have hmsg : u ++ v.flatten ++ t ∈ K∗ := by
    rw [ht, ← List.flatten_cons]
    exact Language.join_mem_kstar fun z hz => (List.mem_cons.mp hz).elim (· ▸ hu') (hwK z)
  obtain ⟨M, hM, hMK⟩ := Language.mem_kstar.mp (h v hv hvK u t hmsg).2
  have := hK (u :: M) (u' :: w) (fun z hz => (List.mem_cons.mp hz).elim (· ▸ hu) (hMK z))
    (fun z hz => (List.mem_cons.mp hz).elim (· ▸ hu') (hwK z))
    (by rw [List.flatten_cons, List.flatten_cons, ← hM, ← ht, List.append_assoc])
  exact (List.cons.inj this).1

/-- A uniformly synchronous code of nonempty words is an ω-code
([JurgensenKonstantinidis1997, Theorems 4.4 and 4.5]). -/
theorem IsUniformlySynchronous.isOmegaCode {K : Language α} {n : ℕ} [Inhabited α]
    (hK : IsUniquelyDecodable K) (hnil : [] ∉ K) (h : IsUniformlySynchronous K n) :
    IsOmegaCode K :=
  (h.hasDecipheringDelay hK).isOmegaCode hnil

private theorem mem_kstar_reverse_iff {K : Language α} {x : List α} :
    x ∈ K.reverse∗ ↔ x.reverse ∈ K∗ := by
  rw [← _root_.Language.reverse_kstar]
  rfl

/-- Uniform synchronization is invariant under reversal of the code. -/
theorem IsUniformlySynchronous.reverse {K : Language α} {n : ℕ} (h : IsUniformlySynchronous K n) :
    IsUniformlySynchronous K.reverse n := by
  intro L hL hLK u v huv
  have hK : ∀ w ∈ (L.map List.reverse).reverse, w ∈ K := by
    simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨w, hw, rfl⟩
    exact hLK w hw
  have := h _ (by simp [hL]) hK v.reverse u.reverse
    (by rw [← List.reverse_flatten]; simpa using mem_kstar_reverse_iff.mp huv)
  rw [← List.reverse_flatten] at this
  simp only [mem_kstar_reverse_iff, List.reverse_append]
  exact ⟨by simpa only [List.append_assoc] using this.2, this.1⟩

/-- A uniformly synchronous code of nonempty words is a (−ω)-code
([JurgensenKonstantinidis1997, proof of Theorem 4.6]). -/
theorem IsUniformlySynchronous.isNegOmegaCode {K : Language α} {n : ℕ} [Inhabited α]
    (hK : IsUniquelyDecodable K) (hnil : [] ∉ K) (h : IsUniformlySynchronous K n) :
    IsNegOmegaCode K :=
  h.reverse.isOmegaCode ((isUniquelyDecodable_reverse_iff K).mpr hK) (by simpa using hnil)

/-- Uniform synchronization with delay `n` implies uniform synchronization with any larger
delay (for the noiseless channel; [JurgensenKonstantinidis1997, footnote 20]). -/
theorem IsUniformlySynchronous.mono {K : Language α} {n n' : ℕ} (h : IsUniformlySynchronous K n)
    (hn : n ≤ n') : IsUniformlySynchronous K n' := by
  intro L hL hLK u v huv
  have hK₁ : ∀ w ∈ L.take n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_take hw)
  have hK₂ : ∀ w ∈ L.drop n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_drop hw)
  rw [← List.take_append_drop n L, List.flatten_append] at huv ⊢
  have hs := h _ (by simp [hL, hn]) hK₁ u ((L.drop n).flatten ++ v)
    (by simpa only [List.append_assoc] using huv)
  exact ⟨by simpa only [List.append_assoc] using
    append_mem_kstar hs.1 (Language.join_mem_kstar hK₂),
    by simpa only [List.append_assoc] using hs.2⟩

/-- `K` is a *circular code* [JurgensenKonstantinidis1997, condition (C_circular), §6, p. 556]
if there are no codewords `u₀, …, u_{n-1}`, `v₀, …, v_{m-1}` and no nonempty word `w` shorter
than `v₀` with `w u₀ ⋯ u_{n-1} = v₀ ⋯ v_{m-1} w`. (The source requires `n ≥ 1`; for `n = 0`
the equation is impossible by length, so the condition is the same.) -/
def IsCircularCode (K : Language α) : Prop :=
  ∀ (U : List (List α)) (v₀ : List α) (V : List (List α)), (∀ z ∈ U, z ∈ K) → v₀ ∈ K →
    (∀ z ∈ V, z ∈ K) → ∀ w : List α, w ≠ [] → w.length < v₀.length →
      w ++ U.flatten ≠ v₀ ++ V.flatten ++ w

/-- If a list of words `Z₁ ++ Z₂` equals `P ++ v₀ :: R`, then `Z₁` cannot end strictly inside
`v₀`. -/
private theorem not_flatten_length_eq {Z₁ Z₂ P R : List (List α)} {v₀ w : List α}
    (h : Z₁ ++ Z₂ = P ++ v₀ :: R) (hw : w ≠ []) (hlt : w.length < v₀.length)
    (hlen : Z₁.flatten.length = P.flatten.length + w.length) : False := by
  have hw' := List.length_pos_of_ne_nil hw
  rcases List.append_eq_append_iff.mp h with ⟨a, rfl, -⟩ | ⟨c, rfl, hc⟩
  · simp only [List.flatten_append, List.length_append] at hlen
    omega
  · cases c with
    | nil => simp only [List.append_nil] at hlen; omega
    | cons c₀ c =>
      obtain ⟨rfl, -⟩ := List.cons.inj hc
      simp only [List.flatten_append, List.flatten_cons, List.length_append] at hlen
      omega

private theorem append_flatten_replicate {w x y : List α} (h : w ++ x = y ++ w) (j : ℕ) :
    w ++ (List.replicate j x).flatten = (List.replicate j y).flatten ++ w := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, ← ih]
    rw [← List.append_assoc, h, List.append_assoc]

/-- A uniformly synchronous code is circular ([JurgensenKonstantinidis1997, Corollary 6.1], the
direction that holds for arbitrary codes). If `w u = v w` with `0 < |w| < |v₀|`, then
synchronizing at `u^d` inside `v^(d+1) = w u^d s v₁ ⋯ v_{m-1}` (where `v₀ = w s`) cuts the
message `v^(2d+1)` strictly inside a copy of `v₀`, contradicting unique decodability. -/
theorem IsUniformlySynchronous.isCircularCode {K : Language α} {d : ℕ}
    (hK : IsUniquelyDecodable K) (h : IsUniformlySynchronous K d) : IsCircularCode K := by
  intro U v₀ V hU hv₀ hV w hw hlt heq
  have hw' := List.length_pos_of_ne_nil hw
  by_cases hU₀ : U = []
  · subst hU₀
    have := congrArg List.length heq
    simp only [List.flatten_nil, List.append_nil, List.length_append] at this
    omega
  obtain ⟨s, rfl⟩ : w <+: v₀ := List.prefix_of_prefix_length_le
    (heq ▸ List.prefix_append w U.flatten) (by simp [List.append_assoc]) hlt.le
  set Vl := (w ++ s) :: V with hVl
  have hVlK : ∀ z ∈ Vl, z ∈ K := fun z hz => (List.mem_cons.mp hz).elim (· ▸ hv₀) (hV z)
  have hrep : ∀ j, ∀ z ∈ (List.replicate j Vl).flatten, z ∈ K := fun j z hz => by
    obtain ⟨l, hl, hzl⟩ := List.mem_flatten.mp hz
    exact hVlK z (List.eq_of_mem_replicate hl ▸ hzl)
  have hflat : ∀ j (L : List (List α)),
      (List.replicate j L).flatten.flatten = (List.replicate j L.flatten).flatten := by
    intro j L
    rw [List.flatten_flatten, List.map_replicate]
  have heq' : w ++ U.flatten = Vl.flatten ++ w := by rw [hVl, List.flatten_cons]; exact heq
  have hpow := append_flatten_replicate (j := d) heq'
  have hlen : d ≤ ((List.replicate d U).flatten).length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have := List.length_pos_of_ne_nil hU₀
    exact Nat.le_mul_of_pos_right d this
  have hUK : ∀ z ∈ (List.replicate d U).flatten, z ∈ K := fun z hz => by
    obtain ⟨l, hl, hzl⟩ := List.mem_flatten.mp hz
    exact hU z (List.eq_of_mem_replicate hl ▸ hzl)
  have hx : Vl.flatten = w ++ s ++ V.flatten := by rw [hVl, List.flatten_cons, List.append_assoc]
  set P := (List.replicate d Vl.flatten).flatten with hP
  have hcomm : P ++ Vl.flatten = Vl.flatten ++ P := by
    rw [hP, ← List.flatten_concat, ← List.replicate_succ', List.replicate_succ, List.flatten_cons]
  have hPK : ∀ z ∈ (List.replicate d Vl).flatten ++ Vl, z ∈ K := fun z hz =>
    (List.mem_append.mp hz).elim (hrep d z) (hVlK z)
  have hPflat : ((List.replicate d Vl).flatten ++ Vl).flatten = P ++ Vl.flatten := by
    rw [List.flatten_append, hflat]
  obtain ⟨h₁, h₂⟩ := h.mono hlen _ rfl hUK w (s ++ V.flatten) (by
    rw [hflat, hpow, List.append_assoc, ← List.append_assoc w, ← hx, ← hPflat]
    exact Language.join_mem_kstar hPK)
  obtain ⟨Z₁, hZ₁, hZ₁K⟩ := Language.mem_kstar.mp h₁
  obtain ⟨Z₂, hZ₂, hZ₂K⟩ := Language.mem_kstar.mp h₂
  have hfl := hK (Z₁ ++ Z₂) ((List.replicate d Vl).flatten ++ (w ++ s) ::
      (V ++ (List.replicate d Vl).flatten))
    (fun z hz => (List.mem_append.mp hz).elim (hZ₁K z) (hZ₂K z))
    (fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact hrep d z hz
      · rw [← List.cons_append] at hz
        exact (List.mem_append.mp hz).elim (hVlK z) (hrep d z))
    (by
      rw [List.flatten_append, ← hZ₁, ← hZ₂, hflat, ← List.cons_append, List.flatten_append,
        ← hVl, List.flatten_append, hflat, ← hP, ← hcomm, hx, hpow]
      simp only [List.append_assoc]
      rw [← List.append_assoc w, hpow, List.append_assoc])
  refine not_flatten_length_eq hfl hw hlt ?_
  rw [← hZ₁, hflat, hpow, List.length_append, hflat]

/-- A circular code of nonempty words is a code: two different factorizations
`u ⋯ = v ⋯` with `|u| < |v|` give the circular dependence `u (⋯ u) = v (⋯) u`. -/
theorem IsCircularCode.isUniquelyDecodable {K : Language α} (hnil : [] ∉ K)
    (h : IsCircularCode K) : IsUniquelyDecodable K := by
  have key : ∀ u v : List α, u ∈ K → v ∈ K → ∀ L₁ L₂ : List (List α), (∀ z ∈ L₁, z ∈ K) →
      (∀ z ∈ L₂, z ∈ K) → u ++ L₁.flatten = v ++ L₂.flatten → u.length < v.length → False := by
    intro u v hu hv L₁ L₂ h₁ h₂ heq hlt
    refine h (L₁ ++ [u]) v L₂ (fun z hz => ?_) hv h₂ u (fun hu' => hnil (hu' ▸ hu)) hlt ?_
    · rcases List.mem_append.mp hz with hz | hz
      · exact h₁ z hz
      · exact (List.mem_singleton.mp hz) ▸ hu
    · rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc, heq]
  intro L₁ L₂ h₁ h₂ heq
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons z L₂ =>
      have hz : z = [] := by
        simp only [List.flatten_nil, List.flatten_cons] at heq
        exact (List.append_eq_nil_iff.mp heq.symm).1
      exact (hnil (hz ▸ h₂ z List.mem_cons_self)).elim
  | cons u L₁ ih =>
    cases L₂ with
    | nil =>
      have hu : u = [] := by
        simp only [List.flatten_nil, List.flatten_cons] at heq
        exact (List.append_eq_nil_iff.mp heq).1
      exact (hnil (hu ▸ h₁ u List.mem_cons_self)).elim
    | cons v L₂ =>
      simp only [List.flatten_cons] at heq
      have hu := h₁ u List.mem_cons_self
      have hv := h₂ v List.mem_cons_self
      have h₁' := fun z hz => h₁ z (List.mem_cons_of_mem u hz)
      have h₂' := fun z hz => h₂ z (List.mem_cons_of_mem v hz)
      rcases lt_trichotomy u.length v.length with hlt | hlen | hlt
      · exact (key u v hu hv L₁ L₂ h₁' h₂' heq hlt).elim
      · obtain ⟨rfl, heq⟩ := List.append_inj heq hlen
        rw [ih L₂ h₁' h₂' (List.append_cancel_left heq)]
      · exact (key v u hv hu L₂ L₁ h₂' h₁' heq.symm hlt).elim

private theorem flatten_take_of_le (Ms : List (List α)) {a b : ℕ} (h : a ≤ b) :
    (Ms.take b).flatten = (Ms.take a).flatten ++ ((Ms.drop a).take (b - a)).flatten := by
  rw [← List.flatten_append, ← List.take_add, Nat.add_sub_cancel' h]

/-- A prefix of a factorized word either ends at a cut of the factorization or strictly inside
one of its factors. -/
private theorem exists_cut_of_prefix {Ms : List (List α)} {p : List α} (hp : p <+: Ms.flatten) :
    ∃ j, (Ms.take j).flatten = p ∨ ∃ z t, Ms[j]? = some z ∧ 0 < t ∧ t < z.length ∧
      p = (Ms.take j).flatten ++ z.take t := by
  induction Ms generalizing p with
  | nil => exact ⟨0, Or.inl (List.eq_nil_of_prefix_nil hp).symm⟩
  | cons z Ms ih =>
    rw [List.flatten_cons] at hp
    rcases lt_or_ge p.length z.length with hlt | hle
    · have hpz : p <+: z := List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hlt.le
      rcases Nat.eq_zero_or_pos p.length with h0 | h0
      · exact ⟨0, Or.inl (by simpa using (List.length_eq_zero_iff.mp h0).symm)⟩
      · exact ⟨0, Or.inr ⟨z, p.length, rfl, h0, hlt, by
          simpa using List.prefix_iff_eq_take.mp hpz⟩⟩
    · obtain ⟨p', rfl⟩ : z <+: p :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hp hle
      obtain ⟨j, hj⟩ := ih ((List.prefix_append_right_inj z).mp hp)
      refine ⟨j + 1, ?_⟩
      simp only [List.take_succ_cons, List.flatten_cons, List.getElem?_cons_succ]
      rcases hj with hj | ⟨y, t, hy, ht, hty, hj⟩
      · exact Or.inl (by rw [hj])
      · exact Or.inr ⟨y, t, hy, ht, hty, by rw [hj, List.append_assoc]⟩

/-- Two positions of a factorization `L` inside a message factorized as `Ms` that fall at the same
offset of the same codeword of `Ms` give a circular dependence. -/
private theorem false_of_state_eq {K : Language α} (h : IsCircularCode K) (hnil : [] ∉ K)
    {Ms L : List (List α)} (hMs : ∀ z ∈ Ms, z ∈ K) (hL : ∀ z ∈ L, z ∈ K) {u z : List α}
    {i i' j j' t : ℕ} (hii' : i < i') (hi'L : i' ≤ L.length)
    (hz : Ms[j]? = some z) (hz' : Ms[j']? = some z) (ht : 0 < t) (htz : t < z.length)
    (hi : u ++ (L.take i).flatten = (Ms.take j).flatten ++ z.take t)
    (hi' : u ++ (L.take i').flatten = (Ms.take j').flatten ++ z.take t) : False := by
  set U := (L.drop i).take (i' - i) with hU
  have hUK : ∀ y ∈ U, y ∈ K := fun y hy => hL y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  have hPU : u ++ (L.take i').flatten = u ++ (L.take i).flatten ++ U.flatten := by
    rw [flatten_take_of_le L hii'.le, List.append_assoc]
  have hUne : 0 < U.flatten.length := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil U
      (List.ne_nil_of_length_pos (by simp only [hU, List.length_take, List.length_drop]; omega))
    refine List.length_pos_of_ne_nil fun h0 => hnil ?_
    exact (List.flatten_eq_nil_iff.mp h0 y hy) ▸ hUK y hy
  have hzK : z ∈ K := hMs z (List.mem_of_getElem? hz)
  have hsucc : ∀ {j}, Ms[j]? = some z → (Ms.take (j + 1)).flatten = (Ms.take j).flatten ++ z :=
    fun hz => by rw [List.take_add_one, hz]; simp
  have hlt : (z.take t).length = t := by simp only [List.length_take]; omega
  have e1 := congrArg List.length hi
  have e2 := congrArg List.length hi'
  have e3 := congrArg List.length hPU
  simp only [List.length_append, hlt] at e1 e2 e3
  have hjj' : j < j' := by
    by_contra hle
    rcases (Nat.le_of_not_lt hle).lt_or_eq with hlt' | rfl
    · have e4 := congrArg List.length (flatten_take_of_le Ms (by omega : j' + 1 ≤ j))
      have e5 := congrArg List.length (hsucc hz')
      simp only [List.length_append] at e4 e5
      omega
    · omega
  set V := (Ms.drop (j + 1)).take (j' - (j + 1))
  have hVK : ∀ y ∈ V, y ∈ K := fun y hy => hMs y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  have hcut : (Ms.take j').flatten = (Ms.take j).flatten ++ z ++ V.flatten := by
    rw [flatten_take_of_le Ms hjj', hsucc hz]
  refine h U z V hUK hzK hVK (z.take t) (List.ne_nil_of_length_pos (by omega)) (by omega)
    (List.append_cancel_left (as := (Ms.take j).flatten) ?_)
  calc (Ms.take j).flatten ++ (z.take t ++ U.flatten) = u ++ (L.take i').flatten := by
        rw [hPU, hi, List.append_assoc]
    _ = _ := by rw [hi', hcut]; simp only [List.append_assoc]

/-- The possible states (codeword, offset strictly inside it) of a position inside a message. -/
private def stateSet (K : Language α) : Set (List α × ℕ) := {q | q.1 ∈ K ∧ q.2 < q.1.length}

private theorem stateSet_finite {K : Language α} (hfin : Set.Finite K) :
    (stateSet K).Finite := by
  refine (hfin.biUnion fun z _ => (Set.finite_singleton z).prod (Set.finite_Iio z.length)).subset ?_
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  exact Set.mem_biUnion hz ⟨Set.mem_singleton z, ht⟩

private theorem flatten_take_prefix (L : List (List α)) (i : ℕ) :
    (L.take i).flatten <+: L.flatten := by
  conv_rhs => rw [← List.take_append_drop i L]
  rw [List.flatten_append]
  exact List.prefix_append _ _

/-- In a circular code, among any `|stateSet K| + 1` consecutive cut points of a factorization
inside a message, one is also a cut point of the message's factorization. -/
private theorem exists_shared_of_window {K : Language α} (hfin : Set.Finite K)
    (h : IsCircularCode K) (hnil : [] ∉ K) {Ms L : List (List α)} (hMs : ∀ z ∈ Ms, z ∈ K)
    (hL : ∀ z ∈ L, z ∈ K) {u : List α} (hpre : u ++ L.flatten <+: Ms.flatten) {a : ℕ}
    (ha : a + (stateSet K).ncard ≤ L.length) :
    ∃ i, a ≤ i ∧ i ≤ a + (stateSet K).ncard ∧
      ∃ j, (Ms.take j).flatten = u ++ (L.take i).flatten := by
  have hS := stateSet_finite hfin
  set N := (stateSet K).ncard with hN
  by_contra hall
  push Not at hall
  have hex : ∀ i ∈ Finset.Icc a (a + N), ∃ q : List α × ℕ, ∃ j, Ms[j]? = some q.1 ∧ 0 < q.2 ∧
      q.2 < q.1.length ∧ u ++ (L.take i).flatten = (Ms.take j).flatten ++ q.1.take q.2 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hp : u ++ (L.take i).flatten <+: Ms.flatten :=
      ((List.prefix_append_right_inj u).mpr (flatten_take_prefix L i)).trans hpre
    obtain ⟨j, hj | ⟨z, t, hz, ht, htz, hj⟩⟩ := exists_cut_of_prefix hp
    · exact (hall i hi.1 hi.2 j hj).elim
    · exact ⟨(z, t), j, hz, ht, htz, hj⟩
  choose! f g hfg using hex
  have hmaps : Set.MapsTo f (Finset.Icc a (a + N) : Set ℕ) hS.toFinset := fun i hi => by
    obtain ⟨hz, -, htz, -⟩ := hfg i hi
    rw [Set.Finite.coe_toFinset]
    exact ⟨hMs _ (List.mem_of_getElem? hz), htz⟩
  have hcard : hS.toFinset.card < (Finset.Icc a (a + N)).card := by
    rw [← Set.ncard_eq_toFinset_card _ hS, Nat.card_Icc]
    omega
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have key : ∀ x ∈ Finset.Icc a (a + N), ∀ y ∈ Finset.Icc a (a + N), x < y → f x = f y → False := by
    intro x hx y hy hlt hfxy
    obtain ⟨hz, ht, htz, hj⟩ := hfg x hx
    obtain ⟨hz', -, -, hj'⟩ := hfg y hy
    rw [hfxy] at hz ht htz hj
    rw [Finset.mem_Icc] at hy
    exact false_of_state_eq h hnil hMs hL hlt (by omega) hz hz' ht htz hj hj'
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact key x hx y hy hlt hfxy
  · exact key y hy x hx hlt hfxy.symm

/-- In a code, a factorization inside a message agrees with the message's factorization between
two common cut points. -/
private theorem shared_of_between {K : Language α} (hK : IsUniquelyDecodable K)
    {Ms L : List (List α)} (hMs : ∀ z ∈ Ms, z ∈ K) (hL : ∀ z ∈ L, z ∈ K) {u : List α}
    {i k i' j j' : ℕ} (hik : i ≤ k) (hki' : k ≤ i')
    (hj : (Ms.take j).flatten = u ++ (L.take i).flatten)
    (hj' : (Ms.take j').flatten = u ++ (L.take i').flatten) :
    ∃ j'', (Ms.take j'').flatten = u ++ (L.take k).flatten := by
  rcases le_total j j' with hjj | hjj
  · have hAB : (Ms.drop j).take (j' - j) = (L.drop i).take (i' - i) :=
      hK _ _ (fun y hy => hMs y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
        (fun y hy => hL y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
        (List.append_cancel_left (as := (Ms.take j).flatten) (by
          rw [← flatten_take_of_le Ms hjj, hj', flatten_take_of_le L (hik.trans hki'), hj,
            List.append_assoc]))
    refine ⟨j + min (k - i) (j' - j), ?_⟩
    rw [List.take_add, ← List.take_take, List.flatten_append, hj, hAB, List.take_take,
      min_eq_left (Nat.sub_le_sub_right hki' i), flatten_take_of_le L hik, List.append_assoc]
  · have e1 := congrArg List.length (flatten_take_of_le Ms hjj)
    have e2 := congrArg List.length (flatten_take_of_le L hik)
    have e3 := congrArg List.length (flatten_take_of_le L hki')
    rw [hj, hj'] at e1
    simp only [List.length_append] at e1 e2 e3
    refine ⟨j, ?_⟩
    rw [hj, flatten_take_of_le L hik,
      List.eq_nil_of_length_eq_zero (l := ((L.drop i).take (k - i)).flatten) (by omega),
      List.append_nil]

/-- **[JurgensenKonstantinidis1997, Corollary 6.1]**, from circular to uniformly synchronous: a
finite circular code of nonempty words is uniformly synchronous. Among `N + 1` consecutive cut
points of a product of codewords inside a message, where `N` bounds the number of pairs
(codeword, inner offset), two would fall at the same offset of the same codeword unless one of
them is a cut point of the message; equal offsets would give a circular dependence. Between two
common cut points the factorizations agree, since `K` is a code. -/
theorem IsCircularCode.exists_isUniformlySynchronous {K : Language α} (hfin : Set.Finite K)
    (hnil : [] ∉ K) (h : IsCircularCode K) : ∃ n, IsUniformlySynchronous K n := by
  have hK := h.isUniquelyDecodable hnil
  rw [exists_isUniformlySynchronous_iff]
  refine ⟨(stateSet K).ncard, fun L₁ L₂ hl₁ hl₂ hK₁ hK₂ => ⟨Language.join_mem_kstar hK₁,
    Language.join_mem_kstar hK₂, fun u v huv => ?_⟩⟩
  obtain ⟨Ms, hMs, hMsK⟩ := Language.mem_kstar.mp huv
  have hLK : ∀ z ∈ L₁ ++ L₂, z ∈ K := fun z hz => (List.mem_append.mp hz).elim (hK₁ z) (hK₂ z)
  have hlen : (L₁ ++ L₂).length = (stateSet K).ncard + (stateSet K).ncard := by simp [hl₁, hl₂]
  have hpre : u ++ (L₁ ++ L₂).flatten <+: Ms.flatten :=
    ⟨v, by rw [← hMs, List.flatten_append]; simp only [List.append_assoc]⟩
  obtain ⟨i, -, hi, j, hj⟩ := exists_shared_of_window hfin h hnil hMsK hLK hpre (a := 0)
    (by omega)
  obtain ⟨i', hi', -, j', hj'⟩ := exists_shared_of_window hfin h hnil hMsK hLK hpre
    (a := (stateSet K).ncard) (by omega)
  obtain ⟨j'', hj''⟩ := shared_of_between hK hMsK hLK (by omega : i ≤ (stateSet K).ncard) hi' hj hj'
  rw [List.take_left' hl₁] at hj''
  refine ⟨hj'' ▸ Language.join_mem_kstar fun z hz => hMsK z (List.mem_of_mem_take hz), ?_⟩
  have hsplit := List.take_append_drop j'' Ms
  rw [← hsplit, List.flatten_append, hj''] at hMs
  have hyv : L₂.flatten ++ v = (Ms.drop j'').flatten :=
    List.append_cancel_left (as := u ++ L₁.flatten) (by simpa only [List.append_assoc] using hMs)
  rw [hyv]
  exact Language.join_mem_kstar fun z hz => hMsK z (List.mem_of_mem_drop hz)

/-- **[JurgensenKonstantinidis1997, Corollary 6.1]**: a finite code of nonempty words is circular
if and only if it is uniformly synchronous. -/
theorem isCircularCode_iff_exists_isUniformlySynchronous {K : Language α} (hfin : Set.Finite K)
    (hnil : [] ∉ K) (hK : IsUniquelyDecodable K) :
    IsCircularCode K ↔ ∃ n, IsUniformlySynchronous K n :=
  ⟨IsCircularCode.exists_isUniformlySynchronous hfin hnil, fun ⟨_, h⟩ => h.isCircularCode hK⟩

/-! ### Example 4.2 (noiseless channel) -/

/-- A prefix code of nonempty words in which no codeword starts strictly inside a codeword of a
message is uniformly synchronous with delay `1`. -/
theorem isUniformlySynchronous_one_of_forall_drop {K : Language α} (hK : IsPrefixFree K)
    (hnil : [] ∉ K)
    (h : ∀ z ∈ K, ∀ k, 0 < k → k < z.length → ∀ F ∈ K, ∀ rest ∈ K∗, ∀ v,
      z.drop k ++ rest ≠ F ++ v) :
    IsUniformlySynchronous K 1 := by
  have key : ∀ F ∈ K, ∀ (Ms : List (List α)), (∀ z ∈ Ms, z ∈ K) → ∀ u v,
      u ++ F ++ v = Ms.flatten → u ∈ K∗ ∧ v ∈ K∗ := by
    intro F hF Ms
    induction Ms with
    | nil =>
      intro _ u v huv
      exact (hnil ((List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp huv).1).2 ▸ hF)).elim
    | cons z Ms ih =>
      intro hMs u v huv
      have hz := hMs z List.mem_cons_self
      have hMs' := fun y hy => hMs y (List.mem_cons_of_mem z hy)
      rw [List.flatten_cons] at huv
      rcases Nat.eq_zero_or_pos u.length with hu | hu
      · obtain rfl := List.length_eq_zero_iff.mp hu
        rw [List.nil_append] at huv
        have hFz : F = z := by
          rcases List.prefix_or_prefix_of_prefix (huv ▸ List.prefix_append F v)
            (List.prefix_append z Ms.flatten) with hp | hp
          · exact hK F hF z hz hp
          · exact (hK z hz F hF hp).symm
        subst hFz
        exact ⟨Language.nil_mem_kstar _, Language.mem_kstar.mpr
          ⟨Ms, List.append_cancel_left huv, hMs'⟩⟩
      have hpre : u <+: z ++ Ms.flatten :=
        huv ▸ (List.prefix_append u F).trans (List.prefix_append _ v)
      rcases le_or_gt z.length u.length with hle | hlt
      · obtain ⟨u', rfl⟩ : z <+: u :=
          List.prefix_of_prefix_length_le (List.prefix_append z Ms.flatten) hpre hle
        obtain ⟨hu', hv⟩ := ih hMs' u' v
          (List.append_cancel_left (by simpa only [List.append_assoc] using huv))
        exact ⟨append_mem_kstar (Language.mem_kstar.mpr ⟨[z], by simp, by simpa using hz⟩) hu',
          hv⟩
      · obtain ⟨r, rfl⟩ : u <+: z :=
          List.prefix_of_prefix_length_le hpre (List.prefix_append z Ms.flatten) hlt.le
        refine (h _ hz u.length hu hlt F hF Ms.flatten
          (Language.mem_kstar.mpr ⟨Ms, rfl, hMs'⟩) v ?_).elim
        rw [List.drop_left]
        exact (List.append_cancel_left (by simpa only [List.append_assoc] using huv)).symm
  intro L hL hLK u v huv
  obtain ⟨F, rfl⟩ := List.length_eq_one_iff.mp hL
  have hF := hLK F List.mem_cons_self
  have hFK : F ∈ K∗ := Language.mem_kstar.mpr ⟨[F], by simp, by simpa using hF⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at huv ⊢
  obtain ⟨Ms, hMs, hMsK⟩ := Language.mem_kstar.mp huv
  obtain ⟨hu, hv⟩ := key F hF Ms hMsK u v hMs
  exact ⟨append_mem_kstar hu hFK, append_mem_kstar hFK hv⟩

/-- **[JurgensenKonstantinidis1997, Example 4.2]**, noiseless channel: the code
`{0001, 01011}` is uniformly synchronous with delay `1`. -/
theorem isUniformlySynchronous_example42 :
    IsUniformlySynchronous
      ({[false, false, false, true], [false, true, false, true, true]} : Set (List Bool)) 1 := by
  refine isUniformlySynchronous_one_of_forall_drop ?_ ?_ ?_
  · simp only [IsPrefixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl) y (rfl | rfl) <;> decide
  · intro h
    change [] ∈ ({_, _} : Set (List Bool)) at h
    simp at h
  · intro z hz k hk hkz F hF rest hrest v heq
    change z ∈ ({_, _} : Set (List Bool)) at hz
    change F ∈ ({_, _} : Set (List Bool)) at hF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hF
    rcases hz with rfl | rfl <;> rcases hF with rfl | rfl <;>
    · obtain ⟨Ms, rfl, hMs⟩ := Language.mem_kstar.mp hrest
      simp only [List.length_cons, List.length_nil] at hkz
      interval_cases k <;>
      · cases Ms with
        | nil => simp at heq
        | cons c Ms =>
          have hc : c ∈ ({_, _} : Set (List Bool)) := hMs c List.mem_cons_self
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
          rcases hc with rfl | rfl <;> simp at heq

end Cslib.Language
