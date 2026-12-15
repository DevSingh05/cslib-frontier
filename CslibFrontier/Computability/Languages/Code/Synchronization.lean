/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.OmegaCodes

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

end Cslib.Language
