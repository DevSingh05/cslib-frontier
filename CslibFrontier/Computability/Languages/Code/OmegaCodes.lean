/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Cslib.Foundations.Data.OmegaSequence.Flatten

/-!
# ω-codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §3, Definitions 3.4 and 3.5] call a
language `K` of nonempty words an *ω-code* if every right-infinite word has at most one
factorization into words of `K`. This file formalizes ω-codes with Cslib's `ωSequence.flatten`
and proves:

* Proposition 3.1, `𝒦_ω ⊆ 𝒦_*`: every ω-code is a code (`IsOmegaCode.isUniquelyDecodable`). Two
  different factorizations of a finite word, followed by the same infinite repetition of a
  codeword, would give two factorizations of an infinite word.
* Every prefix code of nonempty words is an ω-code (`IsPrefixFree.isOmegaCode`, stated on
  p. 550), and hence so is every block code (Example 3.1(2)).
* Example 3.1(4): `{0, 01, 11}` is a code but not an ω-code, since
  `0 (11)^ω = 01 (11)^ω`; so the inclusion `𝒦_ω ⊆ 𝒦_*` is proper.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*} [Inhabited α]

/-- `K` is an *ω-code* [JurgensenKonstantinidis1997, Definitions 3.4, 3.5]: it does not contain
the empty word, and an infinite word has at most one factorization into words of `K`. -/
def IsOmegaCode (K : Set (List α)) : Prop :=
  [] ∉ K ∧ ∀ ls ls' : ωSequence (List α), (∀ k, ls k ∈ K) → (∀ k, ls' k ∈ K) →
    ls.flatten = ls'.flatten → ls = ls'

omit [Inhabited α] in
private theorem take_const (v : List α) (m : ℕ) :
    (ωSequence.const v).take m = List.replicate m v :=
  List.ext_getElem (by simp) fun i _ _ => by simp [get_const]

private theorem flatten_append_const {L : List (List α)} {v : List α} (hv : v ≠ [])
    (hL : ∀ w ∈ L, w ≠ []) :
    (L ++ω ωSequence.const v).flatten = L.flatten ++ω (ωSequence.const v).flatten := by
  have hpos : ∀ k, 0 < ((L ++ω ωSequence.const v) k).length := by
    intro k
    rcases lt_or_ge k L.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact List.length_pos_iff.mpr (hL _ (List.getElem_mem hk))
    · rw [get_append_right' hk, get_const]
      exact List.length_pos_iff.mpr hv
  rw [← append_flatten hpos L.length, take_append_of_le_length (h := le_rfl), List.take_length,
    drop_append_ωSequence]

/-- **[JurgensenKonstantinidis1997, Proposition 3.1]** Every ω-code is a code. -/
theorem IsOmegaCode.isUniquelyDecodable {K : Set (List α)} (h : IsOmegaCode K) :
    IsUniquelyDecodable K := by
  intro L₁ L₂ h₁ h₂ hflat
  rcases K.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · cases L₁ with
    | nil => cases L₂ with
      | nil => rfl
      | cons w _ => exact absurd (h₂ w List.mem_cons_self) (Set.notMem_empty w)
    | cons w _ => exact absurd (h₁ w List.mem_cons_self) (Set.notMem_empty w)
  have hv0 : v ≠ [] := fun h0 => h.1 (h0 ▸ hv)
  have hne : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) → ∀ w ∈ L, w ≠ [] :=
    fun L hL w hw h0 => h.1 (h0 ▸ hL w hw)
  have hmem : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) →
      ∀ k, (L ++ω ωSequence.const v) k ∈ K := by
    intro L hL k
    rcases lt_or_ge k L.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact hL _ (List.getElem_mem hk)
    · rw [get_append_right' hk, get_const]
      exact hv
  have hseq := h.2 _ _ (hmem L₁ h₁) (hmem L₂ h₂) (by
    rw [flatten_append_const hv0 (hne L₁ h₁), flatten_append_const hv0 (hne L₂ h₂), hflat])
  -- Compare the first `|L₁| + |L₂|` entries of the two sequences.
  have htake := congrArg (·.take (L₁.length + L₂.length)) hseq
  rw [← append_take, Nat.add_comm, ← append_take, take_const, take_const] at htake
  have hlen := congrArg (fun L : List (List α) => L.flatten.length) htake
  simp only [List.flatten_append, List.length_append, hflat, List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul] at hlen
  have hv' : 0 < v.length := List.length_pos_iff.mpr hv0
  have hl : L₂.length = L₁.length := Nat.eq_of_mul_eq_mul_right hv' (by omega)
  exact List.append_inj_left htake (by simp [hl])

omit [Inhabited α] in
private theorem prefix_of_append_eq {x y : List α} {a b : ωSequence α} (hxy : x ++ω a = y ++ω b)
    (hle : x.length ≤ y.length) : x <+: y := by
  have := congrArg (·.take x.length) hxy
  simp only [take_append_of_le_length (h := le_rfl), List.take_length,
    take_append_of_le_length (h := hle)] at this
  exact this ▸ List.take_prefix _ _

/-- In a factorization over a prefix code, the first codeword and the rest are determined. -/
private theorem prefixFree_head_eq_and_tail {K : Set (List α)} (h : IsPrefixFree K)
    (hK : [] ∉ K) {ls ls' : ωSequence (List α)} (hls : ∀ k, ls k ∈ K) (hls' : ∀ k, ls' k ∈ K)
    (hflat : ls.flatten = ls'.flatten) : ls 0 = ls' 0 ∧ ls.tail.flatten = ls'.tail.flatten := by
  have hpos : ∀ (s : ωSequence (List α)), (∀ k, s k ∈ K) → ∀ k, 0 < (s k).length :=
    fun s hs k => List.length_pos_iff.mpr fun h0 => hK (h0 ▸ hs k)
  rw [← cons_flatten (hpos ls hls), ← cons_flatten (hpos ls' hls')] at hflat
  have hhead : ls 0 = ls' 0 := by
    rcases le_total (ls 0).length (ls' 0).length with hle | hle
    · exact h _ (hls 0) _ (hls' 0) (prefix_of_append_eq hflat hle)
    · exact (h _ (hls' 0) _ (hls 0) (prefix_of_append_eq hflat.symm hle)).symm
  exact ⟨hhead, (append_left_right_injective _ _ _ _ hflat (congrArg List.length hhead)).2⟩

/-- **[JurgensenKonstantinidis1997, §6, p. 550]** Every prefix code of nonempty words is an
ω-code: the first codeword of a factorization is the unique codeword that is a prefix of the
infinite word. -/
theorem IsPrefixFree.isOmegaCode {K : Set (List α)} (h : IsPrefixFree K) (hK : [] ∉ K) :
    IsOmegaCode K := by
  refine ⟨hK, fun ls ls' hls hls' hflat => ωSequence.ext fun k => ?_⟩
  induction k generalizing ls ls' with
  | zero => exact (prefixFree_head_eq_and_tail h hK hls hls' hflat).1
  | succ k ih =>
    rw [get_succ, get_succ]
    exact ih ls.tail ls'.tail (fun k => hls (k + 1)) (fun k => hls' (k + 1))
      (prefixFree_head_eq_and_tail h hK hls hls' hflat).2

/-- **[JurgensenKonstantinidis1997, Example 3.1(2)]** Block codes, whose words all have the same
positive length, are ω-codes. -/
theorem isOmegaCode_of_forall_length_eq {K : Set (List α)} {n : ℕ} (hn : 0 < n)
    (hK : ∀ w ∈ K, w.length = n) : IsOmegaCode K :=
  IsPrefixFree.isOmegaCode (fun x hx y hy hxy => hxy.eq_of_length (by rw [hK x hx, hK y hy]))
    fun h => absurd (hK [] h) (by simpa using hn.ne)

/-! ### Example 3.1(4) -/

/-- The language `{0, 01, 11}` over `Bool`. -/
def omegaCodeExample : Set (List Bool) := {[false], [false, true], [true, true]}

/-- **[JurgensenKonstantinidis1997, Example 3.1(4)]** `{0, 01, 11}` is a code (it is a suffix
code). -/
theorem isUniquelyDecodable_omegaCodeExample : IsUniquelyDecodable omegaCodeExample := by
  refine IsSuffixFree.isUniquelyDecodable ?_ (by simp [omegaCodeExample])
  simp only [IsSuffixFree, omegaCodeExample, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> decide

/-- **[JurgensenKonstantinidis1997, Example 3.1(4)]** `{0, 01, 11}` is not an ω-code:
`0 (11)^ω = 01 (11)^ω`. Hence `𝒦_ω ⊊ 𝒦_*`. -/
theorem not_isOmegaCode_omegaCodeExample : ¬IsOmegaCode omegaCodeExample := by
  rintro ⟨-, h⟩
  have hc : ∀ k, 0 < ((ωSequence.const [true, true]) k).length := fun k => by simp [get_const]
  have hF : (ωSequence.const [true, true]).flatten = ωSequence.const true := by
    ext n
    have := (forall_flatten_iff hc (· = true)).mpr fun k => by simp [get_const]
    rw [this n, get_const]
  have hpos : ∀ (w : List Bool), w ≠ [] →
      ∀ k, 0 < ((w ::ω ωSequence.const [true, true]) k).length := by
    intro w hw k
    cases k with
    | zero => simpa [get_zero_cons] using List.length_pos_iff.mpr hw
    | succ k => simp [get_succ_cons]
  have hmem : ∀ w ∈ omegaCodeExample, ∀ k, (w ::ω ωSequence.const [true, true]) k ∈
      omegaCodeExample := by
    intro w hw k
    cases k with
    | zero => simpa [get_zero_cons] using hw
    | succ k => simp [get_succ_cons, get_const, omegaCodeExample]
  have heq := h _ _ (hmem [false] (by simp [omegaCodeExample]))
    (hmem [false, true] (by simp [omegaCodeExample])) (by
      rw [← cons_flatten (hpos _ (by simp)), ← cons_flatten (hpos _ (by simp))]
      simp only [head_cons, tail_cons, hF]
      rw [show [false, true] = [false] ++ [true] from rfl, append_append_ωSequence,
        singleton_append_ωSequence true, ← const_eq])
  have := congrArg (· 0) heq
  simp [get_zero_cons] at this

end Cslib.Language
