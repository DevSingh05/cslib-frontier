/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Cslib.Foundations.Data.OmegaSequence.Flatten
public import Mathlib.Data.Fintype.Pigeonhole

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
* Example 3.1(3): `{101, 01}` is an ω-code and a (−ω)-code.
* Theorem 4.5, ⇒: a language of nonempty words with finite deciphering delay
  (`HasDecipheringDelay`, Definition 4.4 for the noiseless channel) is an ω-code
  (`HasDecipheringDelay.isOmegaCode`); the languages with delay `0` are the prefix codes.
* (−ω)-codes (`IsNegOmegaCode`), via reversal: every (−ω)-code is a code, suffix codes are
  (−ω)-codes, and by Example 3.1(4) the classes of ω-codes and (−ω)-codes are incomparable.
* Theorem 5.1 for η = ω: a letter-to-word encoding is injective on infinite words if and only if
  it is injective on letters and its image is an ω-code (`injective_flatten_map_iff`).
* Theorem 3.1: for a language `K` of nonempty words, with `factorizations K s` the set of
  factorizations of an infinite word `s` over `K`, the following are equivalent: (a) `K` is a
  code; (b) for every `u ∈ K⁺`, `u^ω` has at most one factorization
  (`isUniquelyDecodable_iff_forall_subsingleton_factorizations`); (c) for every nonempty `u`,
  `u^ω` has finitely many factorizations (`isUniquelyDecodable_iff_forall_finite_factorizations`);
  (d) every `x v^ω` with `v` nonempty has finitely many factorizations
  (`isUniquelyDecodable_iff_forall_finite_factorizations_append`). The key step, (a) ⇒ (b), uses
  that among any `|u| + 1` consecutive cut points of a factorization of `u^ω` two have the same
  residue modulo `|u|`; unique decodability turns this into `P ++ B = U^t ++ P` for the
  factorization prefix `P`, so `P` is a prefix of the periodic factorization. For (a) ⇒ (d),
  every factorization of `x v^ω` continues, from some cut point, with the unique factorization of
  a periodic word, and is determined by the residues of that cut point. Conversely, two different
  factorizations `L₁ ≠ L₂` of a word `w` give the infinitely many factorizations `L₁ⁿ L₂ L₁^ω` of
  `w^ω`.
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

omit [Inhabited α] in
private theorem mem_of_mem_take {K : Set (List α)} {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ∈ K) (n : ℕ) : ∀ w ∈ ls.take n, w ∈ K := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [take_get]
  exact hls i

omit [Inhabited α] in
private theorem le_length_flatten_take {K : Set (List α)} (hK : [] ∉ K) {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ∈ K) (n : ℕ) : n ≤ (ls.take n).flatten.length := by
  simpa [List.length_flatten] using List.length_le_sum_of_one_le ((ls.take n).map List.length) (by
    simp only [List.mem_map]
    rintro _ ⟨w, hw, rfl⟩
    exact List.length_pos_iff.mpr fun h0 => hK (h0 ▸ mem_of_mem_take hls n w hw))

private theorem flatten_append {L : List (List α)} {s : ωSequence (List α)}
    (hs : ∀ k, 0 < (s k).length) (hL : ∀ w ∈ L, w ≠ []) :
    (L ++ω s).flatten = L.flatten ++ω s.flatten := by
  have hpos : ∀ k, 0 < ((L ++ω s) k).length := by
    intro k
    rcases lt_or_ge k L.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact List.length_pos_iff.mpr (hL _ (List.getElem_mem hk))
    · rw [get_append_right' hk]
      exact hs _
  rw [← append_flatten hpos L.length, take_append_of_le_length (h := le_rfl), List.take_length,
    drop_append_ωSequence]

private theorem flatten_append_const {L : List (List α)} {v : List α} (hv : v ≠ [])
    (hL : ∀ w ∈ L, w ≠ []) :
    (L ++ω ωSequence.const v).flatten = L.flatten ++ω (ωSequence.const v).flatten :=
  flatten_append (fun k => by simpa [get_const] using List.length_pos_iff.mpr hv) hL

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

/-! ### Theorem 3.1: codes and periodic infinite words -/

/-- `l^ω` is a fixed point of `l ++ω ·`. -/
private theorem flatten_const_eq_append {l : List α} (hl : l ≠ []) :
    (ωSequence.const l).flatten = l ++ω (ωSequence.const l).flatten := by
  have hpos : ∀ k, 0 < ((ωSequence.const l) k).length := fun k => by
    simpa [get_const] using List.length_pos_iff.mpr hl
  conv_lhs => rw [← cons_flatten hpos]
  simp [head, get_const, tail_const]

/-- The only fixed point of `l ++ω ·`, for a nonempty `l`, is `l^ω`. -/
private theorem eq_flatten_const_of_eq_append {l : List α} (hl : l ≠ []) {s : ωSequence α}
    (hs : s = l ++ω s) : s = (ωSequence.const l).flatten := by
  have ht := flatten_const_eq_append hl
  refine ωSequence.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hs, ht]
    rcases lt_or_ge n l.length with h | h
    · rw [get_append_left _ _ _ h, get_append_left _ _ _ h]
    · rw [get_append_right' h, get_append_right' h]
      exact ih _ (by have := List.length_pos_iff.mpr hl; omega)

omit [Inhabited α] in
private theorem eq_replicate_append_of_eq_append {l : List α} {s : ωSequence α}
    (hs : s = l ++ω s) (t : ℕ) : s = (List.replicate t l).flatten ++ω s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, List.flatten_cons, append_append_ωSequence, ← ih, ← hs]

omit [Inhabited α] in
/-- A list `P` with `P ++ B = Z ++ P` is a prefix of a power of `Z`. -/
private theorem prefix_replicate_of_append_eq {Z : List α} :
    ∀ (n : ℕ) {P B : List α}, P ++ B = Z ++ P → P.length ≤ n * Z.length →
      P <+: (List.replicate n Z).flatten
  | 0, P, _, _, hle => by simp_all
  | n + 1, P, B, h, hle => by
    rw [List.replicate_succ, List.flatten_cons]
    have hP : P <+: Z ++ P := h ▸ List.prefix_append P B
    rcases le_total P.length Z.length with h' | h'
    · exact (List.prefix_of_prefix_length_le hP (List.prefix_append Z P) h').trans
        (List.prefix_append _ _)
    · obtain ⟨P', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append Z P) hP h'
      refine (List.prefix_append_right_inj _).mpr (prefix_replicate_of_append_eq n (B := B)
        (by simpa using h) ?_)
      simp only [List.length_append, Nat.succ_mul] at hle
      omega

/-- Over a code, if the cut points after `j` and after `j + d` codewords of a factorization of
`u^ω`, for `u = U.flatten` with `U` a nonempty list of codewords, have the same residue modulo
`|u|`, then the first `j` codewords agree with the periodic factorization `U^ω`. -/
private theorem take_eq_of_mod_eq {K : Set (List α)} (h : IsUniquelyDecodable K) (hK : [] ∉ K)
    {U : List (List α)} (hU : U ≠ []) (hUK : ∀ w ∈ U, w ∈ K) {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ∈ K) (hflat : ls.flatten = (ωSequence.const U.flatten).flatten)
    {j d : ℕ} (hd : 0 < d)
    (hmod : (ls.take (j + d)).flatten.length % U.flatten.length =
      (ls.take j).flatten.length % U.flatten.length) :
    ls.take j = (ωSequence.const U).flatten.take j := by
  set c := (ωSequence.const U).flatten
  set cf := (ωSequence.const U.flatten).flatten
  have hne : ∀ w ∈ K, w ≠ [] := fun w hw h0 => hK (h0 ▸ hw)
  have hu : U.flatten ≠ [] := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil U hU
    exact fun h0 => hne w (hUK w hw) (List.flatten_eq_nil_iff.mp h0 w hw)
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (hne _ (hls k))
  have hmemTake := mem_of_mem_take hls
  have hT : ∀ j, (ls.take j).flatten = cf.take (ls.take j).flatten.length := fun j => by
    rw [← hflat, ← append_flatten hpos j, take_append_of_le_length (h := le_rfl),
      List.take_length]
  set P := ls.take j
  set B := (ls.drop j).take d
  have hPB : ls.take (j + d) = P ++ B := take_add _ _ _
  -- The two cut points have the same residue, so `B` is as long as a power of `u`.
  rw [hPB, List.flatten_append, List.length_append] at hmod
  obtain ⟨t, ht⟩ : U.flatten.length ∣ B.flatten.length := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.add_sub_cancel_left] using Nat.sub_mod_eq_zero_of_mod_eq hmod
  set Ut := (List.replicate t U).flatten
  have hUt : Ut.flatten = (List.replicate t U.flatten).flatten := by
    simp [Ut, List.flatten_flatten, List.map_replicate]
  have hlenUt : (List.replicate t U.flatten).flatten.length = U.flatten.length * t := by
    simp [List.length_flatten, List.map_replicate, Nat.mul_comm]
  have heq : P ++ B = Ut ++ P := by
    refine h _ _ (by rw [← hPB]; exact hmemTake _) ?_ ?_
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨l, hl, hwl⟩ := List.mem_flatten.mp hw
        exact hUK w (List.eq_of_mem_replicate hl ▸ hwl)
      · exact hmemTake _ w hw
    · have hq : (ls.take (j + d)).flatten.length =
          (List.replicate t U.flatten).flatten.length + P.flatten.length := by
        rw [hPB, List.flatten_append, List.length_append, hlenUt]
        omega
      rw [← hPB, hT, hq, List.flatten_append, hUt,
        show P.flatten = cf.take P.flatten.length from hT _, append_take,
        ← eq_replicate_append_of_eq_append (flatten_const_eq_append hu), length_take]
  have hlenB : Ut.length = d := by
    have := congrArg List.length heq
    simp only [List.length_append, B, length_take] at this
    omega
  have hPlen : P.length = j := length_take _ _
  have hc : c = U ++ω c := flatten_const_eq_append hU
  have hR := eq_replicate_append_of_eq_append (eq_replicate_append_of_eq_append hc t) j
  have hpre := prefix_replicate_of_append_eq j heq (hPlen ▸ Nat.le_mul_of_pos_right _ (by omega))
  rw [List.prefix_iff_eq_take.mp hpre, hPlen, hR,
    take_append_of_le_length (h := hPlen ▸ hpre.length_le)]

/-- Over a code, the only factorization of `u^ω`, for `u = U.flatten` with `U` a nonempty list
of codewords, is the periodic one `U^ω`: among any `|u| + 1` consecutive cut points two have the
same residue modulo `|u|`. -/
private theorem eq_flatten_const {K : Set (List α)}
    (h : IsUniquelyDecodable K) (hK : [] ∉ K) {U : List (List α)} (hU : U ≠ [])
    (hUK : ∀ w ∈ U, w ∈ K) {ls : ωSequence (List α)} (hls : ∀ k, ls k ∈ K)
    (hflat : ls.flatten = (ωSequence.const U.flatten).flatten) :
    ls = (ωSequence.const U).flatten := by
  have hm : 0 < U.flatten.length := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil U hU
    refine List.length_pos_iff.mpr fun h0 => hK ?_
    exact List.flatten_eq_nil_iff.mp h0 w hw ▸ hUK w hw
  have key : ∀ N, ∃ j ≥ N, ls.take j = (ωSequence.const U).flatten.take j := by
    intro N
    let r : Fin (U.flatten.length + 1) → Fin U.flatten.length :=
      fun i => ⟨(ls.take (N + i)).flatten.length % U.flatten.length, Nat.mod_lt _ hm⟩
    obtain ⟨i, i', hii', hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
    wlog hlt : i < i' generalizing i i'
    · exact this i' i hii'.symm hr.symm (lt_of_le_of_ne (not_lt.mp hlt) hii'.symm)
    refine ⟨N + i, by omega, take_eq_of_mod_eq h hK hU hUK hls hflat (d := i' - i) (by omega) ?_⟩
    rw [show N + i + (i' - i) = N + i' by omega]
    exact (congrArg Fin.val hr).symm
  refine ωSequence.ext fun k => ?_
  obtain ⟨j, hj, he⟩ := key (k + 1)
  have := congrArg (fun l => l[k]?) he
  simp only [getElem?_take (show k < j by omega)] at this
  exact Option.some_inj.mp this

omit [Inhabited α] in
private theorem forall_mem_append {K : Set (List α)} {L : List (List α)} {s : ωSequence (List α)}
    (hL : ∀ w ∈ L, w ∈ K) (hs : ∀ k, s k ∈ K) : ∀ k, (L ++ω s) k ∈ K := by
  intro k
  rcases lt_or_ge k L.length with hk | hk
  · rw [get_append_left _ _ _ hk]
    exact hL _ (List.getElem_mem hk)
  · rw [get_append_right' hk]
    exact hs _

omit [Inhabited α] in
/-- Lists of codewords with the same concatenation, one a prefix of the other, are equal. -/
private theorem eq_of_append_eq_of_flatten_eq {K : Set (List α)} (hK : [] ∉ K)
    {A B : List (List α)} (hA : ∀ w ∈ A, w ∈ K) (hB : ∀ w ∈ B, w ∈ K)
    (hAB : A.flatten = B.flatten) {a b : ωSequence (List α)} (h : A ++ω a = B ++ω b) : A = B := by
  have key : ∀ {A B : List (List α)}, (∀ w ∈ B, w ∈ K) → A.flatten = B.flatten → A <+: B →
      A = B := by
    rintro A B hB hAB ⟨R, rfl⟩
    have hR : R.flatten = [] := by simpa using hAB
    rw [List.eq_nil_iff_forall_not_mem.mpr fun w hw => hK (List.flatten_eq_nil_iff.mp hR w hw ▸
      hB w (List.mem_append_right _ hw)), List.append_nil]
  rcases le_total A.length B.length with hle | hle
  · exact key hB hAB (prefix_of_append_eq h hle)
  · exact (key hA hAB.symm (prefix_of_append_eq h.symm hle)).symm

/-- The factorizations of an infinite word `s` over `K`: the ω-sequences of words of `K` whose
concatenation is `s`. -/
def factorizations (K : Set (List α)) (s : ωSequence α) : Set (ωSequence (List α)) :=
  {ls | (∀ k, ls k ∈ K) ∧ ls.flatten = s}

/-- If two different lists `L₁ ≠ L₂` of codewords have the same concatenation `w`, then the
words `L₁ⁿ L₂ L₁^ω` are pairwise different factorizations of `w^ω`. -/
private theorem injective_factorizations_of_ne {K : Set (List α)} (hK : [] ∉ K)
    {L₁ L₂ : List (List α)} (h₁ : ∀ w ∈ L₁, w ∈ K) (h₂ : ∀ w ∈ L₂, w ∈ K)
    (hflat : L₁.flatten = L₂.flatten) (hne : L₁ ≠ L₂) (hL : L₁ ≠ []) :
    Function.Injective (fun n => (List.replicate n L₁).flatten ++ω
        (L₂ ++ω (ωSequence.const L₁).flatten)) ∧
      ∀ n, (List.replicate n L₁).flatten ++ω (L₂ ++ω (ωSequence.const L₁).flatten) ∈
        factorizations K (ωSequence.const L₁.flatten).flatten := by
  set c := (ωSequence.const L₁).flatten
  have hnK : ∀ w ∈ K, w ≠ [] := fun w hw h0 => hK (h0 ▸ hw)
  have hc : c = L₁ ++ω c := flatten_const_eq_append hL
  have hcK : ∀ k, c k ∈ K := by
    have hpos : ∀ k, 0 < ((ωSequence.const L₁) k).length := fun k => by
      simpa [get_const] using List.length_pos_iff.mpr hL
    intro k
    have := (forall_flatten_iff hpos (· ∈ L₁)).mpr fun k => by
      simp [get_const, List.forall_iff_forall_mem]
    exact h₁ _ (this k)
  have hu : L₁.flatten ≠ [] := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil L₁ hL
    exact fun h0 => hnK w (h₁ w hw) (List.flatten_eq_nil_iff.mp h0 w hw)
  have hRK : ∀ n, ∀ w ∈ (List.replicate n L₁).flatten, w ∈ K := fun n w hw => by
    obtain ⟨l, hl, hwl⟩ := List.mem_flatten.mp hw
    exact h₁ w (List.eq_of_mem_replicate hl ▸ hwl)
  have hpos : ∀ {s : ωSequence (List α)}, (∀ k, s k ∈ K) → ∀ k, 0 < (s k).length :=
    fun hs k => List.length_pos_iff.mpr (hnK _ (hs k))
  have hcflat : c.flatten = (ωSequence.const L₁.flatten).flatten :=
    eq_flatten_const_of_eq_append hu (by
      rw [← flatten_append (hpos hcK) fun w hw => hnK w (h₁ w hw), ← hc])
  have hX : ∀ k, (L₂ ++ω c) k ∈ K := forall_mem_append h₂ hcK
  refine ⟨fun n n' heq => ?_, fun n => ⟨forall_mem_append (hRK n) hX, ?_⟩⟩
  · by_contra hnn
    wlog hlt : n < n' generalizing n n'
    · exact this n' n heq.symm (Ne.symm hnn) (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, n' = n + (d + 1) := ⟨n' - n - 1, by omega⟩
    simp only at heq
    rw [List.replicate_add, List.flatten_append, append_append_ωSequence] at heq
    have h' := (append_left_right_injective _ _ _ _ heq rfl).2
    rw [List.replicate_succ, List.flatten_cons, append_append_ωSequence] at h'
    exact hne (eq_of_append_eq_of_flatten_eq hK h₂ h₁ hflat.symm h').symm
  · rw [flatten_append (hpos hX) fun w hw => hnK w (hRK n w hw), flatten_append (hpos hcK)
      fun w hw => hnK w (h₂ w hw), hcflat, ← hflat, ← flatten_const_eq_append hu]
    have : (List.replicate n L₁).flatten.flatten = (List.replicate n L₁.flatten).flatten := by
      simp [List.flatten_flatten, List.map_replicate]
    rw [this, ← eq_replicate_append_of_eq_append (flatten_const_eq_append hu)]

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇔ (b)]** A language `K` of nonempty words
is a code if and only if, for every `u ∈ K⁺` (written as `u = U.flatten` for a nonempty list `U`
of codewords), the infinite word `u^ω` has a unique factorization over `K`. -/
theorem isUniquelyDecodable_iff_forall_subsingleton_factorizations {K : Set (List α)}
    (hK : [] ∉ K) :
    IsUniquelyDecodable K ↔ ∀ U : List (List α), U ≠ [] → (∀ w ∈ U, w ∈ K) →
      (factorizations K (ωSequence.const U.flatten).flatten).Subsingleton := by
  refine ⟨fun h U hU hUK ls hls ls' hls' =>
    (eq_flatten_const h hK hU hUK hls.1 hls.2).trans
      (eq_flatten_const h hK hU hUK hls'.1 hls'.2).symm, fun h L₁ L₂ h₁ h₂ hflat => ?_⟩
  by_contra hne
  have hL : L₁ ≠ [] := by
    rintro rfl
    refine hne (List.eq_nil_iff_forall_not_mem.mpr fun w hw => hK ?_).symm
    exact List.flatten_eq_nil_iff.mp hflat.symm w hw ▸ h₂ w hw
  obtain ⟨hinj, hmem⟩ := injective_factorizations_of_ne hK h₁ h₂ hflat hne hL
  exact absurd (hinj (h L₁ hL h₁ (hmem 0) (hmem 1))) (by simp)

/-- Cutting a factorization of `s` after `j` codewords leaves a factorization of the
corresponding suffix of `s`. -/
private theorem flatten_drop_eq_drop {K : Set (List α)} (hK : [] ∉ K) {s : ωSequence α}
    {ls : ωSequence (List α)} (hls : ls ∈ factorizations K s) (j : ℕ) :
    (ls.drop j).flatten = s.drop (ls.take j).flatten.length := by
  rw [← hls.2, ← append_flatten (fun k => List.length_pos_iff.mpr fun h0 => hK (h0 ▸ hls.1 k)) j,
    drop_append_ωSequence]

private theorem flatten_take_eq_take {K : Set (List α)} (hK : [] ∉ K) {s : ωSequence α}
    {ls : ωSequence (List α)} (hls : ls ∈ factorizations K s) (j : ℕ) :
    (ls.take j).flatten = s.take (ls.take j).flatten.length := by
  rw [← hls.2, ← append_flatten (fun k => List.length_pos_iff.mpr fun h0 => hK (h0 ▸ hls.1 k)) j,
    take_append_of_le_length (h := le_rfl), List.take_length]

omit [Inhabited α] in
private theorem drop_add_mul_of_eq_append {v : List α} {c : ωSequence α} (hc : c = v ++ω c)
    (n k : ℕ) : c.drop (n + k * v.length) = c.drop n := by
  have h1 : c.drop v.length = c := by
    conv_lhs => rw [hc]
    exact drop_append_ωSequence v c
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * v.length = v.length + (n + k * v.length) by rw [Nat.succ_mul]; omega,
      ← drop_drop, h1, ih]

/-- The infinite word `x v^ω` is `|v|`-periodic after position `|x|`. -/
private theorem drop_append_const_add_mul {x v : List α} (hv : v ≠ []) {p : ℕ}
    (hp : x.length ≤ p) (k : ℕ) :
    (x ++ω (ωSequence.const v).flatten).drop (p + k * v.length) =
      (x ++ω (ωSequence.const v).flatten).drop p := by
  rw [drop_append_of_ge_length hp, drop_append_of_ge_length (by omega),
    show p + k * v.length - x.length = p - x.length + k * v.length by omega,
    drop_add_mul_of_eq_append (flatten_const_eq_append hv)]

/-- Every factorization of `x v^ω` over a code has a cut point after `|x|` from which on the
rest of the word is `w^ω` for some `w ∈ K⁺`: two of the cut points after `|x|, …, |x| + |v|`
codewords have the same residue modulo `|v|`. -/
private theorem exists_periodic_cut {K : Set (List α)} (hK : [] ∉ K) {x v : List α}
    (hv : v ≠ []) {ls : ωSequence (List α)}
    (hls : ls ∈ factorizations K (x ++ω (ωSequence.const v).flatten)) :
    ∃ j, x.length ≤ (ls.take j).flatten.length ∧ ∃ B : List (List α), B ≠ [] ∧
      (∀ w ∈ B, w ∈ K) ∧ (x ++ω (ωSequence.const v).flatten).drop (ls.take j).flatten.length =
        (ωSequence.const B.flatten).flatten := by
  have hnK : ∀ w ∈ K, w ≠ [] := fun w hw h0 => hK (h0 ▸ hw)
  have hm : 0 < v.length := List.length_pos_iff.mpr hv
  have hmemTake := mem_of_mem_take hls.1
  have hlen := le_length_flatten_take hK hls.1
  let r : Fin (v.length + 1) → Fin v.length :=
    fun i => ⟨((ls.take (x.length + i)).flatten.length - x.length) % v.length, Nat.mod_lt _ hm⟩
  obtain ⟨i, i', hii', hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  wlog hlt : i < i' generalizing i i'
  · exact this i' i hii'.symm hr.symm (lt_of_le_of_ne (not_lt.mp hlt) hii'.symm)
  set j := x.length + i
  set B := (ls.drop j).take (i' - i)
  have hj' : x.length + i' = j + (i' - i) := by omega
  have hPB : ls.take (x.length + i') = ls.take j ++ B := by rw [hj']; exact take_add _ _ _
  have hpj : x.length ≤ (ls.take j).flatten.length := (Nat.le_add_right _ _).trans (hlen j)
  have hBK : ∀ w ∈ B, w ∈ K := fun w hw => hmemTake _ w (hPB ▸ List.mem_append_right _ hw)
  have hBne : B ≠ [] := by
    rw [← List.length_pos_iff]
    simp only [B, length_take]
    omega
  have hBflat : B.flatten ≠ [] := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil B hBne
    exact fun h0 => hnK w (hBK w hw) (List.flatten_eq_nil_iff.mp h0 w hw)
  refine ⟨j, hpj, B, hBne, hBK, eq_flatten_const_of_eq_append hBflat ?_⟩
  have hmod := congrArg Fin.val hr
  simp only [r, hPB, List.flatten_append, List.length_append] at hmod
  obtain ⟨t, ht⟩ : v.length ∣ B.flatten.length := by
    apply Nat.dvd_of_mod_eq_zero
    have := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    rwa [show (ls.take j).flatten.length + B.flatten.length - x.length -
      ((ls.take j).flatten.length - x.length) = B.flatten.length by omega] at this
  have hD : ls.drop j = B ++ω ls.drop (x.length + i') := by
    rw [hj', ← drop_drop (i' - i) j ls]
    exact (append_take_drop _ _).symm
  have hX : ∀ k, 0 < ((ls.drop (x.length + i')) k).length := fun k => by
    rw [get_drop]
    exact List.length_pos_iff.mpr (hnK _ (hls.1 _))
  calc (x ++ω (ωSequence.const v).flatten).drop (ls.take j).flatten.length
      = (ls.drop j).flatten := (flatten_drop_eq_drop hK hls j).symm
    _ = B.flatten ++ω (x ++ω (ωSequence.const v).flatten).drop
          (ls.take (x.length + i')).flatten.length := by
      rw [hD, flatten_append hX fun w hw => hnK w (hBK w hw), flatten_drop_eq_drop hK hls]
    _ = _ := by
      rw [hPB, List.flatten_append, List.length_append, ht, Nat.mul_comm,
        drop_append_const_add_mul hv hpj]

/-- Two factorizations that, from cut points at positions `p` and `p + k |B.flatten|`, both
continue with the periodic factorization `B^ω`, are equal. -/
private theorem eq_of_drop_eq_flatten_const {K : Set (List α)} (h : IsUniquelyDecodable K)
    (hK : [] ∉ K) {s : ωSequence α} {B : List (List α)} (hB : B ≠ [])
    {ls ls' : ωSequence (List α)} (hls : ls ∈ factorizations K s)
    (hls' : ls' ∈ factorizations K s) {j j' k : ℕ} (hd : ls.drop j = (ωSequence.const B).flatten)
    (hd' : ls'.drop j' = (ωSequence.const B).flatten)
    (hk : (ls'.take j').flatten.length = (ls.take j).flatten.length + k * B.flatten.length) :
    ls = ls' := by
  have hc := flatten_const_eq_append hB
  have hR : ls.drop (j + k * B.length) = (ωSequence.const B).flatten := by
    rw [← drop_drop, hd]
    simpa using drop_add_mul_of_eq_append hc 0 k
  have hRt : (ls.drop j).take (k * B.length) = (List.replicate k B).flatten := by
    rw [hd, eq_replicate_append_of_eq_append hc k, take_append_of_le_length (h := by simp)]
    simp
  have hlen : (ls.take (j + k * B.length)).flatten.length =
      (ls.take j).flatten.length + k * B.flatten.length := by
    rw [take_add, hRt, List.flatten_append, List.length_append]
    simp [List.flatten_flatten, List.map_replicate, List.length_flatten]
  have hpre : ls.take (j + k * B.length) = ls'.take j' :=
    h _ _ (mem_of_mem_take hls.1 _) (mem_of_mem_take hls'.1 _) (by
      rw [flatten_take_eq_take hK hls, flatten_take_eq_take hK hls', hlen, hk])
  rw [← append_take_drop (j + k * B.length) ls, ← append_take_drop j' ls', hpre, hR, hd']

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇒ (d)]** Over a code, every ultimately
periodic infinite word `x v^ω` has only finitely many factorizations. -/
theorem finite_factorizations_of_isUniquelyDecodable {K : Set (List α)}
    (h : IsUniquelyDecodable K) (hK : [] ∉ K) (x : List α) {v : List α} (hv : v ≠ []) :
    (factorizations K (x ++ω (ωSequence.const v).flatten)).Finite := by
  -- For each residue `r` modulo `|v|`, fix a periodic factorization `(B r)^ω` of the suffix
  -- of `x v^ω` from position `|x| + r`, if there is one.
  have hB : ∀ r : ℕ, ∃ B : List (List α), (∃ B' : List (List α), B' ≠ [] ∧ (∀ w ∈ B', w ∈ K) ∧
      (x ++ω (ωSequence.const v).flatten).drop (x.length + r) =
        (ωSequence.const B'.flatten).flatten) → B ≠ [] ∧ (∀ w ∈ B, w ∈ K) ∧
      (x ++ω (ωSequence.const v).flatten).drop (x.length + r) =
        (ωSequence.const B.flatten).flatten := fun r => by
    by_cases hr : ∃ B' : List (List α), B' ≠ [] ∧ (∀ w ∈ B', w ∈ K) ∧
        (x ++ω (ωSequence.const v).flatten).drop (x.length + r) =
          (ωSequence.const B'.flatten).flatten
    · obtain ⟨B', hB'⟩ := hr
      exact ⟨B', fun _ => hB'⟩
    · exact ⟨[], fun h' => absurd h' hr⟩
  choose B hB using hB
  -- A factorization is determined by the residue `r` of a periodic cut point `p` modulo `|v|`
  -- and by the residue of `p` modulo the period `|(B r).flatten|`.
  let S : ℕ → ℕ → Set (ωSequence (List α)) := fun r q =>
    {ls | ls ∈ factorizations K (x ++ω (ωSequence.const v).flatten) ∧ B r ≠ [] ∧ ∃ j,
      x.length ≤ (ls.take j).flatten.length ∧
      ((ls.take j).flatten.length - x.length) % (B r).flatten.length = q ∧
      ls.drop j = (ωSequence.const (B r)).flatten}
  have key : ∀ r q {ls ls'} {j j' : ℕ}, ls ∈ S r q → ls' ∈ S r q →
      ls.drop j = (ωSequence.const (B r)).flatten → ls'.drop j' = (ωSequence.const (B r)).flatten →
      x.length ≤ (ls.take j).flatten.length →
      ((ls.take j).flatten.length - x.length) % (B r).flatten.length = q →
      ((ls'.take j').flatten.length - x.length) % (B r).flatten.length = q →
      (ls.take j).flatten.length ≤ (ls'.take j').flatten.length → ls = ls' := by
    intro r q ls ls' j j' hls hls' hd hd' hj hq hq' hle
    obtain ⟨k, hk⟩ : (B r).flatten.length ∣
        (ls'.take j').flatten.length - (ls.take j).flatten.length := by
      apply Nat.dvd_of_mod_eq_zero
      have := Nat.sub_mod_eq_zero_of_mod_eq (hq'.trans hq.symm)
      rwa [show (ls'.take j').flatten.length - x.length - ((ls.take j).flatten.length - x.length)
        = (ls'.take j').flatten.length - (ls.take j).flatten.length by omega] at this
    rw [Nat.mul_comm] at hk
    exact eq_of_drop_eq_flatten_const h hK hls.2.1 hls.1 hls'.1 hd hd' (k := k) (by omega)
  have hsub : ∀ r q, (S r q).Subsingleton := by
    rintro r q ls hls ls' hls'
    obtain ⟨j, hj, hq, hd⟩ := hls.2.2
    obtain ⟨j', hj', hq', hd'⟩ := hls'.2.2
    rcases le_total (ls.take j).flatten.length (ls'.take j').flatten.length with hle | hle
    · exact key r q hls hls' hd hd' hj hq hq' hle
    · exact (key r q hls' hls hd' hd hj' hq' hq hle).symm
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_lt_nat v.length) fun r _ =>
    Set.Finite.biUnion (Set.finite_lt_nat (B r).flatten.length) fun q _ => (hsub r q).finite) ?_
  intro ls hls
  obtain ⟨j, hj, B', hB'ne, hB'K, hdrop⟩ := exists_periodic_cut hK hv hls
  set p := (ls.take j).flatten.length
  have hp : (x ++ω (ωSequence.const v).flatten).drop (x.length + (p - x.length) % v.length) =
      (x ++ω (ωSequence.const v).flatten).drop p := by
    rw [← drop_append_const_add_mul hv (Nat.le_add_right _ _) ((p - x.length) / v.length)]
    congr 1
    have := Nat.mod_add_div' (p - x.length) v.length
    omega
  obtain ⟨hBne, hBK, hBdrop⟩ := hB ((p - x.length) % v.length) ⟨B', hB'ne, hB'K, hp ▸ hdrop⟩
  have hT : 0 < (B ((p - x.length) % v.length)).flatten.length := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hBne
    exact List.length_pos_iff.mpr fun h0 => hK (List.flatten_eq_nil_iff.mp h0 w hw ▸ hBK w hw)
  have hd : ls.drop j = (ωSequence.const (B ((p - x.length) % v.length))).flatten :=
    eq_flatten_const h hK hBne hBK (fun k => by rw [get_drop]; exact hls.1 _)
      (by rw [flatten_drop_eq_drop hK hls, ← hp, hBdrop])
  exact Set.mem_iUnion₂.mpr ⟨_, Nat.mod_lt _ (List.length_pos_iff.mpr hv),
    Set.mem_iUnion₂.mpr ⟨_, Nat.mod_lt _ hT, hls, hBne, j, hj, rfl, hd⟩⟩

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇔ (c)]** A language `K` of nonempty words
is a code if and only if, for every nonempty word `u`, the infinite word `u^ω` has only finitely
many factorizations over `K`. -/
theorem isUniquelyDecodable_iff_forall_finite_factorizations {K : Set (List α)} (hK : [] ∉ K) :
    IsUniquelyDecodable K ↔
      ∀ u : List α, u ≠ [] → (factorizations K (ωSequence.const u).flatten).Finite := by
  refine ⟨fun h u hu => by simpa using finite_factorizations_of_isUniquelyDecodable h hK [] hu,
    fun h L₁ L₂ h₁ h₂ hflat => ?_⟩
  by_contra hne
  have hL : L₁ ≠ [] := by
    rintro rfl
    refine hne (List.eq_nil_iff_forall_not_mem.mpr fun w hw => hK ?_).symm
    exact List.flatten_eq_nil_iff.mp hflat.symm w hw ▸ h₂ w hw
  have hu : L₁.flatten ≠ [] := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil L₁ hL
    exact fun h0 => hK (List.flatten_eq_nil_iff.mp h0 w hw ▸ h₁ w hw)
  obtain ⟨hinj, hmem⟩ := injective_factorizations_of_ne hK h₁ h₂ hflat hne hL
  exact Set.infinite_of_injective_forall_mem hinj hmem (h _ hu)

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇔ (d)]** A language `K` of nonempty words
is a code if and only if every ultimately periodic infinite word `x v^ω` has only finitely many
factorizations over `K`. -/
theorem isUniquelyDecodable_iff_forall_finite_factorizations_append {K : Set (List α)}
    (hK : [] ∉ K) :
    IsUniquelyDecodable K ↔ ∀ x v : List α, v ≠ [] →
      (factorizations K (x ++ω (ωSequence.const v).flatten)).Finite :=
  ⟨fun h x _ hv => finite_factorizations_of_isUniquelyDecodable h hK x hv, fun h =>
    (isUniquelyDecodable_iff_forall_finite_factorizations hK).mpr fun u hu => by
      simpa using h [] u hu⟩

/-! ### Example 3.1(4) -/

/-- The language `{0, 01, 11}` over `Bool`. -/
def omegaCodeExample : Set (List Bool) := {[false], [false, true], [true, true]}

theorem isSuffixFree_omegaCodeExample : IsSuffixFree omegaCodeExample := by
  simp only [IsSuffixFree, omegaCodeExample, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> decide

/-- **[JurgensenKonstantinidis1997, Example 3.1(4)]** `{0, 01, 11}` is a code (it is a suffix
code). -/
theorem isUniquelyDecodable_omegaCodeExample : IsUniquelyDecodable omegaCodeExample :=
  IsSuffixFree.isUniquelyDecodable isSuffixFree_omegaCodeExample (by simp [omegaCodeExample])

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

/-- **[JurgensenKonstantinidis1997, Example 3.1(3)]** `{101, 01}` is an ω-code: it is a prefix
code. -/
theorem isOmegaCode_oneZeroOne_zeroOne :
    IsOmegaCode ({[true, false, true], [false, true]} : Set (List Bool)) := by
  refine IsPrefixFree.isOmegaCode ?_ (by simp)
  simp only [IsPrefixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl) y (rfl | rfl) <;> decide

/-! ### (−ω)-codes -/

/-- `K` is a *(−ω)-code* [JurgensenKonstantinidis1997, Definitions 3.4, 3.5]: a left-infinite
word `⋯ a₂ a₁ a₀` has at most one factorization `⋯ u₂ u₁ u₀` into words of `K`. Reading
left-infinite words from the right, this says that the reversals of the words of `K` form an
ω-code. -/
def IsNegOmegaCode (K : Set (List α)) : Prop :=
  IsOmegaCode (Language.reverse K)

/-- A language is a (−ω)-code if and only if its reversal is an ω-code, and vice versa. -/
theorem isNegOmegaCode_reverse_iff (K : Language α) : IsNegOmegaCode K.reverse ↔ IsOmegaCode K := by
  unfold IsNegOmegaCode
  rw [Language.reverse_reverse]

/-- **[JurgensenKonstantinidis1997, Proposition 3.1]** Every (−ω)-code is a code, by duality. -/
theorem IsNegOmegaCode.isUniquelyDecodable {K : Set (List α)} (h : IsNegOmegaCode K) :
    IsUniquelyDecodable K :=
  (isUniquelyDecodable_reverse_iff K).mp (IsOmegaCode.isUniquelyDecodable h)

/-- Every suffix code of nonempty words is a (−ω)-code. -/
theorem IsSuffixFree.isNegOmegaCode {K : Set (List α)} (h : IsSuffixFree K) (hK : [] ∉ K) :
    IsNegOmegaCode K :=
  IsPrefixFree.isOmegaCode ((isSuffixFree_iff_isPrefixFree_reverse K).mp h) fun h0 => hK h0

/-- **[JurgensenKonstantinidis1997, Example 3.1(4)]** `{0, 01, 11}` is a (−ω)-code. -/
theorem isNegOmegaCode_omegaCodeExample : IsNegOmegaCode omegaCodeExample :=
  IsSuffixFree.isNegOmegaCode isSuffixFree_omegaCodeExample (by simp [omegaCodeExample])

/-- **[JurgensenKonstantinidis1997, §3, p. 526 and §7, p. 559]** The classes of ω-codes and of
(−ω)-codes are incomparable: `{0, 01, 11}` is a (−ω)-code but not an ω-code, and its reversal
`{0, 10, 11}` is an ω-code but not a (−ω)-code. -/
theorem isOmegaCode_and_isNegOmegaCode_incomparable :
    (∃ K : Set (List Bool), IsNegOmegaCode K ∧ ¬IsOmegaCode K) ∧
      ∃ K : Set (List Bool), IsOmegaCode K ∧ ¬IsNegOmegaCode K :=
  ⟨⟨_, isNegOmegaCode_omegaCodeExample, not_isOmegaCode_omegaCodeExample⟩,
    ⟨Language.reverse omegaCodeExample, isNegOmegaCode_omegaCodeExample,
      fun h => not_isOmegaCode_omegaCodeExample ((isNegOmegaCode_reverse_iff _).mp h)⟩⟩

/-! ### Deciphering delay -/

/-- A language of nonempty words is an ω-code as soon as any two factorizations of the same
infinite word start with the same codeword. -/
private theorem isOmegaCode_of_head_eq {K : Set (List α)} (hK : [] ∉ K)
    (h : ∀ ls ls' : ωSequence (List α), (∀ k, ls k ∈ K) → (∀ k, ls' k ∈ K) →
      ls.flatten = ls'.flatten → ls 0 = ls' 0) : IsOmegaCode K := by
  refine ⟨hK, fun ls ls' hls hls' hflat => ωSequence.ext fun k => ?_⟩
  induction k generalizing ls ls' with
  | zero => exact h ls ls' hls hls' hflat
  | succ k ih =>
    have hpos : ∀ (s : ωSequence (List α)), (∀ k, s k ∈ K) → ∀ k, 0 < (s k).length :=
      fun s hs k => List.length_pos_iff.mpr fun h0 => hK (h0 ▸ hs k)
    have h0 := h ls ls' hls hls' hflat
    rw [← cons_flatten (hpos ls hls), ← cons_flatten (hpos ls' hls')] at hflat
    rw [get_succ, get_succ]
    exact ih ls.tail ls'.tail (fun k => hls (k + 1)) (fun k => hls' (k + 1))
      (append_left_right_injective _ _ _ _ hflat (congrArg List.length h0)).2

/-- `K` has *(right) deciphering delay* `d` [JurgensenKonstantinidis1997, Definition 4.4, for the
noiseless channel and η = *]: whenever a codeword `u` followed by `d` codewords is a prefix of a
codeword `u'` followed by any number of codewords, then `u = u'`. So a left-to-right decoder
identifies each codeword after reading the next `d` codewords. -/
def HasDecipheringDelay (K : Set (List α)) (d : ℕ) : Prop :=
  ∀ u ∈ K, ∀ u' ∈ K, ∀ v w : List (List α), v.length = d → (∀ z ∈ v, z ∈ K) →
    (∀ z ∈ w, z ∈ K) → u ++ v.flatten <+: u' ++ w.flatten → u = u'

omit [Inhabited α] in
/-- The languages with deciphering delay `0` are exactly the prefix codes. -/
theorem hasDecipheringDelay_zero_iff {K : Set (List α)} :
    HasDecipheringDelay K 0 ↔ IsPrefixFree K := by
  constructor
  · intro h u hu u' hu' hpre
    exact h u hu u' hu' [] [] rfl (by simp) (by simp) (by simpa using hpre)
  · intro h u hu u' hu' v w hv _ _ hpre
    rw [List.length_eq_zero_iff.mp hv, List.flatten_nil, List.append_nil] at hpre
    rcases le_total u.length u'.length with hle | hle
    · exact h u hu u' hu' (List.prefix_of_prefix_length_le hpre (List.prefix_append u' _) hle)
    · exact (h u' hu' u hu
        (List.prefix_of_prefix_length_le (List.prefix_append u' _) hpre hle)).symm

/-- **[JurgensenKonstantinidis1997, Theorem 4.5, ⇒]** A language of nonempty words with finite
deciphering delay is an ω-code: the first codeword of a factorization of an infinite word is
determined by a long enough prefix. (The source states the equivalence for finite languages.) -/
theorem HasDecipheringDelay.isOmegaCode {K : Set (List α)} {d : ℕ} (h : HasDecipheringDelay K d)
    (hK : [] ∉ K) : IsOmegaCode K := by
  refine isOmegaCode_of_head_eq hK fun ls ls' hls hls' hflat => ?_
  set N := (ls.take (d + 1)).flatten.length
  have hX := flatten_take_eq_take hK (s := ls.flatten) ⟨hls, rfl⟩ (d + 1)
  have hY := flatten_take_eq_take hK (s := ls'.flatten) ⟨hls', rfl⟩ (N + 1)
  have hle : N ≤ (ls'.take (N + 1)).flatten.length :=
    (Nat.le_succ N).trans (le_length_flatten_take hK hls' _)
  have hpre : (ls.take (d + 1)).flatten <+: (ls'.take (N + 1)).flatten := by
    rw [hX, hY, ← hflat, show ls.flatten.take N = (ls.flatten.take
      (ls'.take (N + 1)).flatten.length).take N by rw [take_take, Nat.min_eq_right hle]]
    exact List.take_prefix _ _
  rw [take_succ, take_succ, List.flatten_cons, List.flatten_cons] at hpre
  exact h _ (hls 0) _ (hls' 0) _ _ (length_take _ _) (mem_of_mem_take (fun k => hls (k + 1)) d)
    (mem_of_mem_take (fun k => hls' (k + 1)) _) hpre

/-- **[JurgensenKonstantinidis1997, Example 3.1(3)]** `{101, 01}` is a (−ω)-code: the reversed
language `{101, 10}` has deciphering delay `1`. -/
theorem isNegOmegaCode_oneZeroOne_zeroOne :
    IsNegOmegaCode ({[true, false, true], [false, true]} : Set (List Bool)) := by
  have hmem : ∀ z ∈ Language.reverse ({[true, false, true], [false, true]} : Set (List Bool)),
      z = [true, false, true] ∨ z = [true, false] := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (by simpa using congrArg List.reverse hz)
    · exact Or.inr (by simpa using congrArg List.reverse (Set.mem_singleton_iff.mp hz))
  have hW : ∀ w : List (List Bool), (∀ z ∈ w, z = [true, false, true] ∨ z = [true, false]) →
      w.flatten = [] ∨ ∃ W, w.flatten = true :: false :: W := by
    rintro (_ | ⟨z, w⟩) hw
    · simp
    · rcases hw z (by simp) with rfl | rfl <;> simp
  refine HasDecipheringDelay.isOmegaCode (d := 1) ?_ fun h0 => by
    rcases h0 with h0 | h0 <;> simp at h0
  intro u hu u' hu' v w hv hvK hwK hpre
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hv
  rcases hW w fun z hz => hmem z (hwK z hz) with hw | ⟨W, hw⟩ <;> rw [hw] at hpre <;>
  rcases hmem u hu with rfl | rfl <;> rcases hmem u' hu' with rfl | rfl <;>
  rcases hmem z (hvK z (by simp)) with rfl | rfl <;> simp at hpre ⊢

/-! ### Theorem 5.1 for right-infinite words -/

/-- **[JurgensenKonstantinidis1997, Theorem 5.1, η = ω]** An encoding `f : β → Y⁺` is uniquely
ω-decodable, that is, every infinite word over `β` is determined by its encoding, if and only if
`f` is injective and its image is an ω-code. The case η = * is
`InformationTheory.injective_languageHom_lift_iff`. -/
theorem injective_flatten_map_iff {β : Type*} {f : β → List α} (hf : ∀ b, f b ≠ []) :
    Function.Injective (fun s : ωSequence β => (s.map f).flatten) ↔
      Function.Injective f ∧ IsOmegaCode (Set.range f) := by
  constructor
  · intro hinj
    refine ⟨fun a b hab => ?_, by simpa [eq_comm] using hf, fun ls ls' hls hls' hflat => ?_⟩
    · have := congrArg (· 0) (hinj (a₁ := ωSequence.const a) (a₂ := ωSequence.const b)
        (by simp only [map, get_const, hab]))
      simpa [get_const] using this
    · choose xs hxs using hls
      choose ys hys using hls'
      have hl : ls = (xs : ωSequence β).map f := ωSequence.ext fun k => (hxs k).symm
      have hl' : ls' = (ys : ωSequence β).map f := ωSequence.ext fun k => (hys k).symm
      have hxy : (xs : ωSequence β) = ys := hinj (by simpa only [hl, hl'] using hflat)
      rw [hl, hl', hxy]
  · rintro ⟨hinj, hK⟩ s t hst
    have := hK.2 _ _ (fun k => ⟨s k, (get_map f k s).symm⟩)
      (fun k => ⟨t k, (get_map f k t).symm⟩) hst
    exact ωSequence.ext fun k => hinj (by simpa [get_map] using congrArg (· k) this)

end Cslib.Language
