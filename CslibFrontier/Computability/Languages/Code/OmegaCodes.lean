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
* Example 3.1(3): `{101, 01}` is an ω-code.
* (−ω)-codes (`IsNegOmegaCode`), via reversal: every (−ω)-code is a code, suffix codes are
  (−ω)-codes, and by Example 3.1(4) the classes of ω-codes and (−ω)-codes are incomparable.
* Theorem 5.1 for η = ω: a letter-to-word encoding is injective on infinite words if and only if
  it is injective on letters and its image is an ω-code (`injective_flatten_map_iff`).
* Theorem 3.1, (a) ⇔ (b): a language of nonempty words is a code if and only if, for every
  `u ∈ K⁺`, the periodic word `u^ω` has a unique factorization over `K`
  (`isUniquelyDecodable_iff_forall_flatten_const`). For the forward direction, among any
  `|u| + 1` consecutive cut points of a factorization of `u^ω` two have the same residue modulo
  `|u|`; unique decodability turns this into `P ++ B = U^t ++ P` for the factorization prefix
  `P`, so `P` is a prefix of the periodic factorization.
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
  have hmemTake : ∀ n, ∀ w ∈ ls.take n, w ∈ K := by
    intro n w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [take_get]
    exact hls i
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

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇔ (b)]** A language `K` of nonempty words
is a code if and only if, for every `u ∈ K⁺` (written as `u = U.flatten` for a nonempty list `U`
of codewords), the infinite word `u^ω` has a unique factorization over `K`. -/
theorem isUniquelyDecodable_iff_forall_flatten_const {K : Set (List α)} (hK : [] ∉ K) :
    IsUniquelyDecodable K ↔ ∀ U : List (List α), U ≠ [] → (∀ w ∈ U, w ∈ K) →
      ∀ ls ls' : ωSequence (List α), (∀ k, ls k ∈ K) → (∀ k, ls' k ∈ K) →
        ls.flatten = (ωSequence.const U.flatten).flatten →
        ls'.flatten = (ωSequence.const U.flatten).flatten → ls = ls' := by
  refine ⟨fun h U hU hUK ls ls' hls hls' hf hf' =>
    (eq_flatten_const h hK hU hUK hls hf).trans
      (eq_flatten_const h hK hU hUK hls' hf').symm,
    fun h L₁ L₂ h₁ h₂ hflat => ?_⟩
  have hne : ∀ w ∈ K, w ≠ [] := fun w hw h0 => hK (h0 ▸ hw)
  have hnil : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) → L.flatten = [] → L = [] :=
    fun L hL h0 => List.eq_nil_iff_forall_not_mem.mpr fun w hw =>
      hne w (hL w hw) (List.flatten_eq_nil_iff.mp h0 w hw)
  by_cases hL : L₁ = []
  · subst hL
    exact (hnil L₂ h₂ (by simpa using hflat.symm)).symm
  set c := (ωSequence.const L₁).flatten
  have hc : c = L₁ ++ω c := flatten_const_eq_append hL
  have hcK : ∀ k, c k ∈ K := by
    have hpos : ∀ k, 0 < ((ωSequence.const L₁) k).length := fun k => by
      simpa [get_const] using List.length_pos_iff.mpr hL
    intro k
    have := (forall_flatten_iff hpos (· ∈ L₁)).mpr fun k => by
      simp [get_const, List.forall_iff_forall_mem]
    exact h₁ _ (this k)
  have hcpos : ∀ k, 0 < (c k).length := fun k => List.length_pos_iff.mpr (hne _ (hcK k))
  have hLne : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) → ∀ w ∈ L, w ≠ [] :=
    fun L hL w hw => hne w (hL w hw)
  have hu : L₁.flatten ≠ [] := fun h0 => hL (hnil L₁ h₁ h0)
  have hcflat : c.flatten = (ωSequence.const L₁.flatten).flatten :=
    eq_flatten_const_of_eq_append hu (by rw [← flatten_append hcpos (hLne L₁ h₁), ← hc])
  have hmem : ∀ k, (L₂ ++ω c) k ∈ K := by
    intro k
    rcases lt_or_ge k L₂.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact h₂ _ (List.getElem_mem hk)
    · rw [get_append_right' hk]
      exact hcK _
  have hseq := h L₁ hL h₁ c (L₂ ++ω c) hcK hmem hcflat (by
    rw [flatten_append hcpos (hLne L₂ h₂), ← hflat, ← hcflat, ← flatten_append hcpos
      (hLne L₁ h₁), ← hc])
  rw [hc] at hseq
  -- `L₁ ++ω c = L₂ ++ω c`, so one of `L₁`, `L₂` is a prefix of the other.
  have hpre : ∀ A B : List (List α), (∀ w ∈ B, w ∈ K) → A.flatten = B.flatten → A <+: B →
      A = B := by
    rintro A B hB hAB ⟨R, rfl⟩
    rw [hnil R (fun w hw => hB w (List.mem_append_right _ hw)) (by simpa using hAB),
      List.append_nil]
  rcases le_total L₁.length L₂.length with hle | hle
  · exact hpre _ _ h₂ hflat (prefix_of_append_eq hseq hle)
  · exact (hpre _ _ h₁ hflat.symm (prefix_of_append_eq hseq.symm hle)).symm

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
