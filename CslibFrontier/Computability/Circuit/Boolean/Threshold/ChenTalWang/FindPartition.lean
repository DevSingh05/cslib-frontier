/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.FindPartitionSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` complexity of `findGoodPartition` (Chen–Tal–Wang, Theorem 4.5)

This module proves the native `Turing.MultiTapeTM` `linearPolyBox` time and space certificate for
`findGoodPartition` ([Chen, Tal, Wang, Section 4, Theorem 4.5][ChenTalWang2026]), atop the
exactness and bad-column bounds in `ChenTalWang.FindPartitionSpec`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.FindPartIn`, `.encFindPartIn`: input structure `(n, k, gs)`
  and its binary-tape encoding (with unary `n`, `k`).
* `Cslib.Circuits.Boolean.ChenTalWang.findPartBoxN`: stream-length envelope for
  `findGoodPartition`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_findGoodPartition_box`: native `MultiTapeTM`
  time and space `O((min ((n + 1) ^ k) (2 ^ n) + 1) · (|gs| + 1) · (2 ^ ((n - k + 1) / 2) + 1) ·
  poly(encLen))`.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 4, Theorem 4.5][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Public input structure and stream-length envelope -/

/-- Input parameters `(n, k, gs)` for `findGoodPartition`. -/
structure FindPartIn where
  /-- Ambient Boolean input dimension `n`. -/
  n : ℕ
  /-- Size `k` of the live variable subset `I ⊆ [n]`. -/
  k : ℕ
  /-- List of integer LTF gate codes. -/
  gs : List IntLTFCode
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `FindPartIn` (unary `n`, unary `k`, and list of integer LTF codes). -/
enc_structure encFindPartIn : FindPartIn where
  n : encUnary, k : encUnary, gs : (encList encIntLTFCode)

/-- Stream-length envelope for `findGoodPartition`:
`(min ((n + 1) ^ k) (2 ^ n) + 1) · (|gs| + 1) · (2 ^ ((n - k + 1) / 2) + 1)`. -/
@[expose] def findPartBoxN (n k : ℕ) (gs : List IntLTFCode) : ℕ :=
  (min ((n + 1) ^ k) (2 ^ n) + 1) * (gs.length + 1) * (2 ^ ((n - k + 1) / 2) + 1)

/-! ### 2. Internal structures and size bounds -/

private structure FindPartMeta where
  n : ℕ
  k : ℕ
  bound : ℕ
  bVal : ℕ
  bG : ℕ
  bI : ℕ

private instance : Inhabited FindPartMeta := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

private enc_structure encFindPartMeta : FindPartMeta where
  n : encUnary, k : encUnary, bound : encNat, bVal : encUnary, bG : encUnary, bI : encUnary

attribute [local fun_prop] encFindPartMeta_n_polyTime encFindPartMeta_k_polyTime
  encFindPartMeta_bound_polyTime encFindPartMeta_bVal_polyTime encFindPartMeta_bG_polyTime
  encFindPartMeta_bI_polyTime encFindPartMeta_mk_polyTime

private structure FindPartKeyIn where
  bVal : ℕ
  bG : ℕ
  bI : ℕ
  v : ℕ
  isMin : Bool
  gIdx : ℕ
  iIdx : ℕ

private instance : Inhabited FindPartKeyIn := ⟨⟨0, 0, 0, 0, false, 0, 0⟩⟩

private enc_structure encFindPartKeyIn : FindPartKeyIn where
  bVal : encUnary, bG : encUnary, bI : encUnary, v : encNat, isMin : encBool,
  gIdx : encNat, iIdx : encNat

attribute [local fun_prop] encFindPartKeyIn_bVal_polyTime encFindPartKeyIn_bG_polyTime
  encFindPartKeyIn_bI_polyTime encFindPartKeyIn_v_polyTime encFindPartKeyIn_isMin_polyTime
  encFindPartKeyIn_gIdx_polyTime encFindPartKeyIn_iIdx_polyTime encFindPartKeyIn_mk_polyTime

private structure FindPartSubGate where
  sub : List ℕ
  iIdx : ℕ
  gate : IntLTFCode
  gIdx : ℕ

private instance : Inhabited FindPartSubGate := ⟨⟨[], 0, ⟨[], 0⟩, 0⟩⟩

private enc_structure encFindPartSubGate : FindPartSubGate where
  sub : (encList encNat), iIdx : encNat, gate : encIntLTFCode, gIdx : encNat

attribute [local fun_prop] encFindPartSubGate_sub_polyTime encFindPartSubGate_iIdx_polyTime
  encFindPartSubGate_gate_polyTime encFindPartSubGate_gIdx_polyTime encFindPartSubGate_mk_polyTime

private abbrev findPartW2 (p : FindPartIn) : ℕ := ((encFindPartIn p).length + 2) ^ 2

private abbrev encFindPartSubIdx : (List ℕ × ℕ) ↪ List Bool :=
  encProd (encList encNat) encNat

private abbrev encFindPartRecord : (List Bool × (ℕ × ℕ)) ↪ List Bool :=
  encProd encBits (encProd encNat encNat)

private def findPartMeta (n k : ℕ) (gs : List IntLTFCode) : FindPartMeta :=
  let M := andEthrBase n gs
  let subs := sublistsOfLen k (List.range n)
  ⟨n, k, M, (4 * M + 3).size, (gs.length + 1).size, (subs.length + 1).size⟩

private def toFindPartSubGate (sg : (List ℕ × ℕ) × (IntLTFCode × ℕ)) : FindPartSubGate :=
  ⟨sg.1.1, sg.1.2, sg.2.1, sg.2.2⟩

private theorem le_findPartBoxN {n k a b c : ℕ} {gs : List IntLTFCode}
    (ha : a ≤ min ((n + 1) ^ k) (2 ^ n) + 1) (hb : b ≤ gs.length + 1)
    (hc : c ≤ 2 ^ ((n - k + 1) / 2) + 1) :
    a * b * c ≤ findPartBoxN n k gs :=
  Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

private theorem choose_le_min_pow_two_pow (n k j : ℕ) (hj : j ≤ k) :
    n.choose j ≤ min ((n + 1) ^ k) (2 ^ n) := by
  refine le_min ?_ ?_
  · have h1 : n.choose j ≤ n ^ j := by
      by_cases hjn : j ≤ n
      · have hdesc : n.descFactorial j = j.factorial * n.choose j :=
          Nat.descFactorial_eq_factorial_mul_choose n j
        have hle := Nat.descFactorial_le_pow n j
        have hpos : 0 < j.factorial := Nat.factorial_pos j
        nlinarith
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _
    exact h1.trans ((Nat.pow_le_pow_left (Nat.le_succ n) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hj))
  · by_cases hjn : j ≤ n
    · rw [← Nat.sum_range_choose n]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

private theorem size_findPartBoxN_le (n k : ℕ) (gs : List IntLTFCode) :
    (findPartBoxN n k gs).size ≤ 2 * n + gs.length + 10 := by
  have h1 : (min ((n + 1) ^ k) (2 ^ n) + 1).size ≤ n + 2 := Nat.size_le.mpr (by
    have := min_le_right ((n + 1) ^ k) (2 ^ n)
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ, pow_succ]
    omega)
  have h2 : (gs.length + 1).size ≤ gs.length + 1 := Nat.size_le_self _
  have h3 : (2 ^ ((n - k + 1) / 2) + 1).size ≤ n + 2 := Nat.size_le.mpr (by
    have : 2 ^ ((n - k + 1) / 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ, pow_succ]
    omega)
  unfold findPartBoxN
  have hm1 := Nat.size_mul_le ((min ((n + 1) ^ k) (2 ^ n) + 1) * (gs.length + 1))
    (2 ^ ((n - k + 1) / 2) + 1)
  have hm2 := Nat.size_mul_le (min ((n + 1) ^ k) (2 ^ n) + 1) (gs.length + 1)
  omega

private theorem findPartNk_le (p : FindPartIn) :
    p.n ≤ (encFindPartIn p).length + 1 ∧
      p.k ≤ (encFindPartIn p).length + 1 ∧
      p.gs.length ≤ (encFindPartIn p).length + 1 := by
  have hgl := SizedListEncoding.length_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) p.gs
  refine ⟨by enc_len [encFindPartIn_apply, encFindPartInFields],
    by enc_len [encFindPartIn_apply, encFindPartInFields],
    by enc_len [encFindPartIn_apply, encFindPartInFields]⟩

private theorem findPartBoxN_size_le_W2 :
    (fun p : FindPartIn => (findPartBoxN p.n p.k p.gs).size) ≼ findPartW2 :=
  ⟨12, fun p => by
    have h1 := size_findPartBoxN_le p.n p.k p.gs
    obtain ⟨hn1, _, hgl⟩ := findPartNk_le p
    dsimp only [findPartW2]
    nlinarith⟩

private theorem findPartSubsIdx_length_le_boxN (n k : ℕ) (gs : List IntLTFCode) :
    (List.zipWith Prod.mk (sublistsOfLen k (List.range n))
      (List.range (sublistsOfLen k (List.range n)).length)).length ≤ findPartBoxN n k gs := by
  simp only [List.length_zipWith, List.length_range, min_self, length_sublistsOfLen]
  have h1 := choose_le_min_pow_two_pow n k k le_rfl
  have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose k) (b := 1) (c := 1)
    (h1.trans (Nat.le_succ _)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  omega

private theorem findPartSubGate_length_le_boxN (n k : ℕ) (gs : List IntLTFCode) :
    (findPartSubGate (sublistsOfLen k (List.range n)) gs).length ≤ findPartBoxN n k gs := by
  simp only [findPartSubGate, List.length_flatMap, List.length_map, List.length_zipWith,
    List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul,
    length_sublistsOfLen]
  have h1 := choose_le_min_pow_two_pow n k k le_rfl
  have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose k) (b := gs.length)
    (c := 1) (h1.trans (Nat.le_succ _)) (Nat.le_succ _) (Nat.le_add_left 1 _)
  omega

private theorem andEthrBase_bitwidth_le (p : FindPartIn) :
    (4 * andEthrBase p.n p.gs + 3).size ≤ 4 * ((encFindPartIn p).length + 1) + 6 := by
  let Lenc := (encProd encUnary (encList encIntLTFCode) (p.n, p.gs)).length
  have hmax : ∀ l : List IntLTFCode,
      (∀ x ∈ l, ltfAbsSum p.n x < 2 ^ Lenc) → listMax (ltfAbsSum p.n) l < 2 ^ Lenc := by
    intro l hl
    induction l with
    | nil => simp [listMax]
    | cons a t ih =>
      simp only [listMax]
      exact max_lt (hl a (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have hM : andEthrBase p.n p.gs ≤ 2 * 2 ^ Lenc := by
    unfold andEthrBase
    have := hmax p.gs fun x hx => ltfAbsSum_lt_two_pow_enc p.n p.gs hx
    omega
  have hlen : Lenc ≤ (encFindPartIn p).length + 1 := by
    enc_len [Lenc, encFindPartIn_apply, encFindPartInFields]
  have h1 : 2 ^ Lenc ≤ 2 ^ (4 * ((encFindPartIn p).length + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (4 * ((encFindPartIn p).length + 1) + 6) =
      64 * 2 ^ (4 * ((encFindPartIn p).length + 1)) := by
    rw [pow_add]
    ring
  have hpos := Nat.one_le_two_pow (n := 4 * ((encFindPartIn p).length + 1))
  exact Nat.size_le.mpr (by omega)

private theorem findPartKey_bitwidth_le (p : FindPartIn) :
    (4 * andEthrBase p.n p.gs + 3).size + 1 + (p.gs.length + 1).size +
      ((sublistsOfLen p.k (List.range p.n)).length + 1).size ≤
      16 * (findPartW2 p + 1) := by
  obtain ⟨hn1, _, hgl⟩ := findPartNk_le p
  have hMs := andEthrBase_bitwidth_le p
  have hbG : (p.gs.length + 1).size ≤ p.gs.length + 1 := Nat.size_le_self _
  have hbI : ((sublistsOfLen p.k (List.range p.n)).length + 1).size ≤ p.n + 2 :=
    Nat.size_le.mpr (by
      rw [length_sublistsOfLen, List.length_range]
      have := (choose_le_min_pow_two_pow p.n p.k p.k le_rfl).trans (min_le_right _ _)
      have := Nat.one_le_two_pow (n := p.n)
      rw [pow_succ, pow_succ]
      omega)
  dsimp only [findPartW2]
  nlinarith

private theorem encFindPartMeta_length_le (p : FindPartIn) :
    (encFindPartMeta (findPartMeta p.n p.k p.gs)).length ≤ 120 * (findPartW2 p + 1) := by
  obtain ⟨hn1, hn2, _⟩ := findPartNk_le p
  have hMs := andEthrBase_bitwidth_le p
  have hbt := findPartKey_bitwidth_le p
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  have hM_enc : (encNat (andEthrBase p.n p.gs)).length ≤
      4 * ((encFindPartIn p).length + 1) + 6 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size
      (by omega : andEthrBase p.n p.gs ≤ 4 * andEthrBase p.n p.gs + 3)).trans hMs
  enc_len [findPartMeta, encFindPartMeta_apply, encFindPartMetaFields]

private theorem findPartSubsIdx_enc_le (p : FindPartIn) {si : List ℕ × ℕ}
    (hsi : si ∈ List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
      (List.range (sublistsOfLen p.k (List.range p.n)).length)) :
    (encProd (encList encNat) encNat si).length ≤ 20 * (findPartW2 p + 1) := by
  obtain ⟨hn1, hn2, _⟩ := findPartNk_le p
  obtain ⟨hI, hi⟩ := zipWith_range_mem_lt hsi
  obtain ⟨hl, _, hlt⟩ := sublistsOfLen_range_props hI
  have h1 : (encList encNat si.1).length ≤ si.1.length * (2 * p.n + 1) :=
    length_encList_le encNat si.1 fun i hi' =>
      (length_encNat_le_self i).trans (hlt i hi').le
  have h2 : (encNat si.2).length ≤ p.n + 1 := by
    rw [length_encNat_eq_size]
    have hch := choose_le_min_pow_two_pow p.n p.k p.k le_rfl
    rw [length_sublistsOfLen, List.length_range] at hi
    exact Nat.size_le.mpr (lt_of_lt_of_le hi ((hch.trans (min_le_right _ _)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  rw [hl] at h1
  have hquad : p.k * (2 * p.n + 1) ≤ 2 * findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  enc_len

private theorem findPartSubGate_enc_le (p : FindPartIn) {sg : FindPartSubGate}
    (hsg : sg ∈ (findPartSubGate (sublistsOfLen p.k (List.range p.n)) p.gs).map toFindPartSubGate) :
    (encFindPartSubGate sg).length ≤ 100 * (findPartW2 p + 1) := by
  obtain ⟨_, _, hgl⟩ := findPartNk_le p
  obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hsg
  obtain ⟨si, hsi, hraw'⟩ := List.mem_flatMap.mp hraw
  obtain ⟨gi, hgi, rfl⟩ := List.mem_map.mp hraw'
  have h1 := findPartSubsIdx_enc_le p hsi
  obtain ⟨hL, hgi_lt⟩ := zipWith_range_mem_lt hgi
  have h2 := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) p.gs gi.1 hL
  have h3 : (encNat gi.2).length ≤ p.gs.length := (length_encNat_le_self _).trans hgi_lt.le
  have h4 : (encList encIntLTFCode p.gs).length ≤ (encFindPartIn p).length := by
    enc_len [encFindPartIn_apply, encFindPartInFields]
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  rw [length_encProd] at h1
  have hsi_sub : (encList encNat si.1).length ≤ 20 * (findPartW2 p + 1) := by omega
  have hsi_idx : (encNat si.2).length ≤ 20 * (findPartW2 p + 1) := by omega
  enc_len [toFindPartSubGate, encFindPartSubGate_apply, encFindPartSubGateFields]

private theorem findPartAllRecs_length_le (n k : ℕ) (gs : List IntLTFCode) :
    (findPartAllRecs n k gs).length ≤ 7 * findPartBoxN n k gs := by
  have hch := choose_le_min_pow_two_pow n k k le_rfl
  have h1 : 2 ^ ((n - k) - (n - k) / 2) ≤ 2 ^ ((n - k + 1) / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ ((n - k) / 2) ≤ 2 ^ ((n - k + 1) / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlen_all : (findPartAllRecs n k gs).length =
      2 * ((n.choose k * gs.length) * 2 ^ ((n - k) - (n - k) / 2)) +
      2 * ((n.choose k * gs.length) * 2 ^ ((n - k) / 2)) +
      2 * (n.choose k * gs.length) + n.choose k := by
    simp only [findPartAllRecs, findPartRecsB, findPartRecsA, findPartGateSent, findPartSubSent,
      findPartSubGate, List.length_append, List.length_flatMap, List.length_map,
      List.length_zipWith, List.length_range, min_self, length_sublistsOfLen, length_allMasks,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
    ring
  rw [hlen_all]
  unfold findPartBoxN
  have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_right gs.length hch) h1
  have hm2 := Nat.mul_le_mul (Nat.mul_le_mul_right gs.length hch) h2
  have hm3 := Nat.mul_le_mul_right gs.length hch
  have h2p := Nat.one_le_two_pow (n := (n - k + 1) / 2)
  nlinarith

private theorem findPartAllRecs_mem_spec (n k : ℕ) (gs : List IntLTFCode)
    {key' : List Bool} {tag' idx' : ℕ} (hr : (key', (tag', idx')) ∈ findPartAllRecs n k gs) :
    key'.length = (4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
      ((sublistsOfLen k (List.range n)).length + 1).size ∧
    tag' ≤ 4 ∧ idx' ≤ (sublistsOfLen k (List.range n)).length := by
  simp only [findPartAllRecs, findPartRecsB, findPartRecsA, findPartGateSent, findPartSubSent,
    findPartSubGate, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((⟨_, ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, _, _, rfl⟩, h | h⟩ |
    ⟨_, ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, _, _, rfl⟩, h | h⟩) |
    ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, h | h⟩) | ⟨⟨I', i'⟩, hsi, h⟩) <;>
  · cases h
    have hi := (zipWith_range_mem_lt hsi).2
    dsimp only at hi ⊢
    refine ⟨by simp [findPartKey, length_lowBits]; omega, by omega, hi.le⟩

/-! ### 3. Polynomial-time record emitters and fold step -/

@[local fun_prop]
private theorem computableInPolyTime_findPartKey :
    ComputableInPolyTime
      (fun q : FindPartKeyIn => findPartKey q.bVal q.bG q.bI q.v q.isMin q.gIdx q.iIdx)
      encFindPartKeyIn encBits := by
  have h1 : ComputableInPolyTime (fun q : FindPartKeyIn => lowBits q.bVal q.v)
      encFindPartKeyIn encBits := bitsLow (by polytime) (by polytime)
  have h2 : ComputableInPolyTime (fun q : FindPartKeyIn => [q.isMin])
      encFindPartKeyIn encBits :=
    (of_finite (encIn := encBool) (encOut := encBits) fun b : Bool => [b]).comp (by polytime)
  have h3 : ComputableInPolyTime (fun q : FindPartKeyIn => lowBits q.bG q.gIdx)
      encFindPartKeyIn encBits := bitsLow (by polytime) (by polytime)
  have h4 : ComputableInPolyTime (fun q : FindPartKeyIn => lowBits q.bI q.iIdx)
      encFindPartKeyIn encBits := bitsLow (by polytime) (by polytime)
  exact bitsAppend (bitsAppend (bitsAppend h1 h2) h3) h4

private theorem computableInPolyTime_findPartFoldStep :
    ComputableInPolyTime (fun q : FindPartState × (List Bool × (ℕ × ℕ)) =>
      findPartFoldStep q.1 q.2)
      (encProd encFindPartState (encProd encBits (encProd encNat encNat))) encFindPartState := by
  let Q := FindPartState × (List Bool × (ℕ × ℕ))
  let encQ := encProd encFindPartState (encProd encBits (encProd encNat encNat))
  have hst : ComputableInPolyTime (fun q : Q => q.1) encQ encFindPartState := by polytime
  have htag : ComputableInPolyTime (fun q : Q => q.2.2.1) encQ encNat := by polytime
  have h0 : ComputableInPolyTime
      (fun q : Q => { q.1 with seenB := q.1.seenB + 1 }) encQ encFindPartState := by polytime
  have h1 : ComputableInPolyTime
      (fun q : Q => { q.1 with curCnt := q.1.curCnt + q.1.seenB }) encQ encFindPartState := by
    polytime
  have h2 : ComputableInPolyTime
      (fun q : Q => { q.1 with seenB := 0, curCnt := 0, curIScore := q.1.curIScore + q.1.curCnt })
      encQ encFindPartState := by polytime
  have h3 : ComputableInPolyTime
      (fun q : Q => { q.1 with seenB := 0, curCnt := 0, curIScore := q.1.curIScore - q.1.curCnt })
      encQ encFindPartState := by polytime
  have h4a : ComputableInPolyTime
      (fun q : Q => FindPartState.mk q.1.seenB q.1.curCnt 0 q.2.2.2 q.1.curIScore true)
      encQ encFindPartState := by polytime
  have h4b : ComputableInPolyTime
      (fun q : Q => { q.1 with curIScore := 0 }) encQ encFindPartState := by polytime
  have h4c : ComputableInPolyTime
      (fun q : Q => (!q.1.hasBest) || decide (q.1.curIScore < q.1.bestScore)) encQ encBool := by
    polytime
  have h4 := ComputableInPolyTime.ite h4c h4a h4b
  exact (ComputableInPolyTime.ite (htag.beq (const 0)) h0 <|
    ComputableInPolyTime.ite (htag.beq (const 1)) h1 <|
    ComputableInPolyTime.ite (htag.beq (const 2)) h2 <|
    ComputableInPolyTime.ite (htag.beq (const 3)) h3 <|
    ComputableInPolyTime.ite (htag.beq (const 4)) h4 hst).of_enc_eq fun q =>
    congrArg encFindPartState (by
      rcases q with ⟨s, key', tag', idx'⟩
      unfold findPartFoldStep
      dsimp only
      simp only [beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq])

private theorem findPartFoldStep_prefix_bound (l : List (List Bool × (ℕ × ℕ))) (B : ℕ)
    (hB : ∀ key' tag' idx', (key', (tag', idx')) ∈ l → idx' ≤ B) :
    let st := l.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
    st.seenB ≤ l.length ∧ st.curCnt ≤ l.length ^ 2 ∧ st.curIScore ≤ l.length ^ 3 ∧
    st.bestI ≤ B ∧ st.bestScore ≤ l.length ^ 3 := by
  have hgen : ∀ (xs : List (List Bool × (ℕ × ℕ))) (s : FindPartState),
      (∀ key' tag' idx', (key', (tag', idx')) ∈ xs → idx' ≤ B) → s.bestI ≤ B →
      let st := xs.foldl findPartFoldStep s
      st.seenB ≤ s.seenB + xs.length ∧
      st.curCnt ≤ s.curCnt + xs.length * (s.seenB + xs.length) ∧
      st.curIScore ≤ s.curIScore + xs.length * (s.curCnt + xs.length * (s.seenB + xs.length)) ∧
      st.bestI ≤ B ∧
      st.bestScore ≤ max s.bestScore
        (s.curIScore + xs.length * (s.curCnt + xs.length * (s.seenB + xs.length))) := by
    intro xs
    induction xs with
    | nil => intro s _ hbi; simp [hbi]
    | cons r rs ih =>
      intro s hB' hbi
      rcases r with ⟨key', tag', idx'⟩
      have hrB : idx' ≤ B := hB' key' tag' idx' (List.mem_cons_self ..)
      have hrsB : ∀ k' t' i', (k', (t', i')) ∈ rs → i' ≤ B :=
        fun k' t' i' hx => hB' k' t' i' (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (findPartFoldStep s (key', (tag', idx'))).seenB ≤ s.seenB + 1 ∧
          (findPartFoldStep s (key', (tag', idx'))).curCnt ≤ s.curCnt + s.seenB ∧
          (findPartFoldStep s (key', (tag', idx'))).curIScore ≤ s.curIScore + s.curCnt ∧
          (findPartFoldStep s (key', (tag', idx'))).bestI ≤ B ∧
          (findPartFoldStep s (key', (tag', idx'))).bestScore ≤ max s.bestScore s.curIScore := by
        unfold findPartFoldStep
        dsimp only
        split_ifs <;> simp <;> omega
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hstep
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (findPartFoldStep s (key', (tag', idx'))) hrsB hs4
      have hinner : (findPartFoldStep s (key', (tag', idx'))).curCnt + rs.length *
          ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length) ≤
          s.curCnt + (rs.length + 1) * (s.seenB + (rs.length + 1)) := by nlinarith
      have hmul : rs.length * ((findPartFoldStep s (key', (tag', idx'))).curCnt +
          rs.length * ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length)) ≤
          rs.length * (s.curCnt + (rs.length + 1) * (s.seenB + (rs.length + 1))) :=
        Nat.mul_le_mul_left rs.length hinner
      have hcur1 : s.curIScore ≤ s.curIScore + (rs.length + 1) * (s.curCnt +
          (rs.length + 1) * (s.seenB + (rs.length + 1))) := Nat.le_add_right _ _
      have hcur2 : (findPartFoldStep s (key', (tag', idx'))).curIScore + rs.length *
          ((findPartFoldStep s (key', (tag', idx'))).curCnt +
          rs.length * ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length)) ≤
          s.curIScore + (rs.length + 1) * (s.curCnt +
            (rs.length + 1) * (s.seenB + (rs.length + 1))) := by nlinarith
      exact ⟨by omega, h2.trans hinner, h3.trans hcur2, h4,
        h5.trans (max_le (hs5.trans (max_le (le_max_left _ _)
          (hcur1.trans (le_max_right _ _)))) (hcur2.trans (le_max_right _ _)))⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgen l ⟨0, 0, 0, 0, 0, false⟩ hB (Nat.zero_le B)
  dsimp only at h1 h2 h3 h4 h5
  have hpow3 : l.length * (l.length * l.length) = l.length ^ 3 := by ring
  refine ⟨by omega, by nlinarith, by nlinarith, h4, by
    simp only [Nat.zero_add, zero_le, max_eq_right] at h5
    nlinarith⟩

private theorem findPartFoldStep_prefix_enc_le (p : FindPartIn) (j : ℕ) :
    let subs := sublistsOfLen p.k (List.range p.n)
    let M := andEthrBase p.n p.gs
    let bTot := (4 * M + 3).size + 1 + (p.gs.length + 1).size + (subs.length + 1).size
    (encFindPartState (((radixSortLSB bTot (findPartAllRecs p.n p.k p.gs)).take j).foldl
      findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩)).length ≤ 2000 * (findPartW2 p + 1) := by
  intro subs M bTot
  obtain ⟨hn1, _, hgl⟩ := findPartNk_le p
  set L := (radixSortLSB bTot (findPartAllRecs p.n p.k p.gs)).take j
  set st := L.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
  have hL_len : L.length ≤ 7 * findPartBoxN p.n p.k p.gs :=
    (List.length_take_le' _ _).trans
      ((perm_radixSortLSB _ _).length_eq.le.trans (findPartAllRecs_length_le p.n p.k p.gs))
  have hL_sub : ∀ key' tag' idx', (key', (tag', idx')) ∈ L → idx' ≤ subs.length :=
    fun key' tag' idx' hr =>
      (findPartAllRecs_mem_spec p.n p.k p.gs
        ((perm_radixSortLSB _ _).mem_iff.mp (List.mem_of_mem_take hr))).2.2
  obtain ⟨h1, h2, h3, h4, h5⟩ := findPartFoldStep_prefix_bound L subs.length hL_sub
  have hszL : L.length.size ≤ 2 * p.n + p.gs.length + 16 := by
    have hN := size_findPartBoxN_le p.n p.k p.gs
    have h7 : (7 : ℕ).size = 3 := by decide
    have := (Nat.size_le_size hL_len).trans (Nat.size_mul_le 7 (findPartBoxN p.n p.k p.gs))
    omega
  have hsz_pow (a e : ℕ) (ha : a ≤ L.length ^ e) : (encNat a).length ≤ e * L.length.size + 1 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size ha).trans (Nat.size_pow_le _ e)
  have hs1 : (encNat st.seenB).length ≤ L.length.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size h1
  have hs2 := hsz_pow st.curCnt 2 h2
  have hs3 := hsz_pow st.curIScore 3 h3
  have hs5 := hsz_pow st.bestScore 3 h5
  have hs4 : (encNat st.bestI).length ≤ p.n + 1 := by
    rw [length_encNat_eq_size]
    have := (choose_le_min_pow_two_pow p.n p.k p.k le_rfl).trans (min_le_right _ _)
    rw [length_sublistsOfLen, List.length_range] at h4
    exact Nat.size_le.mpr (lt_of_le_of_lt (h4.trans this)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := p.n); omega))
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  have := encBool_length_le_two st.hasBest
  enc_len [encFindPartState_apply, encFindPartStateFields]

private theorem computableInPolyTime_findPartEmitBA (isA : Bool) :
    ComputableInPolyTime
      (fun q : FindPartMeta × (FindPartSubGate × List Bool) =>
        let m := q.1
        let sg := q.2.1
        let bs := q.2.2
        if isA then
          [ (findPartKey m.bVal m.bG m.bI
              (2 * thrValA (m.n - m.k) m.bound (maxLTFOnComp m.n sg.sub sg.gate) bs + 1)
              false sg.gIdx sg.iIdx, (1, sg.iIdx)),
            (findPartKey m.bVal m.bG m.bI
              (2 * thrValA (m.n - m.k) m.bound (minLTFOnComp m.n sg.sub sg.gate) bs + 1)
              true sg.gIdx sg.iIdx, (1, sg.iIdx)) ]
        else
          [ (findPartKey m.bVal m.bG m.bI
              (2 * thrValB (m.n - m.k) m.bound (maxLTFOnComp m.n sg.sub sg.gate) bs)
              false sg.gIdx sg.iIdx, (0, sg.iIdx)),
            (findPartKey m.bVal m.bG m.bI
              (2 * thrValB (m.n - m.k) m.bound (minLTFOnComp m.n sg.sub sg.gate) bs)
              true sg.gIdx sg.iIdx, (0, sg.iIdx)) ])
      (encProd encFindPartMeta (encProd encFindPartSubGate encBits))
      (encList encFindPartRecord) := by
  let Q := FindPartMeta × (FindPartSubGate × List Bool)
  let encQ := encProd encFindPartMeta (encProd encFindPartSubGate encBits)
  let encRec := encProd encBits (encProd encNat encNat)
  have hm_u : ComputableInPolyTime (fun q : Q => q.1.n - q.1.k) encQ encUnary := by polytime
  have hM_z : ComputableInPolyTime (fun q : Q => (q.1.bound : ℤ)) encQ encIntBin :=
    intBin_natCast.comp (by polytime : ComputableInPolyTime (fun q : Q => q.1.bound) encQ encNat)
  have hmaxL : ComputableInPolyTime (fun q : Q => maxLTFOnComp q.1.n q.2.1.sub q.2.1.gate)
      encQ encIntLTFCode := computableInPolyTime_maxLTFOnComp.comp (by
        polytime : ComputableInPolyTime (fun q : Q => ((q.1.n, q.2.1.sub), q.2.1.gate))
          encQ (encProd encCoordSubset encIntLTFCode))
  have hminL : ComputableInPolyTime (fun q : Q => minLTFOnComp q.1.n q.2.1.sub q.2.1.gate)
      encQ encIntLTFCode := computableInPolyTime_minLTFOnComp.comp (by
        polytime : ComputableInPolyTime (fun q : Q => ((q.1.n, q.2.1.sub), q.2.1.gate))
          encQ (encProd encCoordSubset encIntLTFCode))
  have mkOne (isMin : Bool) (tag : ℕ) (vFn : Q → ℕ) (hv : ComputableInPolyTime vFn encQ encNat) :
      ComputableInPolyTime (fun q : Q =>
        (findPartKey q.1.bVal q.1.bG q.1.bI (vFn q) isMin q.2.1.gIdx q.2.1.iIdx,
          (tag, q.2.1.iIdx))) encQ encRec := by
    have hkey : ComputableInPolyTime (fun q : Q =>
        findPartKey q.1.bVal q.1.bG q.1.bI (vFn q) isMin q.2.1.gIdx q.2.1.iIdx) encQ encBits :=
      computableInPolyTime_findPartKey.comp (by
        have _ := hv
        polytime : ComputableInPolyTime (fun q : Q =>
          FindPartKeyIn.mk q.1.bVal q.1.bG q.1.bI (vFn q) isMin q.2.1.gIdx q.2.1.iIdx)
          encQ encFindPartKeyIn)
    have _ := hkey
    polytime
  cases isA
  · have mkValB (g : Q → IntLTFCode) (hg : ComputableInPolyTime g encQ encIntLTFCode) :
        ComputableInPolyTime (fun q : Q => 2 * thrValB (q.1.n - q.1.k) q.1.bound (g q) q.2.2)
          encQ encNat := by
      have hm2_u : ComputableInPolyTime (fun q : Q => (q.1.n - q.1.k) / 2) encQ encUnary :=
        (unary_div_const 2).comp hm_u
      have hm2_b : ComputableInPolyTime (fun q : Q => (q.1.n - q.1.k) / 2) encQ encNat :=
        unary_to_binary.comp hm2_u
      have hsumB : ComputableInPolyTime (fun q : Q =>
          ltfSliceSum ((q.1.n - q.1.k) / 2) ((q.1.n - q.1.k) - (q.1.n - q.1.k) / 2) (g q) q.2.2)
          encQ encIntBin :=
        computableInPolyTime_ltfSliceSum.comp (by
          have _ := hm_u; have _ := hm2_u; have _ := hm2_b; have _ := hg
          polytime : ComputableInPolyTime
            (fun q : Q => (((q.1.n - q.1.k) / 2, (q.1.n - q.1.k) - (q.1.n - q.1.k) / 2),
              (g q, q.2.2)))
            encQ (encProd (encProd encNat encUnary) (encProd encIntLTFCode encBits)))
      have _ := hsumB; have _ := hM_z; have _ := hg
      unfold thrValB
      polytime
    have hr1 := mkOne false 0 _ (mkValB _ hmaxL)
    have hr2 := mkOne true 0 _ (mkValB _ hminL)
    exact ((ComputableInPolyTime.cons encRec).comp (hr1.prod
      ((ComputableInPolyTime.cons encRec).comp (hr2.prod (const []))))).of_enc_eq fun _ => rfl
  · have mkValA (g : Q → IntLTFCode) (hg : ComputableInPolyTime g encQ encIntLTFCode) :
        ComputableInPolyTime (fun q : Q => 2 * thrValA (q.1.n - q.1.k) q.1.bound (g q) q.2.2 + 1)
          encQ encNat := by
      have hm2_u : ComputableInPolyTime (fun q : Q => (q.1.n - q.1.k) / 2) encQ encUnary :=
        (unary_div_const 2).comp hm_u
      have hsumA : ComputableInPolyTime (fun q : Q =>
          ltfSliceSum 0 ((q.1.n - q.1.k) / 2) (g q) q.2.2) encQ encIntBin :=
        computableInPolyTime_ltfSliceSum.comp (by
          have _ := hm2_u; have _ := hg
          polytime : ComputableInPolyTime
            (fun q : Q => ((0, (q.1.n - q.1.k) / 2), (g q, q.2.2)))
            encQ (encProd (encProd encNat encUnary) (encProd encIntLTFCode encBits)))
      have _ := hsumA; have _ := hM_z
      unfold thrValA
      polytime
    have hr1 := mkOne false 1 _ (mkValA _ hmaxL)
    have hr2 := mkOne true 1 _ (mkValA _ hminL)
    exact ((ComputableInPolyTime.cons encRec).comp (hr1.prod
      ((ComputableInPolyTime.cons encRec).comp (hr2.prod (const []))))).of_enc_eq fun _ => rfl

/-! ### 4. Streaming `linearPolyBox` stages and Theorem 4.5 complexity -/

private theorem computableInO_findPartSubsIdx_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d,
      ComputableInOWithOutput (fun p : FindPartIn =>
        let subs := sublistsOfLen p.k (List.range p.n)
        List.zipWith Prod.mk subs (List.range subs.length))
        encFindPartIn (encList encFindPartSubIdx)
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  have hEncW2 : (fun p : FindPartIn => (encFindPartIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2, findPartW2]; nlinarith
  have hNsz : (fun p : FindPartIn => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hk_b⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N)
    ((unary_to_binary.comp (by polytime : ComputableInPolyTime FindPartIn.k encFindPartIn encUnary)
      ).of_enc_eq (g := FindPartIn.k) fun _ => rfl) hEncW2
  obtain ⟨_, hrange_n⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N)
    (((ComputableInPolyTime.map unary_to_binary).comp (ComputableInPolyTime.range.comp
      (by polytime : ComputableInPolyTime FindPartIn.n encFindPartIn encUnary))).of_enc_eq
      (g := fun p : FindPartIn => List.range p.n) fun _ => congrArg (encList encNat) (by simp))
    hEncW2
  have hsubs_len : (fun p : FindPartIn => (sublistsOfLen p.k (List.range p.n)).length) ≼ N :=
    ⟨1, fun p => by
      have h := findPartSubsIdx_length_le_boxN p.n p.k p.gs
      simp only [List.length_zipWith, List.length_range, min_self] at h
      dsimp only [N]
      omega⟩
  obtain ⟨_, hsubs⟩ := computableInO_sublistsOfLen_box hk_b hrange_n
    (BigOLe.of_le fun p => by
      obtain ⟨_, hn2, _⟩ := findPartNk_le p
      dsimp only [W2, findPartW2]
      nlinarith)
    ⟨3, fun p => by
      have h1 : (encList encNat (List.range p.n)).length ≤ p.n * (2 * p.n + 1) := by
        simpa only [List.length_range] using
          length_encList_le encNat (List.range p.n) fun i hi =>
            (length_encNat_le_self i).trans (List.mem_range.mp hi).le
      obtain ⟨hn1, _, _⟩ := findPartNk_le p
      dsimp only [W2, findPartW2]
      nlinarith⟩
    ⟨1, fun p j hj => by
      rw [List.length_range]
      have h1 := choose_le_min_pow_two_pow p.n p.k j hj
      have h2 := le_findPartBoxN (n := p.n) (k := p.k) (gs := p.gs) (a := p.n.choose j)
        (b := 1) (c := 1) (h1.trans (Nat.le_succ _)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      dsimp only [N]
      omega⟩
  have hsubs_mem : ∃ c, ∀ p : FindPartIn, ∀ I ∈ sublistsOfLen p.k (List.range p.n),
      (encList encNat I).length ≤ c * (W2 p + 1) :=
    ⟨3, fun p I hI => by
      obtain ⟨hl, _, hlt⟩ := sublistsOfLen_range_props hI
      have h1 : (encList encNat I).length ≤ I.length * (2 * p.n + 1) :=
        length_encList_le encNat I fun i hi => (length_encNat_le_self i).trans (hlt i hi).le
      obtain ⟨hn1, hn2, _⟩ := findPartNk_le p
      rw [hl] at h1
      dsimp only [W2, findPartW2]
      nlinarith⟩
  obtain ⟨_, hsubs_len_c⟩ := computableInO_streamLength_box hsubs hNsz hsubs_len hsubs_mem
  have hsubs_lsz : (fun p : FindPartIn =>
      (encNat (sublistsOfLen p.k (List.range p.n)).length).length) ≼ W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hsubs_len hNsz)
  obtain ⟨_, hsubs_rng⟩ := computableInO_listRange_box hsubs_len_c hsubs_len hsubs_lsz
  have hsubs_rmem : ∃ c, ∀ p : FindPartIn,
      ∀ i ∈ List.range (sublistsOfLen p.k (List.range p.n)).length,
      (encNat i).length ≤ c * (W2 p + 1) :=
    ⟨hsubs_lsz.choose, fun p i hi => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (List.mem_range.mp hi).le).trans
        ((length_encNat_eq_size _).symm.le.trans (hsubs_lsz.choose_spec p))⟩
  obtain ⟨d, hsubsIdx⟩ := computableInO_listZipWith_box hsubs hsubs_rng
    (ComputableInPolyTime.id' (encIn := encProd (encList encNat) encNat)) hNsz
    hsubs_len hsubs_mem (by simpa using hsubs_len) hsubs_rmem
  exact ⟨d, hsubsIdx.of_enc_eq fun _ => rfl⟩

private theorem computableInO_findPartSubGate_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d,
      ComputableInOWithOutput (fun p : FindPartIn =>
        let subs := sublistsOfLen p.k (List.range p.n)
        (List.zipWith Prod.mk subs (List.range subs.length),
          (findPartSubGate subs p.gs).map toFindPartSubGate))
        encFindPartIn
        (encProd (encList encFindPartSubIdx) (encList encFindPartSubGate))
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  have hEncW2 : (fun p : FindPartIn => (encFindPartIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2, findPartW2]; nlinarith
  have hNsz : (fun p : FindPartIn => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hsubsIdx⟩ := computableInO_findPartSubsIdx_box
  have hsubs_len : (fun p : FindPartIn => (List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
      (List.range (sublistsOfLen p.k (List.range p.n)).length)).length) ≼ N :=
    ⟨1, fun p => by
      have h := findPartSubsIdx_length_le_boxN p.n p.k p.gs
      dsimp only [N]
      omega⟩
  have hgsIdx_pt : ComputableInPolyTime
      (fun p : FindPartIn => List.zipWith Prod.mk p.gs (List.range p.gs.length)) encFindPartIn
      (encList (encProd encIntLTFCode encNat)) := by
    have hrng : ComputableInPolyTime (fun p : FindPartIn => List.range p.gs.length) encFindPartIn
        (encList encNat) :=
      ((ComputableInPolyTime.map unary_to_binary).comp (ComputableInPolyTime.range.comp
        (by polytime : ComputableInPolyTime (fun p : FindPartIn => p.gs.length)
          encFindPartIn encUnary))).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
    exact ((ComputableInPolyTime.zip encIntLTFCode encNat).comp
      ((by polytime : ComputableInPolyTime FindPartIn.gs encFindPartIn
        (encList encIntLTFCode)).prod hrng)).of_enc_eq fun p =>
      congrArg (encList (encProd encIntLTFCode encNat)) (by simp [List.zip_eq_zipWith])
  obtain ⟨_, hgsIdx⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N) hgsIdx_pt hEncW2
  have hgs_len : (fun p : FindPartIn =>
      (List.zipWith Prod.mk p.gs (List.range p.gs.length)).length) ≼ N :=
    ⟨1, fun p => by
      simp only [List.length_zipWith, List.length_range, min_self]
      have h2 := le_findPartBoxN (n := p.n) (k := p.k) (gs := p.gs) (a := 1)
        (b := p.gs.length) (c := 1) (Nat.le_add_left 1 _) (Nat.le_succ _) (Nat.le_add_left 1 _)
      dsimp only [N]
      omega⟩
  have hprod_len : (fun p : FindPartIn =>
      (List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
        (List.range (sublistsOfLen p.k (List.range p.n)).length)).length *
      (List.zipWith Prod.mk p.gs (List.range p.gs.length)).length) ≼ N :=
    ⟨1, fun p => by
      have h := findPartSubGate_length_le_boxN p.n p.k p.gs
      simp only [findPartSubGate, List.length_flatMap, List.length_map, List.length_zipWith,
        List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul] at h ⊢
      dsimp only [N]
      omega⟩
  have hgs_mem : ∃ c, ∀ p : FindPartIn, ∀ gi ∈ List.zipWith Prod.mk p.gs (List.range p.gs.length),
      (encProd encIntLTFCode encNat gi).length ≤ c * (W2 p + 1) :=
    ⟨4, fun p gi hgi => by
      obtain ⟨hL, hi⟩ := zipWith_range_mem_lt hgi
      have h1 := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
        (encL := encList encIntLTFCode) p.gs gi.1 hL
      have h2 : (encNat gi.2).length ≤ p.gs.length := (length_encNat_le_self _).trans hi.le
      have h3 : (encList encIntLTFCode p.gs).length ≤ (encFindPartIn p).length := by
        enc_len [encFindPartIn_apply, encFindPartInFields]
      obtain ⟨_, _, hgl⟩ := findPartNk_le p
      have hE : (encFindPartIn p).length ≤ W2 p := by
        dsimp only [W2, findPartW2]
        nlinarith
      enc_len⟩
  have hmkSG : ComputableInPolyTime toFindPartSubGate
      (encProd encFindPartSubIdx (encProd encIntLTFCode encNat)) encFindPartSubGate := by
    unfold toFindPartSubGate
    polytime
  obtain ⟨_, hsubGate⟩ := computableInO_cartProd_box ([], 0) (⟨[], 0⟩, 0) hsubsIdx hgsIdx
    hmkSG hNsz hsubs_len hgs_len hprod_len
    ⟨20, fun p _ h => findPartSubsIdx_enc_le p h⟩ hgs_mem
  refine ⟨_, (computableInO_prod_box hsubsIdx hsubGate).of_enc_eq fun p =>
    congrArg (encProd (encList encFindPartSubIdx) (encList encFindPartSubGate)) ?_⟩
  ext1
  · rfl
  · dsimp only
    unfold findPartSubGate
    rw [List.map_flatMap]
    simp only [Function.comp_def, List.map_map]

private theorem computableInO_findPartMeta_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d, ComputableInOWithOutput (fun p : FindPartIn => findPartMeta p.n p.k p.gs)
      encFindPartIn encFindPartMeta
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  have hNsz : (fun p : FindPartIn => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  have hsubsIdx := ComputableInOWithOutput.fst' hpairSG
  have hsubs_len : (fun p : FindPartIn => (List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
      (List.range (sublistsOfLen p.k (List.range p.n)).length)).length) ≼ N :=
    ⟨1, fun p => (findPartSubsIdx_length_le_boxN p.n p.k p.gs).trans (by dsimp only [N]; omega)⟩
  obtain ⟨_, hsubs_cnt⟩ := computableInO_streamLength_box hsubsIdx hNsz hsubs_len
    ⟨20, fun p _ h => findPartSubsIdx_enc_le p h⟩
  have hsubs_cnt' : ComputableInOWithOutput
      (fun p : FindPartIn => (sublistsOfLen p.k (List.range p.n)).length) encFindPartIn encNat
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) _)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) _) :=
    hsubs_cnt.of_enc_eq fun p => congrArg encNat (by simp [List.length_zipWith, List.length_range])
  have hmeta_pt : ComputableInPolyTime (fun q : FindPartIn × ℕ =>
      let M := andEthrBase q.1.n q.1.gs
      FindPartMeta.mk q.1.n q.1.k M (4 * M + 3).size (q.1.gs.length + 1).size (q.2 + 1).size)
      (encProd encFindPartIn encNat) encFindPartMeta := by
    let encQ := encProd encFindPartIn encNat
    have hM : ComputableInPolyTime (fun q : FindPartIn × ℕ => andEthrBase q.1.n q.1.gs)
        encQ encNat := computableInPolyTime_andEthrBase.comp (by
          polytime : ComputableInPolyTime (fun q : FindPartIn × ℕ => (q.1.n, q.1.gs))
            encQ encArityIntLTFList)
    have hbV : ComputableInPolyTime
        (fun q : FindPartIn × ℕ => (4 * andEthrBase q.1.n q.1.gs + 3).size) encQ encUnary :=
      binary_size.comp (by
        have _ := hM
        polytime : ComputableInPolyTime
          (fun q : FindPartIn × ℕ => 4 * andEthrBase q.1.n q.1.gs + 3) encQ encNat)
    have hbG : ComputableInPolyTime (fun q : FindPartIn × ℕ => (q.1.gs.length + 1).size)
        encQ encUnary :=
      binary_size.comp (unary_to_binary.comp (by polytime : ComputableInPolyTime
        (fun q : FindPartIn × ℕ => q.1.gs.length + 1) encQ encUnary))
    have hbI : ComputableInPolyTime (fun q : FindPartIn × ℕ => (q.2 + 1).size) encQ encUnary :=
      binary_size.comp (by polytime : ComputableInPolyTime
        (fun q : FindPartIn × ℕ => q.2 + 1) encQ encNat)
    have _ := hM; have _ := hbV; have _ := hbG; have _ := hbI
    polytime
  have hid_box : ComputableInOWithOutput (fun p : FindPartIn => p) encFindPartIn encFindPartIn
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) 1)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hsc_sz : (fun p : FindPartIn =>
      (encNat (sublistsOfLen p.k (List.range p.n)).length).length) ≼ W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound (by simpa [List.length_zipWith, List.length_range] using hsubs_len)
        hNsz)
  obtain ⟨cSc, hcSc⟩ := hsc_sz
  have hpair_sz : (fun p : FindPartIn =>
      (encProd encFindPartIn encNat
        (p, (sublistsOfLen p.k (List.range p.n)).length)).length) ≼ W2 :=
    ⟨cSc + 4, fun p => by
      have h1 := hcSc p
      have hE : (encFindPartIn p).length ≤ W2 p := by
        dsimp only [W2, findPartW2]
        nlinarith
      dsimp only at h1 ⊢
      rw [length_encProd]
      dsimp only
      nlinarith⟩
  obtain ⟨d, hres⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hid_box hsubs_cnt')
    hmeta_pt hpair_sz
  exact ⟨d, hres.of_enc_eq fun _ => rfl⟩

private theorem computableInO_findPartRecsBA_box (isA : Bool) :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d, ComputableInOWithOutput
      (fun p : FindPartIn => if isA then findPartRecsA p.n p.k p.gs else findPartRecsB p.n p.k p.gs)
      encFindPartIn (encList encFindPartRecord)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  have hEncW2 : (fun p : FindPartIn => (encFindPartIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2, findPartW2]; nlinarith
  have hNsz : (fun p : FindPartIn => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hmeta⟩ := computableInO_findPartMeta_box
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  have hsubGate := ComputableInOWithOutput.snd' hpairSG
  let fLen : ℕ → ℕ := fun m => if isA then m / 2 else m - m / 2
  have hf_pt : ComputableInPolyTime (fun p : FindPartIn => fLen (p.n - p.k))
      encFindPartIn encNat := by
    have hm : ComputableInPolyTime (fun p : FindPartIn => p.n - p.k) encFindPartIn encUnary := by
      polytime
    cases isA
    · exact (unary_to_binary.comp (unary_sub.comp (hm.prod ((unary_div_const 2).comp hm)))
        ).of_enc_eq fun _ => rfl
    · exact (unary_to_binary.comp ((unary_div_const 2).comp hm)).of_enc_eq fun _ => rfl
  obtain ⟨_, hm_n⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N) hf_pt hEncW2
  have h2m_le : (fun p : FindPartIn => 2 ^ fLen (p.n - p.k)) ≼ N := ⟨1, fun p => by
    have h1 : 2 ^ fLen (p.n - p.k) ≤ 2 ^ ((p.n - p.k + 1) / 2) :=
      Nat.pow_le_pow_right (by decide)
        (by cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega)
    have h2 := le_findPartBoxN (n := p.n) (k := p.k) (gs := p.gs) (a := 1) (b := 1)
      (c := 2 ^ fLen (p.n - p.k)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      (h1.trans (Nat.le_succ _))
    dsimp only [N]
    omega⟩
  obtain ⟨_, hmasks⟩ := computableInO_allMasks_box hm_n h2m_le
    (BigOLe.of_le fun p => by
      obtain ⟨hn1, _, _⟩ := findPartNk_le p
      have hf : fLen (p.n - p.k) ≤ p.n := by
        cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega
      dsimp only [W2, findPartW2]
      nlinarith)
  have hsg_len : (fun p : FindPartIn =>
      ((findPartSubGate (sublistsOfLen p.k (List.range p.n)) p.gs).map toFindPartSubGate).length) ≼
      N :=
    ⟨1, fun p => by
      dsimp only
      rw [List.length_map]
      exact (findPartSubGate_length_le_boxN p.n p.k p.gs).trans (by dsimp only [N]; omega)⟩
  have hsgm_len : (fun p : FindPartIn =>
      ((findPartSubGate (sublistsOfLen p.k (List.range p.n)) p.gs).map toFindPartSubGate).length *
      (allMasks (fLen (p.n - p.k))).length) ≼ N := ⟨1, fun p => by
    simp only [List.length_map, findPartSubGate, List.length_flatMap, List.length_zipWith,
      List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul,
      length_sublistsOfLen, length_allMasks]
    have h1 := choose_le_min_pow_two_pow p.n p.k p.k le_rfl
    have h2 : 2 ^ fLen (p.n - p.k) ≤ 2 ^ ((p.n - p.k + 1) / 2) :=
      Nat.pow_le_pow_right (by decide)
        (by cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega)
    have h3 := le_findPartBoxN (n := p.n) (k := p.k) (gs := p.gs) (a := p.n.choose p.k)
      (b := p.gs.length) (c := 2 ^ fLen (p.n - p.k)) (h1.trans (Nat.le_succ _)) (Nat.le_succ _)
      (h2.trans (Nat.le_succ _))
    dsimp only [N]
    omega⟩
  have hmask_mem : ∀ p : FindPartIn, ∀ bs ∈ allMasks (fLen (p.n - p.k)),
      (encBits bs).length ≤ 1 * (W2 p + 1) := fun p bs hbs => by
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨_, _, rfl⟩ := hbs
    rw [encBits_apply, length_lowBits]
    obtain ⟨hn1, _, _⟩ := findPartNk_le p
    have hf : fLen (p.n - p.k) ≤ p.n := by
      cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega
    dsimp only [W2, findPartW2]
    nlinarith
  obtain ⟨_, hsgM⟩ := computableInO_cartProd_box (default : FindPartSubGate) [] hsubGate hmasks
    (ComputableInPolyTime.id' (encIn := encProd encFindPartSubGate encBits)) hNsz hsg_len
    (by simpa [length_allMasks] using h2m_le) hsgm_len
    ⟨100, fun p _ h => findPartSubGate_enc_le p h⟩ ⟨1, hmask_mem⟩
  obtain ⟨d, hrecs⟩ := computableInO_streamFlatMapWith_box hmeta hsgM
    (computableInPolyTime_findPartEmitBA isA)
    ⟨120, fun p => encFindPartMeta_length_le p⟩
    (by simpa [List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul] using hsgm_len)
    ⟨205, fun p q hq => by
      obtain ⟨sg, hsg, hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hq'
      have h1 := findPartSubGate_enc_le p hsg
      have h2 := hmask_mem p bs hbs
      rw [encBits_apply] at h2
      dsimp only [W2] at h2 ⊢
      enc_len⟩
  refine ⟨d, hrecs.of_enc_eq fun p => congrArg (encList encFindPartRecord) ?_⟩
  cases isA <;> simp [fLen, findPartRecsB, findPartRecsA, findPartMeta, toFindPartSubGate,
    List.flatMap_map, List.flatMap_assoc]

private theorem computableInO_findPartSentinels_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d, ComputableInOWithOutput
      (fun p : FindPartIn => (findPartGateSent p.n p.k p.gs, findPartSubSent p.n p.k p.gs))
      encFindPartIn (encProd (encList encFindPartRecord) (encList encFindPartRecord))
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  let encRec := encProd encBits (encProd encNat encNat)
  have hEncW2 : (fun p : FindPartIn => (encFindPartIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2, findPartW2]; nlinarith
  obtain ⟨_, hmeta⟩ := computableInO_findPartMeta_box
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  have hsubsIdx := ComputableInOWithOutput.fst' hpairSG
  have hsubGate := ComputableInOWithOutput.snd' hpairSG
  have hmeta_sz : (fun p : FindPartIn => (encFindPartMeta (findPartMeta p.n p.k p.gs)).length) ≼
      W2 := ⟨120, fun p => encFindPartMeta_length_le p⟩
  have hgateSent_pt : ComputableInPolyTime
      (fun q : FindPartMeta × FindPartSubGate =>
        let m := q.1
        let sg := q.2
        [ (findPartKey m.bVal m.bG m.bI (4 * m.bound + 2) false sg.gIdx sg.iIdx, (2, sg.iIdx)),
          (findPartKey m.bVal m.bG m.bI (4 * m.bound + 2) true sg.gIdx sg.iIdx, (3, sg.iIdx)) ])
      (encProd encFindPartMeta encFindPartSubGate) (encList encRec) := by
    let Q := FindPartMeta × FindPartSubGate
    let encQ := encProd encFindPartMeta encFindPartSubGate
    have hk1 : ComputableInPolyTime (fun q : Q =>
        findPartKey q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) false q.2.gIdx q.2.iIdx)
        encQ encBits :=
      computableInPolyTime_findPartKey.comp (by
        polytime : ComputableInPolyTime (fun q : Q =>
          FindPartKeyIn.mk q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) false q.2.gIdx q.2.iIdx)
          encQ encFindPartKeyIn)
    have hk2 : ComputableInPolyTime (fun q : Q =>
        findPartKey q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) true q.2.gIdx q.2.iIdx)
        encQ encBits :=
      computableInPolyTime_findPartKey.comp (by
        polytime : ComputableInPolyTime (fun q : Q =>
          FindPartKeyIn.mk q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) true q.2.gIdx q.2.iIdx)
          encQ encFindPartKeyIn)
    have hr1 : ComputableInPolyTime (fun q : Q =>
        (findPartKey q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) false q.2.gIdx q.2.iIdx,
          (2, q.2.iIdx))) encQ encRec := by
      have _ := hk1
      polytime
    have hr2 : ComputableInPolyTime (fun q : Q =>
        (findPartKey q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) true q.2.gIdx q.2.iIdx,
          (3, q.2.iIdx))) encQ encRec := by
      have _ := hk2
      polytime
    exact (ComputableInPolyTime.cons encRec).comp (hr1.prod
      ((ComputableInPolyTime.cons encRec).comp (hr2.prod (const []))))
  have hsg_len : (fun p : FindPartIn =>
      ((findPartSubGate (sublistsOfLen p.k (List.range p.n)) p.gs).map toFindPartSubGate).length) ≼
      N :=
    ⟨1, fun p => by
      dsimp only
      rw [List.length_map]
      exact (findPartSubGate_length_le_boxN p.n p.k p.gs).trans (by dsimp only [N]; omega)⟩
  obtain ⟨_, hgateSent⟩ := computableInO_streamFlatMapWith_box hmeta hsubGate hgateSent_pt
    hmeta_sz hsg_len ⟨100, fun p _ h => findPartSubGate_enc_le p h⟩
  have hsubSent_pt : ComputableInPolyTime
      (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) =>
        (findPartKey q.1.1.bVal q.1.1.bG q.1.1.bI 0 false q.1.2 q.2.2, (4, q.2.2)))
      (encProd (encProd encFindPartMeta encNat) (encProd (encList encNat) encNat)) encRec := by
    let Q := (FindPartMeta × ℕ) × (List ℕ × ℕ)
    let encQ := encProd (encProd encFindPartMeta encNat) (encProd (encList encNat) encNat)
    have hk : ComputableInPolyTime (fun q : Q =>
        findPartKey q.1.1.bVal q.1.1.bG q.1.1.bI 0 false q.1.2 q.2.2) encQ encBits :=
      computableInPolyTime_findPartKey.comp (by
        polytime : ComputableInPolyTime (fun q : Q =>
          FindPartKeyIn.mk q.1.1.bVal q.1.1.bG q.1.1.bI 0 false q.1.2 q.2.2)
          encQ encFindPartKeyIn)
    have _ := hk
    polytime
  obtain ⟨_, hgsLen⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N)
    ((unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun p : FindPartIn => p.gs.length) encFindPartIn encUnary)).of_enc_eq
      (g := fun p : FindPartIn => p.gs.length) fun _ => rfl) hEncW2
  have hsubs_len : (fun p : FindPartIn => (List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
      (List.range (sublistsOfLen p.k (List.range p.n)).length)).length) ≼ N :=
    ⟨1, fun p => (findPartSubsIdx_length_le_boxN p.n p.k p.gs).trans (by dsimp only [N]; omega)⟩
  have hpair_sz : (fun p : FindPartIn =>
      (encProd encFindPartMeta encNat (findPartMeta p.n p.k p.gs, p.gs.length)).length) ≼ W2 :=
    ⟨244, fun p => by
      have h1 := encFindPartMeta_length_le p
      have h2 : (encNat p.gs.length).length ≤ W2 p := by
        obtain ⟨_, _, hgl⟩ := findPartNk_le p
        have := length_encNat_le_self p.gs.length
        dsimp only [W2, findPartW2]
        nlinarith
      dsimp only [W2] at h2 ⊢
      enc_len⟩
  obtain ⟨_, hsubSent⟩ := computableInO_streamMapWith_box (computableInO_prod_box hmeta hgsLen)
    hsubsIdx hsubSent_pt hpair_sz hsubs_len ⟨20, fun p _ h => findPartSubsIdx_enc_le p h⟩
  refine ⟨_, (computableInO_prod_box hgateSent hsubSent).of_enc_eq fun p =>
    congrArg (encProd (encList encFindPartRecord) (encList encFindPartRecord)) ?_⟩
  ext1
  · simp [findPartGateSent, findPartMeta, toFindPartSubGate, List.flatMap_map]
  · rfl

private theorem computableInO_findPartAllRecs_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d,
      ComputableInOWithOutput (fun p : FindPartIn =>
        let subs := sublistsOfLen p.k (List.range p.n)
        let M := andEthrBase p.n p.gs
        (((4 * M + 3).size + 1 + (p.gs.length + 1).size + (subs.length + 1).size,
          findPartAllRecs p.n p.k p.gs),
          List.zipWith Prod.mk subs (List.range subs.length)))
        encFindPartIn (encProd (encProd encNat (encList encFindPartRecord))
          (encList encFindPartSubIdx))
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  obtain ⟨_, hmeta⟩ := computableInO_findPartMeta_box
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  obtain ⟨_, hrecsB⟩ := computableInO_findPartRecsBA_box false
  obtain ⟨_, hrecsA⟩ := computableInO_findPartRecsBA_box true
  obtain ⟨_, hsents⟩ := computableInO_findPartSentinels_box
  have hallRecs := (computableInO_append_box (computableInO_append_box
    (computableInO_append_box hrecsB hrecsA) (ComputableInOWithOutput.fst' hsents))
    (ComputableInOWithOutput.snd' hsents)).of_enc_eq
    (g := fun p : FindPartIn => findPartAllRecs p.n p.k p.gs) fun _ => rfl
  have hbTot_pt : ComputableInPolyTime
      (fun m : FindPartMeta => m.bVal + 1 + m.bG + m.bI) encFindPartMeta encNat :=
    unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun m : FindPartMeta => m.bVal + 1 + m.bG + m.bI) encFindPartMeta encUnary)
  obtain ⟨_, hbTot⟩ := computableInO_comp_polyTime_box hmeta hbTot_pt
    ⟨120, fun p => encFindPartMeta_length_le p⟩
  exact ⟨_, (computableInO_prod_box (computableInO_prod_box hbTot hallRecs)
    (ComputableInOWithOutput.fst' hpairSG)).of_enc_eq fun _ => rfl⟩

private theorem computableInO_pickIndexed_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} {d₁ d₂ : ℕ}
    {idx : ι → ℕ} {xs : ι → List (α × ℕ)} (dflt : α)
    (hidx : ComputableInOWithOutput idx encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁))
    (hxs : ComputableInOWithOutput xs encIn (encList (encProd encA encNat))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂))
    (hidx_sz : (fun x => (encNat (idx x)).length) ≼ W)
    (hxs_len : (fun x => (xs x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ p ∈ xs x, (encProd encA encNat p).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (xs x).foldl (fun acc p => if p.2 = idx x then p.1 else acc) dflt)
      encIn encA
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × α) × (α × ℕ) => (q.1.1, if q.2.2 = q.1.1 then q.2.1 else q.1.2))
      (encProd (encProd encNat encA) (encProd encA encNat)) (encProd encNat encA) := by
    let encQ := encProd (encProd encNat encA) (encProd encA encNat)
    have hb : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.1) encQ encNat := by polytime
    have hacc : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.2) encQ encA := by polytime
    have hI : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.1) encQ encA := by polytime
    have hi : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.2) encQ encNat := by polytime
    exact hb.prod ((ComputableInPolyTime.ite (hi.beq hb) hI hacc).of_enc_eq fun q =>
      congrArg encA (by simp [beq_iff_eq]))
  have hinv : ∀ (b : ℕ) (l : List (α × ℕ)) (acc : α),
      l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (b, acc) =
      (b, l.foldl (fun a p => if p.2 = b then p.1 else a) acc) := by
    intro b l
    induction l with
    | nil => intro acc; rfl
    | cons x t ih => intro acc; simp only [List.foldl_cons, ih]
  have hmem : ∀ (b : ℕ) (l : List (α × ℕ)) (acc : α),
      let r := l.foldl (fun a p => if p.2 = b then p.1 else a) acc
      r = acc ∨ ∃ p ∈ l, r = p.1 := by
    intro b l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons x t ih =>
      intro acc
      dsimp only
      rw [List.foldl_cons]
      rcases ih (if x.2 = b then x.1 else acc) with h | ⟨p, hp, hr⟩
      · by_cases hx : x.2 = b
        · simp only [hx, ↓reduceIte] at h ⊢
          exact Or.inr ⟨x, List.mem_cons_self .., h⟩
        · simp only [hx, ↓reduceIte] at h ⊢
          exact Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hr⟩
  obtain ⟨cI, hcI⟩ := hidx_sz
  obtain ⟨cM, hcM⟩ := hxs_mem
  let C := 2 * cI + cM + (encA dflt).length + 4
  have hbound : ∀ x (l : List (α × ℕ)), (∀ p ∈ l, p ∈ xs x) →
      (encProd encNat encA
        (l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (idx x, dflt))).length ≤
        C * (W x + 1) := fun x l hl => by
    rw [hinv]
    have hi := hcI x
    rcases hmem (idx x) l dflt with h0 | ⟨p, hp, hr⟩
    · rw [h0]
      rw [length_encProd]
      dsimp only [C]
      nlinarith
    · rw [hr]
      have hm := hcM x p (hl p hp)
      rw [length_encProd] at hm ⊢
      dsimp only [C]
      nlinarith
  obtain ⟨_, hpick⟩ := computableInO_listFoldl_box
    (computableInO_prod_box hidx (computableInO_const_box (encIn := encIn) (encA := encA)
      (N := N) (W := W) 0 dflt))
    hxs hstep
    ⟨C, fun x => by
      have := hbound x [] (fun _ h => nomatch h)
      simpa only [List.foldl_nil] using this⟩
    hxs_len ⟨cM, hcM⟩
    ⟨C, fun x j _ => hbound x ((xs x).take j) fun _ h => List.mem_of_mem_take h⟩
  obtain ⟨d, hfin⟩ := computableInO_comp_polyTime_box hpick (ComputableInPolyTime.snd encNat encA)
    ⟨C, fun x => hbound x (xs x) fun _ h => h⟩
  exact ⟨d, hfin.of_enc_eq fun x => congrArg encA (by rw [hinv])⟩

/-- **Theorem 4.5 complexity**: native `MultiTapeTM` `linearPolyBox` certificate for
`findGoodPartition` in time and space `O(findPartBoxN p.n p.k p.gs · poly(encLen))`. -/
theorem computableInO_findGoodPartition_box :
    ∃ d, ComputableInOWithOutput
      (fun p : FindPartIn => findGoodPartition p.n p.k p.gs)
      encFindPartIn (encList encNat)
      (fun p => linearPolyBox (encFindPartIn p).length
        (findPartBoxN p.n p.k p.gs) ((encFindPartIn p).length + 1) d)
      (fun p => linearPolyBox (encFindPartIn p).length
        (findPartBoxN p.n p.k p.gs) ((encFindPartIn p).length + 1) d) := by
  let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
  let W : FindPartIn → ℕ := fun p => (encFindPartIn p).length + 1
  let W2 := findPartW2
  obtain ⟨_, hpre⟩ := computableInO_findPartAllRecs_box
  have hbTot := ComputableInOWithOutput.fst' (ComputableInOWithOutput.fst' hpre)
  have hallRecs := ComputableInOWithOutput.snd' (ComputableInOWithOutput.fst' hpre)
  have hsubsIdx := ComputableInOWithOutput.snd' hpre
  have hbTot_le : (fun p : FindPartIn => (4 * andEthrBase p.n p.gs + 3).size + 1 +
      (p.gs.length + 1).size + ((sublistsOfLen p.k (List.range p.n)).length + 1).size) ≼ W2 :=
    ⟨16, fun p => findPartKey_bitwidth_le p⟩
  have hrecs_len : (fun p : FindPartIn => (findPartAllRecs p.n p.k p.gs).length) ≼ N :=
    ⟨7, fun p => (findPartAllRecs_length_le p.n p.k p.gs).trans (by dsimp only [N]; omega)⟩
  have hrecs_mem : ∀ p : FindPartIn, ∀ r ∈ findPartAllRecs p.n p.k p.gs,
      (encFindPartRecord r).length ≤ 50 * (W2 p + 1) := fun p ⟨key', tag', idx'⟩ hr => by
    obtain ⟨hkl, ht, hi⟩ := findPartAllRecs_mem_spec p.n p.k p.gs hr
    have hbt := findPartKey_bitwidth_le p
    have hsz_i : (encNat idx').length ≤ p.n + 1 := by
      rw [length_encNat_eq_size]
      have := (choose_le_min_pow_two_pow p.n p.k p.k le_rfl).trans (min_le_right _ _)
      rw [length_sublistsOfLen, List.length_range] at hi
      exact Nat.size_le.mpr (lt_of_le_of_lt (hi.trans this)
        (by rw [pow_succ]; have := Nat.one_le_two_pow (n := p.n); omega))
    have hsz_t : (encNat tag').length ≤ 3 := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (by omega)
    obtain ⟨hn1, _, _⟩ := findPartNk_le p
    have hE : (encFindPartIn p).length ≤ W2 p := by
      dsimp only [W2, findPartW2]
      nlinarith
    dsimp only [W2] at hE ⊢
    enc_len [encFindPartRecord]
  obtain ⟨_, _, hsort⟩ := computableInO_radixSortLSB_box hbTot hallRecs (BigOLe.refl _)
    hbTot_le hrecs_len ⟨50, hrecs_mem⟩
  obtain ⟨_, hst⟩ := computableInO_listFoldl_box
    (computableInO_const_box (encIn := encFindPartIn) (encA := encFindPartState)
      (N := N) (W := W2) 0 ⟨0, 0, 0, 0, 0, false⟩)
    hsort computableInPolyTime_findPartFoldStep
    (BigOLe.const ((encFindPartState ⟨0, 0, 0, 0, 0, false⟩).length) W2)
    (by simpa only [(perm_radixSortLSB _ _).length_eq] using hrecs_len)
    ⟨50, fun p r hr => hrecs_mem p r ((perm_radixSortLSB _ _).mem_iff.mp hr)⟩
    ⟨2000, fun p j _ => findPartFoldStep_prefix_enc_le p j⟩
  obtain ⟨_, hbestI⟩ := computableInO_comp_polyTime_box hst
    (by polytime : ComputableInPolyTime FindPartState.bestI encFindPartState encNat)
    ⟨2000, fun p => by
      have h := findPartFoldStep_prefix_enc_le p
        (radixSortLSB ((4 * andEthrBase p.n p.gs + 3).size + 1 + (p.gs.length + 1).size +
          ((sublistsOfLen p.k (List.range p.n)).length + 1).size)
          (findPartAllRecs p.n p.k p.gs)).length
      dsimp only at h
      rw [List.take_length] at h
      exact h⟩
  have hsi_len : (fun p : FindPartIn => (List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
      (List.range (sublistsOfLen p.k (List.range p.n)).length)).length) ≼ N :=
    ⟨1, fun p => (findPartSubsIdx_length_le_boxN p.n p.k p.gs).trans (by dsimp only [N]; omega)⟩
  obtain ⟨d2, hfin⟩ := computableInO_pickIndexed_box ([] : List ℕ) hbestI hsubsIdx
    ⟨2000, fun p => by
      have h := findPartFoldStep_prefix_enc_le p
        (radixSortLSB ((4 * andEthrBase p.n p.gs + 3).size + 1 + (p.gs.length + 1).size +
          ((sublistsOfLen p.k (List.range p.n)).length + 1).size)
          (findPartAllRecs p.n p.k p.gs)).length
      dsimp only at h
      rw [List.take_length] at h
      have hle : ∀ s : FindPartState, (encNat s.bestI).length ≤ (encFindPartState s).length :=
        fun s => by enc_len [encFindPartState_apply, encFindPartStateFields]
      exact (hle _).trans h⟩
    hsi_len ⟨20, fun p _ h => findPartSubsIdx_enc_le p h⟩
  have hcollapse : (fun p : FindPartIn => linearPolyBox (encFindPartIn p).length (N p) (W2 p) d2) ≼
      fun p => linearPolyBox (encFindPartIn p).length (findPartBoxN p.n p.k p.gs) (W p) (2 * d2) :=
    BigOLe.linearPolyBox_of_pow_width (k := 2) BigOLe.linearPolyBox_base
      (BigOLe.refl _) ⟨1, fun p => by dsimp only [W, W2, findPartW2]; nlinarith⟩ le_rfl
  exact ⟨2 * d2, hfin.weaken hcollapse hcollapse⟩

private example :
    findGoodPartition 2 1 [⟨[1, 0], 1⟩] = [1] := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
