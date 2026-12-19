/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerPolyAlg
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerSampler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable binary-field polynomial hash, subcube advice, and `BigO` tuple combinators

This module provides the polynomial-time and `linearPolyBox` building blocks underlying
[Chen, Tal, Wang, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026] on native deterministic
multi-tape Turing machines (`Turing.MultiTapeTM`):

1. **Explicit binary-field polynomial hash** (`evalPolyHashBits`, `polyHashLayerList`): evaluates
   the `2r`-wise independent polynomial hash over `Cslib.BinaryField L` using `fieldTable L`,
   selecting nested layers `k = 0, …, K` via `inDyadicSelBits`.
2. **Computable subcube advice and error bound** (`subcubeAdviceCode`, `decodeAdviceList`,
   `listApproxPolyFor`, `dens_listApproxPolyFor_ne_le`): deterministic polynomial-time advice
   extraction from a concise subcube `ρ : List (Option Bool)` and explicit error bound over
   uniform `2rL`-bit seeds `allMasks (2 * r * L)`.
3. **Reusable `linearPolyBox` enumerators** (`allBaseTuples`, `computableInO_allBaseTuples_box`,
   `computableInO_cartProd_box`): deterministic `MultiTapeTM` enumeration of base-`B` tuples and
   mapped Cartesian products of lists.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.evalPolyHashBits`, `.polyHashLayerList`: computable
  binary-field polynomial hash and nested layer lists.
* `Cslib.Circuits.Boolean.ChenTalWang.subcubeAdviceCode`, `.decodeAdviceList`,
  `.partialAssignmentOfList`, `.listApproxPolyFor`: subcube advice and list-approximation
  polynomial for fixed `(seed, advCode)`.
* `Cslib.Circuits.Boolean.ChenTalWang.allBaseTuples`: enumerator for `len`-tuples over
  `{0, …, base - 1}`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.dens_listApproxPolyFor_ne_le`: explicit error bound over
  `allMasks (2 * r * L)`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_polyHashLayerList`,
  `.computableInPolyTime_subcubeAdviceCode`: deterministic polynomial-time certificates.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_allBaseTuples_box`,
  `.computableInO_cartProd_box`: reusable `linearPolyBox` combinators.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Filter Cslib Cslib.BitString Cslib.BitString.PartialAssignment
open Cslib.BinaryField Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Explicit binary-field polynomial hash and nested layers -/

/-- `L`-bit LSB binary representation of `i : ℕ`, zero-padded to length `L`. -/
@[expose] def natToBitsLen (L i : ℕ) : List Bool :=
  (i.bits ++ List.replicate L false).take L

@[simp, scoped grind =]
theorem length_natToBitsLen (L i : ℕ) : (natToBitsLen L i).length = L := by
  simp [natToBitsLen]

private theorem getD_natToBitsLen (L i b : ℕ) (hb : b < L) :
    (natToBitsLen L i).getD b false = i.testBit b := by
  have hbits_getD : ∀ (n k : ℕ), n.bits.getD k false = n.testBit k := by
    intro n
    induction n using Nat.binaryRec with
    | zero => intro k; simp [Nat.zero_bits]
    | bit bit n ih =>
      intro k
      by_cases hbn : Nat.bit bit n = 0
      · rw [hbn]; simp [Nat.zero_bits]
      · rw [Nat.bits_append_bit _ _ (by intro hn; subst hn; cases bit <;> simp_all [Nat.bit])]
        cases k with
        | zero => simp
        | succ k => rw [List.getD_cons_succ, ih, Nat.testBit_bit_succ]
  rw [natToBitsLen, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb]
  by_cases hlt : b < i.bits.length
  · rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD, hbits_getD]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
    have hge : i.size ≤ b := by
      rw [Nat.size_eq_bits_len] at hlt
      exact Nat.le_of_not_lt hlt
    have hlt2 : i < 2 ^ b := (Nat.lt_size_self i).trans_le (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow hlt2]
    cases h : (List.replicate L false)[b - i.bits.length]? with
    | none => rfl
    | some v =>
      have hv : v ∈ List.replicate L false := List.mem_of_getElem? h
      exact (List.eq_of_mem_replicate hv)

/-- Decoding `natToBitsLen L i` in `BinaryField L` recovers
`(BinaryField.equivFin hL).symm ⟨i, hi⟩`. -/
theorem fieldOfBits_natToBitsLen {L i : ℕ} (hL : L ≠ 0) (hi : i < 2 ^ L) :
    fieldOfBits (BinaryField.basis hL) (natToBitsLen L i) =
      (BinaryField.equivFin hL).symm ⟨i, hi⟩ := by
  have hv : (fun u : Fin L => (natToBitsLen L i).getD u.val false) =
      (BitString.equivFin L).symm ⟨i, hi⟩ := by
    funext u
    rw [getD_natToBitsLen L i u.val u.isLt, BitString.equivFin_symm_apply]
  rw [fieldOfBits, hv, BinaryField.equivFin, Equiv.symm_trans_apply, BinaryField.equivBits]
  exact (basisEquivBits_symm_apply (BinaryField.basis hL) _).symm

/-- Extract the `j`-th `L`-bit block of a flat seed word `seed`. -/
@[expose] def coeffWord (L : ℕ) (seed : List Bool) (j : ℕ) : List Bool :=
  (seed.drop (j * L)).take L

/-- Decode a flat seed bit-list `seed` into a `Fin (2 * r) → BinaryField L` coefficient vector. -/
@[expose] noncomputable def seedToCoeffs {L : ℕ} (hL : L ≠ 0) (r : ℕ) (seed : List Bool) :
    Fin (2 * r) → BinaryField L :=
  fun j => fieldOfBits (BinaryField.basis hL) (coeffWord L seed j.val)

/-- Encode a coefficient vector `c : Fin (2 * r) → BinaryField L` as a flat `2 * r * L`-bit word. -/
@[expose] noncomputable def coeffsToSeed {L : ℕ} (hL : L ≠ 0) (r : ℕ)
    (c : Fin (2 * r) → BinaryField L) : List Bool :=
  (List.ofFn fun j : Fin (2 * r) => fieldBits (BinaryField.basis hL) (c j)).flatten

/-- Length of `coeffsToSeed hL r c` is `2 * r * L`. -/
theorem length_coeffsToSeed {L : ℕ} (hL : L ≠ 0) (r : ℕ) (c : Fin (2 * r) → BinaryField L) :
    (coeffsToSeed hL r c).length = 2 * r * L := by
  unfold coeffsToSeed
  rw [List.length_flatten, List.map_ofFn]
  simp [Function.comp_def, length_fieldBits]

/-- `seedToCoeffs` is a left inverse to `coeffsToSeed`. -/
theorem seedToCoeffs_coeffsToSeed {L : ℕ} (hL : L ≠ 0) (r : ℕ)
    (c : Fin (2 * r) → BinaryField L) :
    seedToCoeffs hL r (coeffsToSeed hL r c) = c := by
  funext j
  unfold seedToCoeffs coeffWord coeffsToSeed
  have hblock : ∀ (k : ℕ) (f : Fin k → List Bool), (∀ i, (f i).length = L) →
      ∀ (i : Fin k), (((List.ofFn f).flatten.drop (i.val * L)).take L) = f i := by
    intro k
    induction k with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ k ih =>
      intro f hf i
      rw [List.ofFn_succ, List.flatten_cons]
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
        rw [List.take_append_of_le_length (hf 0).ge, List.take_of_length_le (hf 0).le]
      | succ i =>
        simp only [Fin.val_succ, Nat.succ_mul]
        rw [List.drop_append, Nat.add_comm,
          List.drop_eq_nil_of_le (by rw [hf 0]; exact Nat.le_add_right _ _), hf 0,
          List.nil_append, Nat.add_sub_cancel_left]
        exact ih (fun u => f u.succ) (fun u => hf u.succ) i
  rw [hblock (2 * r) (fun i => fieldBits (BinaryField.basis hL) (c i))
    (fun i => length_fieldBits _ _) j, fieldOfBits_fieldBits]

/-- `coeffsToSeed` is a left inverse to `seedToCoeffs` on bit-lists of length `2 * r * L`. -/
theorem coeffsToSeed_seedToCoeffs {L : ℕ} (hL : L ≠ 0) (r : ℕ) {seed : List Bool}
    (hseed : seed.length = 2 * r * L) :
    coeffsToSeed hL r (seedToCoeffs hL r seed) = seed := by
  unfold coeffsToSeed seedToCoeffs
  have hgen : ∀ (k : ℕ) (s : List Bool), s.length = k * L →
      (List.ofFn fun j : Fin k => (s.drop (j.val * L)).take L).flatten = s := by
    intro k
    induction k with
    | zero => intro s hs; simpa using List.eq_nil_of_length_eq_zero (by simpa using hs)
    | succ k ih =>
      intro s hs
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ, Nat.succ_mul]
      have hdrop : ∀ j : Fin k, (s.drop (j.val * L + L)).take L =
          ((s.drop L).drop (j.val * L)).take L := fun j => by
        rw [List.drop_drop, Nat.add_comm]
      simp_rw [hdrop]
      rw [ih (s.drop L) (by simp [hs, Nat.succ_mul]), List.take_append_drop]
  have hfb : (fun j : Fin (2 * r) =>
      fieldBits (BinaryField.basis hL)
        (fieldOfBits (BinaryField.basis hL) (coeffWord L seed j.val))) =
      fun j : Fin (2 * r) => coeffWord L seed j.val := by
    funext j
    refine fieldBits_fieldOfBits_of_length _ ?_
    simp only [coeffWord, List.length_take, List.length_drop, hseed]
    have hj : j.val + 1 ≤ 2 * r := j.isLt
    have : j.val * L + L ≤ 2 * r * L := by
      calc j.val * L + L = (j.val + 1) * L := by ring
        _ ≤ 2 * r * L := Nat.mul_le_mul_right L hj
    omega
  rw [hfb]
  exact hgen (2 * r) seed hseed

/-- Evaluate the polynomial hash of coordinate `i` in `BinaryField L` using Horner's rule and
multiplication table `tab`. Always returns a word of length `L`. -/
@[expose] def evalPolyHashBits (L r : ℕ) (tab : List (List (List Bool))) (seed : List Bool)
    (i : ℕ) : List Bool :=
  let xBits := natToBitsLen L i
  (List.range (2 * r)).reverse.foldl
    (fun acc j => BitString.listXor L [coeffWord L seed j, fieldMul tab acc xBits])
    (List.replicate L false)

@[simp, scoped grind =]
theorem length_evalPolyHashBits (L r : ℕ) (tab : List (List (List Bool))) (seed : List Bool)
    (i : ℕ) : (evalPolyHashBits L r tab seed i).length = L := by
  have hgen : ∀ (l : List ℕ) (acc : List Bool), acc.length = L →
      (l.foldl (fun a j => BitString.listXor L
        [coeffWord L seed j, fieldMul tab a (natToBitsLen L i)]) acc).length = L := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons j l ih => intro acc _; exact ih _ (by simp [BitString.length_listXor])
  exact hgen _ _ (by simp)

/-- `evalPolyHashBits` agrees with `Cslib.Probability.polynomialHash` in `BinaryField L`. -/
theorem fieldOfBits_evalPolyHashBits {L r i : ℕ} (hL : L ≠ 0) (hi : i < 2 ^ L)
    (seed : List Bool) :
    fieldOfBits (BinaryField.basis hL) (evalPolyHashBits L r (fieldTable L) seed i) =
      polynomialHash (seedToCoeffs hL r seed) ((BinaryField.equivFin hL).symm ⟨i, hi⟩) := by
  set B := BinaryField.basis hL
  set tab := fieldTable L
  set xBits := natToBitsLen L i
  set x := (BinaryField.equivFin hL).symm ⟨i, hi⟩
  have hx : fieldOfBits B xBits = x := fieldOfBits_natToBitsLen hL hi
  have hmul : ∀ a b, fieldOfBits B (fieldMul tab a b) = fieldOfBits B a * fieldOfBits B b :=
    fun a b => fieldOfBits_fieldMul (isMulTable_fieldTable hL) a b
  have hgen : ∀ (k : ℕ) (acc : List Bool),
      fieldOfBits B ((List.range k).reverse.foldl
        (fun a j => BitString.listXor L [coeffWord L seed j, fieldMul tab a xBits]) acc) =
        fieldOfBits B acc * x ^ k +
          ∑ j : Fin k, fieldOfBits B (coeffWord L seed j.val) * x ^ j.val := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, ih, fieldOfBits_listXor]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmul, hx]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      ring
  have hzero : fieldOfBits B (List.replicate L false) = 0 := by
    simp only [fieldOfBits, BinaryField.ofBits]
    refine Finset.sum_eq_zero fun u _ => ?_
    have : (List.replicate L false).getD u.val false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [u.isLt]
    simp
  unfold evalPolyHashBits polynomialHash seedToCoeffs
  simpa [hzero] using hgen (2 * r) (List.replicate L false)

/-- Test whether an `L`-bit hash word lies in dyadic selector `k` (top `k` bits are all `false`). -/
@[expose] def inDyadicSelBits (L k : ℕ) (h : List Bool) : Bool :=
  (h.drop (L - k)).all (!·)

/-- Explicit dyadic selector in `BinaryField L`: elements with `equivFin` value `< 2 ^ (L - k)`. -/
@[expose] noncomputable def dyadicSelBin {L : ℕ} (hL : L ≠ 0) (k : ℕ) : Finset (BinaryField L) :=
  Finset.univ.filter fun y => (BinaryField.equivFin hL y).val < 2 ^ (L - k)

/-- Cardinality of `dyadicSelBin hL k` is `2 ^ (L - k)`. -/
theorem card_dyadicSelBin {L : ℕ} (hL : L ≠ 0) (k : ℕ) :
    #(dyadicSelBin hL k) = 2 ^ (L - k) := by
  have h : (dyadicSelBin hL k).map (BinaryField.equivFin hL).toEmbedding =
      Finset.univ.filter (fun i : Fin (2 ^ L) => i.val < 2 ^ (L - k)) := by
    ext i
    simp only [dyadicSelBin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, hy, hyeq⟩ => hyeq ▸ hy,
      fun hi => ⟨(BinaryField.equivFin hL).symm i, by simpa using hi, by simp⟩⟩
  rw [← Finset.card_map (BinaryField.equivFin hL).toEmbedding, h, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le L k))

/-- `inDyadicSelBits` agrees with `dyadicSelBin` on `L`-bit words. -/
theorem inDyadicSelBits_iff {L k : ℕ} (hL : L ≠ 0) {h : List Bool} (hh : h.length = L) :
    inDyadicSelBits L k h = true ↔
      fieldOfBits (BinaryField.basis hL) h ∈ dyadicSelBin hL k := by
  set y := fieldOfBits (BinaryField.basis hL) h
  have hy_bits : ∀ u : Fin L, (BinaryField.equivBits hL y) u = h.getD u.val false := by
    intro u
    simp [y, BinaryField.equivBits_apply, repr_fieldOfBits]
  have hval : (BinaryField.equivFin hL y).val < 2 ^ (L - k) ↔
      ∀ u : Fin L, L - k ≤ u.val → (BinaryField.equivBits hL y) u = false := by
    set v := (BinaryField.equivFin hL y).val
    have hv_bit : ∀ u : Fin L, v.testBit u.val = (BinaryField.equivBits hL y) u := fun u => by
      have h1 := BitString.equivFin_symm_apply (n := L) (BinaryField.equivFin hL y) u
      have h2 : (BitString.equivFin L).symm (BinaryField.equivFin hL y) u =
          (BinaryField.equivBits hL y) u := by
        rw [BinaryField.equivFin, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      exact h1.symm.trans h2
    constructor
    · intro hlt u hu
      rw [← hv_bit u]
      exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) hu))
    · intro hall
      by_contra hge
      push Not at hge
      have hpos : 0 < v := lt_of_lt_of_le (Nat.two_pow_pos _) hge
      have hlog_ge : L - k ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by decide) hge
      have hlog_lt : Nat.log 2 v < L :=
        Nat.log_lt_of_lt_pow hpos.ne' (BinaryField.equivFin hL y).isLt
      have hdiv1 : v / 2 ^ Nat.log 2 v = 1 := by
        have hlo : 1 ≤ v / 2 ^ Nat.log 2 v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
          (by simpa using Nat.pow_log_le_self 2 hpos.ne')
        have hhi : v / 2 ^ Nat.log 2 v < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
          (by simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self one_lt_two v)
        omega
      have htb : v.testBit (Nat.log 2 v) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]; rfl
      have hfalse := hall ⟨Nat.log 2 v, hlog_lt⟩ hlog_ge
      rw [← hv_bit ⟨Nat.log 2 v, hlog_lt⟩, htb] at hfalse
      cases hfalse
  rw [dyadicSelBin, Finset.mem_filter, and_iff_right (Finset.mem_univ _), hval, inDyadicSelBits,
    List.all_eq_true]
  constructor
  · intro hall u hu
    rw [hy_bits u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    have hmem : h[u.val]'(by omega) ∈ h.drop (L - k) := by
      have : u.val - (L - k) < (h.drop (L - k)).length := by simp [hh]; omega
      have hget := List.getElem_mem this
      simpa [List.getElem_drop, Nat.add_sub_cancel' hu] using hget
    simpa using hall _ hmem
  · intro hall b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hidx : L - k + j < L := by simp [hh] at hj; omega
    have hget := hall ⟨L - k + j, hidx⟩ (Nat.le_add_right _ _)
    rw [hy_bits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hget
    simpa [List.getElem_drop] using hget

/-- Explicit embedding of `Fin m` into `BinaryField L` along `BinaryField.equivFin hL`. -/
@[expose] noncomputable def embedFin {L m : ℕ} (hL : L ≠ 0) (hm : m ≤ 2 ^ L) :
    Fin m ↪ BinaryField L :=
  (Fin.castLEEmb hm).trans (BinaryField.equivFin hL).symm.toEmbedding

/-- Nested layers `[Layer_0, …, Layer_K]` sampled by the explicit binary-field polynomial hash. -/
@[expose] def polyHashLayerList (L r K m : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) : List (List ℕ) :=
  let hashes := (List.range m).map fun i => evalPolyHashBits L r tab seed i
  (List.range (K + 1)).map fun k =>
    (List.range m).filter fun i => inDyadicSelBits L k (hashes.getD i [])

@[simp, scoped grind =]
theorem length_polyHashLayerList (L r K m : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) : (polyHashLayerList L r K m tab seed).length = K + 1 := by
  simp [polyHashLayerList]

/-- Every layer in `polyHashLayerList` is duplicate-free, bounded in length by `m`, and has
entries `< m`. -/
theorem polyHashLayerList_props (L r K m : ℕ) (tab : List (List (List Bool))) (seed : List Bool) :
    (∀ lay ∈ polyHashLayerList L r K m tab seed, lay.Nodup) ∧
    (∀ lay ∈ polyHashLayerList L r K m tab seed, lay.length ≤ m) ∧
    (∀ lay ∈ polyHashLayerList L r K m tab seed, ∀ i ∈ lay, i < m) := by
  refine ⟨fun lay hl => ?_, fun lay hl => ?_, fun lay hl i hi => ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    exact List.nodup_range.filter _
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    exact (List.length_filter_le _ _).trans (by simp)
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mp (List.mem_filter.mp hi).1

/-- Layer `0` of `polyHashLayerList` is all of `List.range m`. -/
theorem polyHashLayerList_zero (L r K m : ℕ) (tab : List (List (List Bool))) (seed : List Bool) :
    (polyHashLayerList L r K m tab seed).getD 0 [] = List.range m := by
  rw [polyHashLayerList, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_range]
  simp only [Option.getD_some, Nat.sub_zero, inDyadicSelBits]
  refine List.filter_eq_self.mpr fun i hi => ?_
  have hi' : i < m := List.mem_range.mp hi
  have hget : ((List.range m).map fun j => evalPolyHashBits L r tab seed j).getD i [] =
      evalPolyHashBits L r tab seed i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi'),
      List.getElem_map, List.getElem_range]; rfl
  rw [hget, List.drop_eq_nil_of_le (by simp)]
  rfl

/-- Each layer `k ≤ K` of `polyHashLayerList` matches `sampledLayer` over `BinaryField L`. -/
theorem toFinset_polyHashLayerList {L r K m k : ℕ} (hL : L ≠ 0) (hm : m ≤ 2 ^ L) (hk : k ≤ K)
    (seed : List Bool) :
    (Finset.univ.filter fun i : Fin m =>
      i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD k []) =
      sampledLayer (embedFin hL hm) (dyadicSelBin hL) polynomialHash
        (seedToCoeffs hL r seed) k := by
  ext i
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), mem_sampledLayer]
  have hk' : k < (polyHashLayerList L r K m (fieldTable L) seed).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  simp only [Option.getD_some, polyHashLayerList, List.getElem_map, List.getElem_range,
    List.mem_filter, and_iff_right (List.mem_range.mpr i.isLt)]
  have hget : ((List.range m).map fun j => evalPolyHashBits L r (fieldTable L) seed j).getD i.val []
      = evalPolyHashBits L r (fieldTable L) seed i.val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      List.getElem_map, List.getElem_range]; rfl
  rw [hget, inDyadicSelBits_iff hL (length_evalPolyHashBits _ _ _ _ _),
    fieldOfBits_evalPolyHashBits hL (lt_of_lt_of_le i.isLt hm)]
  rfl

/-! ### 2. Computable subcube advice and explicit error bound -/

/-- Integer subcube advice list `[a_0, …, a_K]` for a concise subcube description
`ρ : List (Option Bool)` (`none` = free, `some b` = fixed to `b`). -/
@[expose] def subcubeAdviceInt (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) : List ℤ :=
  let layers := polyHashLayerList L r K ρ.length tab seed
  let fw (k : ℕ) : ℕ :=
    ((layers.getD k []).filter fun i => ρ.getD i none == some true).length
  (List.range (K + 1)).map fun k =>
    if k < K then (fw k : ℤ) - 2 * (fw (k + 1) : ℤ) else (fw K : ℤ)

/-- Shifted non-negative subcube advice code `a_k + 2m ∈ [0, 4m]` for `k ≤ K`. -/
@[expose] def subcubeAdviceCode (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) : List ℕ :=
  (subcubeAdviceInt L r K tab ρ seed).map fun z => (z + 2 * (ρ.length : ℤ)).toNat

/-- Decode a shifted advice code list back to integer advice `[a_0, …, a_K]`. -/
@[expose] def decodeAdviceList (m : ℕ) (code : List ℕ) : List ℤ :=
  code.map fun u : ℕ => (u : ℤ) - 2 * (m : ℤ)

/-- View a list `ρ : List (Option Bool)` of length `m` as a `PartialAssignment (Fin m)`. -/
@[expose] def partialAssignmentOfList {m : ℕ} (ρ : List (Option Bool)) :
    PartialAssignment (Fin m) :=
  fun i => ρ.getD i.val none

@[simp, scoped grind =]
theorem length_subcubeAdviceCode (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) :
    (subcubeAdviceCode L r K tab ρ seed).length = K + 1 := by
  simp [subcubeAdviceCode, subcubeAdviceInt]

/-- Every entry of `subcubeAdviceCode` lies in `[0, 4m]`. -/
theorem mem_subcubeAdviceCode_lt (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) {u : ℕ}
    (hu : u ∈ subcubeAdviceCode L r K tab ρ seed) : u < 4 * ρ.length + 1 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
  have hfw (t : ℕ) :
      (((polyHashLayerList L r K ρ.length tab seed).getD t []).filter
        fun i => ρ.getD i none == some true).length ≤ ρ.length := by
    refine (List.length_filter_le _ _).trans ?_
    rcases List.getD_mem_or (polyHashLayerList L r K ρ.length tab seed) t [] with hm | h0
    · exact (polyHashLayerList_props L r K ρ.length tab seed).2.1 _ hm
    · rw [h0]; exact Nat.zero_le _
  have h1 := hfw k; have h2 := hfw (k + 1); have h3 := hfw K
  dsimp only
  split_ifs <;> omega

/-- Decoding `subcubeAdviceCode` recovers the fixed-weight advice difference at every layer
`k ≤ K`. -/
theorem getD_decodeAdviceList_subcubeAdviceCode {L r K m k : ℕ} (hL : L ≠ 0) (hm : m ≤ 2 ^ L)
    (hk : k ≤ K) (ρ : List (Option Bool)) (hρ : ρ.length = m) (seed : List Bool) :
    let lay := sampledLayer (embedFin hL hm) (dyadicSelBin hL) polynomialHash
      (seedToCoeffs hL r seed)
    let fw (t : ℕ) : ℕ := #{i ∈ lay t | partialAssignmentOfList (m := m) ρ i = some true}
    (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed)).getD k 0 =
      if k < K then (fw k : ℤ) - 2 * (fw (k + 1) : ℤ) else (fw K : ℤ) := by
  subst hρ
  intro lay fw
  have hfw_eq : ∀ t ≤ K,
      (((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD t []).filter
        fun i => ρ.getD i none == some true).length = fw t := by
    intro t ht
    dsimp only [fw, lay]
    rw [← toFinset_polyHashLayerList hL hm ht seed]
    have hmem_L : (polyHashLayerList L r K ρ.length (fieldTable L) seed).getD t [] ∈
        polyHashLayerList L r K ρ.length (fieldTable L) seed := by
      have ht' : t < (polyHashLayerList L r K ρ.length (fieldTable L) seed).length := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
      exact List.getElem_mem ht'
    have hnd := (polyHashLayerList_props L r K ρ.length (fieldTable L) seed).1 _ hmem_L
    have hlt := (polyHashLayerList_props L r K ρ.length (fieldTable L) seed).2.2 _ hmem_L
    set cur := (polyHashLayerList L r K ρ.length (fieldTable L) seed).getD t []
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    symm
    refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq]
      exact ⟨hi.1.2, hi.2⟩
    · intro a ha
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at ha
      refine ⟨⟨a, hlt a ha.1⟩, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, ha.1⟩, ha.2⟩
  have hlen : k < (decodeAdviceList ρ.length
      (subcubeAdviceCode L r K (fieldTable L) ρ seed)).length := by
    simp [decodeAdviceList]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hk_lt : k < (List.range (K + 1)).length := by simp; omega
  have h1 : (decodeAdviceList ρ.length (subcubeAdviceCode L r K (fieldTable L) ρ seed))[k]'hlen =
      (((subcubeAdviceInt L r K (fieldTable L) ρ seed)[k]'(by simp [subcubeAdviceInt]; omega) +
        2 * (ρ.length : ℤ)).toNat : ℤ) - 2 * (ρ.length : ℤ) := by
    simp only [decodeAdviceList, subcubeAdviceCode, List.getElem_map]
  rw [h1]
  have h2 : (subcubeAdviceInt L r K (fieldTable L) ρ seed)[k]'(by simp [subcubeAdviceInt]; omega) =
      if k < K then
        ((((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD k []).filter
          fun i => ρ.getD i none == some true).length : ℤ) -
        2 * ((((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD (k + 1) []).filter
          fun i => ρ.getD i none == some true).length : ℤ)
      else
        ((((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD K []).filter
          fun i => ρ.getD i none == some true).length : ℤ) := by
    simp only [subcubeAdviceInt, List.getElem_map, List.getElem_range]
  rw [h2]
  have hbd : ∀ t ≤ K, (((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD t []).filter
      fun i => ρ.getD i none == some true).length ≤ ρ.length := fun t ht =>
    (hfw_eq t ht).le.trans ((Finset.card_le_univ _).trans (by simp))
  split_ifs with hlt
  · have h1 := hfw_eq k hk; have h2 := hfw_eq (k + 1) (by omega)
    have hb1 := hbd k hk; have hb2 := hbd (k + 1) (by omega)
    have hge : 0 ≤ (((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD k []).filter
          fun i => ρ.getD i none == some true).length -
        2 * ((((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD (k + 1) []).filter
          fun i => ρ.getD i none == some true).length : ℤ) + 2 * (ρ.length : ℤ) := by omega
    rw [Int.toNat_of_nonneg hge]
    simp only [h1, h2]
    ring
  · have hK := hfw_eq K le_rfl
    have hge : 0 ≤ ((((polyHashLayerList L r K ρ.length (fieldTable L) seed).getD K []).filter
        fun i => ρ.getD i none == some true).length : ℤ) + 2 * (ρ.length : ℤ) := by positivity
    rw [Int.toNat_of_nonneg hge]
    simp only [hK]
    ring

/-- The explicit list-approximation tagged polynomial for fixed `(L, r, K, m, w, seed, advCode)`. -/
@[expose] def listApproxPolyFor (L r K m w : ℕ) (seed : List Bool) (advCode : List ℕ) :
    List (ℕ × List ℕ) :=
  layerPolyTagged m w (polyHashLayerList L r K m (fieldTable L) seed) (decodeAdviceList m advCode)

/-- `allMasks b` is duplicate-free. -/
theorem nodup_allMasks (b : ℕ) : (allMasks b).Nodup := by
  rw [allMasks_eq]
  exact List.nodup_range.map_on fun a ha c hc hab => by
    have ha' : a < 2 ^ b := List.mem_range.mp ha
    have hc' : c < 2 ^ b := List.mem_range.mp hc
    exact Nat.eq_of_testBit_eq fun j => by
      by_cases hj : j < b
      · have := congrArg (fun l => l.getD j false) hab
        simpa [lowBits, List.getD_eq_getElem?_getD, hj] using this
      · rw [Nat.testBit_lt_two_pow (ha'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (hc'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem weightOn_split_free {m : ℕ} {ρ : PartialAssignment (Fin m)} {x : BitString m}
    (hx : ρ.Agrees x) (S : Finset (Fin m)) :
    weightOn S x = weightOn (S ∩ ρ.free) x + #{i ∈ S | ρ i = some true} := by
  unfold weightOn
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, mem_free]
    constructor
    · rintro ⟨hi, hxi⟩
      cases hri : ρ i with
      | none => exact Or.inl ⟨⟨hi, rfl⟩, hxi⟩
      | some b => exact Or.inr ⟨hi, by rw [hx i b hri] at hxi; rw [hxi]⟩
    · rintro (⟨⟨hi, _⟩, hxi⟩ | ⟨hi, hri⟩)
      · exact ⟨hi, hxi⟩
      · exact ⟨hi, hx i true hri⟩
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_inter, mem_free] at h1 h2
    rw [h1.1.2] at h2; cases h2.2

/-- **Explicit error bound for `listApproxPolyFor`**: over uniform seeds `seed ∈ allMasks (2rL)`,
the fraction of seeds on which some coordinate `s ≤ m` of `listApproxPolyFor` with advice
`subcubeAdviceCode` disagrees with `decide (weight x = s)` is at most
`(K + 1) · r · (r² max(|free ρ|, 1) / (w/3)²)^r`. -/
theorem dens_listApproxPolyFor_ne_le {L r K m : ℕ} (hL : L ≠ 0) (hKL : K ≤ L) (hr : 1 ≤ r)
    (hm : m ≤ 2 ^ L) (ρ : List (Option Bool)) (hρ : ρ.length = m) (x : BitString m)
    (hx : (partialAssignmentOfList (m := m) ρ).Agrees x) (w : ℕ) (hw : 0 < w)
    (hμ : (#(partialAssignmentOfList (m := m) ρ).free : ℝ) / 2 ^ K ≤ 2 * w / 3) :
    (((allMasks (2 * r * L)).countP fun seed =>
        decide (∃ s ≤ m, (layerPolyCoord (listApproxPolyFor L r K m w seed
          (subcubeAdviceCode L r K (fieldTable L) ρ seed)) s).eval x ≠
            decide (weight x = s))) : ℝ) / (2 ^ (2 * r * L) : ℝ) ≤
      (K + 1) * (r * (r ^ 2 * max (#(partialAssignmentOfList (m := m) ρ).free : ℝ) 1 /
        ((w : ℝ) / 3) ^ 2) ^ r) := by
  classical
  set ρP := partialAssignmentOfList ρ
  set H := (polynomialHash : (Fin (2 * r) → BinaryField L) → BinaryField L → BinaryField L)
  set ι := embedFin hL hm
  set sel := dyadicSelBin hL
  have hsel : ∀ k ≤ K, (#(sel k) : ℝ) / Fintype.card (BinaryField L) = 1 / 2 ^ k := by
    intro k hk
    rw [card_dyadicSelBin hL k, BinaryField.card hL]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.sub_add_cancel (hk.trans hKL)]
  have hfail := dens_layerCondition_fail_le hr (isKWiseIndependentHash_polynomialHash (2 * r))
    ι sel hsel ρP x w hw hμ
  set badSeeds : Finset (Fin (2 * r) → BinaryField L) := Finset.univ.filter fun c =>
    ¬ (weightOn (sampledLayer ι sel H c K ∩ ρP.free) x ≤ w ∧
      ∀ k < K, |(weightOn (sampledLayer ι sel H c k ∩ ρP.free) x : ℤ) -
        2 * weightOn (sampledLayer ι sel H c (k + 1) ∩ ρP.free) x| ≤ w)
  have hcard_Omega : Fintype.card (Fin (2 * r) → BinaryField L) = 2 ^ (2 * r * L) := by
    rw [Fintype.card_fun, Fintype.card_fin, BinaryField.card hL, ← pow_mul, Nat.mul_comm]
  have hcount_le : ((allMasks (2 * r * L)).countP fun seed =>
      decide (∃ s ≤ m, (layerPolyCoord (listApproxPolyFor L r K m w seed
        (subcubeAdviceCode L r K (fieldTable L) ρ seed)) s).eval x ≠
          decide (weight x = s))) ≤ badSeeds.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_allMasks _).filter _)]
    refine Finset.card_le_card_of_injOn (seedToCoeffs hL r) (fun seed hseed => ?_)
      (fun s₁ hs₁ s₂ hs₂ heq => ?_)
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hseed
      obtain ⟨_, s, hs, hne⟩ := hseed
      simp only [badSeeds, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨hK_free, hB_free⟩
      apply hne
      have hprops := polyHashLayerList_props L r K m (fieldTable L) seed
      have hK_lay : |(weightOn (Finset.univ.filter fun i : Fin m =>
          i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD K []) x : ℤ) -
          (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed)).getD K 0| ≤ w := by
        rw [toFinset_polyHashLayerList hL hm le_rfl seed,
          getD_decodeAdviceList_subcubeAdviceCode hL hm le_rfl ρ hρ seed,
          weightOn_split_free hx]
        dsimp only [ι, sel, H, ρP] at hK_free ⊢
        simp only [lt_irrefl, ↓reduceIte, abs_le]
        constructor <;> push_cast <;> omega
      have hB_lay : ∀ k, k + 1 < (polyHashLayerList L r K m (fieldTable L) seed).length →
          |(weightOn (Finset.univ.filter fun i : Fin m =>
            i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD k []) x : ℤ) -
            2 * weightOn (Finset.univ.filter fun i : Fin m =>
              i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD (k + 1) []) x -
            (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed)).getD k 0| ≤ w := by
        intro k hk
        simp only [length_polyHashLayerList] at hk
        rw [toFinset_polyHashLayerList hL hm (by omega) seed,
          toFinset_polyHashLayerList hL hm (by omega) seed,
          getD_decodeAdviceList_subcubeAdviceCode hL hm (by omega) ρ hρ seed,
          weightOn_split_free hx (sampledLayer ι sel H (seedToCoeffs hL r seed) k),
          weightOn_split_free hx (sampledLayer ι sel H (seedToCoeffs hL r seed) (k + 1))]
        dsimp only
        rw [ite_eq_left (show k < K by omega)]
        convert hB_free k (by omega) using 2
        push_cast
        ring
      have heval := eval_layerPolyCoord w (polyHashLayerList L r K m (fieldTable L) seed)
        (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed))
        (by simp) (by simp [decodeAdviceList]) hprops.1 hprops.2.2 x
        (by simpa [length_polyHashLayerList] using hK_lay) hB_lay s hs
      have hlay0 : (Finset.univ.filter fun i : Fin m =>
          i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD 0 []) = Finset.univ := by
        rw [polyHashLayerList_zero]; ext i; simp
      rwa [hlay0] at heval
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hs₁ hs₂
      have hm1 := hs₁.1; have hm2 := hs₂.1
      rw [allMasks_eq, List.mem_map] at hm1 hm2
      rcases hm1 with ⟨u₁, _, rfl⟩; rcases hm2 with ⟨u₂, _, rfl⟩
      calc lowBits (2 * r * L) u₁
          = coeffsToSeed hL r (seedToCoeffs hL r (lowBits (2 * r * L) u₁)) :=
            (coeffsToSeed_seedToCoeffs hL r (length_lowBits _ _)).symm
        _ = coeffsToSeed hL r (seedToCoeffs hL r (lowBits (2 * r * L) u₂)) := congrArg _ heq
        _ = lowBits (2 * r * L) u₂ := coeffsToSeed_seedToCoeffs hL r (length_lowBits _ _)
  have hd_eq : (badSeeds.dens : ℝ) = (badSeeds.card : ℝ) / (2 ^ (2 * r * L) : ℝ) := by
    simp [Finset.dens, hcard_Omega]
  calc _ ≤ (badSeeds.card : ℝ) / (2 ^ (2 * r * L) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount_le) (by positivity)
    _ = (badSeeds.dens : ℝ) := hd_eq.symm
    _ ≤ _ := hfail

/-! ### 3. Polynomial-time `MultiTapeTM` certificates for hash, layers, and advice -/

/-- Polynomial-time computability of `natToBitsLen` (unary `L`, binary `i`). -/
@[fun_prop]
theorem computableInPolyTime_natToBitsLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => natToBitsLen p.1 p.2)
      (encProd encUnary encNat) encBits := by
  have _ : ComputableInPolyTime Nat.bits encNat encBits := of_eq fun _ => rfl
  polytime [natToBitsLen]

/-- Polynomial-time computability of `inDyadicSelBits`. -/
@[fun_prop]
theorem computableInPolyTime_inDyadicSelBits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => inDyadicSelBits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBool :=
  bitsAllWithInput
    (bitsDropWithInput (snd' id') (unary_sub.comp (fst' id')))
    (bool_not.comp (snd' id'))

/-- Polynomial-time computability of `evalPolyHashBits`. -/
@[fun_prop]
theorem computableInPolyTime_evalPolyHashBits :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ =>
        evalPolyHashBits p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encTable encBits)) encNat)
      encBits := by
  let encIn := encProd (encProd (encProd encUnary encUnary) (encProd encTable encBits)) encNat
  let encQ := encProd (encProd encIn encBits) encUnary
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ =>
        (List.range (2 * p.1.1.2)).reverse) encIn (encList encUnary) :=
    ComputableInPolyTime.listReverseWithInput (ComputableInPolyTime.range.comp (by polytime))
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ =>
        List.replicate p.1.1.1 false) encIn encBits := by polytime
  have hL : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) × List Bool) × ℕ =>
        q.1.1.1.1.1) encQ encUnary := by polytime
  have hcw : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) × List Bool) × ℕ =>
        coeffWord q.1.1.1.1.1 q.1.1.1.2.2 q.2) encQ encBits :=
    bitsTakeWithInput
      (bitsDropWithInput (by polytime) (unary_mul.comp ((snd' id').prod hL))) hL
  have hi : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) × List Bool) × ℕ =>
        q.1.1.2) encQ encNat := by polytime
  have hnatB : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) × List Bool) × ℕ =>
        natToBitsLen q.1.1.1.1.1 q.1.1.2) encQ encBits :=
    (computableInPolyTime_natToBitsLen.comp (hL.prod hi)).of_enc_eq fun _ => rfl
  have hfm : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) × List Bool) × ℕ =>
        fieldMul q.1.1.1.2.1 q.1.2 (natToBitsLen q.1.1.1.1.1 q.1.1.2)) encQ encBits :=
    computableInPolyTime_fieldMul' (by polytime) (by polytime) hnatB
  have hwords : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) × List Bool) × ℕ =>
        [coeffWord q.1.1.1.1.1 q.1.1.1.2.2 q.2,
         fieldMul q.1.1.1.2.1 q.1.2 (natToBitsLen q.1.1.1.1.1 q.1.1.2)]) encQ (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp (hcw.prod
      ((ComputableInPolyTime.cons encBits).comp (hfm.prod (const []))))
  have hstep : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) × List Bool) × ℕ =>
        BitString.listXor q.1.1.1.1.1
          [coeffWord q.1.1.1.1.1 q.1.1.1.2.2 q.2,
           fieldMul q.1.1.1.2.1 q.1.2 (natToBitsLen q.1.1.1.1.1 q.1.1.2)]) encQ encBits :=
    bitsXorWithInput hL hwords
  let stepFn : (((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × ℕ) →
      List Bool → ℕ → List Bool :=
    fun p acc j => BitString.listXor p.1.1.1
      [coeffWord p.1.1.1 p.1.2.2 j, fieldMul p.1.2.1 acc (natToBitsLen p.1.1.1 p.2)]
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := id) (list := fun p => (List.range (2 * p.1.1.2)).reverse)
    (init := fun p => List.replicate p.1.1.1 false) (step := stepFn)
    id' hlist hinit hstep (B := fun p => p.1.1.1)
    (PolyBounded.of_forall_le 1 1 fun p => by
      have : p.1.1.1 ≤ (encIn p).length := by
        dsimp only [encIn]
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        omega
      simp only [pow_one, one_mul]
      omega)
    fun p i _ => by
      have hlen : ∀ (l : List ℕ) (acc : List Bool), acc.length = p.1.1.1 →
          (l.foldl (stepFn p) acc).length = p.1.1.1 := by
        intro l
        induction l with
        | nil => intro acc ha; exact ha
        | cons _ l ih => intro acc _; exact ih _ (by simp [stepFn, BitString.length_listXor])
      rw [encBits_apply]
      exact (hlen _ _ (by simp)).le
  exact hfold.of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `polyHashLayerList` (unary `L, r, K, m`, table `tab`,
bit-list `seed`). -/
@[fun_prop]
theorem computableInPolyTime_polyHashLayerList :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool) =>
        polyHashLayerList p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encTable encBits))
      (encList (encList encNat)) := by
  let encIn := encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
    (encProd encTable encBits)
  have hrangeM : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool) => List.range p.1.2.2)
      encIn (encList encNat) :=
    ((ComputableInPolyTime.map unary_to_binary).comp
      (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool) => p.1.2.2)
        encIn encUnary))).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
  have hevArg : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool)) × ℕ =>
        (((q.1.1.1.1, q.1.1.1.2), (q.1.2.1, q.1.2.2)), q.2))
      (encProd encIn encNat)
      (encProd (encProd (encProd encUnary encUnary) (encProd encTable encBits)) encNat) := by
    polytime
  have hhashes : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool) =>
        (List.range p.1.2.2).map fun i => evalPolyHashBits p.1.1.1 p.1.1.2 p.2.1 p.2.2 i)
      encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput (encIn := encIn)
      (f := fun p i => evalPolyHashBits p.1.1.1 p.1.1.2 p.2.1 p.2.2 i)
      hrangeM ((computableInPolyTime_evalPolyHashBits.comp hevArg).of_enc_eq fun _ => rfl)
  have hrangeK : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool) =>
        List.range (p.1.2.1 + 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (by polytime)
  have hget : ComputableInPolyTime
      (fun r : (((((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool)) × ℕ) × ℕ) =>
        ((List.range r.1.1.1.2.2).map fun i =>
          evalPolyHashBits r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.2.1 r.1.1.2.2 i).getD r.2 [])
      (encProd (encProd encIn encUnary) encNat) encBits := by
    have hget_raw := optionGetDWithInput (listGetElem?_binary_with (encA := encBits)
        (hhashes.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          (ComputableInPolyTime.fst (encProd encIn encUnary) encNat)))
        (ComputableInPolyTime.snd (encProd encIn encUnary) encNat)) (const [])
    exact hget_raw.of_enc_eq fun r => congrArg encBits (by simp [List.getD_eq_getElem?_getD])
  have hLk : ComputableInPolyTime
      (fun r : (((((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool)) × ℕ) × ℕ) =>
        (r.1.1.1.1.1, r.1.2))
      (encProd (encProd encIn encUnary) encNat) (encProd encUnary encUnary) := by polytime
  have hpred : ComputableInPolyTime
      (fun r : (((((ℕ × ℕ) × (ℕ × ℕ)) × (List (List (List Bool)) × List Bool)) × ℕ) × ℕ) =>
        inDyadicSelBits r.1.1.1.1.1 r.1.2
          (((List.range r.1.1.1.2.2).map fun i =>
            evalPolyHashBits r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.2.1 r.1.1.2.2 i).getD r.2 []))
      (encProd (encProd encIn encUnary) encNat) encBool :=
    (computableInPolyTime_inDyadicSelBits.comp (hLk.prod hget)).of_enc_eq fun _ => rfl
  have hfilt := ComputableInPolyTime.filterWithInput (encIn := encProd encIn encUnary)
    (test := fun q i => inDyadicSelBits q.1.1.1.1 q.2
      (((List.range q.1.1.2.2).map fun j =>
        evalPolyHashBits q.1.1.1.1 q.1.1.1.2 q.1.2.1 q.1.2.2 j).getD i []))
    (hrangeM.comp (ComputableInPolyTime.fst encIn encUnary)) hpred
  exact ComputableInPolyTime.mapWithInput (encIn := encIn) hrangeK hfilt

/-- Polynomial-time computability of `subcubeAdviceCode` (unary `L, r, K`, table `tab`,
concise subcube `ρ : List (Option Bool)`, bit-list `seed`). -/
@[fun_prop]
theorem computableInPolyTime_subcubeAdviceCode :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List (List Bool)) × (List (Option Bool) × List Bool)) =>
        subcubeAdviceCode p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary)
        (encProd encTable (encProd (encList (encSilentOption encBool)) encBits)))
      (encList encNat) := by
  let P := ((ℕ × ℕ) × ℕ) × (List (List (List Bool)) × (List (Option Bool) × List Bool))
  let encIn := encProd (encProd (encProd encUnary encUnary) encUnary)
    (encProd encTable (encProd (encList (encSilentOption encBool)) encBits))
  let encOpt := encSilentOption encBool
  have hm : ComputableInPolyTime (fun p : P => p.2.2.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encOpt).comp (by polytime)
  have hlayArg : ComputableInPolyTime
      (fun p : P => (((p.1.1.1, p.1.1.2), (p.1.2, p.2.2.1.length)), (p.2.1, p.2.2.2))) encIn
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encTable encBits)) := by
    have _ := hm
    polytime
  have hlayers : ComputableInPolyTime
      (fun p : P => polyHashLayerList p.1.1.1 p.1.1.2 p.1.2 p.2.2.1.length p.2.1 p.2.2.2)
      encIn (encList (encList encNat)) :=
    (computableInPolyTime_polyHashLayerList.comp hlayArg).of_enc_eq fun _ => rfl
  have hfw : ComputableInPolyTime
      (fun q : P × ℕ =>
        (((polyHashLayerList q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.2.1.length q.1.2.1 q.1.2.2.2).getD
          q.2 []).filter fun i => q.1.2.2.1.getD i none == some true).length)
      (encProd encIn encUnary) encNat := by
    have hlay := ComputableInPolyTime.listGetDWithInput
      (hlayers.comp (ComputableInPolyTime.fst encIn encUnary))
      (ComputableInPolyTime.snd encIn encUnary) []
    have hgetRho : ComputableInPolyTime (fun r : (P × ℕ) × ℕ => r.1.1.2.2.1.getD r.2 none)
        (encProd (encProd encIn encUnary) encNat) encOpt := by
      simpa only [List.getD_eq_getElem?_getD] using
        optionGetDWithInput (listGetElem?_binary_with (encA := encOpt)
          (by polytime) (ComputableInPolyTime.snd (encProd encIn encUnary) encNat))
          (const (encOut := encOpt) none)
    have hpred : ComputableInPolyTime
        (fun r : (P × ℕ) × ℕ => r.1.1.2.2.1.getD r.2 none == some true)
        (encProd (encProd encIn encUnary) encNat) encBool :=
      ((of_finite (encIn := encOpt) (encOut := encBool) fun o : Option Bool => o == some true).comp
        hgetRho).of_enc_eq fun _ => rfl
    have hfilt := ComputableInPolyTime.filterWithInput (encIn := encProd encIn encUnary)
      (test := fun q i => q.1.2.2.1.getD i none == some true) hlay hpred
    exact unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hfilt)
  have hfw1 := hfw.comp ((ComputableInPolyTime.fst encIn encUnary).prod
    (unary_add.comp ((ComputableInPolyTime.snd encIn encUnary).prod
      (const (encOut := encUnary) 1))))
  have hKproj : ComputableInPolyTime (fun q : P × ℕ => q.1.1.2)
      (encProd encIn encUnary) encUnary := by polytime
  have hfwK := hfw.comp ((ComputableInPolyTime.fst encIn encUnary).prod hKproj)
  have hcond : ComputableInPolyTime (fun q : P × ℕ => decide (q.2 < q.1.1.2))
      (encProd encIn encUnary) encBool :=
    unary_lt.comp ((ComputableInPolyTime.snd encIn encUnary).prod hKproj)
  have hthen := intBin_sub.comp ((intBin_natCast.comp hfw).prod
    (intBin_mul.comp ((const (encOut := encIntBin) (2 : ℤ)).prod (intBin_natCast.comp hfw1))))
  have hbody : ComputableInPolyTime
      (fun q : P × ℕ =>
        let layers := polyHashLayerList q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.2.1.length
          q.1.2.1 q.1.2.2.2
        let fw (k : ℕ) : ℕ :=
          ((layers.getD k []).filter fun i => q.1.2.2.1.getD i none == some true).length
        if q.2 < q.1.1.2 then (fw q.2 : ℤ) - 2 * (fw (q.2 + 1) : ℤ) else (fw q.1.1.2 : ℤ))
      (encProd encIn encUnary) encIntBin :=
    (ComputableInPolyTime.ite hcond hthen (intBin_natCast.comp hfwK)).of_enc_eq fun q =>
      congrArg encIntBin <| by by_cases hlt : q.2 < q.1.1.2 <;> simp [hlt]
  have hrangeK : ComputableInPolyTime (fun p : P => List.range (p.1.2 + 1))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun p : P => p.1.2 + 1) encIn encUnary)
  have hint := ComputableInPolyTime.mapWithInput (encIn := encIn)
    (f := fun (p : P) (k : ℕ) =>
      let layers := polyHashLayerList p.1.1.1 p.1.1.2 p.1.2 p.2.2.1.length p.2.1 p.2.2.2
      let fw (t : ℕ) : ℕ :=
        ((layers.getD t []).filter fun i => p.2.2.1.getD i none == some true).length
      if k < p.1.2 then (fw k : ℤ) - 2 * (fw (k + 1) : ℤ) else (fw p.1.2 : ℤ))
    hrangeK hbody
  have hshift : ComputableInPolyTime
      (fun q : P × ℤ => (q.2 + (2 : ℤ) * (q.1.2.2.1.length : ℤ)).toNat)
      (encProd encIn encIntBin) encNat :=
    intBin_toNat.comp (intBin_add.comp ((ComputableInPolyTime.snd encIn encIntBin).prod
      (intBin_mul.comp ((const (encOut := encIntBin) (2 : ℤ)).prod
        (intBin_natCast_unary.comp (hm.comp (ComputableInPolyTime.fst encIn encIntBin)))))))
  exact ComputableInPolyTime.mapWithInput (encIn := encIn)
    (f := fun (p : P) (z : ℤ) => (z + (2 : ℤ) * (p.2.2.1.length : ℤ)).toNat) hint hshift


/-! ### 4. Reusable `linearPolyBox` tuple and Cartesian-product combinators -/

/-- Iterative enumerator for all `len`-tuples of naturals `< base` (for `allAdvices`). -/
@[expose] def baseTupleStep (st : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  (List.range st.1).map fun d => (st.1, d :: st.2)

/-- All `len`-tuples over `{0, …, base - 1}` (exact length `base ^ len`). -/
@[expose] def allBaseTuples (len base : ℕ) : List (List ℕ) :=
  ((fun L => L.flatMap baseTupleStep)^[len] [(base, [])]).map Prod.snd

@[simp, scoped grind =]
theorem length_allBaseTuples (len base : ℕ) : (allBaseTuples len base).length = base ^ len := by
  have hgen : ∀ k, ((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).length = base ^ k ∧
      ∀ st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])], st.1 = base := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', List.length_flatMap]
      refine ⟨?_, fun st hst => ?_⟩
      · have hsum : (((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).map
            fun st => (baseTupleStep st).length).sum =
            (((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).map fun _ => base).sum := by
          congr 1
          exact List.map_congr_left fun st hst => by simp [baseTupleStep, ih.2 st hst]
        rw [hsum, List.map_const', List.sum_replicate, smul_eq_mul, ih.1, pow_succ]
      · obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hst'
        exact ih.2 prev hprev
  simpa [allBaseTuples] using (hgen len).1

private theorem baseTupleStep_iter_mem (base : ℕ) : ∀ k (st : ℕ × List ℕ),
    st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])] ↔
      st.1 = base ∧ st.2.length = k ∧ ∀ d ∈ st.2, d < base := by
  intro k
  induction k with
  | zero =>
    intro ⟨b, xs⟩
    simp only [Function.iterate_zero_apply, List.mem_singleton, Prod.mk.injEq,
      List.length_eq_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ => by simp [h1, h2], fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  | succ k ih =>
    intro ⟨b, xs⟩
    rw [Function.iterate_succ_apply', List.mem_flatMap]
    constructor
    · rintro ⟨prev, hprev, hst⟩
      obtain ⟨hb, hl, hlt⟩ := (ih prev).mp hprev
      simp only [baseTupleStep, List.mem_map, List.mem_range] at hst
      rcases hst with ⟨d, hd, hpair⟩
      injection hpair with hb' hxs; subst hb'; subst hxs
      refine ⟨hb, by simp [hl], fun u hu => ?_⟩
      exact (List.mem_cons.mp hu).elim (fun h => h ▸ (hb ▸ hd)) (hlt u)
    · rintro ⟨rfl, hlen, hlt⟩
      cases xs with
      | nil => simp at hlen
      | cons d rest =>
        refine ⟨(b, rest), (ih (b, rest)).mpr ⟨rfl,
          by simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen,
          fun u hu => hlt u (List.mem_cons_of_mem d hu)⟩, ?_⟩
        simp only [baseTupleStep, List.mem_map, List.mem_range]
        exact ⟨d, hlt d List.mem_cons_self, rfl⟩

/-- Every `len`-tuple with entries `< base` appears in `allBaseTuples len base`. -/
theorem mem_allBaseTuples_iff {len base : ℕ} {xs : List ℕ} :
    xs ∈ allBaseTuples len base ↔ xs.length = len ∧ ∀ d ∈ xs, d < base := by
  simp only [allBaseTuples, List.mem_map]
  constructor
  · rintro ⟨st, hst, rfl⟩; exact ((baseTupleStep_iter_mem base len st).mp hst).2
  · rintro ⟨hl, hlt⟩
    exact ⟨(base, xs), (baseTupleStep_iter_mem base len (base, xs)).mpr ⟨rfl, hl, hlt⟩, rfl⟩


/-- `allBaseTuples len base` is duplicate-free. -/
theorem nodup_allBaseTuples (len base : ℕ) : (allBaseTuples len base).Nodup := by
  have hgen : ∀ k, ((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).Nodup ∧
      ∀ st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])], st.1 = base := by
    intro k
    induction k with
    | zero => exact ⟨List.nodup_singleton _, fun st hst => by simp at hst; simp [hst]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨List.nodup_flatMap.mpr ⟨fun st _ => List.nodup_range.map fun _ _ h => by
          injection h with _ h2; injection h2,
        ih.1.imp_of_mem fun _ _ hne x hx1 hx2 => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨_, _, h2⟩ := List.mem_map.mp hx2
          injection h2 with h1 htl; injection htl with _ hrest
          exact hne (Prod.ext h1.symm hrest.symm)⟩, fun st hst => by
        obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hst'
        exact ih.2 prev hprev⟩
  exact (hgen len).1.map_on fun st₁ h1 st₂ h2 heq =>
    Prod.ext (((hgen len).2 st₁ h1).trans ((hgen len).2 st₂ h2).symm) heq


/-- Native `MultiTapeTM` `linearPolyBox` certificate for `allBaseTuples`. -/
theorem computableInO_allBaseTuples_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dL dB : ℕ} {lenFn baseFn : ι → ℕ}
    (hlen : ComputableInOWithOutput lenFn encIn encNat
      (fun q => linearPolyBox (E q) (N q) (W q) dL)
      (fun q => linearPolyBox (E q) (N q) (W q) dL))
    (hbase : ComputableInOWithOutput baseFn encIn encUnary
      (fun q => linearPolyBox (E q) (N q) (W q) dB)
      (fun q => linearPolyBox (E q) (N q) (W q) dB))
    (hlen_le : lenFn ≼ W) (hbase_le : baseFn ≼ W)
    (hN_bound : ∃ c, ∀ q, (baseFn q) ^ (lenFn q) ≤ c * (N q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => allBaseTuples (lenFn q) (baseFn q))
      encIn (encList (encList encNat))
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  let encSt := encProd encUnary (encList encNat)
  have hstep : ComputableInPolyTime baseTupleStep encSt (encList encSt) := by
    have hrange : ComputableInPolyTime (fun st : ℕ × List ℕ => List.range st.1)
        encSt (encList encNat) :=
      ((ComputableInPolyTime.map unary_to_binary).comp
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ =>
          congrArg (encList encNat) (by simp)
    exact ComputableInPolyTime.mapWithInput hrange (by polytime)
  have hinit_poly : ComputableInPolyTime (fun b : ℕ => [(b, ([] : List ℕ))])
      encUnary (encList encSt) := by polytime
  obtain ⟨dI, hinit⟩ := computableInO_comp_polyTime_box hbase hinit_poly
    (by simpa [encUnary_apply] using hbase_le)
  obtain ⟨cN, hcN⟩ := hN_bound
  have ⟨cL, hcL⟩ := hlen_le
  have ⟨cB, hcB⟩ := hbase_le
  let W2 : ι → ℕ := fun q => (W q + 1) ^ 2
  have hW_le : ∀ q, W q ≤ W2 q := fun q => by dsimp only [W2]; nlinarith
  have hlen2 := hlen.weaken
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
  have hinit2 := hinit.weaken
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
  have hst_bound : ∀ q k, k ≤ lenFn q →
      ∀ st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(baseFn q, [])],
        (encSt st).length ≤ 16 * (cL + cB + 1) ^ 2 * (W q + 1) ^ 2 := by
    intro q k hk st hst
    have hmem := (baseTupleStep_iter_mem (baseFn q) k st).mp hst
    have hl2 : (encList encNat st.2).length ≤ lenFn q * (2 * baseFn q + 1) :=
      length_encList_le_mul encNat (by omega) fun d hd =>
        (length_encNat_le_self d).trans (hmem.2.2 d hd).le
    have hlen_st : (encSt st).length = 2 * baseFn q + 1 + (encList encNat st.2).length := by
      dsimp only [encSt]; simp only [length_encProd, encUnary_apply, List.length_replicate, hmem.1]
    set C := (cL + cB + 1) * (W q + 1)
    have : lenFn q ≤ C := (hcL q).trans (Nat.mul_le_mul_right _ (by omega))
    have : baseFn q ≤ C := (hcB q).trans (Nat.mul_le_mul_right _ (by omega))
    have : 1 ≤ C := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hsq : C * C = (cL + cB + 1) ^ 2 * (W q + 1) ^ 2 := by dsimp only [C]; ring
    nlinarith
  have hpow_le : ∀ q k, k ≤ lenFn q → (baseFn q) ^ k ≤ max 1 ((baseFn q) ^ (lenFn q)) := by
    intro q k hk
    rcases Nat.eq_zero_or_pos (baseFn q) with h0 | hpos
    · cases k with
      | zero => simp
      | succ k => simp [h0]
    · exact (Nat.pow_le_pow_right hpos hk).trans (le_max_right _ _)
  obtain ⟨dIt, hiter⟩ := computableInO_iterFlatMap_box hlen2 hinit2 hstep
    (hlen_le.trans (BigOLe.of_le hW_le))
    ⟨max (cN + 1) (16 * (cL + cB + 1) ^ 2), fun q k hk => by
      have hlen_k : ((fun L => L.flatMap baseTupleStep)^[k] [(baseFn q, [])]).length =
          (baseFn q) ^ k := by
        simpa [allBaseTuples] using length_allBaseTuples k (baseFn q)
      refine ⟨hlen_k.le.trans ((hpow_le q k hk).trans ?_), fun st hst =>
        (hst_bound q k hk st hst).trans (Nat.mul_le_mul (le_max_right _ _) (Nat.le_succ _))⟩
      have := hcN q
      have : max 1 (baseFn q ^ lenFn q) ≤ (cN + 1) * (N q + 1) :=
        max_le (by nlinarith) (this.trans (Nat.mul_le_mul_right _ (by omega)))
      exact this.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
  obtain ⟨dM, hmap⟩ := computableInO_streamMap_box hiter (ComputableInPolyTime.snd encUnary _)
    ⟨cN + 1, fun q => by
      have hlen_f : ((fun L => L.flatMap baseTupleStep)^[lenFn q] [(baseFn q, [])]).length =
          (baseFn q) ^ (lenFn q) := by simpa [allBaseTuples] using length_allBaseTuples _ _
      exact hlen_f.le.trans ((hcN q).trans (Nat.mul_le_mul_right _ (by omega)))⟩
    ⟨16 * (cL + cB + 1) ^ 2, fun q st hst =>
      (hst_bound q (lenFn q) le_rfl st hst).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have hcoll : (fun q => linearPolyBox (E q) (N q) (W2 q) dM) ≼
      fun q => linearPolyBox (E q) (N q) (W q) (2 * dM) :=
    BigOLe.linearPolyBox_of_pow_width BigOLe.linearPolyBox_base (BigOLe.refl N)
      (BigOLe.refl W2) le_rfl
  exact ⟨2 * dM, hmap.weaken hcoll hcoll⟩

private theorem getElem_cartProd {α β γ : Type*} (f : α × β → γ) (as : List α) (bs : List β)
    (k : ℕ) (hk : k < as.length * bs.length) :
    (as.flatMap fun a => bs.map fun b => f (a, b))[k]'(by simpa [List.length_flatMap] using hk) =
      f (as[k / bs.length]'((Nat.div_lt_iff_lt_mul
          (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk)).mpr hk),
        bs[k % bs.length]'(Nat.mod_lt k
          (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk))) := by
  induction as generalizing k with
  | nil => simp at hk
  | cons a as iha =>
    have hbs_pos : 0 < bs.length := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
    change (bs.map (fun b => f (a, b)) ++ as.flatMap fun a => bs.map fun b => f (a, b))[k]'_ = _
    by_cases hkb : k < bs.length
    · rw [List.getElem_append_left (by simpa using hkb), List.getElem_map]
      simp [Nat.div_eq_of_lt hkb, Nat.mod_eq_of_lt hkb]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hkb)]
      have hk' : k - bs.length < as.length * bs.length := by
        simp only [List.length_cons, Nat.succ_mul] at hk; omega
      have hdiv_s : k / bs.length = (k - bs.length) / bs.length + 1 :=
        Nat.div_eq_sub_div hbs_pos (Nat.le_of_not_lt hkb)
      simpa [List.length_map, hdiv_s, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hkb)] using
        iha (k - bs.length) hk'

/-- Native `MultiTapeTM` `linearPolyBox` certificate for the length of a streamed list. -/
theorem computableInO_streamLength_box {ι α : Type} {encIn : ι ↪ List Bool}
    {encA : α ↪ List Bool} {E N W : ι → ℕ} {dL : ℕ} {L : ι → List α}
    (hL : ComputableInOWithOutput L encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hL_len : (fun x => (L x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ L x, (encA a).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (L x).length) encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨d1, h1⟩ := computableInO_streamMap_box hL (const (encOut := encNat) (1 : ℕ)) hL_len hL_mem
  obtain ⟨d2, h2⟩ := computableInO_streamSum_box h1 (by simpa using hL_len)
    (BigOLe.size_of_le_bound (by simpa using hL_len) hNsz)
    ⟨(encNat 1).length, fun x a ha => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  exact ⟨d2, h2.of_enc_eq fun x => congrArg encNat (by simp)⟩

/-- Native `MultiTapeTM` `linearPolyBox` certificate for mapped Cartesian products of lists. -/
theorem computableInO_cartProd_box {ι α β γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {N W : ι → ℕ} {d1 d2 : ℕ} (dfltA : α) (dfltB : β)
    {L1 : ι → List α} {L2 : ι → List β} {f : α × β → γ}
    (h1 : ComputableInOWithOutput L1 encIn (encList encA)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1))
    (h2 : ComputableInOWithOutput L2 encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (hNsz : (fun x => (N x).size) ≼ W)
    (h1_len : (fun x => (L1 x).length) ≼ N)
    (h2_len : (fun x => (L2 x).length) ≼ N)
    (hprod_len : (fun x => (L1 x).length * (L2 x).length) ≼ N)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (L1 x).flatMap fun a => (L2 x).map fun b => f (a, b))
      encIn (encList encC)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨_, hn1_sum⟩ := computableInO_streamLength_box h1 hNsz h1_len h1_mem
  obtain ⟨_, hn2_sum⟩ := computableInO_streamLength_box h2 hNsz h2_len h2_mem
  have h1_sz : (fun x => (encNat (L1 x).length).length) ≼ W :=
    (BigOLe.of_le fun x => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound h1_len hNsz)
  have h2_sz : (fun x => (encNat (L2 x).length).length) ≼ W :=
    (BigOLe.of_le fun x => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound h2_len hNsz)
  have hp_sz : (fun x => (encProd encNat encNat ((L1 x).length, (L2 x).length)).length) ≼ W :=
    (BigOLe.of_le fun x => by enc_len).trans
      ((h1_sz.const_mul 2).add (h2_sz.add (BigOLe.const 1 W)))
  obtain ⟨_, hmul⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hn1_sum hn2_sum)
    binary_mul hp_sz
  have hprod_sz : (fun x => (encNat ((L1 x).length * (L2 x).length)).length) ≼ W :=
    (BigOLe.of_le fun x => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hprod_len hNsz)
  obtain ⟨_, hrange⟩ := computableInO_listRange_box hmul hprod_len hprod_sz
  obtain ⟨cP, hcP⟩ := hprod_sz
  have hidx_le : ∀ x idx, idx < (L1 x).length * (L2 x).length →
      (encNat idx).length ≤ cP * (W x + 1) := fun x idx hidx => by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size hidx.le).trans ((length_encNat_eq_size _).symm.le.trans (hcP x))
  have hrange_mem : ∃ c, ∀ x, ∀ idx ∈ List.range ((L1 x).length * (L2 x).length),
      (encNat idx).length ≤ c * (W x + 1) :=
    ⟨cP, fun x idx h => hidx_le x idx (List.mem_range.mp h)⟩
  obtain ⟨_, hq1⟩ := computableInO_streamMapWith_box hn2_sum hrange
    (binary_div.comp ((ComputableInPolyTime.snd encNat encNat).prod
      (ComputableInPolyTime.fst encNat encNat))) h2_sz (by simpa using hprod_len) hrange_mem
  obtain ⟨_, hq2⟩ := computableInO_streamMapWith_box hn2_sum hrange
    (binary_mod.comp ((ComputableInPolyTime.snd encNat encNat).prod
      (ComputableInPolyTime.fst encNat encNat))) h2_sz (by simpa using hprod_len) hrange_mem
  have hq1_mem : ∃ c, ∀ x, ∀ q ∈ (List.range ((L1 x).length * (L2 x).length)).map
      (fun idx => idx / (L2 x).length), (encNat q).length ≤ c * (W x + 1) :=
    ⟨cP, fun x _ h => by
      obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp h
      exact hidx_le x _ ((Nat.div_le_self _ _).trans_lt (List.mem_range.mp hi))⟩
  have hq2_mem : ∃ c, ∀ x, ∀ r ∈ (List.range ((L1 x).length * (L2 x).length)).map
      (fun idx => idx % (L2 x).length), (encNat r).length ≤ c * (W x + 1) :=
    ⟨cP, fun x _ h => by
      obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp h
      exact hidx_le x _ ((Nat.mod_le _ _).trans_lt (List.mem_range.mp hi))⟩
  obtain ⟨_, hg1⟩ := computableInO_listMap_getD_box dfltA h1 hq1 hNsz h1_len h1_mem
    (by simpa using hprod_len) hq1_mem
  obtain ⟨_, hg2⟩ := computableInO_listMap_getD_box dfltB h2 hq2 hNsz h2_len h2_mem
    (by simpa using hprod_len) hq2_mem
  obtain ⟨dz, hzip⟩ := computableInO_listZipWith_box hg1 hg2 hf hNsz
    (by simpa using hprod_len) (mem_map_getD_len_le encA dfltA h1_mem)
    (by simpa using hprod_len) (mem_map_getD_len_le encB dfltB h2_mem)
  refine ⟨dz, hzip.of_enc_eq fun x => congrArg (encList encC) ?_⟩
  apply List.ext_getElem
  · simp [List.length_flatMap]
  · intro idx h1' _
    have hidx : idx < (L1 x).length * (L2 x).length := by simpa using h1'
    have hn2_pos : 0 < (L2 x).length := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
    have hq_lt : idx / (L2 x).length < (L1 x).length := (Nat.div_lt_iff_lt_mul hn2_pos).mpr hidx
    have hr_lt : idx % (L2 x).length < (L2 x).length := Nat.mod_lt idx hn2_pos
    rw [getElem_cartProd f (L1 x) (L2 x) idx hidx]
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, Function.comp_def,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, List.getElem?_eq_getElem hr_lt,
      Option.getD_some, Function.curry]

end Cslib.Circuits.Boolean.ChenTalWang
