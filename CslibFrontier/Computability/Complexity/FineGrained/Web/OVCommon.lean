/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.WordRAM.OfTuring.ListOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared streaming and hardness-transfer infrastructure for Orthogonal Vectors reductions

This module collects reusable infrastructure shared across fine-grained reductions from
Orthogonal Vectors (`Cslib.Complexity.OV`), including Edit Distance
(`CslibFrontier.Computability.Complexity.FineGrained.Web.OVToEditDistance`) and Discrete
Fréchet Distance (`CslibFrontier.Computability.Complexity.FineGrained.Web.OVToFrechet`):

1. **Uniform-dimension vector padding (`Cslib.Complexity.OV.padVec`)**: pads or truncates a bit
   vector to a target dimension `d` while preserving coordinatewise orthogonality whenever the
   input vectors have length at most `d`.
2. **Encoding-length bounds for `encOV`**: bounds `p.left.length`, `p.right.length`, and
   `OV.dim p` by `(encOV p).length`, and bounds `(encOV p).length` linearly in
   `(|p.left| + |p.right|) * (OV.dim p + 1)`.
3. **Reusable `MultiTapeTM` streaming combinators**:
   * `OV.exists_computableInO_iterateEmit`: iterates a polynomial-time state update and raw-bit
     emitter `k` times using `iterate_unary_stream_sum`, running in time
     `O((k + 1) * (B s + 1) ^ E)`.
   * `OV.exists_computableInO_streamList`: streams a framed list of bit vectors using
     `streamFold_pair_sum` with polynomial-time per-vector callbacks, running in time
     `O((l.length + 1) * (B s + listMax List.length l + 1) ^ E + |encList encBits l|)`.
   * `OV.exists_computableInO_dim`, `OV.computableInO_lenA`, `OV.computableInO_lenB`,
     `OV.computableInO_left`, `OV.computableInO_right`, `OV.computableInO_isEmpty`.
4. **Generic `OVH` and word-RAM transfers**:
   * `OV.decidableInTimeO_of_reduction`: transfers any `L ^ (2 - ε)` decider across a reduction
     running in time `O((N + 1) * (d + 1) ^ E)` with encoded output length
     `O((N + 1) * (d + 1) ^ eL)` to a strongly subquadratic `OV` decider.
   * `OV.not_decidableInTimeO_of_OVH_reduction`, `OV.not_decidableInTimeO_size_of_OVH_reduction`:
     conditional `OVH` lower bounds in encoding-length and instance-size parameterizations.
   * `OV.computesListInTime_of_reduction`: lifts any such reduction to a fixed `Basis.additive`
     word-RAM program computing the encoded output in time `O((N + 1) * (d + 1) ^ E + |encOV p|)`
     at logarithmic word size via `Cslib.WordRAM.computesListInTime_of_computableInO_polySpace`.

## Scope and hypothesis status

`OVH` (`Cslib.Complexity.OVH`, [Williams2005]) is stated in its moderate-dimension form
(`N ^ (2 - ε) * (d + 1) ^ e`). Fixed-width `SETH` is refuted on the repository's native machines
(`Cslib.Complexity.CountingNativeEndpoint.not_SETH`), so `OVH` is not derived from `SETH`;
`OVH` itself is unresolved, and `OV.decidableInTimeO_of_reduction` is unconditional.

## References

* [R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its
  implications*][Williams2005]
-/

public section

namespace Cslib.Complexity.OV

open Turing.MultiTapeTM

/-! ### 1. Uniform-dimension vector padding -/

/-- Pad (or truncate) a bit vector `u` to exact length `d` by appending `false` entries. -/
@[expose] def padVec (d : ℕ) (u : List Bool) : List Bool :=
  u.take d ++ List.replicate (d - u.length) false

/-- `padVec d u` always has length `d`. -/
@[simp, scoped grind =]
theorem padVec_length (d : ℕ) (u : List Bool) : (padVec d u).length = d := by
  simp only [padVec, List.length_append, List.length_take, List.length_replicate]
  omega

/-- When `u.length ≤ d`, `padVec d u` simply appends `d - u.length` copies of `false`. -/
@[scoped grind =]
theorem padVec_eq_append {d : ℕ} {u : List Bool} (h : u.length ≤ d) :
    padVec d u = u ++ List.replicate (d - u.length) false := by
  rw [padVec, List.take_of_length_le h]

/-- For `i < d`, reading coordinate `i` of `padVec d u` agrees with reading `u.getD i false`. -/
@[scoped grind =]
theorem padVec_getD (d : ℕ) (u : List Bool) {i : ℕ} (hi : i < d) :
    (padVec d u).getD i false = u.getD i false := by
  simp only [padVec, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hiu : i < u.length
  · have ht : i < (u.take d).length := by simp only [List.length_take]; omega
    rw [ite_eq_left ht, List.getElem?_take_of_lt hi]
  · have ht : ¬i < (u.take d).length := by simp only [List.length_take]; omega
    rw [ite_eq_right ht, List.getElem?_replicate]
    have hlt : i - (u.take d).length < d - u.length := by simp only [List.length_take]; omega
    rw [ite_eq_left hlt, List.getElem?_eq_none (not_lt.mp hiu)]
    rfl

/-- Padding vectors when the first vector has length at most `d` preserves orthogonality. -/
theorem orthogonal_padVec_iff {d : ℕ} {u v : List Bool} (hu : u.length ≤ d) :
    OV.Orthogonal (padVec d u) (padVec d v) ↔ OV.Orthogonal u v := by
  constructor
  · intro h i
    by_cases hi : i < d
    · simpa only [padVec_getD d u hi, padVec_getD d v hi] using h i
    · left
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · intro h i
    by_cases hi : i < d
    · simpa only [padVec_getD d u hi, padVec_getD d v hi] using h i
    · left
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [padVec_length]; omega)]
      rfl

/-- Orthogonality of equal-length vectors expressed via indexed access. -/
theorem orthogonal_iff_forall_getElem {u v : List Bool} (hlen : u.length = v.length) :
    OV.Orthogonal u v ↔ ∀ i (hi : i < u.length), ¬(u[i] = true ∧ v[i]'(hlen ▸ hi) = true) := by
  rw [OV.orthogonal_iff_forall_lt]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hv : i < v.length := hlen ▸ hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hv,
    Option.getD_some]
  cases u[i] <;> cases v[i] <;> decide

/-! ### 2. Size and encoding-length bounds for `OVInstance` -/

private theorem listMax_length_le_encList (l : List (List Bool)) :
    listMax List.length l ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [listMax]
  | cons v l ih =>
    rw [listMax, List.map_cons, List.foldr_cons, encList_cons, List.length_append,
      length_delimit, encBits_apply]
    change max v.length (listMax List.length l) ≤ 2 * v.length + 1 + (encList encBits l).length
    omega

private theorem encList_bits_length_le (l : List (List Bool)) :
    (encList encBits l).length ≤ l.length * (2 * listMax List.length l + 1) :=
  length_encList_le encBits l (b := listMax List.length l) fun _ hv =>
    le_listMax (f := List.length) hv

private theorem listMax_append (f : List Bool → ℕ) (a b : List (List Bool)) :
    listMax f (a ++ b) = max (listMax f a) (listMax f b) := by
  induction a with
  | nil => simp [listMax]
  | cons x a ih =>
    change max (f x) (listMax f (a ++ b)) = max (max (f x) (listMax f a)) (listMax f b)
    rw [ih, max_assoc]

/-- The left vector count is bounded by the encoded length of `p`. -/
theorem left_length_le_encOV (p : OVInstance) : p.left.length ≤ (encOV p).length := by
  have h := length_le_length_encList encBits p.left
  enc_len [encOV_apply, encOVFields]

/-- The right vector count is bounded by the encoded length of `p`. -/
theorem right_length_le_encOV (p : OVInstance) : p.right.length ≤ (encOV p).length := by
  have h := length_le_length_encList encBits p.right
  enc_len [encOV_apply, encOVFields]

/-- The dimension `OV.dim p` is bounded by the encoded length of `p`. -/
theorem dim_le_encOV (p : OVInstance) : OV.dim p ≤ (encOV p).length := by
  simp only [OV.dim, listMax_append, encOV_apply, encOVFields, length_encProd]
  have hL := listMax_length_le_encList p.left
  have hR := listMax_length_le_encList p.right
  omega

/-- Every vector in `p.left` has length at most `OV.dim p`. -/
theorem length_le_dim_of_mem_left {p : OVInstance} {u : List Bool} (hu : u ∈ p.left) :
    u.length ≤ OV.dim p :=
  le_listMax (f := List.length) (List.mem_append_left p.right hu)

/-- Every vector in `p.right` has length at most `OV.dim p`. -/
theorem length_le_dim_of_mem_right {p : OVInstance} {v : List Bool} (hv : v ∈ p.right) :
    v.length ≤ OV.dim p :=
  le_listMax (f := List.length) (List.mem_append_right p.left hv)

private theorem length_encOV_le_mul (p : OVInstance) :
    (encOV p).length ≤ 6 * (p.left.length + p.right.length) * (OV.dim p + 1) + 1 := by
  simp only [encOV_apply, encOVFields, length_encProd]
  have hL := encList_bits_length_le p.left
  have hR := encList_bits_length_le p.right
  have hdL : listMax List.length p.left ≤ OV.dim p := by
    rw [OV.dim, listMax_append]; exact le_max_left _ _
  have hdR : listMax List.length p.right ≤ OV.dim p := by
    rw [OV.dim, listMax_append]; exact le_max_right _ _
  have h1 : (encList encBits p.left).length ≤ p.left.length * (2 * OV.dim p + 1) :=
    hL.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : (encList encBits p.right).length ≤ p.right.length * (2 * OV.dim p + 1) :=
    hR.trans (Nat.mul_le_mul_left _ (by omega))
  nlinarith

/-- Any `(N + 1) * (d + 1) ^ E` resource bound is polynomial in `(encOV p).length`. -/
theorem polySpace_bound (E : ℕ) (p : OVInstance) :
    (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E ≤
      2 * ((encOV p).length + 1) ^ (E + 1) := by
  have hL := left_length_le_encOV p
  have hR := right_length_le_encOV p
  have hD := dim_le_encOV p
  have hN : p.left.length + p.right.length + 1 ≤ 2 * ((encOV p).length + 1) := by omega
  have hP : (OV.dim p + 1) ^ E ≤ ((encOV p).length + 1) ^ E := Nat.pow_le_pow_left (by omega) E
  calc (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E
      ≤ (2 * ((encOV p).length + 1)) * ((encOV p).length + 1) ^ E := Nat.mul_le_mul hN hP
    _ = 2 * ((encOV p).length + 1) ^ (E + 1) := by rw [Nat.mul_assoc, ← pow_succ']

/-! ### 3. Reusable `MultiTapeTM` streaming and polynomial-time building blocks -/

/-- Project `p.left` from `encOV p` in linear time and space. -/
theorem computableInO_left :
    ComputableInOWithOutput OVInstance.left encOV (encList encBits)
      (fun p => (encOV p).length) (fun p => (encOV p).length) := by
  have h := ComputableInOWithOutput.fst (encList encBits) (encList encBits)
  exact ((h.of_enc_eq (g := fun q : List (List Bool) × List (List Bool) => q.1)
    fun _ => rfl).comp
    (ComputableInOWithOutput.of_eq (f := fun p : OVInstance => (p.left, p.right))
      (encIn := encOV) (encMid := encProd (encList encBits) (encList encBits))
      fun p => by rw [encOV_apply, encOVFields])).mono 2
    (fun p => by rw [encOV_apply, encOVFields]; omega)
    (fun p => by rw [encOV_apply, encOVFields]; omega)

/-- Project `p.right` from `encOV p` in linear time and space. -/
theorem computableInO_right :
    ComputableInOWithOutput OVInstance.right encOV (encList encBits)
      (fun p => (encOV p).length) (fun p => (encOV p).length) := by
  have h := ComputableInOWithOutput.snd (encList encBits) (encList encBits)
  exact ((h.of_enc_eq (g := fun q : List (List Bool) × List (List Bool) => q.2)
    fun _ => rfl).comp
    (ComputableInOWithOutput.of_eq (f := fun p : OVInstance => (p.left, p.right))
      (encIn := encOV) (encMid := encProd (encList encBits) (encList encBits))
      fun p => by rw [encOV_apply, encOVFields])).mono 2
    (fun p => by rw [encOV_apply, encOVFields]; omega)
    (fun p => by rw [encOV_apply, encOVFields]; omega)

/-- Compute `p.left.length` in unary in linear time `O(|encOV p|)`. -/
theorem computableInO_lenA :
    ComputableInOWithOutput (fun p : OVInstance => p.left.length) encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
  ((ComputableInOWithOutput.listLengthUnary encBits).comp computableInO_left).mono 2
    (fun p => by enc_len [encOV_apply, encOVFields])
    (fun p => by enc_len [encOV_apply, encOVFields])

/-- Compute `p.right.length` in unary in linear time `O(|encOV p|)`. -/
theorem computableInO_lenB :
    ComputableInOWithOutput (fun p : OVInstance => p.right.length) encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
  ((ComputableInOWithOutput.listLengthUnary encBits).comp computableInO_right).mono 2
    (fun p => by enc_len [encOV_apply, encOVFields])
    (fun p => by enc_len [encOV_apply, encOVFields])

/-- Test whether `p.left` or `p.right` is empty in linear time `O(|encOV p|)`. -/
theorem computableInO_isEmpty :
    ComputableInOWithOutput (fun p : OVInstance => p.left.isEmpty || p.right.isEmpty) encOV encBool
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
  (ComputableInOWithOutput.or' (ComputableInOWithOutput.isEmpty' computableInO_left)
    (ComputableInOWithOutput.isEmpty' computableInO_right)).mono 4
    (fun p => by enc_len [encOV_apply, encOVFields])
    (fun p => by enc_len [encOV_apply, encOVFields])

/-- Repeat a fixed bit-word `w` a unary number of times in polynomial time. -/
theorem computableInPolyTime_repWord (w : List Bool) :
    ComputableInPolyTime (fun k : ℕ => (List.replicate k w).flatten) encUnary encBits := by
  have hrep := (ComputableInDegree.replicate encBits).computableInPolyTime
  have hpair : ComputableInPolyTime (fun k : ℕ => (k, w)) encUnary (encProd encUnary encBits) :=
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const w)
  exact ComputableInPolyTime.bitsFlatten (hrep.comp hpair)

/-- Map each bit of a raw bitstring to one of two fixed bit-words `wF`, `wT` in polynomial time. -/
theorem computableInPolyTime_mapBitsConst (wF wT : List Bool) :
    ComputableInPolyTime (fun u : List Bool => u.flatMap fun b => if b then wT else wF)
      encBits encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput ComputableInPolyTime.bitsToList
    ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      fun b : Bool => if b then wT else wF).comp (ComputableInPolyTime.snd encBits encBool))

/-- Pad a bit vector `u` to unary length `d` in polynomial time. -/
theorem computableInPolyTime_padVec :
    ComputableInPolyTime (fun q : ℕ × List Bool => padVec q.1 q.2)
      (encProd encUnary encBits) encBits := by
  have hd := ComputableInPolyTime.fst encUnary encBits
  have hu := ComputableInPolyTime.snd encUnary encBits
  have hsub := ComputableInDegree.unary_sub.computableInPolyTime.comp
    (hd.prod (ComputableInPolyTime.length_bits_comp hu))
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsTakeWithInput hu hd)
    ((ComputableInPolyTime.bitsReplicate false).comp hsub)

/-- Undelimit the second component of `(s, u)` in polynomial time. -/
theorem computableInPolyTime_undelimitSnd {S : Type} (encS : S ↪ List Bool) :
    ComputableInPolyTime (fun q : S × List Bool => q.2)
      (encProd encS (encDelimited encBits)) encBits := by
  have h1 : ComputableInPolyTime (fun q : S × List Bool => delimit q.2)
      (encProd encS (encDelimited encBits)) encBits :=
    ((ComputableInDegree.snd encS (encDelimited encBits)).of_enc_eq
      (encOut := encBits) (g := fun q => delimit q.2) fun _ => by simp).computableInPolyTime
  simpa only [Function.comp_def, undelimit_delimit] using ComputableInPolyTime.undelimit.comp h1

private theorem pow_le_four_pow_mul {a K d E : ℕ} (ha : a ≤ 4 * K) (hK : 1 ≤ K) (hd : d ≤ E) :
    a ^ d ≤ 4 ^ E * K ^ E := by
  calc a ^ d ≤ (4 * K) ^ d := Nat.pow_le_pow_left ha d
    _ = 4 ^ d * K ^ d := mul_pow 4 K d
    _ ≤ 4 ^ E * K ^ E := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hd)
        (Nat.pow_le_pow_right hK hd)

private theorem mul_pow_add_one_le {c a K d E : ℕ} (ha : a ≤ 4 * K) (hK : 1 ≤ K) (hd : d ≤ E) :
    c * (a ^ d + 1) ≤ 2 * (c * 4 ^ E) * K ^ E := by
  have h1 : 1 ≤ 4 ^ E * K ^ E := Nat.mul_pos (by positivity) (Nat.pow_pos hK)
  have h2 := pow_le_four_pow_mul ha hK hd
  rw [show 2 * (c * 4 ^ E) * K ^ E = c * (4 ^ E * K ^ E + 4 ^ E * K ^ E) by ring]
  exact Nat.mul_le_mul_left c (by omega)

/-- Iterate a polynomial-time state update `next` and raw-bit emitter `emit` for a unary count `k`,
staying within time and charged space `O((k + 1) * (B s + 1) ^ E)`. -/
theorem exists_computableInO_iterateEmit {S : Type} (encS : S ↪ List Bool) (B : S → ℕ)
    (hSlen : ∀ s, (encS s).length ≤ B s)
    (next : S → S) (emit : S → List Bool)
    (hB : ∀ s i, B (next^[i] s) ≤ B s)
    (hnext : ComputableInPolyTime next encS encS)
    (hemit : ComputableInPolyTime emit encS encBits) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun x : S × ℕ => ((List.range x.2).map fun i => emit (next^[i] x.1)).flatten)
      (encProd encS encUnary) encBits
      (fun x => (x.2 + 1) * (B x.1 + 1) ^ E)
      (fun x => (x.2 + 1) * (B x.1 + 1) ^ E) := by
  obtain ⟨dN, cN, hN, -⟩ := hnext.exists_computableInO_pow
  obtain ⟨dE, cE, hE, -⟩ := hemit.exists_computableInO_pow
  obtain ⟨cF, hF⟩ :=
    computableInTimeAndSpace_of_const (α := S) (encIn := encS) (encOut := encBits) []
  set E := max dN dE + 1
  have hpow (s : S) (i : ℕ) :
      ((encS (next^[i] s)).length + 1) ^ dN ≤ (B s + 1) ^ E ∧
      ((encS (next^[i] s)).length + 1) ^ dE ≤ (B s + 1) ^ E ∧
      (encS (next^[i] s)).length ≤ (B s + 1) ^ E := by
    have hb : (encS (next^[i] s)).length + 1 ≤ B s + 1 :=
      Nat.succ_le_succ ((hSlen _).trans (hB s i))
    have h1 : 1 ≤ B s + 1 := Nat.succ_pos _
    refine ⟨(Nat.pow_le_pow_left hb dN).trans (Nat.pow_le_pow_right h1 (by omega)),
      (Nat.pow_le_pow_left hb dE).trans (Nat.pow_le_pow_right h1 (by omega)),
      (hb.trans (Nat.le_self_pow (by omega) _)).trans' (Nat.le_succ _)⟩
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hN hE hF
    (R := fun x _ => (2 * cN + 2 * cE + 4) * (B x.1 + 1) ^ E)
    (Q := fun x => (2 * cN + 2 * cE) * (B x.1 + 1) ^ E)
    (B := fun x => B x.1)
    (fun x i _ => by
      have hp0 := hpow x.1 i
      have hp1 := hpow x.1 (i + 1)
      have hge1 : 1 ≤ (B x.1 + 1) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
    (fun x i _ => by
      have hp0 := hpow x.1 i
      have hge1 : 1 ≤ (B x.1 + 1) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
    (fun x i _ => (hSlen _).trans (hB x.1 i))
  have hbd (x : S × ℕ) :
      cF + (∑ _i ∈ Finset.range x.2, (2 * cN + 2 * cE + 4) * (B x.1 + 1) ^ E) + B x.1 + 1 ≤
        (cF + 2 * cN + 2 * cE + 7) * ((x.2 + 1) * (B x.1 + 1) ^ E + 1) := by
    set M := (B x.1 + 1) ^ E
    have h1 : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hB_le : B x.1 ≤ M := (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1' : x.2 * ((2 * cN + 2 * cE + 4) * M) ≤
        (cF + 2 * cN + 2 * cE + 7) * (x.2 * M) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x.2, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2' : cF + B x.1 + 1 ≤ (cF + 2 * cN + 2 * cE + 7) * (M + 1) := by nlinarith
    have hdist : (cF + 2 * cN + 2 * cE + 7) * ((x.2 + 1) * M + 1) =
        (cF + 2 * cN + 2 * cE + 7) * (x.2 * M) + (cF + 2 * cN + 2 * cE + 7) * (M + 1) := by ring
    omega
  refine ⟨E, ComputableInOWithOutput.of_bounds
    (by simpa only [Function.const_apply, List.append_nil] using h)
    (c * (cF + 2 * cN + 2 * cE + 7))
    (fun x => (Nat.mul_le_mul_left c (hbd x)).trans_eq (Nat.mul_assoc _ _ _).symm)
    (fun x => ?_) (fun x => ?_)⟩
  · set M := (B x.1 + 1) ^ E
    have h1 : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hB_le : B x.1 ≤ M := (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
    have hle : M ≤ (x.2 + 1) * M + 1 := by nlinarith
    have hsp : 0 + (2 * cN + 2 * cE) * M + B x.1 + 1 ≤
        (cF + 2 * cN + 2 * cE + 7) * M := by nlinarith
    exact (Nat.mul_le_mul_left c (hsp.trans (Nat.mul_le_mul_left _ hle))).trans_eq
      (Nat.mul_assoc _ _ _).symm
  · have hrun := (let ⟨_, _, _, _, htm⟩ := h; (htm x).length_output_le)
    simp only [Function.const_apply, List.append_nil, encBits_apply] at hrun ⊢
    exact hrun.trans ((Nat.mul_le_mul_left c (hbd x)).trans_eq (Nat.mul_assoc _ _ _).symm)

/-- Stream a framed list of bit vectors `(s, l)` through polynomial-time `next`, `emit`, and
`finish` callbacks in time and charged space
`O((l.length + 1) * (B s + listMax List.length l + 1) ^ E + |encList encBits l|)`. -/
theorem exists_computableInO_streamList {S φ ω : Type} (encS : S ↪ List Bool)
    (encF : φ ↪ List Bool) (encOut : ω ↪ List Bool) (B : S → ℕ)
    (hSlen : ∀ s, (encS s).length ≤ B s)
    (next : S × List Bool → S) (emit : S × List Bool → List Bool) (finish : S → φ)
    (g : S × List (List Bool) → ω)
    (hB : ∀ s l j, B (streamState s next l j) ≤ B s + listMax List.length l)
    (hnext : ComputableInPolyTime next (encProd encS (encDelimited encBits)) encS)
    (hemit : ComputableInPolyTime emit (encProd encS (encDelimited encBits)) encBits)
    (hfinish : ComputableInPolyTime finish encS encF)
    (hg : ∀ y, encOut (g y) =
      streamEmit next emit y.1 y.2 ++ encF (finish (streamState y.1 next y.2 y.2.length))) :
    ∃ E : ℕ, ComputableInOWithOutput g (encProd encS (encList encBits)) encOut
      (fun y => (y.2.length + 1) * (B y.1 + listMax List.length y.2 + 1) ^ E +
        (encList encBits y.2).length)
      (fun y => (y.2.length + 1) * (B y.1 + listMax List.length y.2 + 1) ^ E +
        (encList encBits y.2).length) := by
  obtain ⟨dN, cN, hN, -⟩ := hnext.exists_computableInO_pow
  obtain ⟨dE, cE, hE, -⟩ := hemit.exists_computableInO_pow
  obtain ⟨dF, cF, hF, -⟩ := hfinish.exists_computableInO_pow
  let E := max (max dN dE) dF + 1
  let K : S × List (List Bool) → ℕ := fun y => B y.1 + listMax List.length y.2 + 1
  let P := 4 ^ E
  have hcb (y : S × List (List Bool)) (j : ℕ) (hj : j < y.2.length) :
      cN * (((encProd encS (encDelimited encBits)
          (streamState y.1 next y.2 j, y.2[j])).length + 1) ^ dN + 1) ≤ 2 * (cN * P) * (K y) ^ E ∧
      cE * (((encProd encS (encDelimited encBits)
          (streamState y.1 next y.2 j, y.2[j])).length + 1) ^ dE + 1) ≤
        2 * (cE * P) * (K y) ^ E := by
    have hv := le_listMax (f := List.length) (List.getElem_mem hj)
    have hs := (hSlen _).trans (hB y.1 y.2 j)
    have hp : (encProd encS (encDelimited encBits)
        (streamState y.1 next y.2 j, y.2[j])).length + 1 ≤ 4 * K y := by
      enc_len [encDelimited_apply, length_delimit, K]
    exact ⟨mul_pow_add_one_le hp (Nat.succ_pos _) (by omega),
      mul_pow_add_one_le hp (Nat.succ_pos _) (by omega)⟩
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (encA := encDelimited encBits) (encS := encS) (encE := encBits) (encF := encF)
    (encIn := encProd encS (encList encBits)) (encOut := encOut)
    rawFrameReader delimit (fun _ => by simp [delimit]) read_rawFrameReader
    Prod.fst Prod.snd (fun _ => rfl) hN hE hF hg
    (roundCost := fun y _ => (2 * (cN * P) + 2 * (cE * P) + 8) * (K y) ^ E)
    (sMax := fun y => (2 * (cN * P) + 2 * (cE * P)) * (K y) ^ E) (lMax := fun y => 2 * K y)
    (fun y j hj => by
      have ⟨hn, he⟩ := hcb y j hj; have hKE : K y ≤ (K y) ^ E := Nat.le_self_pow (by omega) _
      have hs0 := (hSlen _).trans (hB y.1 y.2 j); have hs1 := (hSlen _).trans (hB y.1 y.2 (j + 1))
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encDelimited_apply, length_delimit, encBits_apply, Nat.add_mul]
      dsimp only [K] at hn he hKE ⊢; omega)
    (fun y j hj => by have ⟨hn, he⟩ := hcb y j hj; simp only [Nat.add_mul]; omega)
    (fun y j _ => by have := (hSlen _).trans (hB y.1 y.2 j); dsimp only [K]; omega)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encDelimited_apply, length_delimit, encBits_apply, K]; omega)
  let D := 2 * (cN * P) + 2 * (cE * P) + 2 * (cF * P) + 16
  have hfin (y : S × List (List Bool)) :
      cF * (((encS (streamState y.1 next y.2 y.2.length)).length + 1) ^ dF + 1) ≤
        2 * (cF * P) * (K y) ^ E :=
    mul_pow_add_one_le (by have := (hSlen _).trans (hB y.1 y.2 y.2.length); dsimp only [K]; omega)
      (Nat.succ_pos _) (by dsimp only [E]; omega)
  have hbd (y : S × List (List Bool)) :
      cF * (((encS (streamState y.1 next y.2 y.2.length)).length + 1) ^ dF + 1) +
        (encProd encS (encList encBits) y).length +
        (∑ _i ∈ Finset.range y.2.length, (2 * (cN * P) + 2 * (cE * P) + 8) * (K y) ^ E) +
        2 * K y + 1 ≤ D * ((y.2.length + 1) * (K y) ^ E + (encList encBits y.2).length + 1) := by
    have hKE : K y ≤ (K y) ^ E := Nat.le_self_pow (by omega) _
    have hfin' := hfin y
    have hs0 : (encS y.1).length ≤ K y := (hSlen y.1).trans (by dsimp only [K]; omega)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, length_encProd]
    have hsum : y.2.length * ((2 * (cN * P) + 2 * (cE * P) + 8) * (K y) ^ E) ≤
        D * (y.2.length * (K y) ^ E) := by
      rw [← Nat.mul_assoc, Nat.mul_comm y.2.length, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have h1K : 1 ≤ (K y) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hD1 : 2 * (cF * P) + 16 ≤ D := by dsimp only [D]; omega
    set A := (K y) ^ E; set L := (encList encBits y.2).length
    have hD2 : 2 * (cF * P) * A + 2 * (cF * P) * L + 2 * (cF * P) + 16 * A + 16 * L + 16 ≤
        D * (A + L + 1) :=
      (by ring : _ = (2 * (cF * P) + 16) * (A + L + 1)).trans_le (Nat.mul_le_mul_right _ hD1)
    have hdist : D * ((y.2.length + 1) * A + L + 1) =
        D * (y.2.length * A) + D * (A + L + 1) := by ring
    omega
  refine ⟨E, ComputableInOWithOutput.of_bounds h (c * D)
    (fun y => (Nat.mul_le_mul_left c (hbd y)).trans_eq (Nat.mul_assoc _ _ _).symm) (fun y => ?_)
    (fun y => (let ⟨_, _, _, _, htm⟩ := h; (htm y).length_output_le).trans
      ((Nat.mul_le_mul_left c (hbd y)).trans_eq (Nat.mul_assoc _ _ _).symm))⟩
  have hKE : K y ≤ (K y) ^ E := Nat.le_self_pow (by omega) _
  have h1K : 1 ≤ (K y) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hfin' := hfin y
  have hsp : cF * (((encS (streamState y.1 next y.2 y.2.length)).length + 1) ^ dF + 1) +
      (2 * (cN * P) + 2 * (cE * P)) * (K y) ^ E + 2 * K y + 1 ≤
      D * ((y.2.length + 1) * (K y) ^ E + (encList encBits y.2).length + 1) := by
    have hDle : D * (K y) ^ E ≤
        D * ((y.2.length + 1) * (K y) ^ E + (encList encBits y.2).length + 1) :=
      Nat.mul_le_mul_left D (by nlinarith)
    have hDexp : D * (K y) ^ E = (2 * (cN * P) + 2 * (cE * P)) * (K y) ^ E +
        2 * (cF * P) * (K y) ^ E + 16 * (K y) ^ E := by dsimp only [D]; ring
    omega
  exact (Nat.mul_le_mul_left c hsp).trans_eq (Nat.mul_assoc _ _ _).symm

private theorem foldl_max_len (l : List (List Bool)) (acc : ℕ) :
    l.foldl (fun a v => max a v.length) acc = max acc (listMax List.length l) := by
  induction l generalizing acc with
  | nil => simp [listMax]
  | cons v l ih => simp [listMax, ih, max_assoc]

private theorem computableInPolyTime_unaryMax :
    ComputableInPolyTime (fun q : ℕ × ℕ => max q.1 q.2) (encProd encUnary encUnary) encUnary := by
  have hsub := ComputableInDegree.unary_sub.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encUnary encUnary).prod (ComputableInPolyTime.fst encUnary encUnary))
  have hadd := ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary) hsub
  convert hadd using 1
  funext ⟨a, b⟩
  dsimp only [Function.comp_apply]
  omega

/-- Compute `listMax List.length l` in unary in time `O((l.length + 1) * (d + 1) ^ E + |enc l|)`. -/
theorem exists_computableInO_listMaxLength :
    ∃ E : ℕ, ComputableInOWithOutput (listMax List.length : List (List Bool) → ℕ)
      (encList encBits) encUnary
      (fun l => (l.length + 1) * (listMax List.length l + 1) ^ E + (encList encBits l).length)
      (fun l => (l.length + 1) * (listMax List.length l + 1) ^ E + (encList encBits l).length) := by
  have hnext : ComputableInPolyTime (fun q : ℕ × List Bool => max q.1 q.2.length)
      (encProd encUnary (encDelimited encBits)) encUnary :=
    computableInPolyTime_unaryMax.comp
      ((ComputableInPolyTime.fst encUnary (encDelimited encBits)).prod
        (ComputableInPolyTime.length_bits_comp (computableInPolyTime_undelimitSnd encUnary)))
  obtain ⟨E, h⟩ := exists_computableInO_streamList encUnary encUnary encUnary id
    (fun s => by enc_len [id_eq])
    (fun q => max q.1 q.2.length) (fun _ => []) id
    (fun y => max y.1 (listMax List.length y.2))
    (fun s l j => by
      rw [streamState, foldl_max_len, id_eq, id_eq]
      exact (max_le (le_max_left _ _)
        ((listMax_le fun v hv => le_listMax (List.mem_of_mem_take hv)).trans
          (le_max_right _ _))).trans (by omega))
    hnext (ComputableInPolyTime.const []) ComputableInPolyTime.id'
    (fun y => by rw [streamEmit_const_nil, List.nil_append, id_eq, streamState, List.take_length,
      foldl_max_len])
  have hpair : ComputableInOWithOutput (fun l : List (List Bool) => (0, l)) (encList encBits)
      (encProd encUnary (encList encBits))
      (fun l => (encList encBits l).length) (fun l => (encList encBits l).length) :=
    ((ComputableInOWithOutput.const (encMid := encUnary) 0).prod
      (ComputableInOWithOutput.of_eq fun _ => rfl)).mono 2 (fun _ => by omega) (fun _ => by omega)
  refine ⟨E, ((h.comp hpair).mono 4 (fun l => ?_) (fun l => ?_)).of_enc_eq fun _ => by simp⟩
  all_goals
    simp only [id_eq, Nat.zero_add]
    omega

/-- Compute `OV.dim p` in unary in time `O((|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E)`. -/
theorem exists_computableInO_dim :
    ∃ E : ℕ, ComputableInOWithOutput OV.dim encOV encUnary
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨E₁, hLmax⟩ := exists_computableInO_listMaxLength
  obtain ⟨dM, hM⟩ := computableInPolyTime_unaryMax.exists_computableInO_pow
  set E := max (E₁ + 1) (dM + 1)
  have hcomp := hM.comp ((hLmax.comp computableInO_left).prod (hLmax.comp computableInO_right))
  refine ⟨E, (hcomp.mono (30 + 4 ^ dM) (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => by
    simp only [Function.comp_apply, OV.dim, listMax_append]⟩
  all_goals
    set d := OV.dim p
    set N := p.left.length + p.right.length
    have hdL : listMax List.length p.left ≤ d := by
      dsimp only [d]; rw [OV.dim, listMax_append]; exact le_max_left _ _
    have hdR : listMax List.length p.right ≤ d := by
      dsimp only [d]; rw [OV.dim, listMax_append]; exact le_max_right _ _
    have henc := length_encOV_le_mul p
    have hencL : (encList encBits p.left).length ≤ (encOV p).length := by
      simp only [encOV_apply, encOVFields, length_encProd]; omega
    have hencR : (encList encBits p.right).length ≤ (encOV p).length := by
      simp only [encOV_apply, encOVFields, length_encProd]; omega
    have h1 : 1 ≤ d + 1 := Nat.succ_pos d
    have hE1 : (d + 1) ^ E₁ ≤ (d + 1) ^ E := Nat.pow_le_pow_right h1 (by omega)
    have hEdM : (d + 1) ^ dM ≤ (d + 1) ^ E := Nat.pow_le_pow_right h1 (by omega)
    have hE1' : d + 1 ≤ (d + 1) ^ E := Nat.le_self_pow (by omega) _
    have hL1 : (listMax List.length p.left + 1) ^ E₁ ≤ (d + 1) ^ E :=
      (Nat.pow_le_pow_left (by omega) E₁).trans hE1
    have hR1 : (listMax List.length p.right + 1) ^ E₁ ≤ (d + 1) ^ E :=
      (Nat.pow_le_pow_left (by omega) E₁).trans hE1
    have hPair : (encProd encUnary encUnary
        (listMax List.length p.left, listMax List.length p.right)).length + 1 ≤ 4 * (d + 1) := by
      enc_len
    have hMpow : ((encProd encUnary encUnary
        (listMax List.length p.left, listMax List.length p.right)).length + 1) ^ dM ≤
        4 ^ dM * (d + 1) ^ E := by
      calc _ ≤ (4 * (d + 1)) ^ dM := Nat.pow_le_pow_left hPair dM
        _ = 4 ^ dM * (d + 1) ^ dM := mul_pow _ _ _
        _ ≤ 4 ^ dM * (d + 1) ^ E := Nat.mul_le_mul_left _ hEdM
    have hNenc : (encOV p).length ≤ 6 * ((N + 1) * (d + 1) ^ E) + 1 := by
      have : N * (d + 1) ≤ (N + 1) * (d + 1) ^ E := Nat.mul_le_mul (by omega) hE1'
      rw [Nat.mul_assoc] at henc
      dsimp only [N, d] at this ⊢; omega
    have hLp : (p.left.length + 1) * (listMax List.length p.left + 1) ^ E₁ ≤
        (N + 1) * (d + 1) ^ E := Nat.mul_le_mul (by omega) hL1
    have hRp : (p.right.length + 1) * (listMax List.length p.right + 1) ^ E₁ ≤
        (N + 1) * (d + 1) ^ E := Nat.mul_le_mul (by omega) hR1
    have hMbd : 4 ^ dM * (d + 1) ^ E ≤ 4 ^ dM * ((N + 1) * (d + 1) ^ E) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
    have hdist : 30 * ((N + 1) * (d + 1) ^ E) + 30 + 4 ^ dM * ((N + 1) * (d + 1) ^ E) ≤
        (30 + 4 ^ dM) * ((N + 1) * (d + 1) ^ E + 1) := by
      rw [show (30 + 4 ^ dM) * ((N + 1) * (d + 1) ^ E + 1) =
          30 * ((N + 1) * (d + 1) ^ E) + 30 + 4 ^ dM * ((N + 1) * (d + 1) ^ E) + 4 ^ dM by ring]
      exact Nat.le_add_right _ _
    dsimp only [Function.comp_apply]
    change _ ≤ (30 + 4 ^ dM) * ((N + 1) * (d + 1) ^ E + 1)
    omega

/-- Unary addition of two `OVInstance → ℕ` computations via bit-string concatenation. -/
theorem computableInO_unaryAdd {f g : OVInstance → ℕ} {Tf Tg : OVInstance → ℕ}
    (hf : ComputableInOWithOutput f encOV encUnary Tf Tf)
    (hg : ComputableInOWithOutput g encOV encUnary Tg Tg) :
    ComputableInOWithOutput (fun p => f p + g p) encOV encUnary
      (fun p => Tf p + Tg p) (fun p => Tf p + Tg p) :=
  ((ComputableInOWithOutput.bitsAppend'
    (hf.of_enc_eq (encC := encBits) (g := fun p => encUnary (f p)) fun _ => rfl)
    (hg.of_enc_eq (encC := encBits) (g := fun p => encUnary (g p)) fun _ => rfl)).of_enc_eq
    (encC := encUnary) (g := fun p => f p + g p) fun p => by
      simp only [encUnary_apply, encBits_apply, List.replicate_add]).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- Concatenate two `OVInstance → List Bool` computations with `(N + 1) * (d + 1) ^ E` budgets. -/
theorem computableInO_bitsAppend_polyDim {f g : OVInstance → List Bool} {E₁ E₂ : ℕ}
    (hf : ComputableInOWithOutput f encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₁)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₁))
    (hg : ComputableInOWithOutput g encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₂)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₂)) :
    ComputableInOWithOutput (fun p => f p ++ g p) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ max E₁ E₂)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ max E₁ E₂) := by
  refine (ComputableInOWithOutput.bitsAppend' hf hg).mono 2 (fun p => ?_) (fun p => ?_)
  all_goals
    have h1 := Nat.mul_le_mul_left (p.left.length + p.right.length + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (le_max_left E₁ E₂))
    have h2 := Nat.mul_le_mul_left (p.left.length + p.right.length + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (le_max_right E₁ E₂))
    omega

/-- Bound `(encOV p).length` by `6 * ((N + 1) * (d + 1) ^ E) + 1` whenever `1 ≤ E`. -/
theorem length_encOV_le_polyDim (p : OVInstance) {E : ℕ} (hE : 1 ≤ E) :
    (encOV p).length ≤ 6 * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) + 1 := by
  have h0 := length_encOV_le_mul p; rw [Nat.mul_assoc] at h0
  have h1 : OV.dim p + 1 ≤ (OV.dim p + 1) ^ E := Nat.le_self_pow (by omega) _
  have h2 : (p.left.length + p.right.length) * (OV.dim p + 1) ≤
      (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E :=
    Nat.mul_le_mul (by omega) h1
  omega

/-- Evaluate a polynomial-time `ℕ → List Bool` function at `OV.dim p` in time
`O((N + 1) * (d + 1) ^ E)`. -/
theorem exists_computableInO_of_dim {g : ℕ → List Bool}
    (hg : ComputableInPolyTime g encUnary encBits) :
    ∃ E : ℕ, ComputableInOWithOutput (fun p : OVInstance => g (OV.dim p)) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Ed, hdim⟩ := exists_computableInO_dim
  obtain ⟨Eg, hgO⟩ := hg.exists_computableInO_pow
  set E := max Ed Eg
  refine ⟨E, (hgO.comp hdim).mono 2 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have h1 := Nat.mul_le_mul_left (p.left.length + p.right.length + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (le_max_left Ed Eg))
    have h2 : ((encUnary (OV.dim p)).length + 1) ^ Eg ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E := by
      rw [encUnary_apply, List.length_replicate]
      exact (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (le_max_right Ed Eg)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [E] at h2 ⊢; omega

/-- Repeat a polynomial-time `OV.dim p`-dependent bit block `cnt p` times in time
`O((N + 1) * (d + 1) ^ E)`. -/
theorem exists_computableInO_repBlock {cnt : OVInstance → ℕ} {K : ℕ}
    (hcnt_le : ∀ p, cnt p ≤ K * (p.left.length + p.right.length + 1))
    (hcnt : ComputableInOWithOutput cnt encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    {emit : ℕ → List Bool} (hemit : ComputableInPolyTime emit encUnary encBits) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => (List.replicate (cnt p) (emit (OV.dim p))).flatten) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Ed, hdim⟩ := exists_computableInO_dim
  obtain ⟨Ep, hiter⟩ := exists_computableInO_iterateEmit encUnary id (fun d => by enc_len [id_eq])
    id emit (fun _ _ => by simp) ComputableInPolyTime.id' hemit
  set E := max Ed Ep + 1
  have hcomp := (hiter.comp (hdim.prod hcnt)).of_enc_eq (encC := encBits)
    (g := fun p => (List.replicate (cnt p) (emit (OV.dim p))).flatten) fun p => by
      simp only [Function.comp_apply, encBits_apply, Function.iterate_id, id_eq, List.map_const',
        List.length_range]
  refine ⟨E, hcomp.mono (16 + K) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have henc := length_encOV_le_polyDim p (by omega : 1 ≤ E)
    have hEd := Nat.mul_le_mul_left (p.left.length + p.right.length + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (by omega : Ed ≤ E))
    have hEp : (cnt p + 1) * (OV.dim p + 1) ^ Ep ≤
        (K + 1) * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
      have h1 : cnt p + 1 ≤ (K + 1) * (p.left.length + p.right.length + 1) := by
        have := hcnt_le p; nlinarith
      exact (Nat.mul_le_mul h1
        (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (by omega : Ep ≤ E))).trans_eq
        (Nat.mul_assoc _ _ _)
    simp only [id_eq]
    nlinarith

/-- Stream a polynomial-time `(OV.dim p, v)` bit emitter across a side (`p.left` or `p.right`) of
an `OVInstance` in time `O((N + 1) * (d + 1) ^ E)`. -/
theorem exists_computableInO_streamOV {side : OVInstance → List (List Bool)}
    (hlen : ∀ p, (side p).length ≤ p.left.length + p.right.length)
    (hmax : ∀ p, listMax List.length (side p) ≤ OV.dim p)
    (hencSide : ∀ p, (encList encBits (side p)).length ≤ (encOV p).length)
    (hside : ComputableInOWithOutput side encOV (encList encBits)
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    {emit : ℕ × List Bool → List Bool}
    (hemit : ComputableInPolyTime emit (encProd encUnary (encDelimited encBits)) encBits) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => (side p).flatMap fun v => emit (OV.dim p, v)) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Ed, hdim⟩ := exists_computableInO_dim
  obtain ⟨Es, hstream⟩ := exists_computableInO_streamList encUnary encBits encBits id
    (fun d => by enc_len [id_eq]) Prod.fst emit (fun _ => [])
    (fun y => y.2.flatMap fun v => emit (y.1, v))
    (fun s l j => by
      have hst : streamState s Prod.fst l j = s := by
        simp only [streamState]; generalize l.take j = t; induction t <;> simp [*]
      simp [hst])
    (ComputableInPolyTime.fst encUnary (encDelimited encBits)) hemit (ComputableInPolyTime.const [])
    (fun y => by
      have hconst : ∀ l : List (List Bool),
          streamEmit Prod.fst emit y.1 l = l.flatMap fun v => emit (y.1, v) := by
        intro l; induction l with
        | nil => rfl
        | cons v l ih => simp only [streamEmit, List.flatMap_cons, ih]
      simp [hconst])
  set E := max Ed Es + 1
  refine ⟨E, (hstream.comp (hdim.prod hside)).mono (20 + 2 ^ Es) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have henc := length_encOV_le_polyDim p (by omega : 1 ≤ E)
    have hEd := Nat.mul_le_mul_left (p.left.length + p.right.length + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (by omega : Ed ≤ E))
    have hEs : ((side p).length + 1) * (OV.dim p + listMax List.length (side p) + 1) ^ Es ≤
        2 ^ Es * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
      have h2d : OV.dim p + listMax List.length (side p) + 1 ≤ 2 * (OV.dim p + 1) := by
        have := hmax p; omega
      have hp : (OV.dim p + listMax List.length (side p) + 1) ^ Es ≤
          2 ^ Es * (OV.dim p + 1) ^ E :=
        (Nat.pow_le_pow_left h2d Es).trans (by
          rw [mul_pow]
          exact Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (by omega)))
      have hlen1 : (side p).length + 1 ≤ p.left.length + p.right.length + 1 := by
        have := hlen p; omega
      exact (Nat.mul_le_mul hlen1 hp).trans_eq (by ring)
    have hsEnc := hencSide p
    simp only [id_eq]
    set M := (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E
    have h1 : (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ Ed + (encOV p).length +
        (((side p).length + 1) * (OV.dim p + listMax List.length (side p) + 1) ^ Es +
          (encList encBits (side p)).length) ≤
        M + (6 * M + 1) + (2 ^ Es * M + (6 * M + 1)) :=
      Nat.add_le_add (Nat.add_le_add hEd henc) (Nat.add_le_add hEs (hsEnc.trans henc))
    have h2 : M + (6 * M + 1) + (2 ^ Es * M + (6 * M + 1)) ≤ (20 + 2 ^ Es) * (M + 1) := by
      rw [show (20 + 2 ^ Es) * (M + 1) = (20 * M + 20 + 2 ^ Es * M) + 2 ^ Es by ring]
      exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
    exact h1.trans h2

/-! ### 4. Generic `OVH` and word-RAM fine-grained hardness transfers -/

/-- Scalar subquadratic transfer estimate for `OV` reductions with encoding length bounded by
`C * ((N + 1) * (d + 1) ^ eL)`. -/
theorem rpow_ovReduction_bound {L N d E C eL : ℕ} {r : ℝ} (hr_ge : 1 ≤ r) (hr_le : r ≤ 2)
    (hNd0 : N = 0 → d = 0) (hL : L ≤ C * ((N + 1) * (d + 1) ^ eL)) :
    ((N : ℝ) + 1) * ((d : ℝ) + 1) ^ E ≤
      2 * ((N : ℝ) ^ r * ((d : ℝ) + 1) ^ (max E (2 * eL))) + 1 ∧
    ((L : ℝ) + 1) ^ r ≤ (2 * (C : ℝ) + 1) ^ 2 *
      ((N : ℝ) ^ r * ((d : ℝ) + 1) ^ (max E (2 * eL))) + (2 * (C : ℝ) + 1) ^ 2 := by
  set Y : ℝ := (N : ℝ) ^ r * ((d : ℝ) + 1) ^ (max E (2 * eL))
  have hr_nn : (0 : ℝ) ≤ r := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hC1 : (1 : ℝ) ≤ 2 * (C : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hr2 : (2 * (C : ℝ) + 1) ^ r ≤ (2 * (C : ℝ) + 1) ^ 2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hC1 hr_le
  have hlen_r : (L : ℝ) + 1 ≤ (C : ℝ) * (((N : ℝ) + 1) * ((d : ℝ) + 1) ^ eL) + 1 := by
    cast_linarith
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hd0 : d = 0 := hNd0 hN0
    refine ⟨by simp only [hN0, hd0, Nat.cast_zero, zero_add, one_pow, mul_one]
               linarith [show (0 : ℝ) ≤ Y by positivity], ?_⟩
    have hleC : (L : ℝ) + 1 ≤ 2 * (C : ℝ) + 1 := by
      simp only [hN0, hd0, Nat.cast_zero, zero_add, one_pow, mul_one] at hlen_r
      linarith [Nat.cast_nonneg (α := ℝ) C]
    exact ((Real.rpow_le_rpow (by positivity) hleC hr_nn).trans hr2).trans
      (le_add_of_nonneg_left (by positivity))
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hNr : (N : ℝ) ≤ (N : ℝ) ^ r :=
      (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hN1 hr_ge)
    have hdE : ((d : ℝ) + 1) ^ E ≤ ((d : ℝ) + 1) ^ (max E (2 * eL)) :=
      pow_le_pow_right₀ hd1 (le_max_left _ _)
    have hdeL : (((d : ℝ) + 1) ^ eL) ^ r ≤ ((d : ℝ) + 1) ^ (max E (2 * eL)) := by
      calc (((d : ℝ) + 1) ^ eL) ^ r
          ≤ (((d : ℝ) + 1) ^ eL) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hd1) hr_le
        _ = ((d : ℝ) + 1) ^ (2 * eL) := by rw [Real.rpow_two, ← pow_mul, mul_comm eL 2]
        _ ≤ ((d : ℝ) + 1) ^ (max E (2 * eL)) := pow_le_pow_right₀ hd1 (le_max_right _ _)
    have hN2 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ r := by linarith
    refine ⟨by nlinarith [mul_le_mul hN2 hdE (by positivity) (by positivity)], ?_⟩
    have hleM : (L : ℝ) + 1 ≤ (2 * (C : ℝ) + 1) * ((N : ℝ) * ((d : ℝ) + 1) ^ eL) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) * ((d : ℝ) + 1) ^ eL :=
        one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hd1)
      have h2 : ((N : ℝ) + 1) * ((d : ℝ) + 1) ^ eL ≤ 2 * ((N : ℝ) * ((d : ℝ) + 1) ^ eL) := by
        nlinarith [one_le_pow₀ (n := eL) hd1]
      nlinarith [Nat.cast_nonneg (α := ℝ) C]
    have hstep : ((L : ℝ) + 1) ^ r ≤ (2 * (C : ℝ) + 1) ^ 2 * Y :=
      calc ((L : ℝ) + 1) ^ r
          ≤ ((2 * (C : ℝ) + 1) * ((N : ℝ) * ((d : ℝ) + 1) ^ eL)) ^ r :=
            Real.rpow_le_rpow (by positivity) hleM hr_nn
        _ = (2 * (C : ℝ) + 1) ^ r * ((N : ℝ) ^ r * (((d : ℝ) + 1) ^ eL) ^ r) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ (2 * (C : ℝ) + 1) ^ 2 * Y :=
            mul_le_mul hr2 (mul_le_mul_of_nonneg_left hdeL (by positivity))
              (by positivity) (by positivity)
    linarith [show (0 : ℝ) ≤ (2 * (C : ℝ) + 1) ^ 2 by positivity]

/-- **Generic unconditional subquadratic `OV` transfer.** If `f : OVInstance → β` reduces `OV` to
`A`, runs in time `O((N + 1) * (d + 1) ^ E)`, and outputs encodings of length
`O((N + 1) * (d + 1) ^ eL)`, then an `L ^ (2 - ε)`-time decider for `A` yields a strongly
subquadratic `N ^ (2 - min ε 1) * (d + 1) ^ (max E (2 * eL))`-time decider for `OV`. -/
theorem decidableInTimeO_of_reduction {β : Type} {A : Set β} {encB : β ↪ List Bool}
    {f : OVInstance → β} {E C eL : ℕ}
    (hiff : ∀ p, f p ∈ A ↔ p ∈ OV)
    (hred : ComputableInOWithOutput f encOV encB
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E))
    (hlen : ∀ p, (encB (f p)).length ≤
      C * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ eL))
    {ε : ℝ} (hε : 0 < ε)
    (hA : DecidableInTimeO A encB fun b => ((encB b).length : ℝ) ^ (2 - ε)) :
    DecidableInTimeO OV encOV fun p =>
      ((p.left.length + p.right.length : ℕ) : ℝ) ^ (2 - min ε 1) *
        (OV.dim p + 1) ^ (max E (2 * eL)) := by
  obtain ⟨g, t, c, hg, hgA, ht⟩ := hA.exists_computableInO
  set r : ℝ := 2 - min ε 1
  have hr_ge : (1 : ℝ) ≤ r := by linarith [min_le_right ε 1]
  have hr_le : r ≤ 2 := by linarith [lt_min hε one_pos]
  set K : ℝ := 2 + (c : ℝ) * (2 * (C : ℝ) + 1) ^ 2 + (c : ℝ)
  have hbound (p : OVInstance) :
      (((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E + t (f p) : ℕ) : ℝ) ≤
        K * (((p.left.length + p.right.length : ℕ) : ℝ) ^ r *
          ((OV.dim p : ℝ) + 1) ^ (max E (2 * eL))) + K := by
    have hpow_le : ((encB (f p)).length : ℝ) ^ (2 - ε) ≤ (((encB (f p)).length : ℝ) + 1) ^ r := by
      rcases Nat.eq_zero_or_pos (encB (f p)).length with h0 | hpos
      · rw [h0, Nat.cast_zero, zero_add, Real.one_rpow]
        by_cases h2 : 2 - ε = 0 <;> simp [h2, Real.zero_rpow]
      · have h1 : (1 : ℝ) ≤ (encB (f p)).length := by exact_mod_cast hpos
        exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left ε 1])).trans
          (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
    have hNd0 : p.left.length + p.right.length = 0 → OV.dim p = 0 := fun h0 => by
      simp [OV.dim, List.eq_nil_of_length_eq_zero (by omega : p.left.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : p.right.length = 0), listMax]
    have hsplit := rpow_ovReduction_bound (E := E) hr_ge hr_le hNd0 (hlen p)
    have ht_bd : (t (f p) : ℝ) ≤ (c : ℝ) * (((encB (f p)).length : ℝ) + 1) ^ r + (c : ℝ) :=
      (ht (f p)).trans (add_le_add (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg c)) le_rfl)
    have hcast : (((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E + t (f p) : ℕ) : ℝ) =
        ((p.left.length + p.right.length : ℕ) + 1 : ℝ) * ((OV.dim p : ℝ) + 1) ^ E +
          (t (f p) : ℝ) := by push_cast; ring
    rw [hcast]
    dsimp only [K]
    have hY0 : (0 : ℝ) ≤ ((p.left.length + p.right.length : ℕ) : ℝ) ^ r *
        ((OV.dim p : ℝ) + 1) ^ max E (2 * eL) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) c, hsplit.1, hsplit.2, hY0]
  refine (DecidableInTimeO.of_computableInO (hg.comp hred)
    (fun p => (hiff p).symm.trans (hgA (f p))) hbound).mono
    ⌈K⌉₊ (fun p => add_le_add (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
      (Nat.le_ceil _)) (fun _ => by positivity)

/-- **Generic `OVH` lower bound (encoding-length parameterization).** -/
theorem not_decidableInTimeO_of_OVH_reduction {β : Type} {A : Set β} {encB : β ↪ List Bool}
    {f : OVInstance → β} {E C eL : ℕ}
    (hiff : ∀ p, f p ∈ A ↔ p ∈ OV)
    (hred : ComputableInOWithOutput f encOV encB
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E))
    (hlen : ∀ p, (encB (f p)).length ≤
      C * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ eL))
    (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO A encB fun b => ((encB b).length : ℝ) ^ (2 - ε) := fun hA =>
  hOVH (min ε 1) (lt_min hε one_pos) (max E (2 * eL))
    (decidableInTimeO_of_reduction hiff hred hlen hε hA)

/-- **Generic `OVH` lower bound (instance-size parameterization).** -/
theorem not_decidableInTimeO_size_of_OVH_reduction {β : Type} {A : Set β} {encB : β ↪ List Bool}
    {size : β → ℕ}
    (hsize : ∀ b, size b ≤ (encB b).length)
    (hpos : ∀ b, 1 ≤ (encB b).length)
    (hEnc : ∀ {ε : ℝ}, 0 < ε → ¬DecidableInTimeO A encB fun b => ((encB b).length : ℝ) ^ (2 - ε))
    {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO A encB fun b => (size b : ℝ) ^ (2 - ε) + (encB b).length := by
  intro hS
  refine hEnc (lt_min hε one_pos)
    (hS.mono 2 (fun b => ?_) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have h1 : (1 : ℝ) ≤ (encB b).length := by exact_mod_cast hpos b
  have hle : (size b : ℝ) ≤ (encB b).length := by exact_mod_cast hsize b
  have hr1 : (1 : ℝ) ≤ 2 - min ε 1 := by linarith [min_le_right ε 1]
  have hA : (size b : ℝ) ^ (2 - ε) ≤ ((encB b).length : ℝ) ^ (2 - min ε 1) := by
    rcases Nat.eq_zero_or_pos (size b) with h0 | h0
    · rw [h0, Nat.cast_zero]
      have h0p : (0 : ℝ) ^ (2 - ε) ≤ 1 := by by_cases h2 : 2 - ε = 0 <;> simp [h2, Real.zero_rpow]
      exact h0p.trans (Real.one_le_rpow h1 (by linarith))
    · have hp : (1 : ℝ) ≤ (size b : ℝ) := by exact_mod_cast h0
      exact (Real.rpow_le_rpow_of_exponent_le hp (by linarith [min_le_left ε 1])).trans
        (Real.rpow_le_rpow (by linarith) hle (by linarith))
  have hB : ((encB b).length : ℝ) ≤ ((encB b).length : ℝ) ^ (2 - min ε 1) :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le h1 hr1)
  simp only [Nat.cast_ofNat]
  linarith

/-- **Word-RAM lift of any `OV` reduction.** Every `OV` reduction in `ComputableInOWithOutput` with
time and space `O((N + 1) * (d + 1) ^ E)` is computed as a length-prefixed bit array by a single
fixed `Basis.additive` word-RAM program at logarithmic word size within
`O((N + 1) * (d + 1) ^ E + |encOV p|)` instructions. -/
theorem computesListInTime_of_reduction {β : Type} {encB : β ↪ List Bool}
    {f : OVInstance → β} {E : ℕ}
    (hred : ComputableInOWithOutput f encOV encB
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)) :
    ∃ (C k' r : ℕ) (prog : Cslib.WordRAM.Program .additive r), 0 < k' ∧
      prog.ComputesListInTime (fun _ p => (encOV p).map Bool.toNat)
        (fun p _ => C * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) +
          C * (encOV p).length + C)
        (fun p w => Cslib.WordRAM.logWidth k' (encOV p).length ≤ w)
        (fun p => (encB (f p)).map Bool.toNat) :=
  Cslib.WordRAM.computesListInTime_of_computableInO_polySpace hred (polySpace_bound E)

end Cslib.Complexity.OV
