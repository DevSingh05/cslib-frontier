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
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListMax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared streaming and hardness-transfer infrastructure for Orthogonal Vectors reductions

This module collects reusable infrastructure for fine-grained reductions from Orthogonal Vectors
(`Cslib.Complexity.OV`), shared by LCS
(`CslibFrontier.Computability.Complexity.FineGrained.LCSHardness`) and Edit Distance
(`CslibFrontier.Computability.Complexity.FineGrained.Web.OVToEditDistance`):

1. **Uniform-dimension vector padding (`Cslib.Complexity.OV.padVec`)**: pads or truncates a bit
   vector to a target dimension `d` while preserving coordinatewise orthogonality whenever the
   input vectors have length at most `d`.
2. **Size and encoding-length bounds for `OVInstance`**: bounds `p.left.length`, `p.right.length`,
   `OV.dim p`, and `(encOV p).length` atop `OV.length_encOV_le`.
3. **Reusable `MultiTapeTM` unary, streaming, and binary-threshold combinators**:
   * `OV.computableInO_lenA`, `OV.computableInO_lenB`, `OV.computableInO_isEmpty`,
     `OV.computableInO_dim`, `OV.computableInO_unaryAdd`, `OV.computableInO_unarySub`,
     `OV.computableInO_repeatWord`, `OV.computableInO_repeatConst`,
     `OV.computableInO_repSymLinear`, `OV.computableInO_mapBitsConst`,
     `OV.computableInO_undelimitSnd`, `OV.computableInO_streamBitsList`,
     `OV.computableInO_of_ovStatsBin`.
   * `OV.computableInO_listAppend_polyDim`, `OV.exists_computableInO_of_dim`,
     `OV.exists_computableInO_repBlock`, `OV.exists_computableInO_streamOV`: evaluate
     `OV.dim`-dependent blocks, repeat blocks, and stream polynomial-time per-vector emitters
     across a side of an `OVInstance` in time `O((N + 1) * (d + 1) ^ E)`.
4. **Generic `OVH` and word-RAM transfers**:
   * `OV.decidableInTimeO_of_reduction`: transfers any `L ^ (2 - ε)` decider across a reduction
     running in `ComputableInOWithOutput` time and space `O((N + 1) * (d + 1) ^ E)` to a
     strongly subquadratic `OV` decider.
   * `OV.not_decidableInTimeO_of_OVH_reduction`: conditional `OVH` lower bound in encoding-length
     parameterization (deriving the output-length bound directly from `ComputableInOWithOutput`).
   * `OV.computesListInTime_of_reduction`: lifts any such reduction to a fixed `Basis.additive`
     word-RAM program at logarithmic word size via
     `Cslib.WordRAM.computesListInTime_of_computableInO_polySpace`.

## Scope and hypothesis status

`OVH` (`Cslib.Complexity.OVH`, [Williams2005]) is stated in its moderate-dimension form
(`N ^ (2 - ε) * (d + 1) ^ e`). Fixed-width `SETH` is refuted on the repository's native machines
(`Cslib.Complexity.CountingNativeEndpoint.not_SETH`), so `OVH` is used directly and
`OV.decidableInTimeO_of_reduction` is unconditional.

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
@[simp]
theorem padVec_length (d : ℕ) (u : List Bool) : (padVec d u).length = d := by
  simp only [padVec, List.length_append, List.length_take, List.length_replicate]
  omega

private theorem padVec_getD (d : ℕ) (u : List Bool) {i : ℕ} (hi : i < d) :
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

/-- Padding preserves orthogonality unconditionally (padding appends `false` entries). -/
theorem orthogonal_padVec (d : ℕ) {u v : List Bool} (h : OV.Orthogonal u v) :
    OV.Orthogonal (padVec d u) (padVec d v) := fun i => by
  by_cases hi : i < d
  · simpa only [padVec_getD d u hi, padVec_getD d v hi] using h i
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [padVec_length]; omega)]
    rfl

/-- Padding vectors when the first vector has length at most `d` preserves orthogonality. -/
theorem orthogonal_padVec_iff {d : ℕ} {u v : List Bool} (hu : u.length ≤ d) :
    OV.Orthogonal (padVec d u) (padVec d v) ↔ OV.Orthogonal u v := by
  refine ⟨fun h i => ?_, orthogonal_padVec d⟩
  by_cases hi : i < d
  · simpa only [padVec_getD d u hi, padVec_getD d v hi] using h i
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-! ### 2. Size and encoding-length bounds for `OVInstance` -/

/-- The left vector count is bounded by the encoded length of `p`. -/
theorem left_length_le_encOV (p : OVInstance) : p.left.length ≤ (encOV p).length := by
  have h := length_le_length_encList encBits p.left
  enc_len [encOV_apply, encOVFields]

/-- The right vector count is bounded by the encoded length of `p`. -/
theorem right_length_le_encOV (p : OVInstance) : p.right.length ≤ (encOV p).length := by
  have h := length_le_length_encList encBits p.right
  enc_len [encOV_apply, encOVFields]

private theorem dim_le_encOV (p : OVInstance) : OV.dim p ≤ (encOV p).length := by
  simp only [OV.dim, listMax_append, encOV_apply, encOVFields, length_encProd]
  have hL : listMax List.length p.left ≤ (encList encBits p.left).length := by
    simpa only [encBits_apply] using listMax_enc_le_encList encBits p.left
  have hR : listMax List.length p.right ≤ (encList encBits p.right).length := by
    simpa only [encBits_apply] using listMax_enc_le_encList encBits p.right
  omega

/-- Every vector in `p.left` has length at most `OV.dim p`. -/
theorem length_le_dim_of_mem_left {p : OVInstance} {u : List Bool} (hu : u ∈ p.left) :
    u.length ≤ OV.dim p :=
  le_listMax (f := List.length) (List.mem_append_left p.right hu)

/-- The maximum left-vector length is at most `OV.dim p`. -/
theorem listMax_left_le_dim (p : OVInstance) : listMax List.length p.left ≤ OV.dim p :=
  listMax_le fun _ hv => le_listMax (f := List.length) (List.mem_append_left p.right hv)

/-- The maximum right-vector length is at most `OV.dim p`. -/
theorem listMax_right_le_dim (p : OVInstance) : listMax List.length p.right ≤ OV.dim p :=
  listMax_le fun _ hv => le_listMax (f := List.length) (List.mem_append_right p.left hv)

/-- `OV.dim p + 1` is bounded by `(|p.left| + |p.right|) * (OV.dim p + 1) + 1`. -/
theorem dim_add_one_le_mul_add_one (p : OVInstance) :
    OV.dim p + 1 ≤ (p.left.length + p.right.length) * (OV.dim p + 1) + 1 := by
  rcases Nat.eq_zero_or_pos (p.left.length + p.right.length) with h0 | hpos
  · have hp1 : p.left = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hp2 : p.right = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [OV.dim, hp1, hp2, listMax]
  · exact (Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_succ _)

/-- Both side counts and `OV.dim p` are bounded by `(|p.left| + |p.right|) * (OV.dim p + 1)`. -/
theorem left_right_dim_le_mul (p : OVInstance) :
    p.left.length ≤ (p.left.length + p.right.length) * (OV.dim p + 1) ∧
    p.right.length ≤ (p.left.length + p.right.length) * (OV.dim p + 1) ∧
    OV.dim p ≤ (p.left.length + p.right.length) * (OV.dim p + 1) := by
  have hd := dim_add_one_le_mul_add_one p
  exact ⟨by nlinarith, by nlinarith, by omega⟩

/-- Bound `(encOV p).length` by `4 * ((N + 1) * (d + 1) ^ E) + 1` whenever `1 ≤ E`. -/
theorem length_encOV_le_polyDim (p : OVInstance) {E : ℕ} (hE : 1 ≤ E) :
    (encOV p).length ≤ 4 * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) + 1 := by
  have h0 := OV.length_encOV_le p
  rw [Nat.mul_assoc] at h0
  have h1 : OV.dim p + 1 ≤ (OV.dim p + 1) ^ E := Nat.le_self_pow (by omega) _
  have h2 : (p.left.length + p.right.length) * (OV.dim p + 1) ≤
      (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E :=
    Nat.mul_le_mul (by omega) h1
  omega

private theorem ov_count_le_polyDim {x c : ℕ} (p : OVInstance)
    (hx : x ≤ c * ((encOV p).length + 1)) :
    x + 1 ≤ (6 * c + 1) * ((p.left.length + p.right.length + 1) * (OV.dim p + 1)) := by
  have henc := OV.length_encOV_le p
  have hM1 : 1 ≤ (p.left.length + p.right.length + 1) * (OV.dim p + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hle : (p.left.length + p.right.length) * (OV.dim p + 1) ≤
      (p.left.length + p.right.length + 1) * (OV.dim p + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  nlinarith

private theorem ov_base_le_polyDim (p : OVInstance) {E : ℕ} (hE : 1 ≤ E) :
    (encOV p).length ≤ 4 * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) + 1 ∧
    (p.left.length + p.right.length) * (OV.dim p + 1) ≤
      (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E :=
  ⟨length_encOV_le_polyDim p hE,
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_self_pow (by omega) _)⟩

private theorem polySpace_bound (E : ℕ) (p : OVInstance) :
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

/-! ### 3. Reusable `MultiTapeTM` unary, streaming, and polynomial-time building blocks -/

/-- Compute `p.left.length` in unary in linear time `O(|encOV p|)`. -/
theorem computableInO_lenA :
    ComputableInOWithOutput (fun p : OVInstance => p.left.length) encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
  ((ComputableInOWithOutput.listLengthUnary encBits).comp encOV_left_inO).mono 2
    (fun p => by enc_len [encOV_apply, encOVFields])
    (fun p => by enc_len [encOV_apply, encOVFields])

/-- Compute `p.right.length` in unary in linear time `O(|encOV p|)`. -/
theorem computableInO_lenB :
    ComputableInOWithOutput (fun p : OVInstance => p.right.length) encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
  ((ComputableInOWithOutput.listLengthUnary encBits).comp encOV_right_inO).mono 2
    (fun p => by enc_len [encOV_apply, encOVFields])
    (fun p => by enc_len [encOV_apply, encOVFields])

/-- Test whether `p.left` or `p.right` is empty in linear time `O(|encOV p|)`. -/
theorem computableInO_isEmpty :
    ComputableInOWithOutput (fun p : OVInstance => p.left.isEmpty || p.right.isEmpty) encOV encBool
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
  (ComputableInOWithOutput.or' (ComputableInOWithOutput.isEmpty' encOV_left_inO)
    (ComputableInOWithOutput.isEmpty' encOV_right_inO)).mono 4
    (fun p => by enc_len [encOV_apply, encOVFields])
    (fun p => by enc_len [encOV_apply, encOVFields])

/-- Unary addition of two `OVInstance → ℕ` computations via `ComputableInOWithOutput.append`. -/
theorem computableInO_unaryAdd {f g : OVInstance → ℕ} {Tf Tg : OVInstance → ℕ}
    (hf : ComputableInOWithOutput f encOV encUnary Tf Tf)
    (hg : ComputableInOWithOutput g encOV encUnary Tg Tg) :
    ComputableInOWithOutput (fun p => f p + g p) encOV encUnary
      (fun p => Tf p + Tg p) (fun p => Tf p + Tg p) :=
  (hf.append (g := fun p => f p + g p) hg fun _ => by
    simp only [encUnary_apply, List.replicate_add]).mono 2
    (fun _ => by omega) (fun _ => by omega)

private theorem computableInO_unaryZip {f : ℕ × ℕ → ℕ} (z : ZipTransducer Unit)
    (hz : ∀ p : ℕ × ℕ, encUnary (f p) = z.run z.q₀ (encUnary p.1) (encUnary p.2))
    (hout : ∀ p : ℕ × ℕ, f p ≤ p.1 + p.2) :
    ComputableInOWithOutput f (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  have hts := z.computableInTimeAndSpace hz
  refine ComputableInOWithOutput.of_bounds hts 6 (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · enc_len
  · enc_len
  · rw [encUnary_apply, List.length_replicate]; exact (hout p).trans (by omega)

private def unarySubZip : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some _, none) => ((), [true])
    | _ => ((), [])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem run_unarySubZip (a b : ℕ) :
    unarySubZip.run () (encUnary a) (encUnary b) = encUnary (a - b) := by
  have hfin : unarySubZip.final () = [] := rfl
  have hnc : unarySubZip.step () (none, some true) = ((), []) := rfl
  have hcn : unarySubZip.step () (some true, none) = ((), [true]) := rfl
  have hcc : unarySubZip.step () (some true, some true) = ((), []) := rfl
  induction a generalizing b with
  | zero =>
    induction b with
    | zero =>
      simp only [encUnary_apply, List.replicate_zero, ZipTransducer.run_nil_nil, hfin,
        Nat.zero_sub]
    | succ b ih =>
      simp only [encUnary_apply, List.replicate_zero, List.replicate_succ,
        ZipTransducer.run_nil_cons, hnc, List.nil_append, Nat.zero_sub] at ih ⊢
      exact ih
  | succ a ih =>
    cases b with
    | zero =>
      simp only [encUnary_apply, List.replicate_succ, List.replicate_zero,
        ZipTransducer.run_cons_nil, hcn, Nat.sub_zero, List.singleton_append]
      exact congrArg (true :: ·)
        (by simpa only [encUnary_apply, List.replicate_zero, Nat.sub_zero] using ih 0)
    | succ b =>
      simp only [encUnary_apply, List.replicate_succ, ZipTransducer.run_cons_cons, hcc,
        List.nil_append, Nat.succ_sub_succ]
      exact ih b

/-- Linear-time unary subtraction via 1-state `ZipTransducer`. -/
theorem computableInO_unarySub :
    ComputableInOWithOutput (fun p : ℕ × ℕ => p.1 - p.2) (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  computableInO_unaryZip unarySubZip (fun p => (run_unarySubZip p.1 p.2).symm)
    fun p => Nat.sub_le_of_le_add (by omega)

private def unaryMaxZip : ZipTransducer Unit where
  q₀ := ()
  step _
    | (none, none) => ((), [])
    | _ => ((), [true])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem run_unaryMaxZip (a b : ℕ) :
    unaryMaxZip.run () (encUnary a) (encUnary b) = encUnary (max a b) := by
  have hfin : unaryMaxZip.final () = [] := rfl
  have hnc : unaryMaxZip.step () (none, some true) = ((), [true]) := rfl
  have hcn : unaryMaxZip.step () (some true, none) = ((), [true]) := rfl
  have hcc : unaryMaxZip.step () (some true, some true) = ((), [true]) := rfl
  induction a generalizing b with
  | zero =>
    induction b with
    | zero =>
      simp only [encUnary_apply, List.replicate_zero, ZipTransducer.run_nil_nil, hfin, max_self]
    | succ b ih =>
      simp only [encUnary_apply, List.replicate_zero, List.replicate_succ,
        ZipTransducer.run_nil_cons, hnc, List.singleton_append, Nat.zero_max]
      exact congrArg (true :: ·)
        (by simpa only [encUnary_apply, List.replicate_zero, Nat.zero_max] using ih)
  | succ a ih =>
    cases b with
    | zero =>
      simp only [encUnary_apply, List.replicate_succ, List.replicate_zero,
        ZipTransducer.run_cons_nil, hcn, Nat.max_zero, List.singleton_append]
      exact congrArg (true :: ·)
        (by simpa only [encUnary_apply, List.replicate_zero, Nat.max_zero] using ih 0)
    | succ b =>
      simp only [encUnary_apply, List.replicate_succ, ZipTransducer.run_cons_cons, hcc,
        List.singleton_append, Nat.succ_max_succ]
      exact congrArg (true :: ·) (ih b)

private theorem computableInO_unaryMax :
    ComputableInOWithOutput (fun p : ℕ × ℕ => max p.1 p.2) (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  computableInO_unaryZip unaryMaxZip (fun p => (run_unaryMaxZip p.1 p.2).symm)
    fun p => max_le (by omega) (by omega)

/-- Repeat a runtime bit-word `w` `k` times in `O(k * (w.length + 1) + w.length)` time using
`iterate_unary_stream_sum`. -/
theorem computableInO_repeatWord :
    ComputableInOWithOutput (fun p : List Bool × ℕ => (List.replicate p.2 p.1).flatten)
      (encProd encBits encUnary) encBits
      (fun p => p.2 * (p.1.length + 1) + p.1.length)
      (fun p => p.2 * (p.1.length + 1) + p.1.length) := by
  have hid := computableInTimeAndSpace_id (enc := encBits)
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := List Bool)
    (encIn := encBits) (encOut := encBits) []
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hid hid hF
    (R := fun p _ => 4 * p.1.length + 3) (Q := fun _ => 0) (B := fun p => p.1.length)
    (fun p i _ => by simp only [Function.iterate_id, encBits_apply, id_eq]; omega)
    (fun _ _ _ => le_rfl)
    (fun p _ _ => by simp only [Function.iterate_id, encBits_apply, id_eq]; rfl)
  have heq (p : List Bool × ℕ) :
      ((List.range p.2).map fun i => id (id^[i] p.1)).flatten ++
        Function.const (List Bool) [] (id^[p.2] p.1) =
        (List.replicate p.2 p.1).flatten := by
    simp only [id_eq, Function.iterate_id, Function.const_apply, List.append_nil,
      List.map_const', List.length_range]
  exact (ComputableInOWithOutput.of_bounds h (c * (cF + 6) + 1)
    (fun p => by
      set U := p.2 * (p.1.length + 1) + p.1.length + 1
      have hcF : cF ≤ cF * U := Nat.le_mul_of_pos_right cF (by omega)
      have h0 : p.2 * (4 * p.1.length + 3) + p.1.length + 1 ≤ 6 * U := by
        dsimp only [U]; nlinarith
      have h1 : cF + ∑ i ∈ Finset.range p.2, (4 * p.1.length + 3) + p.1.length + 1 ≤
          (cF + 6) * U := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact (by omega : cF + p.2 * (4 * p.1.length + 3) + p.1.length + 1 ≤
          cF * U + 6 * U).trans_eq (by ring)
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun p => by
      set U := p.2 * (p.1.length + 1) + p.1.length + 1
      have h1 : 0 + 0 + p.1.length + 1 ≤ (cF + 6) * U :=
        (by dsimp only [U]; omega : 0 + 0 + p.1.length + 1 ≤ U).trans
          (Nat.le_mul_of_pos_left U (by omega))
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun p => by
      rw [encBits_apply, heq p, List.length_flatten, List.map_replicate, List.sum_replicate,
        smul_eq_mul]
      have h1 : p.2 * p.1.length ≤ 1 * (p.2 * (p.1.length + 1) + p.1.length + 1) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)))).of_enc_eq
    fun p => by simp only [heq p]

/-- Repeat a fixed constant bit-word `w` `m` times in `O(m + 1)` time. -/
theorem computableInO_repeatConst (w : List Bool) :
    ComputableInOWithOutput (fun m : ℕ => (List.replicate m w).flatten) encUnary encBits
      (fun m => m) (fun m => m) := by
  refine (computableInO_repeatWord.comp
    ((ComputableInOWithOutput.const (encIn := encUnary) (encMid := encBits) w).prod
      (ComputableInOWithOutput.of_eq fun _ => rfl))).mono (w.length + 4) (fun m => ?_) (fun m => ?_)
  all_goals
    simp only [encUnary_apply, List.length_replicate]
    nlinarith

/-- Replicating a flattened `a`-fold repetition `d` times equals flattening `a * d` repetitions. -/
theorem flatten_replicate_flatten (d a : ℕ) (w : List Bool) :
    (List.replicate d (List.replicate a w).flatten).flatten =
      (List.replicate (a * d) w).flatten := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm (a * d) a,
      List.replicate_add, List.flatten_append]

/-- Emit `List.replicate (a * d + b) c` under `encList encA` in linear time and space `O(d + 1)`
from unary `d`. -/
theorem computableInO_repSymLinear {α : Type} (encA : α ↪ List Bool) (c : α) (a b : ℕ) :
    ComputableInOWithOutput (fun d : ℕ => List.replicate (a * d + b) c) encUnary (encList encA)
      (fun d => d) (fun d => d) :=
  ((computableInO_repeatConst (List.replicate a (delimit (encA c))).flatten).append
    (ComputableInOWithOutput.const (List.replicate b (delimit (encA c))).flatten)
    (fun d => by
      rw [encBits_apply, encBits_apply, encList_replicate, List.replicate_add,
        List.flatten_append, flatten_replicate_flatten])).mono 2
    (fun _ => by enc_len) (fun _ => by enc_len)

/-- Stream a bit list `u`, replacing each bit with constant multi-bit word `wF` or `wT`
in linear time `O(u.length + 1)`. -/
theorem computableInO_mapBitsConst (wF wT : List Bool) :
    ComputableInOWithOutput
      (fun u : List Bool => u.flatMap fun b => if b then wT else wF) encBits encBits
      (fun u => u.length) (fun u => u.length) := by
  let encU : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  have hlenU (u : Unit) : (encU u).length = 0 := rfl
  obtain ⟨cI, hI⟩ := computableInTimeAndSpace_of_const (α := List Bool) (encIn := encBits)
    (encOut := encU) ()
  obtain ⟨cN, hN⟩ := computableInTimeAndSpace_of_const (α := Unit × Bool)
    (encIn := encProd encU encBool) (encOut := encU) ()
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_finite (encIn := encProd encU encBool)
    (encOut := encBits) (fun p : Unit × Bool => if p.2 then wT else wF)
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := Unit) (encIn := encU)
    (encOut := encBits) []
  let reader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.streamFold reader (fun b => [b])
    (fun _ => List.cons_ne_nil _ _) (fun _ _ => by simp [reader, InputReader.read])
    (encA := encBool) id (fun _ => by simp) hI hN hE hF
    (g := fun u : List Bool => u.flatMap fun b => if b then wT else wF)
    (fun u => by
      dsimp only [Function.const_apply, id_eq]
      rw [encBits_apply, encBits_apply, List.append_nil]
      induction u with
      | nil => rfl
      | cons b u ih =>
        simp only [streamEmit, Function.const_apply, List.flatMap_cons, encBits_apply, ih])
    (tMax := fun _ => cN + cE) (sMax := fun _ => 0) (lMax := fun _ => 1)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ => by simp only [hlenU]; omega)
    (fun _ _ _ => le_rfl)
  exact ComputableInOWithOutput.of_bounds h (c * (cI + cF + cN + cE + 6) + max wF.length wT.length)
    (fun u => by
      have h1 : cI + cF + (encBits u).length + (id u).length * (cN + cE + 1 + 1) + 1 + 1 ≤
          (cI + cF + cN + cE + 6) * (u.length + 1) := by
        rw [encBits_apply, id_eq]
        nlinarith
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun u => by
      have h1 : 0 + 0 + 0 + 1 + 1 ≤ (cI + cF + cN + cE + 6) * (u.length + 1) := by nlinarith
      exact ((Nat.mul_le_mul_left c h1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun u => by
      have hl : (u.flatMap fun b => if b then wT else wF).length ≤
          u.length * max wF.length wT.length := by
        rw [List.length_flatMap]
        simpa only [List.length_map, smul_eq_mul] using
          List.sum_le_length_nsmul (u.map fun b => (if b then wT else wF).length)
            (max wF.length wT.length) fun _ h => by
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
              cases b <;> simp
      rw [encBits_apply]
      have h1 : u.length * max wF.length wT.length ≤ max wF.length wT.length * (u.length + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact hl.trans (h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))

/-- Undelimit the second component of `(s, u)` under `encProd encS (encDelimited encBits)` in
linear time. -/
theorem computableInO_undelimitSnd {S : Type} (encS : S ↪ List Bool) :
    ComputableInOWithOutput (fun q : S × List Bool => q.2)
      (encProd encS (encDelimited encBits)) encBits
      (fun q => (encProd encS (encDelimited encBits) q).length)
      (fun q => (encProd encS (encDelimited encBits) q).length) :=
  (ComputableInOWithOutput.undelimit'
    ((ComputableInOWithOutput.snd encS (encDelimited encBits)).of_enc_eq
    (encC := encBits) (g := fun q => delimit q.2) fun _ => by simp)).of_enc_eq
    fun _ => by simp [undelimit_delimit]

/-- Unified streaming fold over `(s, l : S × List (List Bool))` with monotone state-size bound
`bound (streamState y.1 next y.2 j) ≤ bound y.1 + listMax List.length y.2`, linear-time/space
`next`, `emit`, and `finish`. -/
theorem computableInO_streamBitsList {S φ ω : Type} (encS : S ↪ List Bool)
    (encF : φ ↪ List Bool) (encOut : ω ↪ List Bool) (bound : S → ℕ)
    (hSlen : ∀ s, (encS s).length ≤ bound s + 4)
    (next : S × List Bool → S) (emit : S × List Bool → List Bool) (finish : S → φ)
    (g : S × List (List Bool) → ω)
    (hbound : ∀ s l j, bound (streamState s next l j) ≤ bound s + listMax List.length l)
    (hnextO : ComputableInOWithOutput next (encProd encS (encDelimited encBits)) encS
      (fun q => bound q.1 + q.2.length) (fun q => bound q.1 + q.2.length))
    (hemitO : ComputableInOWithOutput emit (encProd encS (encDelimited encBits)) encBits
      (fun q => bound q.1 + q.2.length) (fun q => bound q.1 + q.2.length))
    (hfinishO : ComputableInOWithOutput finish encS encF bound bound)
    (hg : ∀ y, encOut (g y) =
      streamEmit next emit y.1 y.2 ++ encF (finish (streamState y.1 next y.2 y.2.length))) :
    ComputableInOWithOutput g (encProd encS (encList encBits)) encOut
      (fun y => y.2.length * (bound y.1 + listMax List.length y.2 + 1) +
        (encList encBits y.2).length + bound y.1)
      (fun y => y.2.length * (bound y.1 + listMax List.length y.2 + 1) +
        (encList encBits y.2).length + bound y.1) := by
  let encA : List Bool ↪ List Bool := encDelimited encBits
  obtain ⟨cN, hN, _⟩ := hnextO
  obtain ⟨cE, hE, _⟩ := hemitO
  obtain ⟨cF, hF, _⟩ := hfinishO
  let K (y : S × List (List Bool)) := bound y.1 + listMax List.length y.2 + 1
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (encA := encA) (encS := encS) (encE := encBits) (encF := encF)
    (encIn := encProd encS (encList encBits)) (encOut := encOut)
    rawFrameReader delimit (fun _ => by simp [delimit]) read_rawFrameReader
    Prod.fst Prod.snd (fun _ => rfl) hN hE hF hg
    (roundCost := fun y _ => (2 * cN + 2 * cE + 14) * K y)
    (sMax := fun y => (2 * cN + 2 * cE) * K y) (lMax := fun y => 2 * K y + 2)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      have hb0 := hbound y.1 y.2 j
      have hb1 := hbound y.1 y.2 (j + 1)
      have h0 := hSlen (streamState y.1 next y.2 j)
      have h1 := hSlen (streamState y.1 next y.2 (j + 1))
      simp only [encA, encDelimited_apply, length_delimit, encBits_apply, K]
      nlinarith)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      have hb0 := hbound y.1 y.2 j
      dsimp only [K]
      nlinarith)
    (fun y j _ => by
      have hb0 := hbound y.1 y.2 j
      have h0 := hSlen (streamState y.1 next y.2 j)
      dsimp only [K]
      omega)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encA, encDelimited_apply, length_delimit, encBits_apply, K]
      omega)
  set C := 2 * cN + 2 * cE + cF + 28
  have hbd (y : S × List (List Bool)) :
      cF * (bound (streamState y.1 next y.2 y.2.length) + 1) +
        (encProd encS (encList encBits) y).length +
        (∑ _i ∈ Finset.range y.2.length, (2 * cN + 2 * cE + 14) * K y) + (2 * K y + 2) + 1 ≤
        C * (y.2.length * K y + (encList encBits y.2).length + bound y.1 + 1) ∧
      cF * (bound (streamState y.1 next y.2 y.2.length) + 1) +
        (2 * cN + 2 * cE) * K y + (2 * K y + 2) + 1 ≤
        C * (y.2.length * K y + (encList encBits y.2).length + bound y.1 + 1) := by
    have hml : listMax List.length y.2 ≤ (encList encBits y.2).length := by
      simpa only [encBits_apply] using listMax_enc_le_encList encBits y.2
    have hsl := hSlen y.1
    have hbf := hbound y.1 y.2 y.2.length
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, length_encProd]
    have hsum : y.2.length * ((2 * cN + 2 * cE + 14) * K y) ≤ C * (y.2.length * K y) := by
      rw [← Nat.mul_assoc, Nat.mul_comm y.2.length, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hrhs : C * (y.2.length * K y + (encList encBits y.2).length + bound y.1 + 1) =
        C * (y.2.length * K y) + C * ((encList encBits y.2).length + bound y.1 + 1) := by ring
    rw [hrhs]
    dsimp only [K, C] at hsum ⊢
    exact ⟨by nlinarith,
      (by nlinarith : _ ≤ _ * ((encList encBits y.2).length + bound y.1 + 1)).trans
        (Nat.le_add_left _ _)⟩
  exact ComputableInOWithOutput.of_bounds h (c * C)
    (fun y => (Nat.mul_le_mul_left c (hbd y).1).trans_eq (Nat.mul_assoc _ _ _).symm)
    (fun y => (Nat.mul_le_mul_left c (hbd y).2).trans_eq (Nat.mul_assoc _ _ _).symm)
    (fun y => (let ⟨_, _, _, _, htm⟩ := h; (htm y).length_output_le).trans
      ((Nat.mul_le_mul_left c (hbd y).1).trans_eq (Nat.mul_assoc _ _ _).symm))

private theorem computableInO_listMaxLengthUnary :
    ComputableInOWithOutput (listMax List.length : List (List Bool) → ℕ) (encList encBits) encUnary
      (fun l => l.length * (listMax List.length l + 1) + (encList encBits l).length)
      (fun l => l.length * (listMax List.length l + 1) + (encList encBits l).length) := by
  let encA : List Bool ↪ List Bool := encDelimited encBits
  have hstepO : ComputableInOWithOutput (fun q : ℕ × List Bool => max q.1 q.2.length)
      (encProd encUnary encA) encUnary
      (fun q => q.1 + q.2.length) (fun q => q.1 + q.2.length) :=
    (computableInO_unaryMax.comp ((ComputableInOWithOutput.fst encUnary encA).prod
      (ComputableInOWithOutput.bitsLengthUnary' (computableInO_undelimitSnd encUnary)))).mono 12
      (fun q => by enc_len [encA, encDelimited_apply, length_delimit])
      (fun q => by enc_len [encA, encDelimited_apply, length_delimit])
  have hemitO : ComputableInOWithOutput (fun _ : ℕ × List Bool => ([] : List Bool))
      (encProd encUnary encA) encBits
      (fun q => q.1 + q.2.length) (fun q => q.1 + q.2.length) :=
    (ComputableInOWithOutput.const ([] : List Bool)).mono 4
      (fun q => by enc_len [encA, encDelimited_apply, length_delimit])
      (fun q => by enc_len [encA, encDelimited_apply, length_delimit])
  have hwrap := computableInO_streamBitsList encUnary encUnary encUnary id
    (fun s => by enc_len [id_eq]) (fun q => max q.1 q.2.length) (fun _ => []) id
    (fun x : ℕ × List (List Bool) => max x.1 (listMax List.length x.2))
    (fun s l j => by
      rw [streamState, foldl_max_eq_listMax, id_eq, id_eq]
      exact (max_le (le_max_left _ _)
        ((listMax_le fun v hv => le_listMax (List.mem_of_mem_take hv)).trans
          (le_max_right _ _))).trans (by omega))
    hstepO hemitO ((ComputableInOWithOutput.of_eq (encIn := encUnary) fun _ => rfl).mono 1
      (fun _ => by enc_len [id_eq]) (fun _ => by enc_len [id_eq]))
    (fun x => by
      rw [streamEmit_const_nil, List.nil_append, id_eq, streamState, List.take_length,
        foldl_max_eq_listMax])
  have hpair : ComputableInOWithOutput (fun l : List (List Bool) => (0, l)) (encList encBits)
      (encProd encUnary (encList encBits))
      (fun l => (encList encBits l).length) (fun l => (encList encBits l).length) :=
    ((ComputableInOWithOutput.const (encMid := encUnary) 0).prod
      (ComputableInOWithOutput.of_eq fun _ => rfl)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  exact ((hwrap.comp hpair).mono 4
    (fun l => by simp only [id_eq, Nat.zero_add]; omega)
    (fun l => by simp only [id_eq, Nat.zero_add]; omega)).of_enc_eq fun _ => by simp

/-- Compute `OV.dim p` in unary in linear time `O((|p.left| + |p.right|) * (OV.dim p + 1))`. -/
theorem computableInO_dim :
    ComputableInOWithOutput OV.dim encOV encUnary
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) := by
  have happ : ComputableInOWithOutput (fun p : OVInstance => p.left ++ p.right)
      encOV (encList encBits) (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    (encOV_left_inO.append encOV_right_inO fun p => encList_append encBits p.left p.right).mono 2
      (fun _ => by omega) (fun _ => by omega)
  refine (computableInO_listMaxLengthUnary.comp happ).mono 10 (fun p => ?_) (fun p => ?_)
  all_goals
    have hL := OV.length_encOV_le p
    rw [Nat.mul_assoc] at hL
    have hdim : listMax List.length (p.left ++ p.right) = OV.dim p := rfl
    have henc : (encList encBits (p.left ++ p.right)).length ≤ (encOV p).length := by
      rw [encList_append, List.length_append]
      enc_len [encOV_apply, encOVFields]
    simp only [hdim, List.length_append]
    omega

/-- Evaluate a polynomial-time binary function of `((|p.left|, |p.right|), OV.dim p)` in linear
time `O((|p.left| + |p.right|) * (OV.dim p + 1))`. -/
theorem computableInO_of_ovStatsBin {f : (ℕ × ℕ) × ℕ → ℕ}
    (hf : ComputableInPolyTime f (encProd (encProd encNat encNat) encNat) encNat) :
    ComputableInOWithOutput (fun p : OVInstance => f ((p.left.length, p.right.length), OV.dim p))
      encOV encNat
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) := by
  let encT := encProd (encProd encNat encNat) encNat
  obtain ⟨k, hk⟩ := hf.exists_computableInO_pow
  obtain ⟨Kk, hKk⟩ := exists_pow_length_encNat_le k
  have hside_bin {side : OVInstance → List (List Bool)}
      (hside : ComputableInOWithOutput side encOV (encList encBits)
        (fun p => (encOV p).length) (fun p => (encOV p).length))
      (hle : ∀ p, (encList encBits (side p)).length ≤ (encOV p).length) :
      ComputableInOWithOutput (fun p : OVInstance => (side p).length) encOV encNat
        (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
        (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) := by
    refine ((ComputableInOWithOutput.listLengthBin encBits).comp hside).mono 8
      (fun p => ?_) (fun p => ?_)
    all_goals
      have hL := OV.length_encOV_le p
      have hs := hle p
      rw [Nat.mul_assoc] at hL
      omega
  have hA_bin := hside_bin encOV_left_inO fun p => by enc_len [encOV_apply, encOVFields]
  have hB_bin := hside_bin encOV_right_inO fun p => by enc_len [encOV_apply, encOVFields]
  have hD_bin : ComputableInOWithOutput OV.dim encOV encNat
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
    (ComputableInOWithOutput.unaryToNat.comp computableInO_dim).mono 2
      (fun p => by have := (left_right_dim_le_mul p).2.2; omega)
      (fun p => by have := (left_right_dim_le_mul p).2.2; omega)
  refine (hk.comp ((hA_bin.prod hB_bin).prod hD_bin)).mono (6 + 2 * 7 ^ k * Kk)
    (fun p => ?_) (fun p => ?_)
  all_goals
    set M := (p.left.length + p.right.length) * (OV.dim p + 1)
    set s := p.left.length + p.right.length + OV.dim p
    have hle := left_right_dim_le_mul p
    have hNle : p.left.length + p.right.length ≤ M := by dsimp only [M]; nlinarith
    have hA : p.left.length.size ≤ s.size := Nat.size_le_size (by omega)
    have hB : p.right.length.size ≤ s.size := Nat.size_le_size (by omega)
    have hD : (OV.dim p).size ≤ s.size := Nat.size_le_size (by omega)
    have hlenT : (encT ((p.left.length, p.right.length), OV.dim p)).length + 1 ≤
        7 * ((encNat s).length + 1) := by enc_len [encT, length_encNat_eq_size]
    have hpow : ((encT ((p.left.length, p.right.length), OV.dim p)).length + 1) ^ k ≤
        2 * 7 ^ k * Kk * (M + 1) := by
      calc _ ≤ (7 * ((encNat s).length + 1)) ^ k := Nat.pow_le_pow_left hlenT k
        _ = 7 ^ k * ((encNat s).length + 1) ^ k := mul_pow _ _ _
        _ ≤ 7 ^ k * (Kk * (s + 1)) := Nat.mul_le_mul_left _ (hKk s)
        _ ≤ 7 ^ k * (Kk * (2 * (M + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * 7 ^ k * Kk * (M + 1) := by ring
    have hdist : (6 + 2 * 7 ^ k * Kk) * (M + 1) =
        6 * (M + 1) + 2 * 7 ^ k * Kk * (M + 1) := by ring
    dsimp only [encT] at hpow
    omega

/-- Pad a bit vector `u` to unary length `d` in polynomial time. -/
theorem computableInPolyTime_padVec :
    ComputableInPolyTime (fun q : ℕ × List Bool => padVec q.1 q.2)
      (encProd encUnary encBits) encBits := by
  polytime [padVec]

/-- Concatenate two `OVInstance → List β` computations under `encList encB` with
`(N + 1) * (d + 1) ^ E` budgets. -/
theorem computableInO_listAppend_polyDim {β : Type} {encB : β ↪ List Bool}
    {f g : OVInstance → List β} {E₁ E₂ : ℕ}
    (hf : ComputableInOWithOutput f encOV (encList encB)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₁)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₁))
    (hg : ComputableInOWithOutput g encOV (encList encB)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₂)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E₂)) :
    ComputableInOWithOutput (fun p => f p ++ g p) encOV (encList encB)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ max E₁ E₂)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ max E₁ E₂) := by
  refine (ComputableInOWithOutput.listAppend' hf hg).mono 2 (fun p => ?_) (fun p => ?_)
  all_goals
    have h1 := Nat.mul_le_mul_left (p.left.length + p.right.length + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (le_max_left E₁ E₂))
    have h2 := Nat.mul_le_mul_left (p.left.length + p.right.length + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (le_max_right E₁ E₂))
    omega

/-- Evaluate a polynomial-time `ℕ → β` function at `OV.dim p` in time
`O((N + 1) * (d + 1) ^ E)`. -/
theorem exists_computableInO_of_dim {β : Type} {encB : β ↪ List Bool} {g : ℕ → β}
    (hg : ComputableInPolyTime g encUnary encB) :
    ∃ E : ℕ, ComputableInOWithOutput (fun p : OVInstance => g (OV.dim p)) encOV encB
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Eg, hgO⟩ := hg.exists_computableInO_pow
  set E := max 1 Eg
  refine ⟨E, (hgO.comp computableInO_dim).mono 2 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have h1 : (p.left.length + p.right.length) * (OV.dim p + 1) ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E :=
      Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _)
    have h2 : ((encUnary (OV.dim p)).length + 1) ^ Eg ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E := by
      rw [encUnary_apply, List.length_replicate]
      exact (Nat.pow_le_pow_right (by omega : 1 ≤ OV.dim p + 1) (le_max_right 1 Eg)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [E] at h1 h2 ⊢
    omega

/-- Repeat a polynomial-time `OV.dim p`-dependent block `cnt p` times under `encList encB` in time
`O((N + 1) * (d + 1) ^ E)`. -/
theorem exists_computableInO_repBlock {β : Type} {encB : β ↪ List Bool}
    {cnt : OVInstance → ℕ}
    (hcnt : ComputableInOWithOutput cnt encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    {emit : ℕ → List β} (hemit : ComputableInPolyTime emit encUnary (encList encB)) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => (List.replicate (cnt p) (emit (OV.dim p))).flatten) encOV
      (encList encB)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Eb, hblockO⟩ := hemit.exists_computableInO_pow
  have ⟨cb, _, houtb⟩ := hblockO
  have ⟨cC, _, houtC⟩ := hcnt
  have hblock : ComputableInOWithOutput (fun p : OVInstance => encList encB (emit (OV.dim p)))
      encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1) + (OV.dim p + 1) ^ Eb)
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1) + (OV.dim p + 1) ^ Eb) :=
    ((hblockO.comp computableInO_dim).of_enc_eq (encC := encBits) fun _ => rfl).mono 2
      (fun _ => by enc_len) (fun _ => by enc_len)
  refine ⟨Eb + 1, ((computableInO_repeatWord.comp (hblock.prod hcnt)).of_enc_eq
    (encC := encList encB) (g := fun p => (List.replicate (cnt p) (emit (OV.dim p))).flatten)
    fun p => by rw [encBits_apply, encList_flatten_replicate]; rfl).mono
    (12 + (6 * cC + 1) * (2 * cb + 1) + 2 * cb) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    obtain ⟨henc, hdim⟩ := ov_base_le_polyDim p (by omega : 1 ≤ Eb + 1)
    have hcnt' := ov_count_le_polyDim p (by
      simpa only [encUnary_apply, List.length_replicate] using houtC p)
    have hbl : (encList encB (emit (OV.dim p))).length ≤ 2 * cb * (OV.dim p + 1) ^ Eb := by
      have h0 : (encList encB (emit (OV.dim p))).length ≤ cb * ((OV.dim p + 1) ^ Eb + 1) := by
        simpa only [encUnary_apply, List.length_replicate] using houtb (OV.dim p)
      have h1 : 1 ≤ (OV.dim p + 1) ^ Eb := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have hpow : (OV.dim p + 1) ^ Eb ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Eb + 1) :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ Eb)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hblM : (encList encB (emit (OV.dim p))).length ≤
        2 * cb * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Eb + 1)) :=
      hbl.trans (Nat.mul_le_mul_left _ hpow)
    have hprod : cnt p * ((encList encB (emit (OV.dim p))).length + 1) ≤
        (6 * cC + 1) * (2 * cb + 1) *
          ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Eb + 1)) :=
      (Nat.mul_le_mul (by omega : cnt p ≤ (6 * cC + 1) *
          ((p.left.length + p.right.length + 1) * (OV.dim p + 1)))
        (by have := Nat.one_le_pow Eb (OV.dim p + 1) (Nat.succ_pos _); nlinarith :
          (encList encB (emit (OV.dim p))).length + 1 ≤
            (2 * cb + 1) * (OV.dim p + 1) ^ Eb)).trans_eq (by ring)
    set M := (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Eb + 1)
    have hfin : (12 + (6 * cC + 1) * (2 * cb + 1) + 2 * cb) * (M + 1) =
        12 * M + 12 + (6 * cC + 1) * (2 * cb + 1) * M + 2 * cb * M +
          ((6 * cC + 1) * (2 * cb + 1) + 2 * cb) := by ring
    dsimp only [M] at hfin hpow hblM hprod ⊢
    omega

/-- Stream a polynomial-time `(OV.dim p, v) ↦ List β` block emitter across a side (`p.left` or
`p.right`) of an `OVInstance` in time `O((N + 1) * (d + 1) ^ E)` via
`Turing.MultiTapeTM.computableInO_streamFlatMapWith`. -/
theorem exists_computableInO_streamOV {β : Type} {encB : β ↪ List Bool}
    {side : OVInstance → List (List Bool)}
    (hmax : ∀ p, listMax List.length (side p) ≤ OV.dim p)
    (hside : ComputableInOWithOutput side encOV (encList encBits)
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    {emit : ℕ × List Bool → List β}
    (hemit : ComputableInPolyTime emit (encProd encUnary encBits) (encList encB)) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => (side p).flatMap fun v => emit (OV.dim p, v)) encOV (encList encB)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Es, hstream⟩ := computableInO_streamFlatMapWith emit hemit
  have ⟨cS, _, houtS⟩ := hside
  refine ⟨Es + 1, (hstream.comp (computableInO_dim.prod hside)).mono
    (14 + 6 * cS + (6 * cS + 1) * 2 ^ Es) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    obtain ⟨henc, hdim⟩ := ov_base_le_polyDim p (by omega : 1 ≤ Es + 1)
    have hlen := ov_count_le_polyDim p
      ((length_le_length_encList encBits (side p)).trans (houtS p))
    have hsideEnc := ov_count_le_polyDim p (houtS p)
    have hM1_le : (p.left.length + p.right.length + 1) * (OV.dim p + 1) ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    have hd_le : OV.dim p + 1 ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1) :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hst : (encStateStream encUnary encBits (OV.dim p, side p)).length ≤
        2 * OV.dim p + 1 + (6 * cS + 1) *
          ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1)) := by
      have hmul := Nat.mul_le_mul_left (6 * cS + 1) hM1_le
      enc_len [encStateStream]
    have hEs : ((side p).length + 1) *
        ((encUnary (OV.dim p)).length + listMax (fun a => (encBits a).length) (side p) + 1) ^ Es ≤
        (6 * cS + 1) * 2 ^ Es *
          ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1)) := by
      have harg : (encUnary (OV.dim p)).length +
          listMax (fun a => (encBits a).length) (side p) + 1 ≤ 2 * (OV.dim p + 1) := by
        have hm : listMax (fun a : List Bool => a.length) (side p) ≤ OV.dim p := hmax p
        simp only [encUnary_apply, List.length_replicate, encBits_apply]
        omega
      exact (Nat.mul_le_mul hlen ((Nat.pow_le_pow_left harg Es).trans_eq (mul_pow _ _ _))).trans_eq
        (by ring)
    set M := (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1)
    have hfin : (14 + 6 * cS + (6 * cS + 1) * 2 ^ Es) * (M + 1) =
        13 * M + 14 + (6 * cS + 1) * M + (6 * cS + 1) * 2 ^ Es * M +
          (6 * cS + (6 * cS + 1) * 2 ^ Es) := by ring
    dsimp only [M] at hfin hst hd_le hEs ⊢
    omega

/-! ### 4. Generic `OVH` and word-RAM fine-grained hardness transfers -/

private theorem rpow_ovReduction_bound {L N d E C : ℕ} {r : ℝ} (hr_ge : 1 ≤ r) (hr_le : r ≤ 2)
    (hNd0 : N = 0 → d = 0) (hL : L ≤ C * ((N + 1) * (d + 1) ^ E)) :
    ((N : ℝ) + 1) * ((d : ℝ) + 1) ^ E ≤ 2 * ((N : ℝ) ^ r * ((d : ℝ) + 1) ^ (2 * E)) + 1 ∧
    ((L : ℝ) + 1) ^ r ≤ (2 * (C : ℝ) + 1) ^ 2 *
      ((N : ℝ) ^ r * ((d : ℝ) + 1) ^ (2 * E)) + (2 * (C : ℝ) + 1) ^ 2 := by
  set Y : ℝ := (N : ℝ) ^ r * ((d : ℝ) + 1) ^ (2 * E)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hr2 : (2 * (C : ℝ) + 1) ^ r ≤ (2 * (C : ℝ) + 1) ^ 2 := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) C]) hr_le
  have hlen_r : (L : ℝ) + 1 ≤ (C : ℝ) * (((N : ℝ) + 1) * ((d : ℝ) + 1) ^ E) + 1 := by
    cast_linarith
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hd0 : d = 0 := hNd0 hN0
    simp only [hN0, hd0, Nat.cast_zero, zero_add, one_pow, mul_one] at hlen_r ⊢
    refine ⟨by linarith [show (0 : ℝ) ≤ Y by positivity], ?_⟩
    exact ((Real.rpow_le_rpow (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) C] : (L : ℝ) + 1 ≤ 2 * (C : ℝ) + 1)
      (by linarith)).trans hr2).trans (le_add_of_nonneg_left (by positivity))
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hNr : (N : ℝ) ≤ (N : ℝ) ^ r :=
      (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hN1 hr_ge)
    have hdeL : (((d : ℝ) + 1) ^ E) ^ r ≤ ((d : ℝ) + 1) ^ (2 * E) :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hd1) hr_le).trans_eq
        (by rw [Real.rpow_two, ← pow_mul, mul_comm E 2])
    have hdE : ((d : ℝ) + 1) ^ E ≤ ((d : ℝ) + 1) ^ (2 * E) := pow_le_pow_right₀ hd1 (by omega)
    refine ⟨?_, ?_⟩
    · nlinarith [mul_le_mul (by linarith : (N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ r)
        hdE (by positivity) (by positivity)]
    have hleM : (L : ℝ) + 1 ≤ (2 * (C : ℝ) + 1) * ((N : ℝ) * ((d : ℝ) + 1) ^ E) := by
      nlinarith [one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ (n := E) hd1),
        one_le_pow₀ (n := E) hd1, Nat.cast_nonneg (α := ℝ) C]
    have hmul : ((2 * (C : ℝ) + 1) * ((N : ℝ) * ((d : ℝ) + 1) ^ E)) ^ r =
        (2 * (C : ℝ) + 1) ^ r * ((N : ℝ) ^ r * (((d : ℝ) + 1) ^ E) ^ r) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hstep : ((L : ℝ) + 1) ^ r ≤ (2 * (C : ℝ) + 1) ^ 2 * Y :=
      (Real.rpow_le_rpow (by positivity) hleM (by linarith)).trans <|
        hmul.le.trans (mul_le_mul hr2 (mul_le_mul_of_nonneg_left hdeL (by positivity))
          (by positivity) (by positivity))
    linarith [show (0 : ℝ) ≤ (2 * (C : ℝ) + 1) ^ 2 by positivity]

/-- **Generic unconditional `OV` transfer.** If `f : OVInstance → β` reduces `OV` to `A` in
`ComputableInOWithOutput` time and space `O((N + 1) * (d + 1) ^ E)`, then an `L ^ (2 - ε)`-time
decider for `A` (with `0 ≤ ε`) yields an `N ^ (2 - min ε 1) * (d + 1) ^ (2 * E)`-time decider for
`OV` (strongly subquadratic in `N` whenever `ε > 0`). -/
theorem decidableInTimeO_of_reduction {β : Type} {A : Set β} {encB : β ↪ List Bool}
    {f : OVInstance → β} {E : ℕ}
    (hiff : ∀ p, f p ∈ A ↔ p ∈ OV)
    (hred : ComputableInOWithOutput f encOV encB
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : DecidableInTimeO A encB fun b => ((encB b).length : ℝ) ^ (2 - ε)) :
    DecidableInTimeO OV encOV fun p =>
      ((p.left.length + p.right.length : ℕ) : ℝ) ^ (2 - min ε 1) * (OV.dim p + 1) ^ (2 * E) := by
  have ⟨cR, _, houtR⟩ := hred
  obtain ⟨g, t, c, hg, hgA, ht⟩ := hA.exists_computableInO
  set r : ℝ := 2 - min ε 1
  set K : ℝ := 2 + (c : ℝ) * (2 * ((2 * cR : ℕ) : ℝ) + 1) ^ 2 + (c : ℝ)
  have hbound (p : OVInstance) :
      (((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E + t (f p) : ℕ) : ℝ) ≤
        K * (((p.left.length + p.right.length : ℕ) : ℝ) ^ r *
          ((OV.dim p : ℝ) + 1) ^ (2 * E)) + K := by
    have hpow_le : ((encB (f p)).length : ℝ) ^ (2 - ε) ≤ (((encB (f p)).length : ℝ) + 1) ^ r := by
      rcases Nat.eq_zero_or_pos (encB (f p)).length with h0 | hpos
      · rw [h0, Nat.cast_zero, zero_add, Real.one_rpow]
        by_cases h2 : 2 - ε = 0 <;> simp [h2, Real.zero_rpow]
      · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos)
          (by linarith [min_le_left ε 1])).trans
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith [min_le_right ε 1]))
    have hsplit := rpow_ovReduction_bound (r := r) (N := p.left.length + p.right.length)
      (d := OV.dim p) (E := E) (C := 2 * cR) (by linarith [min_le_right ε 1])
      (by linarith [le_min hε zero_le_one])
      (fun h0 => by
        simp [OV.dim, List.eq_nil_of_length_eq_zero (by omega : p.left.length = 0),
          List.eq_nil_of_length_eq_zero (by omega : p.right.length = 0), listMax])
      ((houtR p).trans (by
        have : 1 ≤ (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
        dsimp only
        nlinarith))
    have ht_bd := (ht (f p)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg c)) le_rfl)
    have hcast : (((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E + t (f p) : ℕ) : ℝ) =
        ((p.left.length + p.right.length : ℕ) + 1 : ℝ) * ((OV.dim p : ℝ) + 1) ^ E +
          (t (f p) : ℝ) := by push_cast; ring
    rw [hcast]
    dsimp only [K]
    nlinarith [Nat.cast_nonneg (α := ℝ) c, hsplit.1, hsplit.2,
      show (0 : ℝ) ≤ ((p.left.length + p.right.length : ℕ) : ℝ) ^ r *
        ((OV.dim p : ℝ) + 1) ^ (2 * E) by positivity]
  refine (DecidableInTimeO.of_computableInO (hg.comp hred)
    (fun p => (hiff p).symm.trans (hgA (f p))) hbound).mono
    ⌈K⌉₊ (fun p => add_le_add (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
      (Nat.le_ceil _)) (fun _ => by positivity)

/-- **Generic `OVH` lower bound (encoding-length parameterization).** -/
theorem not_decidableInTimeO_of_OVH_reduction {β : Type} {A : Set β} {encB : β ↪ List Bool}
    {f : OVInstance → β} {E : ℕ}
    (hiff : ∀ p, f p ∈ A ↔ p ∈ OV)
    (hred : ComputableInOWithOutput f encOV encB
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E))
    (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO A encB fun b => ((encB b).length : ℝ) ^ (2 - ε) := fun hA =>
  hOVH (min ε 1) (lt_min hε one_pos) (2 * E) (decidableInTimeO_of_reduction hiff hred hε.le hA)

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
