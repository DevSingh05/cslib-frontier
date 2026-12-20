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
import CslibFrontier.Computability.Complexity.FineGrained.LCSHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListMax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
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
   `(encOV p).length` in terms of `(|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E`.
3. **Reusable `MultiTapeTM` streaming combinators**:
   * `OV.exists_computableInO_of_dim`, `OV.exists_computableInO_repBlock`,
     `OV.exists_computableInO_streamOV`: evaluate polynomial-time `OV.dim`-dependent blocks,
     repeat blocks, and stream polynomial-time per-vector emitters across a side of an
     `OVInstance` in time `O((N + 1) * (d + 1) ^ E)`.
   * `OV.computableInO_lenA`, `OV.computableInO_lenB`, `OV.computableInO_isEmpty`,
     `OV.computableInO_unaryAdd`, `OV.computableInO_bitsAppend_polyDim`.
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

private theorem encList_bits_length_le (l : List (List Bool)) :
    (encList encBits l).length ≤ l.length * (2 * listMax List.length l + 1) :=
  length_encList_le encBits l (b := listMax List.length l) fun _ hv =>
    le_listMax (f := List.length) hv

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

private theorem length_encOV_le_mul (p : OVInstance) :
    (encOV p).length ≤ 6 * (p.left.length + p.right.length) * (OV.dim p + 1) + 1 := by
  simp only [encOV_apply, encOVFields, length_encProd]
  have hL := encList_bits_length_le p.left
  have hR := encList_bits_length_le p.right
  have hdL : listMax List.length p.left ≤ OV.dim p := by
    rw [OV.dim, listMax_append]
    exact le_max_left _ _
  have hdR : listMax List.length p.right ≤ OV.dim p := by
    rw [OV.dim, listMax_append]
    exact le_max_right _ _
  have h1 : (encList encBits p.left).length ≤ p.left.length * (2 * OV.dim p + 1) :=
    hL.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : (encList encBits p.right).length ≤ p.right.length * (2 * OV.dim p + 1) :=
    hR.trans (Nat.mul_le_mul_left _ (by omega))
  nlinarith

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

/-! ### 3. Reusable `MultiTapeTM` streaming and polynomial-time building blocks -/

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

/-- Repeat a fixed bit-word `w` a unary number of times in polynomial time. -/
theorem computableInPolyTime_repWord (w : List Bool) :
    ComputableInPolyTime (fun k : ℕ => (List.replicate k w).flatten) encUnary encBits := by
  have hrep := (ComputableInDegree.replicate encBits).computableInPolyTime
  have hpair : ComputableInPolyTime (fun k : ℕ => (k, w)) encUnary (encProd encUnary encBits) := by
    polytime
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
  polytime [padVec]

/-- Undelimit the second component of `(s, u)` in polynomial time. -/
theorem computableInPolyTime_undelimitSnd {S : Type} (encS : S ↪ List Bool) :
    ComputableInPolyTime (fun q : S × List Bool => q.2)
      (encProd encS (encDelimited encBits)) encBits := by
  have h1 : ComputableInPolyTime (fun q : S × List Bool => delimit q.2)
      (encProd encS (encDelimited encBits)) encBits :=
    ((ComputableInDegree.snd encS (encDelimited encBits)).of_enc_eq
      (encOut := encBits) (g := fun q => delimit q.2) fun _ => by simp).computableInPolyTime
  simpa only [Function.comp_def, undelimit_delimit] using ComputableInPolyTime.undelimit.comp h1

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
  have h0 := length_encOV_le_mul p
  rw [Nat.mul_assoc] at h0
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

private theorem stream_budget_combine {c r₀ f₀ k M L D : ℕ}
    (hr : r₀ ≤ D) (hf : f₀ + 1 ≤ D) :
    c * (f₀ * M + k * (r₀ * M) + L + 1) ≤ (c * D) * ((k + 1) * M + L + 1) := by
  have h1 : k * (r₀ * M) ≤ D * (k * M) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hr
  have h2 : f₀ * M + L + 1 ≤ D * (M + L + 1) := by nlinarith
  have h3 : D * ((k + 1) * M + L + 1) = D * (k * M) + D * (M + L + 1) := by ring
  exact (Nat.mul_le_mul_left c (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm

private theorem mul_pow_four_le {c a K d E : ℕ} (ha : a ≤ 4 * K) (hK : 1 ≤ K) (hd : d ≤ E) :
    c * (a ^ d + 1) ≤ 2 * (c * 4 ^ E) * K ^ E := by
  have h1 : 1 ≤ 4 ^ E * K ^ E := Nat.mul_pos (by positivity) (Nat.pow_pos hK)
  have h2 : a ^ d ≤ 4 ^ E * K ^ E :=
    (Nat.pow_le_pow_left ha d).trans <|
      (mul_pow 4 K d).le.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hd)
        (Nat.pow_le_pow_right hK hd))
  rw [show 2 * (c * 4 ^ E) * K ^ E = c * (4 ^ E * K ^ E + 4 ^ E * K ^ E) by ring]
  exact Nat.mul_le_mul_left c (by omega)

private theorem stream_poly_wrap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {t s k M L : α → ℕ} {c r₀ f₀ : ℕ}
    (h : ComputableInTimeAndSpace f encA encB t s)
    (ht : ∀ x, t x ≤ c * (f₀ * M x + k x * (r₀ * M x) + L x + 1))
    (hs : ∀ x, s x ≤ c * (f₀ * M x + 1)) :
    ComputableInOWithOutput f encA encB (fun x => (k x + 1) * M x + L x)
      (fun x => (k x + 1) * M x + L x) := by
  set D := max (f₀ + 1) (r₀ + 1)
  have hbd (x : α) : t x ≤ (c * D) * (((k x + 1) * M x + L x) + 1) :=
    (ht x).trans (stream_budget_combine (by omega) (by omega))
  refine ComputableInOWithOutput.of_bounds h (c * D) hbd (fun x => (hs x).trans ?_)
    (fun x => ((let ⟨_, _, _, _, htm⟩ := h; (htm x).length_output_le)).trans (hbd x))
  exact (Nat.mul_le_mul_left c (by nlinarith : f₀ * M x + 1 ≤
    f₀ * M x + 0 * (r₀ * M x) + 0 + 1)).trans <|
    (stream_budget_combine (k := 0) (L := 0) (D := D) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (by nlinarith))

/-- Repeat a polynomial-time `OV.dim p`-dependent bit block `cnt p` times in time
`O((N + 1) * (d + 1) ^ E)`. -/
theorem exists_computableInO_repBlock {cnt : OVInstance → ℕ}
    (hcnt : ComputableInOWithOutput cnt encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    {emit : ℕ → List Bool} (hemit : ComputableInPolyTime emit encUnary encBits) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => (List.replicate (cnt p) (emit (OV.dim p))).flatten) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  have hN0 : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := ComputableInPolyTime.id'
  obtain ⟨dN, cN, hN, -⟩ := hN0.exists_computableInO_pow
  obtain ⟨dE, cE, hE, -⟩ := hemit.exists_computableInO_pow
  obtain ⟨cF, hF⟩ :=
    computableInTimeAndSpace_of_const (α := ℕ) (encIn := encUnary) (encOut := encBits) []
  set Ep := max dN dE + 1
  have h1 (d : ℕ) : 1 ≤ (d + 1) ^ Ep := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow (d : ℕ) : (d + 1) ^ dN ≤ (d + 1) ^ Ep ∧ (d + 1) ^ dE ≤ (d + 1) ^ Ep ∧
      d ≤ (d + 1) ^ Ep :=
    ⟨Nat.pow_le_pow_right (Nat.succ_pos d) (by omega),
      Nat.pow_le_pow_right (Nat.succ_pos d) (by omega),
      (Nat.le_succ d).trans (Nat.le_self_pow (by omega) _)⟩
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hN hE hF
    (R := fun x _ => (2 * cN + 2 * cE + 4) * (x.1 + 1) ^ Ep)
    (Q := fun x => (2 * cN + 2 * cE) * (x.1 + 1) ^ Ep) (B := fun x => x.1)
    (fun x _ _ => by
      have hp := hpow x.1
      have h1x := h1 x.1
      simp only [Function.iterate_id, id_eq, encUnary_apply, List.length_replicate]
      nlinarith)
    (fun x _ _ => by
      have hp := hpow x.1
      have h1x := h1 x.1
      simp only [Function.iterate_id, id_eq, encUnary_apply, List.length_replicate]
      nlinarith)
    (fun _ _ _ => by simp [encUnary_apply])
  have hiter := stream_poly_wrap (f := fun x : ℕ × ℕ => (List.replicate x.2 (emit x.1)).flatten)
    (by simpa only [Function.iterate_id, id_eq, Function.const_apply, List.append_nil,
      List.map_const', List.length_range] using h)
    (k := Prod.snd) (M := fun x => (x.1 + 1) ^ Ep) (L := fun _ => 0)
    (r₀ := 2 * cN + 2 * cE + 4) (f₀ := cF + 2 * cN + 2 * cE + 1)
    (fun x => by
      have := (hpow x.1).2.2
      have := h1 x.1
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left c (by nlinarith))
    (fun x => Nat.mul_le_mul_left c (by have := (hpow x.1).2.2; nlinarith))
  have ⟨cC, _, houtC⟩ := hcnt
  refine ⟨Ep + 1, (hiter.comp (computableInO_dim.prod hcnt)).mono (16 + 8 * cC)
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have henc1 : (encOV p).length ≤
        6 * ((p.left.length + p.right.length + 1) * (OV.dim p + 1)) + 1 := by
      simpa only [pow_one] using length_encOV_le_polyDim p (le_refl 1)
    have henc := length_encOV_le_polyDim p (by omega : 1 ≤ Ep + 1)
    have hdim_le : (p.left.length + p.right.length) * (OV.dim p + 1) ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Ep + 1) :=
      Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _)
    have hcnt' : cnt p + 1 ≤
        (8 * cC + 1) * ((p.left.length + p.right.length + 1) * (OV.dim p + 1)) := by
      have h0 : cnt p ≤ cC * ((encOV p).length + 1) := by
        simpa only [encUnary_apply, List.length_replicate] using houtC p
      have hpos : 1 ≤ (p.left.length + p.right.length + 1) * (OV.dim p + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith
    have hEp : (cnt p + 1) * (OV.dim p + 1) ^ Ep ≤
        (8 * cC + 1) * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Ep + 1)) :=
      (Nat.mul_le_mul_right _ hcnt').trans_eq (by ring)
    nlinarith

private theorem streamState_fst (s : ℕ) (l : List (List Bool)) (j : ℕ) :
    streamState s (fun p : ℕ × List Bool => p.1) l j = s := by
  simp only [streamState]
  generalize l.take j = t
  induction t <;> simp [*]

private theorem streamEmit_fst (emit : ℕ × List Bool → List Bool) (s : ℕ) (l : List (List Bool)) :
    streamEmit (fun p : ℕ × List Bool => p.1) emit s l = l.flatMap fun v => emit (s, v) := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [streamEmit, List.flatMap_cons, ih]

private theorem exists_computableInO_streamPair {emit : ℕ × List Bool → List Bool}
    (hemit : ComputableInPolyTime emit (encProd encUnary (encDelimited encBits)) encBits) :
    ∃ Es : ℕ, 1 ≤ Es ∧ ComputableInOWithOutput
      (fun y : ℕ × List (List Bool) => y.2.flatMap fun v => emit (y.1, v))
      (encProd encUnary (encList encBits)) encBits
      (fun y => (y.2.length + 1) * (y.1 + listMax List.length y.2 + 1) ^ Es +
        (encList encBits y.2).length)
      (fun y => (y.2.length + 1) * (y.1 + listMax List.length y.2 + 1) ^ Es +
        (encList encBits y.2).length) := by
  obtain ⟨dN, cN, hN, -⟩ :=
    (ComputableInPolyTime.fst encUnary (encDelimited encBits)).exists_computableInO_pow
  obtain ⟨dE, cE, hE, -⟩ := hemit.exists_computableInO_pow
  obtain ⟨cF, hF⟩ :=
    computableInTimeAndSpace_of_const (α := ℕ) (encIn := encUnary) (encOut := encBits) []
  set Es := max dN dE + 1
  let K : ℕ × List (List Bool) → ℕ := fun y => y.1 + listMax List.length y.2 + 1
  set P := 4 ^ Es
  have hKE (y : ℕ × List (List Bool)) : K y ≤ (K y) ^ Es := Nat.le_self_pow (by omega) _
  have hcb (y : ℕ × List (List Bool)) (j : ℕ) (hj : j < y.2.length) :
      cN * (((encProd encUnary (encDelimited encBits)
          (streamState y.1 (fun p => p.1) y.2 j, y.2[j])).length + 1) ^ dN + 1) ≤
        2 * (cN * P) * (K y) ^ Es ∧
      cE * (((encProd encUnary (encDelimited encBits)
          (streamState y.1 (fun p => p.1) y.2 j, y.2[j])).length + 1) ^ dE + 1) ≤
        2 * (cE * P) * (K y) ^ Es := by
    have hv := le_listMax (f := List.length) (List.getElem_mem hj)
    have hp : (encProd encUnary (encDelimited encBits)
        (streamState y.1 (fun p => p.1) y.2 j, y.2[j])).length + 1 ≤ 4 * K y := by
      rw [streamState_fst]
      enc_len [encDelimited_apply, length_delimit, K]
    exact ⟨mul_pow_four_le hp (Nat.succ_pos _) (by omega),
      mul_pow_four_le hp (Nat.succ_pos _) (by omega)⟩
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (encA := encDelimited encBits) (encS := encUnary) (encE := encBits) (encF := encBits)
    (encIn := encProd encUnary (encList encBits)) (encOut := encBits)
    rawFrameReader delimit (fun _ => by simp [delimit]) read_rawFrameReader
    Prod.fst Prod.snd (fun _ => rfl) hN hE hF (g := fun y => y.2.flatMap fun v => emit (y.1, v))
    (fun y => by simp [streamEmit_fst])
    (roundCost := fun y _ => (2 * (cN * P) + 2 * (cE * P) + 8) * (K y) ^ Es)
    (sMax := fun y => (2 * (cN * P) + 2 * (cE * P)) * (K y) ^ Es) (lMax := fun y => 2 * K y)
    (fun y j hj => by
      have ⟨hn, he⟩ := hcb y j hj
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      have hK := hKE y
      simp only [streamState_fst, encDelimited_apply, length_delimit, encBits_apply, encUnary_apply,
        List.length_replicate, Nat.add_mul, K] at hn he hK ⊢
      omega)
    (fun y j hj => by have ⟨hn, he⟩ := hcb y j hj; simp only [Nat.add_mul]; omega)
    (fun y _ _ => by simp only [streamState_fst, encUnary_apply, List.length_replicate, K]; omega)
    (fun y j hj => by
      have hv := le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encDelimited_apply, length_delimit, encBits_apply, K]
      omega)
  refine ⟨Es, by omega, stream_poly_wrap h (k := fun y => y.2.length) (M := fun y => (K y) ^ Es)
    (L := fun y => (encList encBits y.2).length)
    (r₀ := 2 * (cN * P) + 2 * (cE * P) + 8) (f₀ := cF + 2 * (cN * P) + 2 * (cE * P) + 5)
    (fun y => by
      have hK := hKE y
      have hcF : cF ≤ cF * (K y) ^ Es :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, length_encProd, encUnary_apply,
        List.length_replicate, Nat.add_mul, K] at hK hcF ⊢
      exact Nat.mul_le_mul_left c (by omega))
    (fun y => by
      have hK := hKE y
      simp only [Nat.add_mul, K] at hK ⊢
      exact Nat.mul_le_mul_left c (by nlinarith))⟩

/-- Stream a polynomial-time `(OV.dim p, v)` bit emitter across a side (`p.left` or `p.right`) of
an `OVInstance` in time `O((N + 1) * (d + 1) ^ E)`. -/
theorem exists_computableInO_streamOV {side : OVInstance → List (List Bool)}
    (hmax : ∀ p, listMax List.length (side p) ≤ OV.dim p)
    (hside : ComputableInOWithOutput side encOV (encList encBits)
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    {emit : ℕ × List Bool → List Bool}
    (hemit : ComputableInPolyTime emit (encProd encUnary (encDelimited encBits)) encBits) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => (side p).flatMap fun v => emit (OV.dim p, v)) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Es, hEs1, hstream⟩ := exists_computableInO_streamPair hemit
  have ⟨cS, _, houtS⟩ := hside
  refine ⟨Es + 1, (hstream.comp (computableInO_dim.prod hside)).mono
    (20 + 8 * cS + (8 * cS + 1) * 2 ^ Es) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have henc1 : (encOV p).length ≤
        6 * ((p.left.length + p.right.length + 1) * (OV.dim p + 1)) + 1 := by
      simpa only [pow_one] using length_encOV_le_polyDim p (le_refl 1)
    have henc := length_encOV_le_polyDim p (by omega : 1 ≤ Es + 1)
    have hdim_le : (p.left.length + p.right.length) * (OV.dim p + 1) ≤
        (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1) :=
      Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _)
    have hlen : (side p).length + 1 ≤
        (8 * cS + 1) * ((p.left.length + p.right.length + 1) * (OV.dim p + 1)) := by
      have h0 := (length_le_length_encList encBits (side p)).trans (houtS p)
      have hpos : 1 ≤ (p.left.length + p.right.length + 1) * (OV.dim p + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith
    have hEs : ((side p).length + 1) * (OV.dim p + listMax List.length (side p) + 1) ^ Es ≤
        (8 * cS + 1) * 2 ^ Es *
          ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1)) :=
      (Nat.mul_le_mul hlen
        ((Nat.pow_le_pow_left (by have := hmax p; omega :
          OV.dim p + listMax List.length (side p) + 1 ≤ 2 * (OV.dim p + 1)) Es).trans_eq
            (mul_pow _ _ _))).trans_eq (by ring)
    have hsEnc : (encList encBits (side p)).length ≤
        8 * cS * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1) + 1) := by
      have h0 := houtS p
      nlinarith
    set M := (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ (Es + 1)
    have hfin : (20 + 8 * cS + (8 * cS + 1) * 2 ^ Es) * (M + 1) =
        20 * M + 20 + 8 * cS * (M + 1) + (8 * cS + 1) * 2 ^ Es * M + (8 * cS + 1) * 2 ^ Es := by
      ring
    dsimp only [M] at hfin hsEnc hEs ⊢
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

/-- **Generic unconditional subquadratic `OV` transfer.** If `f : OVInstance → β` reduces `OV` to
`A` in `ComputableInOWithOutput` time and space `O((N + 1) * (d + 1) ^ E)`, then an
`L ^ (2 - ε)`-time decider for `A` yields a strongly subquadratic
`N ^ (2 - min ε 1) * (d + 1) ^ (2 * E)`-time decider for `OV`. -/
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
