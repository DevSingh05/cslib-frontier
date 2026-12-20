/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.OVToLCS
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.FineGrained.Web.OVCommon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal vectors hardness of Longest Common Subsequence over `Fin 6`

Formalizes the fixed 6-symbol LCS decision problem `Cslib.Complexity.LCSFin6`, its binary encoding
`encLCSFin6` (declared via `enc_structure`), a linear-time `MultiTapeTM` `ComputableInOWithOutput`
bound for
`ovToLCS` atop `CslibFrontier/Computability/Complexity/FineGrained/OVToLCS.lean` (inspired by
[AbboudBackursWilliams2015] and [BringmannKunnemann2015], over the constant 6-symbol alphabet
`Fin 6`), and the resulting unconditional reduction and conditional `OVH` lower bounds (paralleling
`CslibFrontier/Computability/Complexity/FineGrained/Diameter.lean` with native `MultiTapeTM` /
`ComputableInOWithOutput` bounds).

## Main definitions

* `Cslib.Complexity.LCSFin6`: LCS threshold decision problem over the fixed 6-symbol alphabet
  `Fin 6`, `{inst : LCSInstance (Fin 6) | inst.target ≤ lcsLength inst.fst inst.snd}`.
* `Cslib.Complexity.encLCSFin6`: `enc_structure` binary encoding of `LCSInstance (Fin 6)` using
  `encFinEnum (Fin 6)` for alphabet symbols and binary `encNat` for `target`.

## Main results

* `Cslib.Complexity.length_encLCSFin6_ovToLCS_le`:
  `(encLCSFin6 (ovToLCS p)).length ≤ 3370 * (|p.left| + |p.right|) * (OV.dim p + 1) + 3`.
* `Cslib.Complexity.OV.computableInO_ovToLCS`: a `MultiTapeTM` `ComputableInOWithOutput` bound for
  `ovToLCS`
  with linear time `O((|p.left| + |p.right|) * (OV.dim p + 1))` and linear charged workspace
  `O((|p.left| + |p.right|) * (OV.dim p + 1))`.
  (Remark: on ragged instances `A = [[]]^m, B = [[true]^m]`, `|encOV p| = 4m + 2` while
  `|(ovToLCS p).fst| = 69m² + 29m - 9 = Θ(|encOV p|²)`, so `O(|encOV p| polylog |encOV p|)` is
  false over arbitrary ragged inputs; on uniform-dimension inputs, `N * (d + 1) ≤ |encOV p|`.)
* `Cslib.Complexity.DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6`: an `L ^ (2 - ε)`-time
  `LCSFin6` decider unconditionally decides `OV` in `N ^ (2 - min ε 1) * (d + 1) ^ 2` time
  (preserving the full savings `ε` whenever `0 < ε ≤ 1`).
* `Cslib.Complexity.not_decidableInTimeO_lcsFin6_of_OVH`,
  `Cslib.Complexity.not_decidableInTimeO_lcsFin6_size_of_OVH`: conditional `OVH` lower bounds for
  `LCSFin6`.

## Scope and hypothesis status

All hardness statements here are scoped to the fixed 6-symbol alphabet `Fin 6`; they lift to
alphabets of size `≥ 6`, while binary-alphabet hardness ([BringmannKunnemann2015]) requires a
separate alphabet-reduction gadget.

`OVH` (`Cslib.Complexity.OVH`, [Williams2005]) is the repository's moderate-dimension form
(`N ^ (2 - ε) * (d + 1) ^ e`); `SETH` is refuted on the repository's native machines
(`Cslib.Complexity.CountingNativeEndpoint.not_SETH`), so `OVH` is not derived from it;
`OVH` itself is unresolved and `decidableInTimeO_OV_of_lcsFin6` is unconditional.

## References

* [A. Abboud, A. Backurs, and V. Vassilevska Williams][AbboudBackursWilliams2015]
* [K. Bringmann and M. Künnemann][BringmannKunnemann2015]
* [R. Williams][Williams2005]
-/

public section

namespace Cslib.Complexity

open Cslib.Algorithms.Lean.EditDistance Turing.MultiTapeTM

/-! ### 1. Decision problem `LCSFin6` and binary encoding `encLCSFin6` -/

/-- The LCS threshold decision problem over the fixed 6-symbol alphabet `Fin 6`. Hardness over
`Fin 6` transfers to alphabets of size `≥ 6`, but not directly to binary or smaller alphabets
([BringmannKunnemann2015]). -/
def LCSFin6 : Set (LCSInstance (Fin 6)) :=
  {inst | inst.target ≤ lcsLength inst.fst inst.snd}

theorem mem_LCSFin6_iff (inst : LCSInstance (Fin 6)) :
    inst ∈ LCSFin6 ↔ inst.target ≤ lcsLength inst.fst inst.snd :=
  Iff.rfl

theorem ovToLCS_mem_LCSFin6_iff (p : OVInstance) :
    ovToLCS p ∈ LCSFin6 ↔ p ∈ OV :=
  ovToLCS_lcsLength_iff p

/-- Binary encoding of `LCSInstance (Fin 6)`: right-nested framed tuple `(fst, (snd, target))`
using `encFinEnum (Fin 6)` for alphabet symbols and binary `encNat` for `target`. -/
enc_structure encLCSFin6 : LCSInstance (Fin 6) where
  fst : (encList (encFinEnum (Fin 6))),
  snd : (encList (encFinEnum (Fin 6))),
  target : encNat

theorem length_encLCSFin6_eq (inst : LCSInstance (Fin 6)) :
    (encLCSFin6 inst).length =
      2 * (encList (encFinEnum (Fin 6)) inst.fst).length +
        2 * (encList (encFinEnum (Fin 6)) inst.snd).length +
        2 + inst.target.size := by
  rw [encLCSFin6_apply, encLCSFin6Fields, length_encProd, length_encProd, length_encNat_eq_size]
  ring

private theorem length_encList_fin6_le (s : List (Fin 6)) :
    (encList (encFinEnum (Fin 6)) s).length ≤ 11 * s.length :=
  (length_encList_le (encFinEnum (Fin 6)) s (b := 5) fun c _ => by
    enc_len [encFinEnum_fin_apply]).trans_eq (Nat.mul_comm _ _)

theorem length_fst_add_snd_le_encLCSFin6 (inst : LCSInstance (Fin 6)) :
    inst.fst.length + inst.snd.length ≤ (encLCSFin6 inst).length := by
  rw [length_encLCSFin6_eq]
  have h1 := length_le_length_encList (encFinEnum (Fin 6)) inst.fst
  have h2 := length_le_length_encList (encFinEnum (Fin 6)) inst.snd
  omega

/-- Linear encoded-length bound on `ovToLCS`:
`(encLCSFin6 (ovToLCS p)).length ≤ 3370 * (|p.left| + |p.right|) * (OV.dim p + 1) + 3`. -/
theorem length_encLCSFin6_ovToLCS_le (p : OVInstance) :
    (encLCSFin6 (ovToLCS p)).length ≤
      3370 * (p.left.length + p.right.length) * (OV.dim p + 1) + 3 := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · rw [ovToLCS_of_empty hemp, length_encLCSFin6_eq]
    have h1 : (1 : ℕ).size = 1 := by decide
    enc_len [h1]
  · rw [not_or] at hemp
    rw [length_encLCSFin6_eq]
    set M := (p.left.length + p.right.length) * (OV.dim p + 1)
    have hX : (encList (encFinEnum (Fin 6)) (ovToLCS p).fst).length ≤ 759 * M := by
      have h0 : (ovToLCS p).fst.length ≤ 69 * M := by
        simpa only [M, Nat.mul_assoc] using ovToLCS_fst_length_le p
      exact (length_encList_fin6_le _).trans (by omega)
    have hY : (encList (encFinEnum (Fin 6)) (ovToLCS p).snd).length ≤ 902 * M := by
      have h0 : (ovToLCS p).snd.length ≤ 82 * M := by
        simpa only [M, Nat.mul_assoc] using ovToLCS_snd_length_le p
      exact (length_encList_fin6_le _).trans (by omega)
    have hT : (ovToLCS p).target ≤ 48 * M + 1 := by
      rw [ovToLCS_target_of_nonempty hemp.1 hemp.2]
      set nA := p.left.length; set nB := p.right.length; set d := OV.dim p
      have h1 : (2 * nA + nB - 1) * (14 * d + 9) ≤ (2 * (nA + nB)) * (14 * d + 9) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : nA * (14 * d + 9) ≤ (nA + nB) * (14 * d + 9) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : nA * (6 * d + 3) ≤ (nA + nB) * (6 * d + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      have hM : M = (nA + nB) * (d + 1) := rfl
      nlinarith
    have hTs : (ovToLCS p).target.size ≤ 48 * M + 1 := (Nat.size_le_self _).trans hT
    have hM_eq : 3370 * (p.left.length + p.right.length) * (OV.dim p + 1) + 3 = 3370 * M + 3 := by
      simp only [M, Nat.mul_assoc]
    omega

/-! ### 2. Linear-time `MultiTapeTM` streaming gadgets -/

namespace OV

private abbrev encF6 : Fin 6 ↪ List Bool := encFinEnum (Fin 6)

/-- Constant encoded gadget fragments over `encList (encFinEnum (Fin 6))`. -/
private def wSym (c : Fin 6) : List Bool := delimit (encF6 c)
private def w2_4 : List Bool := encList encF6 (List.replicate 4 2)
private def wA_false : List Bool := encList encF6 (List.replicate 4 2 ++ [0, 1, 0])
private def wA_true : List Bool := encList encF6 (List.replicate 4 2 ++ [1, 1, 1])
private def wB_false : List Bool := encList encF6 (List.replicate 4 2 ++ [1, 0, 1])
private def wB_true : List Bool := encList encF6 (List.replicate 4 2 ++ [0, 0, 0])

private theorem flatten_replicate_flatten (d a : ℕ) (w : List Bool) :
    (List.replicate d (List.replicate a w).flatten).flatten =
      (List.replicate (a * d) w).flatten := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm (a * d) a,
      List.replicate_add, List.flatten_append]

private theorem encList_replicate_linear (c : Fin 6) (a b d : ℕ) :
    encList encF6 (List.replicate (a * d + b) c) =
      (List.replicate d (List.replicate a (wSym c)).flatten).flatten ++
        (List.replicate b (wSym c)).flatten := by
  rw [encList_replicate, List.replicate_add, List.flatten_append, flatten_replicate_flatten]
  rfl

/-- Emit `encList encF6 (List.replicate (a * d + b) c)` in `O(d + 1)` time from unary `d`. -/
private theorem computableInO_repSymLinear (c : Fin 6) (a b : ℕ) :
    ComputableInOWithOutput
      (fun d : ℕ => encList encF6 (List.replicate (a * d + b) c)) encUnary encBits
      (fun d => d) (fun d => d) :=
  ((computableInO_repeatConst (List.replicate a (wSym c)).flatten).append
    (ComputableInOWithOutput.const (List.replicate b (wSym c)).flatten)
    (fun d => by rw [encBits_apply, encBits_apply, encBits_apply, encList_replicate_linear])).mono 2
    (fun d => by enc_len)
    (fun d => by enc_len)

private def bodyAWord (d : ℕ) (u : List Bool) : List Bool :=
  encList encF6 (List.replicate (14 * d + 9) 5) ++
    encList encF6 (List.replicate (6 * d + 3) 3) ++
    (u.flatMap fun a => if a then wA_true else wA_false) ++
    (List.replicate (d - u.length) wA_false).flatten ++
    w2_4

private def bodyBWord (d : ℕ) (v : List Bool) : List Bool :=
  encList encF6 (List.replicate (14 * d + 9) 4) ++
    encList encF6 (List.replicate (14 * d + 9) 5) ++
    (v.flatMap fun b => if b then wB_true else wB_false) ++
    (List.replicate (d - v.length) wB_false).flatten ++
    w2_4 ++
    encList encF6 (List.replicate (6 * d + 3) 3)

private def streamXMidWord (d : ℕ) : Bool → List (List Bool) → List Bool
  | _, [] => []
  | true, u :: us => bodyAWord d u ++ streamXMidWord d false us
  | false, u :: us => encList encF6 (List.replicate (14 * d + 9) 4) ++ bodyAWord d u ++
      streamXMidWord d false us

private theorem streamXMidWord_false_eq (d : ℕ) (us : List (List Bool)) :
    streamXMidWord d false us =
      us.flatMap fun u' => encList encF6 (List.replicate (14 * d + 9) 4) ++ bodyAWord d u' := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [streamXMidWord, ih, List.append_assoc]

/-- Stream `xMid` over `(d, p.1)` in true linear time `O(p.1.length * (d + 1) + |enc p.1| + d)`.
-/
private theorem computableInO_streamXMid :
    ComputableInOWithOutput (fun x : ℕ × List (List Bool) => streamXMidWord x.1 true x.2)
      (encProd encUnary (encList encBits)) encBits
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1)
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1) := by
  let encS : Bool × ℕ ↪ List Bool := encProd encBool encUnary
  let encA : List Bool ↪ List Bool := encDelimited encBits
  let encInR := encProd encS encA
  have hst := ComputableInOWithOutput.fst encS encA
  have hfirst := (ComputableInOWithOutput.fst encBool encUnary).comp_linear hst
  have hd := (ComputableInOWithOutput.snd encBool encUnary).comp_linear hst
  have hu := computableInO_undelimitSnd encS
  have hrem := computableInO_unarySub.comp (hd.prod (ComputableInOWithOutput.bitsLengthUnary' hu))
  let emitFn : (Bool × ℕ) × List Bool → List Bool := fun q =>
    (if q.1.1 then [] else encList encF6 (List.replicate (14 * q.1.2 + 9) 4)) ++ bodyAWord q.1.2 q.2
  have hlenR (q : (Bool × ℕ) × List Bool) :
      (encProd encS (encDelimited encBits) q).length =
        2 * (3 + q.1.2) + 1 + (2 * q.2.length + 1) := by
    simp only [encS, length_encProd, encBool_apply, List.length_singleton,
      encUnary_apply, List.length_replicate, encDelimited_apply, length_delimit, encBits_apply]
  have hemitO : ComputableInOWithOutput emitFn encInR encBits
      (fun q => q.1.2 + q.2.length) (fun q => q.1.2 + q.2.length) :=
    (((((hfirst.ite (ComputableInOWithOutput.const ([] : List Bool))
        ((computableInO_repSymLinear 4 14 9).comp hd)).bitsAppend'
        ((computableInO_repSymLinear 5 14 9).comp hd)).bitsAppend'
        ((computableInO_repSymLinear 3 6 3).comp hd)).bitsAppend'
        ((computableInO_mapBitsConst wA_false wA_true).comp hu)).bitsAppend'
        ((computableInO_repeatConst wA_false).comp hrem)).bitsAppend'
        (ComputableInOWithOutput.const (encIn := encInR) (encMid := encBits) w2_4)
      |>.of_enc_eq (fun q => by simp [emitFn, bodyAWord, List.append_assoc])
      |>.mono 64
        (fun q => by simp only [encInR, encA, hlenR, Function.comp_apply]; split_ifs <;> omega)
        (fun q => by simp only [encInR, encA, hlenR, Function.comp_apply]; split_ifs <;> omega)
  have hnextO :
    ComputableInOWithOutput (fun q : (Bool × ℕ) × List Bool => (false, q.1.2)) encInR encS
      (fun q => q.1.2 + q.2.length) (fun q => q.1.2 + q.2.length) :=
    ((ComputableInOWithOutput.const false).prod hd).mono 16
      (fun q => by simp only [encA, hlenR]; omega)
      (fun q => by simp only [encA, hlenR]; omega)
  have hst_snd (s : Bool × ℕ) (l : List (List Bool)) (j : ℕ) :
      (streamState s (fun q : (Bool × ℕ) × List Bool => (false, q.1.2)) l j).2 ≤
        s.2 + listMax List.length l := by
    have hfold : ∀ (xs : List (List Bool)) (t : Bool × ℕ),
        (xs.foldl (fun t _ => (false, t.2)) t).2 = t.2 := fun xs => by
      induction xs with
      | nil => intro _; rfl
      | cons _ xs ih => intro t; exact ih (false, t.2)
    rw [streamState, hfold]
    exact Nat.le_add_right _ _
  have hwrap := computableInO_streamBitsList encS encBits encBits Prod.snd
    (fun s => by enc_len [encS])
    (fun q => (false, q.1.2)) emitFn (fun _ => ([] : List Bool))
    (fun y => streamXMidWord y.1.2 y.1.1 y.2) hst_snd hnextO hemitO
    ((ComputableInOWithOutput.const ([] : List Bool)).mono 4 (fun s => by enc_len [encS])
      (fun s => by enc_len [encS]))
    fun ⟨⟨b, d⟩, l⟩ => by
      simp only [encBits_apply, List.append_nil]
      induction l generalizing b with
      | nil => rfl
      | cons u l ih => cases b <;> simp [streamEmit, streamXMidWord, emitFn, ih]
  have hinj : ComputableInOWithOutput (fun x : ℕ × List (List Bool) => ((true, x.1), x.2))
      (encProd encUnary (encList encBits)) (encProd encS (encList encBits))
      (fun x => (encList encBits x.2).length + x.1)
      (fun x => (encList encBits x.2).length + x.1) :=
    (((ComputableInOWithOutput.const true).prod
      (ComputableInOWithOutput.fst encUnary (encList encBits))).prod
      (ComputableInOWithOutput.snd encUnary (encList encBits))).mono 8
      (fun x => by enc_len) (fun x => by enc_len)
  exact (hwrap.comp hinj).mono 2 (fun _ => by dsimp only; omega) (fun _ => by dsimp only; omega)

/-- Stream `p.2.flatMap (bodyBWord d)` in true linear time
`O(p.2.length * (d + 1) + |enc p.2| + d)`. -/
private theorem computableInO_streamYBody :
    ComputableInOWithOutput (fun x : ℕ × List (List Bool) => x.2.flatMap (bodyBWord x.1))
      (encProd encUnary (encList encBits)) encBits
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1)
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1) := by
  let encA : List Bool ↪ List Bool := encDelimited encBits
  let encInR := encProd encUnary encA
  have hd := ComputableInOWithOutput.fst encUnary encA
  have hu := computableInO_undelimitSnd encUnary
  have hrem := computableInO_unarySub.comp (hd.prod (ComputableInOWithOutput.bitsLengthUnary' hu))
  have hlenR (q : ℕ × List Bool) :
      (encProd encUnary (encDelimited encBits) q).length = 2 * q.1 + 1 + (2 * q.2.length + 1) := by
    simp only [length_encProd, encUnary_apply, List.length_replicate,
      encDelimited_apply, length_delimit, encBits_apply]
  have hemitO : ComputableInOWithOutput (fun q : ℕ × List Bool => bodyBWord q.1 q.2) encInR encBits
      (fun q => q.1 + q.2.length) (fun q => q.1 + q.2.length) :=
    ((((((computableInO_repSymLinear 4 14 9).comp hd).bitsAppend'
        ((computableInO_repSymLinear 5 14 9).comp hd)).bitsAppend'
        ((computableInO_mapBitsConst wB_false wB_true).comp hu)).bitsAppend'
        ((computableInO_repeatConst wB_false).comp hrem)).bitsAppend'
        (ComputableInOWithOutput.const (encIn := encInR) (encMid := encBits) w2_4)).bitsAppend'
        ((computableInO_repSymLinear 3 6 3).comp hd)
      |>.of_enc_eq (fun q => by simp [bodyBWord, List.append_assoc])
      |>.mono 64
        (fun q => by simp only [encInR, encA, hlenR, Function.comp_apply]; omega)
        (fun q => by simp only [encInR, encA, hlenR, Function.comp_apply]; omega)
  have hnextO : ComputableInOWithOutput (fun q : ℕ × List Bool => q.1) encInR encUnary
      (fun q => q.1 + q.2.length) (fun q => q.1 + q.2.length) :=
    hd.mono 4
      (fun q => by simp only [encA, hlenR]; omega)
      (fun q => by simp only [encA, hlenR]; omega)
  exact computableInO_streamBitsList encUnary encBits encBits id
    (fun d => by enc_len [id_eq]) Prod.fst (fun q => bodyBWord q.1 q.2)
    (fun _ => ([] : List Bool)) (fun x => x.2.flatMap (bodyBWord x.1))
    (fun d l j => by simp [streamState]) hnextO hemitO
    ((ComputableInOWithOutput.const ([] : List Bool)).mono 4 (fun d => by enc_len [id_eq])
      (fun d => by enc_len [id_eq]))
    fun ⟨d, l⟩ => by
      simp only [encBits_apply, List.append_nil]
      induction l with
      | nil => rfl
      | cons v l ih => simp [streamEmit, ih]

/-- Closed-form binary target formula `(3 * nA + nB - 1) * (14 * d + 9) + nA * (6 * d + 3) + 1`
(agrees with `ovToLCS_target_of_nonempty` for all `nA ≥ 1, nB ≥ 1`). -/
private def targetFormula (q : (ℕ × ℕ) × ℕ) : ℕ :=
  let nA := q.1.1; let nB := q.1.2; let d := q.2
  (nA + nA + nA + nB - 1) * (14 * d + 9) + nA * (6 * d + 3) + 1

private theorem targetFormula_eq_ovToLCS {p : OVInstance}
    (hp₁ : p.left ≠ []) (hp₂ : p.right ≠ []) :
    targetFormula ((p.left.length, p.right.length), OV.dim p) = (ovToLCS p).target := by
  rw [ovToLCS_target_of_nonempty hp₁ hp₂, targetFormula]
  have hnA : 1 ≤ p.left.length := List.length_pos_of_ne_nil hp₁
  zify [show 1 ≤ 2 * p.left.length + p.right.length by omega,
    show 1 ≤ p.left.length + p.left.length + p.left.length + p.right.length by omega]
  ring

/-! ### 3. Main `ComputableInOWithOutput` reduction bound for `ovToLCS` -/

private def w4M (d : ℕ) : List Bool := encList encF6 (List.replicate (14 * d + 9) 4)
private def w5M (d : ℕ) : List Bool := encList encF6 (List.replicate (14 * d + 9) 5)
private def w3C (d : ℕ) : List Bool := encList encF6 (List.replicate (6 * d + 3) 3)

private def padW (p : OVInstance) : List Bool :=
  (List.replicate (p.left.length + p.right.length - 1) (w4M (OV.dim p))).flatten

private def dumW (p : OVInstance) : List Bool :=
  (List.replicate (p.left.length - 1)
    (w4M (OV.dim p) ++ w5M (OV.dim p) ++ w3C (OV.dim p))).flatten

private def xW (p : OVInstance) : List Bool :=
  padW p ++ streamXMidWord (OV.dim p) true p.left ++ padW p

private def yW (p : OVInstance) : List Bool :=
  dumW p ++ p.right.flatMap (bodyBWord (OV.dim p)) ++ dumW p ++ w4M (OV.dim p)

private theorem length_encOV_le_mul (p : OVInstance) :
    (encOV p).length + 1 ≤ 4 * ((p.left.length + p.right.length) * (OV.dim p + 1)) + 2 := by
  simpa only [Nat.mul_assoc] using OV.length_encOV_le p

private theorem computableInO_ovLeft :
    ComputableInOWithOutput OVInstance.left encOV (encList encBits)
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  encOV_left_inO.mono 4
    (fun p => by have := length_encOV_le_mul p; omega)
    (fun p => by have := length_encOV_le_mul p; omega)

private theorem computableInO_ovRight :
    ComputableInOWithOutput OVInstance.right encOV (encList encBits)
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  encOV_right_inO.mono 4
    (fun p => by have := length_encOV_le_mul p; omega)
    (fun p => by have := length_encOV_le_mul p; omega)

private theorem computableInO_ovLenA :
    ComputableInOWithOutput (fun p : OVInstance => p.left.length) encOV encUnary
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  computableInO_lenA.mono 4
    (fun p => by have := length_encOV_le_mul p; omega)
    (fun p => by have := length_encOV_le_mul p; omega)

private theorem computableInO_ovLenB :
    ComputableInOWithOutput (fun p : OVInstance => p.right.length) encOV encUnary
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  computableInO_lenB.mono 4
    (fun p => by have := length_encOV_le_mul p; omega)
    (fun p => by have := length_encOV_le_mul p; omega)

private theorem computableInO_repSymOV (c : Fin 6) (a b : ℕ) :
    ComputableInOWithOutput (fun p => encList encF6 (List.replicate (a * OV.dim p + b) c))
      encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  ((computableInO_repSymLinear c a b).comp computableInO_dim).mono 2
    (fun p => by have := (left_right_dim_le_mul p).2.2; omega)
    (fun p => by have := (left_right_dim_le_mul p).2.2; omega)

/-- Shared helper for `padW` and `dumW`: repeat a word `w p` of length `≤ C * (OV.dim p + 1)`
`k p` times (with `k p ≤ |p.left| + |p.right|` and `k p = 0` when `|p.left| + |p.right| = 0`) in
`O(M)`. -/
private theorem computableInO_repeatOVWord {w : OVInstance → List Bool}
    {k : OVInstance → ℕ} {C : ℕ}
    (hw : ComputableInOWithOutput w encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)))
    (hk : ComputableInOWithOutput k encOV encUnary
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)))
    (hwlen : ∀ p, (w p).length ≤ C * (OV.dim p + 1))
    (hkle : ∀ p, k p ≤ p.left.length + p.right.length) :
    ComputableInOWithOutput (fun p => (List.replicate (k p) (w p)).flatten) encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) := by
  refine (computableInO_repeatWord.comp (hw.prod hk)).mono (2 * C + 5) (fun p => ?_) (fun p => ?_)
  all_goals
    set N := p.left.length + p.right.length
    set M := N * (OV.dim p + 1)
    have hwl := hwlen p
    have hkl := hkle p
    have hd1 := dim_add_one_le_mul_add_one p
    have hterm : k p * ((w p).length + 1) + (w p).length ≤ (2 * C + 1) * (M + 1) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · have hk0 : k p = 0 := by omega
        have hd0 : OV.dim p = 0 := by
          have hp1 : p.left = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hp2 : p.right = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [OV.dim, hp1, hp2, listMax]
        rw [hk0, zero_mul, zero_add]
        rw [hd0] at hwl
        nlinarith
      · have h1 : k p * ((w p).length + 1) ≤ N * (C * (OV.dim p + 1) + 1) :=
          Nat.mul_le_mul hkl (by omega)
        have h2 : N * (C * (OV.dim p + 1) + 1) ≤ (C + 1) * M := by dsimp only [M]; nlinarith
        have h3 : (w p).length ≤ C * M := hwl.trans (by dsimp only [M]; nlinarith)
        nlinarith
    change _ ≤ (2 * C + 5) * (M + 1)
    dsimp only
    nlinarith

private theorem computableInO_padW :
    ComputableInOWithOutput padW encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  computableInO_repeatOVWord (C := 154) (computableInO_repSymOV 4 14 9)
    ((ComputableInOWithOutput.unaryPred'.comp_linear
      (computableInO_unaryAdd computableInO_ovLenA computableInO_ovLenB)).mono 3
      (fun _ => by omega) (fun _ => by omega))
    (fun p => (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega))
    (fun _ => Nat.sub_le _ 1)

private theorem computableInO_dumW :
    ComputableInOWithOutput dumW encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  computableInO_repeatOVWord (C := 374)
    ((((computableInO_repSymOV 4 14 9).bitsAppend' (computableInO_repSymOV 5 14 9)).bitsAppend'
      (computableInO_repSymOV 3 6 3)).mono 3 (fun _ => by omega) (fun _ => by omega))
    ((ComputableInOWithOutput.unaryPred'.comp_linear computableInO_ovLenA).mono 1
      (fun _ => by omega) (fun _ => by omega))
    (fun p => by
      have h4 : (w4M (OV.dim p)).length ≤ 154 * (OV.dim p + 1) :=
        (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega)
      have h5 : (w5M (OV.dim p)).length ≤ 154 * (OV.dim p + 1) :=
        (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega)
      have h3 : (w3C (OV.dim p)).length ≤ 66 * (OV.dim p + 1) :=
        (length_encList_fin6_le _).trans (by rw [List.length_replicate]; omega)
      simp only [List.length_append]; omega)
    (fun _ => by omega)

/-- Shared helper composing a linear `(d, l)` list-streaming machine with `(OV.dim p, side p)`. -/
private theorem computableInO_streamOVSide
    {f : ℕ × List (List Bool) → List Bool}
    {side : OVInstance → List (List Bool)}
    (hf : ComputableInOWithOutput f (encProd encUnary (encList encBits)) encBits
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1)
      (fun x => x.2.length * (x.1 + listMax List.length x.2 + 1) +
        (encList encBits x.2).length + x.1))
    (hside : ComputableInOWithOutput side encOV (encList encBits)
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)))
    (hlen : ∀ p, (side p).length ≤ p.left.length + p.right.length)
    (hmax : ∀ p, listMax List.length (side p) ≤ OV.dim p)
    (henc : ∀ p, (encList encBits (side p)).length ≤ (encOV p).length) :
    ComputableInOWithOutput (fun p => f (OV.dim p, side p)) encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) := by
  refine (hf.comp (OV.computableInO_dim.prod hside)).mono 10 (fun p => ?_) (fun p => ?_)
  all_goals
    have hle := left_right_dim_le_mul p
    have hL := OV.length_encOV_le p
    rw [Nat.mul_assoc] at hL
    have hl := hlen p
    have hm_max := hmax p
    have he := henc p
    have hm : (side p).length * (OV.dim p + listMax List.length (side p) + 1) ≤
        2 * ((p.left.length + p.right.length) * (OV.dim p + 1)) := by nlinarith
    dsimp only
    omega

private theorem computableInO_ovXW :
    ComputableInOWithOutput xW encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  ((computableInO_padW.bitsAppend'
    (computableInO_streamOVSide computableInO_streamXMid computableInO_ovLeft
      (fun _ => Nat.le_add_right _ _) listMax_left_le_dim
      (fun p => by enc_len [encOV_apply, encOVFields]))).bitsAppend' computableInO_padW).mono 3
    (fun _ => by omega) (fun _ => by omega)

private theorem computableInO_ovYW :
    ComputableInOWithOutput yW encOV encBits
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) :=
  (((computableInO_dumW.bitsAppend'
    (computableInO_streamOVSide computableInO_streamYBody computableInO_ovRight
      (fun _ => Nat.le_add_left _ _) listMax_right_le_dim
      (fun p => by enc_len [encOV_apply, encOVFields]))).bitsAppend'
    computableInO_dumW).bitsAppend' (computableInO_repSymOV 4 14 9)).mono 4
    (fun _ => by omega) (fun _ => by omega)

private theorem computableInO_ovTarget :
    ComputableInOWithOutput
      (fun p => targetFormula ((p.left.length, p.right.length), OV.dim p)) encOV encNat
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) := by
  let encT := encProd (encProd encNat encNat) encNat
  refine computableInO_of_ovStatsBin (f := targetFormula) ?_
  have hA : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encT encNat := by polytime
  have hB : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encT encNat := by polytime
  have hD : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encT encNat := by polytime
  have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 + q.1.1 + q.1.1 + q.1.2 - 1)
      encT encNat := by dsimp only [encT] at hA hB ⊢; fun_prop
  have h2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 14 * q.2 + 9) encT encNat := by
    dsimp only [encT] at hD ⊢; fun_prop
  have h3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 6 * q.2 + 3) encT encNat := by
    dsimp only [encT] at hD ⊢; fun_prop
  exact ((h1.binary_mul' h2).binary_add' (hA.binary_mul' h3)).binary_add' (.const 1)

/-- Shared helper equating the `encList encF6` encoding of a vector gadget with its streamed
word representation (`bodyAWord` / `bodyBWord`). -/
private theorem encList_vecBody_eq (pre₁ pre₂ suf cF cT : List (Fin 6)) (wF wT : List Bool)
    (hwF : encList encF6 (List.replicate 4 2 ++ cF) = wF)
    (hwT : encList encF6 (List.replicate 4 2 ++ cT) = wT) (d : ℕ) (u : List Bool) :
    encList encF6 (pre₁ ++ pre₂ ++
      u.flatMap (fun b => List.replicate 4 2 ++ if b then cT else cF) ++
      (List.replicate (d - u.length) (List.replicate 4 2 ++ cF)).flatten ++ List.replicate 4 2 ++
      suf) =
      encList encF6 pre₁ ++ encList encF6 pre₂ ++ (u.flatMap fun b => if b then wT else wF) ++
        (List.replicate (d - u.length) wF).flatten ++ w2_4 ++ encList encF6 suf := by
  have hbit (b : Bool) :
      encList encF6 (List.replicate 4 2 ++ if b then cT else cF) = if b then wT else wF := by
    cases b <;> simp only [hwT, hwF, Bool.false_eq_true, ↓reduceIte]
  simp only [encList_append, encList_flatMap, encList_flatten_replicate, hbit, hwF, w2_4]

/-- A `MultiTapeTM` `ComputableInOWithOutput` bound for `ovToLCS` with linear time and charged
workspace
`O((|p.left| + |p.right|) * (OV.dim p + 1))`. -/
theorem computableInO_ovToLCS :
    ComputableInOWithOutput ovToLCS encOV encLCSFin6
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1))
      (fun p => (p.left.length + p.right.length) * (OV.dim p + 1)) := by
  have hbody := computableInO_ovXW.prod (computableInO_ovYW.prod computableInO_ovTarget)
  have hcomb := computableInO_isEmpty.ite
    (ComputableInOWithOutput.const (encMid := encProd encBits (encProd encBits encNat))
      ([], ([], 1)))
    hbody
  have henc_eq (p : OVInstance) :
      encLCSFin6 (ovToLCS p) =
        encProd encBits (encProd encBits encNat)
          (if p.left.isEmpty || p.right.isEmpty then ([], ([], 1))
           else (xW p, (yW p, targetFormula ((p.left.length, p.right.length), OV.dim p)))) := by
    by_cases h : p.left.isEmpty || p.right.isEmpty
    · have hemp' : p.left = [] ∨ p.right = [] := by
        simpa [Bool.or_eq_true, List.isEmpty_iff] using h
      simp [h, ovToLCS_of_empty hemp', encLCSFin6_apply, encLCSFin6Fields, encList_nil]
    · have hne : p.left ≠ [] ∧ p.right ≠ [] := by
        simpa [Bool.or_eq_true, List.isEmpty_iff, not_or] using h
      have hpad_eq :
          encList encF6 (List.replicate
            ((p.left.length + p.right.length - 1) * (14 * OV.dim p + 9)) 4) = padW p := by
        simp only [padW, w4M]
        rw [encList_replicate, Nat.mul_comm, ← flatten_replicate_flatten, ← encList_replicate]
      have hbodyA_eq (u : List Bool) :=
        encList_vecBody_eq (List.replicate (14 * OV.dim p + 9) 5)
          (List.replicate (6 * OV.dim p + 3) 3) [] [0, 1, 0] [1, 1, 1]
          wA_false wA_true rfl rfl (OV.dim p) u
      have hbodyB_eq (v : List Bool) :=
        encList_vecBody_eq (List.replicate (14 * OV.dim p + 9) 4)
          (List.replicate (14 * OV.dim p + 9) 5) (List.replicate (6 * OV.dim p + 3) 3)
          [1, 0, 1] [0, 0, 0] wB_false wB_true rfl rfl (OV.dim p) v
      have hdum_eq :
          encList encF6 (List.replicate (p.left.length - 1)
            (List.replicate (14 * OV.dim p + 9) 4 ++ List.replicate (14 * OV.dim p + 9) 5 ++
              List.replicate (6 * OV.dim p + 3) 3)).flatten = dumW p := by
        simp only [dumW, encList_flatten_replicate, encList_append, w4M, w5M, w3C]
      simp only [h, Bool.false_eq_true, ↓reduceIte, encLCSFin6_apply, encLCSFin6Fields,
        encProd_apply, encBits_apply]
      have hX_eq : encList encF6 (ovToLCS p).fst = xW p := by
        rw [ovToLCS_fst_of_nonempty hne.1 hne.2]
        simp only [encList_append, hpad_eq, xW]
        cases h1 : p.left with
        | nil => exact absurd h1 hne.1
        | cons u us =>
          simp only [List.append_nil, encList_nil] at hbodyA_eq
          simp only [streamXMidWord, streamXMidWord_false_eq, encList_append, encList_flatMap,
            hbodyA_eq, bodyAWord]
      have hY_eq : encList encF6 (ovToLCS p).snd = yW p := by
        rw [ovToLCS_snd_of_nonempty hne.1 hne.2]
        simp only [encList_append, hdum_eq, encList_flatMap, hbodyB_eq, w4M, yW]
        rfl
      rw [hX_eq, hY_eq, targetFormula_eq_ovToLCS hne.1 hne.2]
  refine (hcomb.of_enc_eq henc_eq).mono 10 (fun p => ?_) (fun p => ?_)
  all_goals
    have hL := OV.length_encOV_le p
    rw [Nat.mul_assoc] at hL
    split_ifs <;> omega

end OV

/-! ### 4. Unconditional algorithmic reduction & conditional `OVH` lower bounds -/

/-- **Subquadratic `LCSFin6` decides `OV` in truly subquadratic time** (unconditional; preserves
the full exponent savings `ε` whenever `0 < ε ≤ 1` because `ovToLCS` runs in linear `O(N(d+1))`
time and outputs an encoding of length `O(N(d+1))`). -/
theorem DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6 {ε : ℝ} (hε : 0 < ε)
    (hLCS : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - ε)) :
    DecidableInTimeO OV encOV fun p =>
      ((p.left.length + p.right.length : ℕ) : ℝ) ^ (2 - min ε 1) * (OV.dim p + 1) ^ 2 :=
  OV.decidableInTimeO_of_reduction (E := 1) ovToLCS_mem_LCSFin6_iff
    (OV.computableInO_ovToLCS.mono 1
      (fun p => by simp only [pow_one]; nlinarith)
      (fun p => by simp only [pow_one]; nlinarith))
    hε.le hLCS

/-- **Orthogonal vectors hardness of `LCSFin6`** (encoding-length parameterization over the fixed
6-symbol alphabet `Fin 6`, paralleling `not_decidableInTimeO_diameter_of_OVH`): under `OVH`, for
every `ε > 0`, `LCSFin6` is not decidable in time `O(|encLCSFin6 inst| ^ (2 - ε))`. -/
theorem not_decidableInTimeO_lcsFin6_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - ε) := fun hLCS =>
  hOVH (min ε 1) (lt_min hε one_pos) 2 (hLCS.decidableInTimeO_OV_of_lcsFin6 hε)

/-- **String-length-parameterized `OVH` hardness of `LCSFin6`** (over the fixed 6-symbol alphabet
`Fin 6`, charging `+ |encLCSFin6|` to cover reading an arbitrarily huge binary `target`,
paralleling `not_decidableInTimeO_diameter_size_of_OVH`). -/
theorem not_decidableInTimeO_lcsFin6_size_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ^ (2 - ε) + (encLCSFin6 inst).length :=
  DecidableInTimeO.not_decidableInTimeO_size_of_length length_fst_add_snd_le_encLCSFin6
    (fun hε' => not_decidableInTimeO_lcsFin6_of_OVH hOVH hε') hε

end Cslib.Complexity
