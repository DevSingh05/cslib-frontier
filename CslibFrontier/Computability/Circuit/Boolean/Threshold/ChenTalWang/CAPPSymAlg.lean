/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.CAPPSymSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` Complexity for `⊕₂ ∘ SYM ∘ THR`-CAPP (Theorem 5.4)

Certifies the deterministic multi-tape Turing machine (`Turing.MultiTapeTM`) time and space
complexity of the streaming `⊕₂ ∘ SYM ∘ THR` CAPP algorithm `symCappEst`
([Chen, Tal, Wang, Section 5.2, Theorem 5.4, pp. 16–18][ChenTalWang2026]), proving unconditional
`ComputableInOWithOutput` bounds for `symCappStep`, `symCappInit`, and `symCappEst`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.symCappStepDelta`: per-round column-count increment.
* `Cslib.Circuits.Boolean.ChenTalWang.symCappStepN`, `.symCappStepW`, `.symCappStepTime`,
  `.symCappInitTime`, `.symCappEstTime`: explicit native `MultiTapeTM` time/space envelopes.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.linearPolyBox_comp_weaken`: generic `linearPolyBox`
  composition-weakening helper.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_symCappStep`, `.computableInO_symCappInit`,
  `.computableInO_symCappEst`: unconditional native `MultiTapeTM` `ComputableInOWithOutput`
  certificates for `symCappStep`, `symCappInit`, and `symCappEst`.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-Quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  STOC 2026 / ECCC TR26-039, Section 5.2, Theorem 5.4, pp. 16–18][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib Cslib.BitString
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Polynomial-time helper certificates -/

/-- Polynomial-time projections of all fields and basic derived lists of `XorSymThrCircuit`. -/
theorem xorSymThrCircuit_field_polyTime :
    ComputableInPolyTime XorSymThrCircuit.n encXorSymThrCircuit encUnary ∧
    ComputableInPolyTime XorSymThrCircuit.leftGates encXorSymThrCircuit (encList encIntLTFCode) ∧
    ComputableInPolyTime XorSymThrCircuit.leftTable encXorSymThrCircuit (encList encBool) ∧
    ComputableInPolyTime XorSymThrCircuit.rightGates encXorSymThrCircuit (encList encIntLTFCode) ∧
    ComputableInPolyTime XorSymThrCircuit.rightTable encXorSymThrCircuit (encList encBool) ∧
    ComputableInPolyTime (fun C : XorSymThrCircuit => C.leftGates.length)
      encXorSymThrCircuit encUnary ∧
    ComputableInPolyTime (fun C : XorSymThrCircuit => C.rightGates.length)
      encXorSymThrCircuit encUnary ∧
    ComputableInPolyTime (fun C : XorSymThrCircuit => C.leftGates ++ C.rightGates)
      encXorSymThrCircuit (encList encIntLTFCode) := by
  have hall : ComputableInPolyTime
      (fun C : XorSymThrCircuit => (C.n, C.leftGates, C.leftTable, C.rightGates, C.rightTable))
      encXorSymThrCircuit encXorSymThrCircuitFields :=
    ComputableInPolyTime.id'.of_enc_eq fun C => encXorSymThrCircuit_apply C
  have hn : ComputableInPolyTime XorSymThrCircuit.n encXorSymThrCircuit encUnary :=
    ((fst _ _).comp hall).of_enc_eq fun _ => rfl
  have hlG : ComputableInPolyTime XorSymThrCircuit.leftGates
      encXorSymThrCircuit (encList encIntLTFCode) :=
    ((fst _ _).comp ((snd _ _).comp hall)).of_enc_eq fun _ => rfl
  have hlT : ComputableInPolyTime XorSymThrCircuit.leftTable
      encXorSymThrCircuit (encList encBool) :=
    (bitsToList.comp ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp hall)))).of_enc_eq
      fun _ => rfl
  have hrG : ComputableInPolyTime XorSymThrCircuit.rightGates
      encXorSymThrCircuit (encList encIntLTFCode) :=
    ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hall)))).of_enc_eq fun _ => rfl
  have hrT : ComputableInPolyTime XorSymThrCircuit.rightTable
      encXorSymThrCircuit (encList encBool) :=
    (bitsToList.comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hall)))))
      |>.of_enc_eq fun _ => rfl
  have hm1 : ComputableInPolyTime (fun C : XorSymThrCircuit => C.leftGates.length)
      encXorSymThrCircuit encUnary := ((length_list encIntLTFCode).comp hlG).of_enc_eq fun _ => rfl
  have hm2 : ComputableInPolyTime (fun C : XorSymThrCircuit => C.rightGates.length)
      encXorSymThrCircuit encUnary := ((length_list encIntLTFCode).comp hrG).of_enc_eq fun _ => rfl
  have hgs : ComputableInPolyTime (fun C : XorSymThrCircuit => C.leftGates ++ C.rightGates)
      encXorSymThrCircuit (encList encIntLTFCode) :=
    ((listAppend encIntLTFCode).comp (hlG.prod hrG)).of_enc_eq fun _ => rfl
  exact ⟨hn, hlG, hlT, hrG, hrT, hm1, hm2, hgs⟩

/-- Polynomial-time computability of `symCappNumA`. -/
@[fun_prop]
theorem computableInPolyTime_symCappNumA :
    ComputableInPolyTime (fun x : ℕ × ℕ => symCappNumA x.1 x.2)
      (encProd encUnary encUnary) encNat := by
  have hK : ComputableInPolyTime ctwK encUnary encUnary :=
    (computableInPolyTime_ctwParams 1 1 one_ne_zero).1
  have hbase : ComputableInPolyTime (fun x : ℕ × ℕ => 4 * x.2 + 1)
      (encProd encUnary encUnary) encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_mul.comp ((const 4).prod (snd encUnary encUnary))).prod (const 1)))
  have hexp : ComputableInPolyTime (fun x : ℕ × ℕ => ctwK x.1 + 1)
      (encProd encUnary encUnary) encUnary :=
    unary_add.comp ((hK.comp (fst encUnary encUnary)).prod (const 1))
  exact (binary_pow' hbase hexp).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `symCappTotalSteps p q`. -/
theorem computableInPolyTime_symCappTotalSteps (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime (symCappTotalSteps p q) encXorSymThrCircuit encNat := by
  obtain ⟨_, hL, hR, _⟩ := computableInPolyTime_ctwParams p q hq
  obtain ⟨hn, _, _, _, _, hm1, hm2, _⟩ := xorSymThrCircuit_field_polyTime
  have hseedBits : ComputableInPolyTime
      (fun C : XorSymThrCircuit => 2 * ctwR p q C.n * ctwL C.n)
      encXorSymThrCircuit encUnary :=
    unary_mul.comp ((unary_mul.comp ((const 2).prod (hR.comp hn))).prod (hL.comp hn))
  have hnumS : ComputableInPolyTime
      (fun C : XorSymThrCircuit => 2 ^ (2 * ctwR p q C.n * ctwL C.n))
      encXorSymThrCircuit encNat := binary_two_pow.comp hseedBits
  have hA1 := computableInPolyTime_symCappNumA.comp (hn.prod hm1)
  have hA2 := computableInPolyTime_symCappNumA.comp (hn.prod hm2)
  exact (binary_mul.comp (hnumS.prod (binary_mul.comp (hA1.prod hA2)))).of_enc_eq fun _ => rfl

/-- Binary-tape encoding for a decoded `symCapp` tuple `(seed, (a₁, a₂))`. -/
abbrev encSymCappTuple : (List Bool × (List ℕ × List ℕ)) ↪ List Bool :=
  encProd encBits (encProd (encList encNat) (encList encNat))

/-- Binary-tape encoding for a tagged `𝔽₂`-monomial `(tag, vars)`. -/
abbrev encTaggedMonomial : (ℕ × List ℕ) ↪ List Bool :=
  encProd encNat (encList encNat)

/-- Polynomial-time computability of `symCappDecode p q`. -/
theorem computableInPolyTime_symCappDecode (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime (fun x : XorSymThrCircuit × ℕ => symCappDecode p q x.1 x.2)
      (encProd encXorSymThrCircuit encNat) encSymCappTuple := by
  obtain ⟨hK, hL, hR, _⟩ := computableInPolyTime_ctwParams p q hq
  obtain ⟨hn0, _, _, _, _, hm10, hm20, _⟩ := xorSymThrCircuit_field_polyTime
  let encX := encProd encXorSymThrCircuit encNat
  have hC : ComputableInPolyTime (fun x : XorSymThrCircuit × ℕ => x.1) encX encXorSymThrCircuit :=
    fst _ _
  have hidx : ComputableInPolyTime (fun x : XorSymThrCircuit × ℕ => x.2) encX encNat := snd _ _
  have hn : ComputableInPolyTime (fun x : XorSymThrCircuit × ℕ => x.1.n) encX encUnary :=
    (hn0.comp hC).of_enc_eq fun _ => rfl
  have hm1 : ComputableInPolyTime (fun x : XorSymThrCircuit × ℕ => x.1.leftGates.length)
      encX encUnary := (hm10.comp hC).of_enc_eq fun _ => rfl
  have hm2 : ComputableInPolyTime (fun x : XorSymThrCircuit × ℕ => x.1.rightGates.length)
      encX encUnary := (hm20.comp hC).of_enc_eq fun _ => rfl
  have hA1 := computableInPolyTime_symCappNumA.comp (hn.prod hm1)
  have hA2 := computableInPolyTime_symCappNumA.comp (hn.prod hm2)
  have hA12 := binary_mul.comp (hA1.prod hA2)
  have hrIdx := binary_div.comp (hidx.prod hA12)
  have hrem := binary_mod.comp (hidx.prod hA12)
  have hseedBits := unary_mul.comp
    ((unary_mul.comp ((const 2).prod (hR.comp hn))).prod (hL.comp hn))
  have hseed := bitsLow hseedBits hrIdx
  have hK1 := unary_add.comp ((hK.comp hn).prod (const 1))
  have hb1 := unary_to_binary.comp
    (unary_add.comp ((unary_mul.comp ((const 4).prod hm1)).prod (const 1)))
  have hb2 := unary_to_binary.comp
    (unary_add.comp ((unary_mul.comp ((const 4).prod hm2)).prod (const 1)))
  have ha1 := computableInPolyTime_baseDigits.comp
    ((hK1.prod hb1).prod (binary_div.comp (hrem.prod hA2)))
  have ha2 := computableInPolyTime_baseDigits.comp
    ((hK1.prod hb2).prod (binary_mod.comp (hrem.prod hA2)))
  exact (hseed.prod (ha1.prod ha2)).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `symCappKeep p q`. -/
theorem computableInPolyTime_symCappKeep (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime
      (fun x : (XorSymThrCircuit × (List Bool × (List ℕ × List ℕ))) × List (Option Bool) =>
        symCappKeep p q x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
      (encProd (encProd encXorSymThrCircuit encSymCappTuple)
        (encList (encSilentOption encBool))) encBool := by
  obtain ⟨hn0, _, _, _, _, hm10, _, _⟩ := xorSymThrCircuit_field_polyTime
  let S := XorSymThrCircuit × (List Bool × (List ℕ × List ℕ))
  let encS := encProd encXorSymThrCircuit
    (encProd encBits (encProd (encList encNat) (encList encNat)))
  let encRow := encList (encSilentOption encBool)
  let encX := encProd encS encRow
  have hS : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1) encX encS := fst _ _
  have hρ : ComputableInPolyTime (fun x : S × List (Option Bool) => x.2) encX encRow := snd _ _
  have hC : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1.1)
      encX encXorSymThrCircuit := (fst _ _).comp hS
  have hdec : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1.2)
      encX (encProd encBits (encProd (encList encNat) (encList encNat))) := (snd _ _).comp hS
  have hseed : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1.2.1) encX encBits :=
    (fst _ _).comp hdec
  have ha1 : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1.2.2.1)
      encX (encList encNat) := (fst _ _).comp ((snd _ _).comp hdec)
  have ha2 : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1.2.2.2)
      encX (encList encNat) := (snd _ _).comp ((snd _ _).comp hdec)
  have hn : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1.1.n) encX encUnary :=
    (hn0.comp hC).of_enc_eq fun _ => rfl
  have hm1 : ComputableInPolyTime (fun x : S × List (Option Bool) => x.1.1.leftGates.length)
      encX encUnary := (hm10.comp hC).of_enc_eq fun _ => rfl
  have hT := (computableInPolyTime_cappSchedule p q hq).2.1.comp hn
  have hcnt : ComputableInPolyTime
      (fun x : S × List (Option Bool) => x.2.countP Option.isNone) encX encNat :=
    unary_to_binary.comp (countPWithInput hρ
      ((of_finite (encIn := encSilentOption encBool) (encOut := encBool) Option.isNone).comp
        (snd _ _)))
  have hgood := (of_finite (encIn := encBool) (encOut := encBool) Bool.not).comp
    (binary_lt' hT hcnt)
  have hadv := computableInPolyTime_ctwSubcubeAdvice p q hq
  have h1 := beq (hadv.comp (hn.prod ((listTakeWithInput hρ hm1).prod hseed))) ha1
  have h2 := beq (hadv.comp (hn.prod ((listDropWithInput hρ hm1).prod hseed))) ha2
  have hand : ComputableInPolyTime (fun b : (Bool × Bool) × Bool => b.1.1 && b.1.2 && b.2)
      (encProd (encProd encBool encBool) encBool) encBool := of_finite _
  refine (hand.comp ((hgood.prod h1).prod h2)).of_enc_eq fun x => congrArg encBool ?_
  simp only [Function.comp_def, symCappKeep]
  by_cases h : x.2.countP Option.isNone ≤ ctwFreeT p q x.1.1.n
  · have hnot : ¬ ctwFreeT p q x.1.1.n < x.2.countP Option.isNone := Nat.not_lt.mpr h
    simp [h, hnot]
  · have hlt : ctwFreeT p q x.1.1.n < x.2.countP Option.isNone := Nat.lt_of_not_ge h
    simp [h, hlt]

/-! ### 2. Native `MultiTapeTM` complexity of `symCappStep`, `symCappInit`, and `symCappEst` -/

/-- Per-round column-count increment added to `st.acc` by `symCappStep p q`. -/
@[expose] noncomputable def symCappStepDelta (p q : ℕ) (st : SymCappState) : ℕ :=
  let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
  let P := symCappTuplePoly p q st.C seed a₁ a₂
  let cnts := polyThrColumnCounts st.C.n st.I (st.C.leftGates ++ st.C.rightGates) P
  sumMatchingCounts st.cols cnts (symCappKeep p q st.C seed a₁ a₂)

/-- Streaming list-size envelope for one round of `symCappStep`. -/
@[expose] noncomputable def symCappStepN (p q : ℕ) (st : SymCappState) : ℕ :=
  singlePolyBoxN p q st.C.n st.C.leftGates.length +
    singlePolyBoxN p q st.C.n st.C.rightGates.length +
    2 ^ (compIndices st.C.n st.I).length + st.cols.length

/-- Per-element width envelope for one round of `symCappStep`. -/
@[expose] noncomputable def symCappStepW (p q : ℕ) (st : SymCappState) : ℕ :=
  (encXorSymThrCircuit st.C).length + (encList encNat st.I).length +
    listMax (fun ρ => (encList (encSilentOption encBool) ρ).length) st.cols +
    st.cols.length.size + 2 * ctwR p q st.C.n * ctwL st.C.n +
    (encNat st.idx).length + (encNat st.acc).length + 1

/-- Combined time and space envelope for one round of `symCappStep`. -/
@[expose] noncomputable def symCappStepTime (p q d c : ℕ) (st : SymCappState) : ℕ :=
  let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
  let P := symCappTuplePoly p q st.C seed a₁ a₂
  linearPolyBox (encSymCappState st).length (symCappStepN p q st) (symCappStepW p q st) d +
    polyThrColumnCountsTime c ((st.C.n, st.I), (st.C.leftGates ++ st.C.rightGates, P))

/-- Combined time and space envelope for `symCappInit`. -/
@[expose] noncomputable def symCappInitTime (p q d : ℕ) (C : XorSymThrCircuit) : ℕ :=
  let gs := C.leftGates ++ C.rightGates
  let I := findGoodPartition C.n (ctwPartK p q C.n) gs
  linearPolyBox (encXorSymThrCircuit C).length
    (findPartBoxN C.n (ctwPartK p q C.n) gs + 2 ^ (C.n - I.length))
    ((encXorSymThrCircuit C).length + (encList encNat I).length + 1) d

/-- Combined time and space envelope for `symCappEst`. -/
@[expose] noncomputable def symCappEstTime (p q d_i d_s c_b d_p : ℕ) (C : XorSymThrCircuit) : ℕ :=
  let nSteps := symCappTotalSteps p q C
  let st0 := symCappInit p q C
  let R := listMax (fun j => symCappStepTime p q d_s c_b ((symCappStep p q)^[j] st0))
    (List.range (nSteps + 1))
  let B := listMax (fun j => (encSymCappState ((symCappStep p q)^[j] st0)).length)
    (List.range (nSteps + 1))
  let stFin := (symCappStep p q)^[nSteps] st0
  ((encXorSymThrCircuit C).length + 1) ^ d_p + symCappInitTime p q d_i C +
    (nSteps + 1) * (R + B + ((encNat nSteps).length + 1) ^ 2) +
    (stFin.C.n + (encNat stFin.acc).length + 1) ^ d_p

/-- Generic weakening for composing two `linearPolyBox` computations when the intermediate input
size and width are `≼ W`. -/
theorem linearPolyBox_comp_weaken {ι : Type} {E₁ E₂ N₁ N₂ N W₁ W₂ W : ι → ℕ} {d₁ d₂ : ℕ}
    (hN₁ : ∀ x, N₁ x ≤ N x) (hN₂ : ∀ x, N₂ x ≤ N x) (hW₁ : ∀ x, W₁ x ≤ W x)
    (hE₂ : E₂ ≼ W) (hW₂ : W₂ ≼ W) :
    (fun x => linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁ + linearPolyBox (E₂ x) (N₂ x) (W₂ x) d₂) ≼
      fun x => linearPolyBox (E₁ x) (N x) (W x) (max (max d₁ d₂) 1) := by
  let D := max (max d₁ d₂) 1
  obtain ⟨cE, hcE⟩ := hE₂
  obtain ⟨cW, hcW⟩ := hW₂
  refine ⟨(cW + 1) ^ d₂ + cE + 4, fun x => ?_⟩
  have h1 : linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁ ≤ linearPolyBox (E₁ x) (N x) (W x) D :=
    linearPolyBox_mono le_rfl (hN₁ x) (hW₁ x) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hw2 : W₂ x + 1 ≤ (cW + 1) * (W x + 1) := by have := hcW x; nlinarith
  have hwp : (W₂ x + 1) ^ d₂ ≤ (cW + 1) ^ d₂ * (W x + 1) ^ D :=
    ((Nat.pow_le_pow_left hw2 d₂).trans_eq (Nat.mul_pow _ _ _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hprod : (N₂ x + 1) * (W₂ x + 1) ^ d₂ ≤ (cW + 1) ^ d₂ * ((N x + 1) * (W x + 1) ^ D) :=
    (Nat.mul_le_mul (Nat.add_le_add_right (hN₂ x) 1) hwp).trans_eq (by ring)
  have hE : E₂ x ≤ cE * ((N x + 1) * (W x + 1) ^ D) := by
    have hD1 : W x + 1 ≤ (W x + 1) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) _
    have h1N : (W x + 1) ^ D ≤ (N x + 1) * (W x + 1) ^ D :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have := hcE x; nlinarith
  set A := E₁ x + (N x + 1) * (W x + 1) ^ D
  have hprod' : (N₂ x + 1) * (W₂ x + 1) ^ d₂ ≤ (cW + 1) ^ d₂ * A :=
    hprod.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hE' : E₂ x ≤ cE * A := hE.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hsum : linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁ + linearPolyBox (E₂ x) (N₂ x) (W₂ x) d₂ ≤
      A + cE * A + (cW + 1) ^ d₂ * A := by
    dsimp only [linearPolyBox] at h1 ⊢; omega
  have hfac : A + cE * A + (cW + 1) ^ d₂ * A = ((cW + 1) ^ d₂ + cE + 1) * A := by ring
  rw [hfac] at hsum
  exact hsum.trans (Nat.mul_le_mul (by omega) (Nat.le_succ A))

/-- Linear-time projections of the fields of `SymCappState` from `encSymCappState`. -/
theorem symCappState_field_projs :
    ComputableInOWithOutput SymCappState.C encSymCappState encXorSymThrCircuit
      (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) ∧
    ComputableInOWithOutput SymCappState.I encSymCappState (encList encNat)
      (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) ∧
    ComputableInOWithOutput SymCappState.cols encSymCappState
      (encList (encList (encSilentOption encBool)))
      (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) ∧
    ComputableInOWithOutput SymCappState.idx encSymCappState encNat
      (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) ∧
    ComputableInOWithOutput SymCappState.acc encSymCappState encNat
      (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) := by
  have hall : ComputableInOWithOutput
      (fun st : SymCappState => (st.C, st.I, st.cols, st.idx, st.acc))
      encSymCappState encSymCappStateFields
      (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) :=
    ComputableInOWithOutput.id'.of_enc_eq fun st => encSymCappState_apply st
  exact ⟨hall.fst', hall.snd'.fst', hall.snd'.snd'.fst', hall.snd'.snd'.snd'.fst',
    hall.snd'.snd'.snd'.snd'⟩

/-- Field-size inequalities for `XorSymThrCircuit`. -/
theorem xorSymThrCircuit_field_le_enc (C : XorSymThrCircuit) :
    C.n ≤ (encXorSymThrCircuit C).length ∧
    C.leftGates.length ≤ (encXorSymThrCircuit C).length ∧
    C.rightGates.length ≤ (encXorSymThrCircuit C).length ∧
    C.leftTable.length ≤ (encXorSymThrCircuit C).length ∧
    C.rightTable.length ≤ (encXorSymThrCircuit C).length ∧
    (encList encIntLTFCode (C.leftGates ++ C.rightGates)).length ≤
      (encXorSymThrCircuit C).length := by
  rw [encXorSymThrCircuit_apply, encXorSymThrCircuitFields]
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
  have h1 : C.leftGates.length ≤ (encList encIntLTFCode C.leftGates).length := by
    simp [Cslib.Encoding.length_encList]
  have h2 : C.rightGates.length ≤ (encList encIntLTFCode C.rightGates).length := by
    simp [Cslib.Encoding.length_encList]
  have ha : (encList encIntLTFCode (C.leftGates ++ C.rightGates)).length =
      (encList encIntLTFCode C.leftGates).length + (encList encIntLTFCode C.rightGates).length := by
    simp [length_encList]
  omega

/-- Encoded-size bound on `symCappDecode p q st.C st.idx` in terms of `symCappStepW p q st`. -/
theorem length_enc_symCappDecode_le (p q : ℕ) (st : SymCappState) :
    (encSymCappTuple (symCappDecode p q st.C st.idx)).length ≤
      130 * (symCappStepW p q st + 1) ^ 2 := by
  set W := symCappStepW p q st
  obtain ⟨hn, hm1, hm2, _, _, _⟩ := xorSymThrCircuit_field_le_enc st.C
  have hE : (encXorSymThrCircuit st.C).length ≤ W := by unfold W symCappStepW; omega
  have hS : 2 * ctwR p q st.C.n * ctwL st.C.n ≤ W := by unfold W symCappStepW; omega
  have hK : ctwK st.C.n + 1 ≤ 4 * (W + 1) := by
    unfold ctwK; have := Nat.log_le_self 2 st.C.n; omega
  have hbd (m : ℕ) (hm : m ≤ W) (v : ℕ) :
      (encList encNat (baseDigits (ctwK st.C.n + 1) (4 * m + 1) v)).length ≤ 40 * (W + 1) ^ 2 := by
    refine (length_encList_le_mul encNat (b := 4 * m + 1) (length_baseDigits _ _ _).le fun u hu =>
      by rw [length_encNat_eq_size]
         exact (Nat.size_le_self u).trans (mem_baseDigits_lt (by omega) hu).le).trans ?_
    have := Nat.mul_le_mul hK (show 2 * (4 * m + 1) + 1 ≤ 9 * (W + 1) by omega)
    nlinarith
  unfold symCappDecode
  simp only [length_encProd, encBits_apply, length_lowBits]
  have hb1 := hbd st.C.leftGates.length (hm1.trans hE)
    (st.idx %
      (symCappNumA st.C.n st.C.leftGates.length * symCappNumA st.C.n st.C.rightGates.length) /
      symCappNumA st.C.n st.C.rightGates.length)
  have hb2 := hbd st.C.rightGates.length (hm2.trans hE)
    (st.idx %
      (symCappNumA st.C.n st.C.leftGates.length * symCappNumA st.C.n st.C.rightGates.length) %
      symCappNumA st.C.n st.C.rightGates.length)
  have hWsq : W ≤ (W + 1) ^ 2 := (Nat.le_succ W).trans (Nat.le_self_pow (by decide) _)
  nlinarith

/-- Encoded-size bound on any tagged term in `listApproxPolyFor` during `symCappStep`. -/
theorem length_enc_symCapp_listApprox_mem (p q : ℕ) (st : SymCappState) {m : ℕ}
    (hm : m ≤ symCappStepW p q st) (a : List ℕ) {e : ℕ × List ℕ}
    (he : e ∈ listApproxPolyFor (ctwL st.C.n) (ctwR p q st.C.n) (ctwK st.C.n) m (ctwW p q st.C.n)
      (symCappDecode p q st.C st.idx).1 a) :
    (encTaggedMonomial e).length ≤ 256 * ((symCappStepW p q st + 1) ^ 3 + 1) := by
  set W := symCappStepW p q st
  obtain ⟨he1, hlen, hlt⟩ := (listApproxPolyFor_bounds _ _ _ _ _ _ _).2 e he
  have hnW : st.C.n ≤ W :=
    (xorSymThrCircuit_field_le_enc st.C).1.trans (by unfold W symCappStepW; omega)
  have hKW : ctwK st.C.n + 1 ≤ 4 * (W + 1) := by
    unfold ctwK; have := Nat.log_le_self 2 st.C.n; omega
  have hwW : ctwW p q st.C.n ≤ W + 3 := by
    unfold ctwW; have := Nat.div_le_self st.C.n (max 1 ⌈(st.C.n : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊)
    omega
  have hdeg : (ctwK st.C.n + 1) * (2 * ctwW p q st.C.n) ≤ 32 * (W + 1) ^ 2 := by
    have := Nat.mul_le_mul hKW (show 2 * ctwW p q st.C.n ≤ 8 * (W + 1) by omega)
    nlinarith
  have hmon : (encList encNat e.2).length ≤ 32 * (W + 1) ^ 2 * (2 * (W + 1) + 1) :=
    length_encList_le_mul encNat (hlen.trans hdeg) fun i hi => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_self i).trans ((hlt i hi).le.trans (hm.trans (Nat.le_succ _)))
  have htag : (encNat e.1).length ≤ W + 1 := by
    rw [length_encNat_eq_size]; exact (Nat.size_le_self _).trans (he1.trans (hm.trans (by omega)))
  rw [length_encProd]; nlinarith

/-- Bit-length bound on `symCappStepN p q st` in terms of `(symCappStepW p q st + 1) ^ 3`. -/
theorem size_symCappStepN_le (p q : ℕ) (st : SymCappState) :
    (symCappStepN p q st).size ≤ 256 * ((symCappStepW p q st + 1) ^ 3 + 1) := by
  set W := symCappStepW p q st
  have hEW : (encXorSymThrCircuit st.C).length ≤ W := by unfold W symCappStepW; omega
  have hnW : st.C.n ≤ W := (xorSymThrCircuit_field_le_enc st.C).1.trans hEW
  have hKW : ctwK st.C.n + 1 ≤ 4 * (W + 1) := by
    unfold ctwK; have := Nat.log_le_self 2 st.C.n; omega
  have hwW : ctwW p q st.C.n ≤ W + 3 := by
    unfold ctwW; have := Nat.div_le_self st.C.n (max 1 ⌈(st.C.n : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊)
    omega
  have hsp (m : ℕ) (hm : m ≤ W) : singlePolyBoxN p q st.C.n m < 2 ^ (64 * (W + 1) ^ 3) := by
    have hm1 : m + 1 < 2 ^ (W + 1) := (by omega : m + 1 ≤ W + 1).trans_lt Nat.lt_two_pow_self
    have hw1 : 2 * ctwW p q st.C.n + 1 < 2 ^ (2 * W + 8) :=
      (by omega : 2 * ctwW p q st.C.n + 1 ≤ 2 * W + 7).trans_lt (by
        have := Nat.lt_two_pow_self (n := 2 * W + 8); omega)
    have hbase : (m + 1) * (2 * ctwW p q st.C.n + 1) * (m + 1) ^ (2 * ctwW p q st.C.n) ≤
        2 ^ ((W + 1) * (2 * ctwW p q st.C.n + 1) + (2 * W + 8)) := by
      calc _ ≤ 2 ^ (W + 1) * 2 ^ (2 * W + 8) * (2 ^ (W + 1)) ^ (2 * ctwW p q st.C.n) :=
            Nat.mul_le_mul (Nat.mul_le_mul hm1.le hw1.le) (Nat.pow_le_pow_left hm1.le _)
        _ = 2 ^ ((W + 1) * (2 * ctwW p q st.C.n + 1) + (2 * W + 8)) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have hexp : ((W + 1) * (2 * ctwW p q st.C.n + 1) + (2 * W + 8)) * (ctwK st.C.n + 1) <
        64 * (W + 1) ^ 3 := by
      have h1 : (W + 1) * (2 * ctwW p q st.C.n + 1) + (2 * W + 8) ≤ 15 * (W + 1) ^ 2 := by
        have := Nat.mul_le_mul_left (W + 1) (show 2 * ctwW p q st.C.n + 1 ≤ 7 * (W + 1) by omega)
        nlinarith
      have := Nat.mul_le_mul h1 hKW; nlinarith
    calc singlePolyBoxN p q st.C.n m
        ≤ (2 ^ ((W + 1) * (2 * ctwW p q st.C.n + 1) + (2 * W + 8))) ^ (ctwK st.C.n + 1) :=
          Nat.pow_le_pow_left hbase _
      _ = 2 ^ (((W + 1) * (2 * ctwW p q st.C.n + 1) + (2 * W + 8)) * (ctwK st.C.n + 1)) := by
          rw [← pow_mul]
      _ < 2 ^ (64 * (W + 1) ^ 3) := Nat.pow_lt_pow_right (by decide) hexp
  have h1 := hsp st.C.leftGates.length ((xorSymThrCircuit_field_le_enc st.C).2.1.trans hEW)
  have h2 := hsp st.C.rightGates.length ((xorSymThrCircuit_field_le_enc st.C).2.2.1.trans hEW)
  have hW3 : W ≤ (W + 1) ^ 3 := (Nat.le_succ W).trans (Nat.le_self_pow (by decide) _)
  have hcomp : (compIndices st.C.n st.I).length ≤ st.C.n :=
    (List.length_filter_le _ _).trans (by simp)
  have h3 : 2 ^ (compIndices st.C.n st.I).length ≤ 2 ^ (64 * (W + 1) ^ 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : st.cols.length < 2 ^ (64 * (W + 1) ^ 3) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by
      have hcs : st.cols.length.size ≤ W := by unfold W symCappStepW; omega
      omega))
  have htot : symCappStepN p q st < 2 ^ (64 * (W + 1) ^ 3 + 2) := by
    unfold symCappStepN; rw [pow_add]; norm_num; omega
  exact (Nat.size_le.mpr htot).trans (by nlinarith)

/-- Compile both left and right tagged list-approximation polynomials in streaming `linearPolyBox`
time at width `(symCappStepW p q st + 1) ^ 3`. -/
theorem computableInO_symCappBranchPolys_box (p q : ℕ) (hq : q ≠ 0) :
    ∃ d1 d2,
      ComputableInOWithOutput
        (fun st : SymCappState =>
          let dec := symCappDecode p q st.C st.idx
          listApproxPolyFor (ctwL st.C.n) (ctwR p q st.C.n) (ctwK st.C.n)
            st.C.leftGates.length (ctwW p q st.C.n) dec.1 dec.2.1)
        encSymCappState (encList encTaggedMonomial)
        (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
          ((symCappStepW p q st + 1) ^ 3) d1)
        (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
          ((symCappStepW p q st + 1) ^ 3) d1) ∧
      ComputableInOWithOutput
        (fun st : SymCappState =>
          let dec := symCappDecode p q st.C st.idx
          listApproxPolyFor (ctwL st.C.n) (ctwR p q st.C.n) (ctwK st.C.n)
            st.C.rightGates.length (ctwW p q st.C.n) dec.1 dec.2.2)
        encSymCappState (encList encTaggedMonomial)
        (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
          ((symCappStepW p q st + 1) ^ 3) d2)
        (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
          ((symCappStepW p q st + 1) ^ 3) d2) := by
  let N := symCappStepN p q; let W := symCappStepW p q
  let W3 (st : SymCappState) := (W st + 1) ^ 3
  have hW_W3 (st : SymCappState) : W st ≤ W3 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hC0, _, _, hidx0, _⟩ := symCappState_field_projs
  obtain ⟨hn_pt, _, _, _, _, hm1_pt, hm2_pt, _⟩ := xorSymThrCircuit_field_polyTime
  have hC := hC0.weaken (T' := fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) 1)
    (S' := fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hidx := hidx0.weaken
    (T' := fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) 1)
    (S' := fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hC_sz : (fun st : SymCappState => (encXorSymThrCircuit st.C).length) ≼ W3 :=
    ⟨1, fun st => by dsimp only; have := hW_W3 st; dsimp only [W, symCappStepW] at this; omega⟩
  have hCidx_sz : (fun st : SymCappState =>
      (encProd encXorSymThrCircuit encNat (st.C, st.idx)).length) ≼ W3 :=
    ⟨2, fun st => by
      dsimp only; rw [length_encProd]; dsimp only
      have := hW_W3 st; dsimp only [W, symCappStepW] at this; omega⟩
  obtain ⟨_, hdec0⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hC hidx)
    (computableInPolyTime_symCappDecode p q hq) hCidx_sz
  have hdec := hdec0.of_enc_eq (g := fun st : SymCappState => symCappDecode p q st.C st.idx)
    fun _ => rfl
  obtain ⟨_, hn0⟩ := computableInO_comp_polyTime_box hC hn_pt hC_sz
  have hn := hn0.of_enc_eq (g := fun st : SymCappState => st.C.n) fun _ => rfl
  obtain ⟨_, hm10⟩ := computableInO_comp_polyTime_box hC hm1_pt hC_sz
  have hm1 := hm10.of_enc_eq (g := fun st : SymCappState => st.C.leftGates.length) fun _ => rfl
  obtain ⟨_, hm20⟩ := computableInO_comp_polyTime_box hC hm2_pt hC_sz
  have hm2 := hm20.of_enc_eq (g := fun st : SymCappState => st.C.rightGates.length) fun _ => rfl
  have hdec_sz : (fun st : SymCappState =>
      (encProd encBits (encProd (encList encNat) (encList encNat))
        (symCappDecode p q st.C st.idx)).length) ≼ W3 :=
    ⟨130, fun st => (length_enc_symCappDecode_le p q st).trans
      (Nat.mul_le_mul_left 130
        ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3)).trans (Nat.le_succ _)))⟩
  have hseed_le : (fun st : SymCappState => (symCappDecode p q st.C st.idx).1.length) ≼ W3 :=
    ⟨1, fun st => by
      dsimp only [symCappDecode]; rw [length_lowBits]
      have := hW_W3 st; dsimp only [W, symCappStepW] at this; omega⟩
  have ha1_sz : (fun st : SymCappState =>
      (encList encNat (symCappDecode p q st.C st.idx).2.1).length) ≼ W3 :=
    (BigOLe.of_le fun st => by
      have := length_encProd encBits (encProd (encList encNat) (encList encNat))
        (symCappDecode p q st.C st.idx)
      have := length_encProd (encList encNat) (encList encNat) (symCappDecode p q st.C st.idx).2
      omega).trans hdec_sz
  have ha2_sz : (fun st : SymCappState =>
      (encList encNat (symCappDecode p q st.C st.idx).2.2).length) ≼ W3 :=
    (BigOLe.of_le fun st => by
      have := length_encProd encBits (encProd (encList encNat) (encList encNat))
        (symCappDecode p q st.C st.idx)
      have := length_encProd (encList encNat) (encList encNat) (symCappDecode p q st.C st.idx).2
      omega).trans hdec_sz
  have hfield_W3 (f : XorSymThrCircuit → ℕ) (hf : ∀ C, f C ≤ (encXorSymThrCircuit C).length) :
      (fun st : SymCappState => f st.C) ≼ W3 :=
    ⟨1, fun st => by
      dsimp only
      exact ((hf st.C).trans (by unfold W symCappStepW; omega)).trans ((hW_W3 st).trans (by omega))⟩
  obtain ⟨d1, hP1⟩ := computableInO_listApproxPolyFor_box p q hq hn hm1 hdec.fst' hdec.snd'.fst'
    (hfield_W3 _ fun C => (xorSymThrCircuit_field_le_enc C).1)
    (hfield_W3 _ fun C => (xorSymThrCircuit_field_le_enc C).2.1) hseed_le ha1_sz
    (fun _ => length_baseDigits _ _ _) (fun _ _ hu => mem_baseDigits_lt (by omega) hu)
    (BigOLe.of_le fun st => by
      dsimp only [N, symCappStepN]
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  obtain ⟨d2, hP2⟩ := computableInO_listApproxPolyFor_box p q hq hn hm2 hdec.fst' hdec.snd'.snd'
    (hfield_W3 _ fun C => (xorSymThrCircuit_field_le_enc C).1)
    (hfield_W3 _ fun C => (xorSymThrCircuit_field_le_enc C).2.2.1) hseed_le ha2_sz
    (fun _ => length_baseDigits _ _ _) (fun _ _ hu => mem_baseDigits_lt (by omega) hu)
    (BigOLe.of_le fun st => by
      dsimp only [N, symCappStepN]
      exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  exact ⟨d1, d2, hP1, hP2⟩

/-- Filter a tagged list-approximation polynomial by a symmetric Boolean lookup table in streaming
`linearPolyBox` time at width `(symCappStepW p q st + 1) ^ 3`. -/
theorem computableInO_symCappFilterTable_box {p q dT dP : ℕ}
    {tab : SymCappState → List Bool} {P : SymCappState → List (ℕ × List ℕ)}
    (htab : ComputableInOWithOutput tab encSymCappState (encList encBool)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        ((symCappStepW p q st + 1) ^ 3) dT)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        ((symCappStepW p q st + 1) ^ 3) dT))
    (hP : ComputableInOWithOutput P encSymCappState (encList encTaggedMonomial)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        ((symCappStepW p q st + 1) ^ 3) dP)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        ((symCappStepW p q st + 1) ^ 3) dP))
    (htab_len : ∀ st, (tab st).length ≤ (encXorSymThrCircuit st.C).length)
    (hP_len : (fun st => (P st).length) ≼ symCappStepN p q)
    (hP_mem : ∀ st, ∀ e ∈ P st,
      (encTaggedMonomial e).length ≤ 256 * ((symCappStepW p q st + 1) ^ 3 + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun st => (P st).filter fun e => (tab st).getD e.1 false)
      encSymCappState (encList encTaggedMonomial)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        ((symCappStepW p q st + 1) ^ 3) d)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        ((symCappStepW p q st + 1) ^ 3) d) := by
  let W := symCappStepW p q
  let W3 (st : SymCappState) := (W st + 1) ^ 3
  have hW_W3 (st : SymCappState) : W st ≤ W3 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hfilt_pt : ComputableInPolyTime
      (fun q : List Bool × (ℕ × List ℕ) => q.1.getD q.2.1 false)
      (encProd (encList encBool) (encProd encNat (encList encNat))) encBool :=
    ((of_finite (encIn := encSilentOption encBool) (encOut := encBool)
      fun o => o.getD false).comp (listGetElem?_binary_with (fst _ _)
        ((fst _ _).comp (snd _ _)))).of_enc_eq fun q =>
      congrArg encBool (by simp [List.getD_eq_getElem?_getD])
  have htab_sz : (fun st : SymCappState => (encList encBool (tab st)).length) ≼ W3 :=
    ⟨3, fun st => by
      dsimp only
      have h3 : (encList encBool (tab st)).length = (tab st).length * 3 :=
        length_encList_of_forall encBool (tab st) (k := 1) fun b _ => by rw [encBool_apply]; rfl
      have hW := (htab_len st).trans (by unfold W symCappStepW; omega : _ ≤ W st)
      have := hW_W3 st
      omega⟩
  exact computableInO_streamFilterWith_box htab hP hfilt_pt htab_sz hP_len ⟨256, hP_mem⟩

/-- Compile `symCappTuplePoly p q st.C dec.1 dec.2.1 dec.2.2` in streaming `linearPolyBox` time
from `SymCappState`. -/
theorem computableInO_symCappTuplePoly_box (p q : ℕ) (hq : q ≠ 0) :
    ∃ d, ComputableInOWithOutput
      (fun st : SymCappState =>
        let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
        symCappTuplePoly p q st.C seed a₁ a₂)
      encSymCappState encF2Poly
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        (symCappStepW p q st) d)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        (symCappStepW p q st) d) := by
  let N := symCappStepN p q
  let W := symCappStepW p q
  let W3 (st : SymCappState) := (W st + 1) ^ 3
  have hW_W3 (st : SymCappState) : W st ≤ W3 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hC0, _, _, _, _⟩ := symCappState_field_projs
  obtain ⟨_, _, hlT_pt, _, hrT_pt, hm1_pt, _, _⟩ := xorSymThrCircuit_field_polyTime
  have hC := hC0.weaken (T' := fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) 1)
    (S' := fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hC_sz : (fun st : SymCappState => (encXorSymThrCircuit st.C).length) ≼ W3 :=
    ⟨1, fun st => by dsimp only; have := hW_W3 st; dsimp only [W, symCappStepW] at this; omega⟩
  obtain ⟨_, htab10⟩ := computableInO_comp_polyTime_box hC hlT_pt hC_sz
  have htab1 := htab10.of_enc_eq (g := fun st : SymCappState => st.C.leftTable) fun _ => rfl
  obtain ⟨_, htab20⟩ := computableInO_comp_polyTime_box hC hrT_pt hC_sz
  have htab2 := htab20.of_enc_eq (g := fun st : SymCappState => st.C.rightTable) fun _ => rfl
  obtain ⟨_, hm10⟩ := computableInO_comp_polyTime_box hC hm1_pt hC_sz
  have hm1 := hm10.of_enc_eq (g := fun st : SymCappState => st.C.leftGates.length) fun _ => rfl
  obtain ⟨_, _, hP1, hP2⟩ := computableInO_symCappBranchPolys_box p q hq
  have hP1_len : (fun st => (listApproxPolyFor (ctwL st.C.n) (ctwR p q st.C.n) (ctwK st.C.n)
      st.C.leftGates.length (ctwW p q st.C.n) (symCappDecode p q st.C st.idx).1
      (symCappDecode p q st.C st.idx).2.1).length) ≼ N :=
    BigOLe.of_le fun st => ((listApproxPolyFor_bounds _ _ _ _ _ _ _).1).trans (by
      dsimp only [N, symCappStepN, singlePolyBoxN]
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hP2_len : (fun st => (listApproxPolyFor (ctwL st.C.n) (ctwR p q st.C.n) (ctwK st.C.n)
      st.C.rightGates.length (ctwW p q st.C.n) (symCappDecode p q st.C st.idx).1
      (symCappDecode p q st.C st.idx).2.2).length) ≼ N :=
    BigOLe.of_le fun st => ((listApproxPolyFor_bounds _ _ _ _ _ _ _).1).trans (by
      dsimp only [N, symCappStepN, singlePolyBoxN]
      exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hc1 : ∀ st, ∀ e ∈ listApproxPolyFor (ctwL st.C.n) (ctwR p q st.C.n) (ctwK st.C.n)
      st.C.leftGates.length (ctwW p q st.C.n) (symCappDecode p q st.C st.idx).1
      (symCappDecode p q st.C st.idx).2.1,
      (encProd encNat (encList encNat) e).length ≤ 256 * (W3 st + 1) := fun st e he =>
    length_enc_symCapp_listApprox_mem p q st
      ((xorSymThrCircuit_field_le_enc st.C).2.1.trans (by unfold symCappStepW; omega)) _ he
  have hc2 : ∀ st, ∀ e ∈ listApproxPolyFor (ctwL st.C.n) (ctwR p q st.C.n) (ctwK st.C.n)
      st.C.rightGates.length (ctwW p q st.C.n) (symCappDecode p q st.C st.idx).1
      (symCappDecode p q st.C st.idx).2.2,
      (encProd encNat (encList encNat) e).length ≤ 256 * (W3 st + 1) := fun st e he =>
    length_enc_symCapp_listApprox_mem p q st
      ((xorSymThrCircuit_field_le_enc st.C).2.2.1.trans (by unfold symCappStepW; omega)) _ he
  obtain ⟨_, hF1⟩ := computableInO_symCappFilterTable_box htab1 hP1
    (fun st => (xorSymThrCircuit_field_le_enc st.C).2.2.2.1) hP1_len hc1
  obtain ⟨_, hQ1⟩ := computableInO_streamMap_box hF1 (snd encNat (encList encNat))
    ((BigOLe.of_le fun _ => List.length_filter_le _ _).trans hP1_len)
    ⟨256, fun st e he => hc1 st e (List.mem_filter.mp he).1⟩
  obtain ⟨_, hF2⟩ := computableInO_symCappFilterTable_box htab2 hP2
    (fun st => (xorSymThrCircuit_field_le_enc st.C).2.2.2.2.1) hP2_len hc2
  have hshift_pt : ComputableInPolyTime (fun q : ℕ × (ℕ × List ℕ) => q.2.2.map (· + q.1))
      (encProd encNat (encProd encNat (encList encNat))) (encList encNat) :=
    mapWithInput ((snd encNat (encList encNat)).comp (snd _ _))
      (binary_add.comp ((snd _ _).prod ((fst _ _).comp (fst _ _))))
  obtain ⟨_, hm1b0⟩ := computableInO_comp_polyTime_box hm1 unary_to_binary
    ⟨1, fun st => by
      dsimp only; rw [encUnary_apply, List.length_replicate]
      exact ((xorSymThrCircuit_field_le_enc st.C).2.1.trans
        (by unfold W symCappStepW; omega)).trans ((hW_W3 st).trans (by omega))⟩
  have hm1b := hm1b0.of_enc_eq (g := fun st : SymCappState => st.C.leftGates.length) fun _ => rfl
  obtain ⟨_, hQ2⟩ := computableInO_streamMapWith_box hm1b hF2 hshift_pt
    ⟨1, fun st => by
      dsimp only; rw [length_encNat_eq_size]
      exact ((Nat.size_le_self _).trans ((xorSymThrCircuit_field_le_enc st.C).2.1.trans
        (by unfold W symCappStepW; omega))).trans ((hW_W3 st).trans (by omega))⟩
    ((BigOLe.of_le fun _ => List.length_filter_le _ _).trans hP2_len)
    ⟨256, fun st e he => hc2 st e (List.mem_filter.mp he).1⟩
  obtain ⟨d0, hres⟩ : ∃ d0, ComputableInOWithOutput
      (fun st : SymCappState =>
        let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
        symCappTuplePoly p q st.C seed a₁ a₂)
      encSymCappState encF2Poly
      (fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) d0)
      (fun st => linearPolyBox (encSymCappState st).length (N st) (W3 st) d0) :=
    ⟨_, (computableInO_append_box hQ1 hQ2).of_enc_eq (encOut := encF2Poly) fun st => by
      rcases symCappDecode p q st.C st.idx with ⟨s, a1, a2⟩; rfl⟩
  have hcol := BigOLe.linearPolyBox_of_pow_width
    (E₁ := fun st : SymCappState => (encSymCappState st).length)
    (E₂ := fun st : SymCappState => (encSymCappState st).length)
    (N₁ := N) (N₂ := N) (W₁ := W3) (W₂ := W) (k := 3) (d := d0) (D := 3 * d0 + 1)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl W3) (by omega)
  exact ⟨3 * d0 + 1, hres.weaken hcol hcol⟩

/-- Upper bound on `sumMatchingCounts cols cnts keep` whenever every entry of `cnts` is `< M`. -/
theorem sumMatchingCounts_le_mul (cols : List (List (Option Bool))) (cnts : List ℕ)
    (keep : List (Option Bool) → Bool) {M : ℕ} (hlt : ∀ v ∈ cnts, v < M) :
    sumMatchingCounts cols cnts keep ≤ cols.length * M := by
  unfold sumMatchingCounts
  induction cols generalizing cnts with
  | nil => simp
  | cons a t ih =>
    cases cnts with
    | nil => simp
    | cons c cs =>
      rw [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hc := hlt c (List.mem_cons_self ..)
      have hcs := ih cs (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
      split_ifs <;> omega

/-- Bit-size bound on `symCappStepDelta p q st` in terms of `symCappStepW p q st`. -/
theorem symCappStep_delta_size_le (p q : ℕ) (st : SymCappState) :
    (encNat (symCappStepDelta p q st)).length ≤ 2 * symCappStepW p q st + 2 := by
  set W := symCappStepW p q st
  unfold symCappStepDelta
  rcases symCappDecode p q st.C st.idx with ⟨seed, a₁, a₂⟩
  dsimp only
  have hsum_le := sumMatchingCounts_le_mul st.cols
    (polyThrColumnCounts st.C.n st.I (st.C.leftGates ++ st.C.rightGates)
      (symCappTuplePoly p q st.C seed a₁ a₂))
    (symCappKeep p q st.C seed a₁ a₂)
    (M := 2 ^ (st.I.length + 1)) fun v hv => by
      simp only [polyThrColumnCounts, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [length_encNat_eq_size]
  have hcs : st.cols.length < 2 ^ W := (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold W symCappStepW; omega))
  have hI : st.I.length ≤ W :=
    (by simp [Cslib.Encoding.length_encList] : st.I.length ≤ (encList encNat st.I).length).trans
      (by unfold W symCappStepW; omega)
  have hm : st.cols.length * 2 ^ (st.I.length + 1) < 2 ^ (2 * W + 1) := by
    calc _ < 2 ^ W * 2 ^ (st.I.length + 1) := Nat.mul_lt_mul_of_pos_right hcs (by positivity)
      _ = 2 ^ (W + (st.I.length + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * W + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ((Nat.size_le_size hsum_le).trans (Nat.size_le.mpr hm)).trans (by omega)

/-- Weakening helper absorbing the width-cubed `linearPolyBox` bound of `symCappStepDelta` into
`symCappStepTime`. -/
theorem symCappStepTime_box_weaken (p q d_pre c_b d_sum : ℕ) :
    (fun st => linearPolyBox (symCappStepTime p q d_pre c_b st) (symCappStepN p q st)
      ((symCappStepW p q st + 1) ^ 3) d_sum) ≼
      symCappStepTime p q (max d_pre (3 * d_sum + 1)) c_b := by
  let N := symCappStepN p q; let W := symCappStepW p q
  let W3 (st : SymCappState) := (W st + 1) ^ 3
  let d_out := max d_pre (3 * d_sum + 1)
  have hE2 : symCappStepTime p q d_pre c_b ≼ symCappStepTime p q d_out c_b := ⟨1, fun st => by
    have h1 := linearPolyBox_mono (e₁ := (encSymCappState st).length) (n₁ := N st) (w₁ := W st)
      le_rfl le_rfl le_rfl (le_max_left d_pre (3 * d_sum + 1))
    dsimp only [symCappStepTime, d_out, N, W] at h1 ⊢; omega⟩
  have htail : (fun st => (N st + 1) * (W3 st + 1) ^ d_sum) ≼ symCappStepTime p q d_out c_b := by
    refine ⟨2 ^ d_sum, fun st => ?_⟩
    have hw : W3 st + 1 ≤ 2 * (W st + 1) ^ 3 := by
      have := Nat.one_le_pow 3 (W st + 1) (Nat.succ_pos _); dsimp only [W3]; omega
    have hwp : (W3 st + 1) ^ d_sum ≤ 2 ^ d_sum * (W st + 1) ^ d_out :=
      ((Nat.pow_le_pow_left hw d_sum).trans_eq (by rw [Nat.mul_pow, ← pow_mul])).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have h1 : (N st + 1) * (W3 st + 1) ^ d_sum ≤ 2 ^ d_sum * ((N st + 1) * (W st + 1) ^ d_out) :=
      (Nat.mul_le_mul_left _ hwp).trans_eq (by ring)
    have h2 : (N st + 1) * (W st + 1) ^ d_out ≤ symCappStepTime p q d_out c_b st := by
      dsimp only [symCappStepTime, linearPolyBox, N, W]; omega
    exact h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.le_succ _)))
  exact hE2.add htail

/-- Assemble the `PolyThrBatchIn` batch-evaluation input from `SymCappState` in streaming
`linearPolyBox` time. -/
theorem computableInO_symCappBatchIn_box (p q : ℕ) (hq : q ≠ 0) :
    ∃ d, ComputableInOWithOutput
      (fun st : SymCappState =>
        let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
        ((st.C.n, st.I), (st.C.leftGates ++ st.C.rightGates,
          symCappTuplePoly p q st.C seed a₁ a₂)))
      encSymCappState encPolyThrBatchIn
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        (symCappStepW p q st) d)
      (fun st => linearPolyBox (encSymCappState st).length (symCappStepN p q st)
        (symCappStepW p q st) d) := by
  let N := symCappStepN p q
  let W := symCappStepW p q
  obtain ⟨hC0, hI0, _, _, _⟩ := symCappState_field_projs
  obtain ⟨hn_pt, _, _, _, _, _, _, hgs_pt⟩ := xorSymThrCircuit_field_polyTime
  have hC := hC0.weaken (T' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    (S' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hI := hI0.weaken (T' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    (S' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hC_sz : (fun st : SymCappState => (encXorSymThrCircuit st.C).length) ≼ W :=
    ⟨1, fun st => by dsimp only; unfold W symCappStepW; omega⟩
  obtain ⟨_, hn0⟩ := computableInO_comp_polyTime_box hC hn_pt hC_sz
  have hn := hn0.of_enc_eq (g := fun st : SymCappState => st.C.n) fun _ => rfl
  obtain ⟨_, hgs0⟩ := computableInO_comp_polyTime_box hC hgs_pt hC_sz
  have hgs := hgs0.of_enc_eq (g := fun st : SymCappState => st.C.leftGates ++ st.C.rightGates)
    fun _ => rfl
  obtain ⟨_, hP⟩ := computableInO_symCappTuplePoly_box p q hq
  exact ⟨_, (computableInO_prod_box (computableInO_prod_box hn hI)
    (computableInO_prod_box hgs hP)).of_enc_eq fun st => by
      generalize symCappDecode p q st.C st.idx = dec
      rcases dec with ⟨s, a1, a2⟩; rfl⟩

/-- Native `MultiTapeTM` `ComputableInOWithOutput` certificate for computing the per-round column
count vector `polyThrColumnCounts` from `SymCappState`. -/
theorem computableInO_symCappStepCounts (p q : ℕ) (hq : q ≠ 0) :
    ∃ d_pre c_b, ComputableInOWithOutput
      (fun st : SymCappState =>
        let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
        polyThrColumnCounts st.C.n st.I (st.C.leftGates ++ st.C.rightGates)
          (symCappTuplePoly p q st.C seed a₁ a₂))
      encSymCappState (encList encNat)
      (symCappStepTime p q d_pre c_b) (symCappStepTime p q d_pre c_b) := by
  obtain ⟨d_pre, hbatchIn⟩ := computableInO_symCappBatchIn_box p q hq
  obtain ⟨c_b, hcnts_raw⟩ := computableInO_polyThrColumnCounts
  refine ⟨d_pre, c_b, ?_⟩
  exact ((hcnts_raw.comp hbatchIn).of_enc_eq
    (g := fun st : SymCappState =>
      let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
      polyThrColumnCounts st.C.n st.I (st.C.leftGates ++ st.C.rightGates)
        (symCappTuplePoly p q st.C seed a₁ a₂)) fun _ => by
    dsimp only [Function.comp_def]).weaken
    (T' := symCappStepTime p q d_pre c_b) (S' := symCappStepTime p q d_pre c_b)
    (BigOLe.of_le fun st => by
      dsimp only [Function.comp_def, symCappStepTime]
      generalize symCappDecode p q st.C st.idx = dec
      rcases dec with ⟨s, a1, a2⟩; exact le_rfl)
    (BigOLe.of_le fun st => by
      dsimp only [Function.comp_def, symCappStepTime]
      generalize symCappDecode p q st.C st.idx = dec
      rcases dec with ⟨s, a1, a2⟩; exact le_rfl)

/-- Native `MultiTapeTM` `ComputableInOWithOutput` certificate for `symCappStepDelta p q`. -/
theorem computableInO_symCappStep_delta (p q : ℕ) (hq : q ≠ 0) :
    ∃ d c, ComputableInOWithOutput (symCappStepDelta p q) encSymCappState encNat
      (symCappStepTime p q d c) (symCappStepTime p q d c) := by
  let N := symCappStepN p q
  let W := symCappStepW p q
  let W3 (st : SymCappState) := (W st + 1) ^ 3
  have hW_W3 (st : SymCappState) : W st ≤ W3 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hC0, _, hcols0, hidx0, _⟩ := symCappState_field_projs
  have hC := hC0.weaken (T' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    (S' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hidx := hidx0.weaken
    (T' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    (S' := fun st => linearPolyBox (encSymCappState st).length (N st) (W st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hCidx_sz : (fun st : SymCappState =>
      (encProd encXorSymThrCircuit encNat (st.C, st.idx)).length) ≼ W :=
    ⟨2, fun st => by dsimp only; rw [length_encProd]; dsimp only; unfold W symCappStepW; omega⟩
  obtain ⟨d_pre, c_b, hcnts_step⟩ := computableInO_symCappStepCounts p q hq
  let E2 (st : SymCappState) := symCappStepTime p q d_pre c_b st
  have hcnts_box : ComputableInOWithOutput
      (fun st : SymCappState =>
        let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
        polyThrColumnCounts st.C.n st.I (st.C.leftGates ++ st.C.rightGates)
          (symCappTuplePoly p q st.C seed a₁ a₂))
      encSymCappState (encList encNat)
      (fun st => linearPolyBox (E2 st) (N st) (W3 st) 1)
      (fun st => linearPolyBox (E2 st) (N st) (W3 st) 1) :=
    hcnts_step.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hbase_E2 : (fun st : SymCappState => (encSymCappState st).length) ≼ E2 :=
    ⟨1, fun st => by dsimp only [E2, symCappStepTime, linearPolyBox]; omega⟩
  have hcols_box := hcols0.weaken (T' := fun st => linearPolyBox (E2 st) (N st) (W3 st) 1)
    (S' := fun st => linearPolyBox (E2 st) (N st) (W3 st) 1)
    (hbase_E2.trans BigOLe.linearPolyBox_base) (hbase_E2.trans BigOLe.linearPolyBox_base)
  obtain ⟨d_dec, hdec_w0⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hC hidx)
    (computableInPolyTime_symCappDecode p q hq) hCidx_sz
  have hdec_w := hdec_w0.of_enc_eq (g := fun st : SymCappState => symCappDecode p q st.C st.idx)
    fun _ => rfl
  have hparam_le : ∀ st, linearPolyBox (encSymCappState st).length (N st) (W st) (max 1 d_dec) ≤
      linearPolyBox (E2 st) (N st) (W3 st) (max 1 d_dec) := fun st =>
    linearPolyBox_mono (by dsimp only [E2, symCappStepTime, linearPolyBox]; omega)
      le_rfl (hW_W3 st) le_rfl
  have hparam_box := (computableInO_prod_box hC hdec_w).weaken
    (BigOLe.of_le hparam_le) (BigOLe.of_le hparam_le)
  obtain ⟨d_sum, hdelta⟩ := computableInO_sumMatchingCounts_box hparam_box hcols_box hcnts_box
    (computableInPolyTime_symCappKeep p q hq)
    ⟨150, fun st => by
      dsimp only; rw [length_encProd]; dsimp only
      have h1 := (by unfold W symCappStepW; omega : (encXorSymThrCircuit st.C).length ≤ W st).trans
        (hW_W3 st)
      have h2 := (length_enc_symCappDecode_le p q st).trans
        (Nat.mul_le_mul_left 130 (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3)))
      dsimp only [W3, encSymCappTuple] at h1 h2 ⊢; nlinarith⟩
    ⟨256, fun st => size_symCappStepN_le p q st⟩
    (BigOLe.of_le fun st => by dsimp only [N, symCappStepN]; exact Nat.le_add_left _ _)
    (BigOLe.of_le fun st => by
      dsimp only [N, symCappStepN]
      rcases symCappDecode p q st.C st.idx with ⟨s, a1, a2⟩
      dsimp only; rw [length_polyThrColumnCounts]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    ⟨1, fun st ρ hρ => by
      have h1 : (encList (encSilentOption encBool) ρ).length ≤ W st :=
        (le_listMax (f := fun r => (encList (encSilentOption encBool) r).length) hρ).trans
          (by unfold W symCappStepW; omega)
      have := hW_W3 st; omega⟩
    ⟨2, fun st v hv => by
      rw [length_encNat_eq_size]
      have hlt : v < 2 ^ (st.I.length + 1) := by
        rcases symCappDecode p q st.C st.idx with ⟨s, a1, a2⟩
        simp only [polyThrColumnCounts, List.mem_map] at hv
        obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hIlen : st.I.length ≤ W st :=
        (by simp [Cslib.Encoding.length_encList] : st.I.length ≤ (encList encNat st.I).length).trans
          (by unfold W symCappStepW; omega)
      exact (Nat.size_le.mpr hlt).trans (by have := hW_W3 st; omega)⟩
  have hweaken := symCappStepTime_box_weaken p q d_pre c_b d_sum
  exact ⟨max d_pre (3 * d_sum + 1), c_b,
    (hdelta.of_enc_eq (g := symCappStepDelta p q) fun st => by
      unfold symCappStepDelta
      generalize symCappDecode p q st.C st.idx = dec
      rcases dec with ⟨s, a1, a2⟩; rfl).weaken
      hweaken hweaken⟩

/-- Native `MultiTapeTM` `ComputableInOWithOutput` certificate for one round `symCappStep p q`. -/
theorem computableInO_symCappStep (p q : ℕ) (hq : q ≠ 0) :
    ∃ d c, ComputableInOWithOutput (symCappStep p q) encSymCappState encSymCappState
      (symCappStepTime p q d c) (symCappStepTime p q d c) := by
  let N := symCappStepN p q; let W := symCappStepW p q
  obtain ⟨hC0, hI0, hcols0, hidx0, hacc0⟩ := symCappState_field_projs
  obtain ⟨d0, c_b, hdelta0⟩ := computableInO_symCappStep_delta p q hq
  let E (st : SymCappState) := symCappStepTime p q d0 c_b st
  have hbase_E : (fun st : SymCappState => (encSymCappState st).length) ≼ E :=
    ⟨1, fun st => by dsimp only [E, symCappStepTime, linearPolyBox]; omega⟩
  have hC_box := hC0.weaken (T' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (S' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (hbase_E.trans BigOLe.linearPolyBox_base) (hbase_E.trans BigOLe.linearPolyBox_base)
  have hI_box := hI0.weaken (T' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (S' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (hbase_E.trans BigOLe.linearPolyBox_base) (hbase_E.trans BigOLe.linearPolyBox_base)
  have hcols_box := hcols0.weaken (T' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (S' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (hbase_E.trans BigOLe.linearPolyBox_base) (hbase_E.trans BigOLe.linearPolyBox_base)
  have hidx_box := hidx0.weaken (T' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (S' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (hbase_E.trans BigOLe.linearPolyBox_base) (hbase_E.trans BigOLe.linearPolyBox_base)
  have hacc_box := hacc0.weaken (T' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (S' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (hbase_E.trans BigOLe.linearPolyBox_base) (hbase_E.trans BigOLe.linearPolyBox_base)
  have hdelta_box := hdelta0.weaken (T' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    (S' := fun st => linearPolyBox (E st) (N st) (W st) 1)
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  obtain ⟨_, hidx1⟩ := computableInO_comp_polyTime_box hidx_box
    (binary_add.comp (id'.prod (const 1)))
    ⟨1, fun st => by dsimp only [W, symCappStepW]; omega⟩
  obtain ⟨_, hacc1⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hacc_box hdelta_box)
    binary_add ⟨4, fun st => by
      dsimp only; rw [length_encProd]; dsimp only
      have ha : (encNat st.acc).length ≤ W st := by unfold W symCappStepW; omega
      have hd : (encNat (symCappStepDelta p q st)).length ≤ 2 * W st + 2 :=
        symCappStep_delta_size_le p q st
      omega⟩
  obtain ⟨d_fin, hstep_box⟩ : ∃ d_fin, ComputableInOWithOutput (symCappStep p q)
      encSymCappState encSymCappState
      (fun st => linearPolyBox (E st) (N st) (W st) d_fin)
      (fun st => linearPolyBox (E st) (N st) (W st) d_fin) :=
    ⟨_, (computableInO_prod_box hC_box (computableInO_prod_box hI_box
      (computableInO_prod_box hcols_box (computableInO_prod_box hidx1 hacc1)))).of_enc_eq
        (encC := encSymCappState) (g := symCappStep p q) fun st => by
          rw [encSymCappState_apply]; rfl⟩
  let d_out := max d0 d_fin
  have hweaken : (fun st => linearPolyBox (E st) (N st) (W st) d_fin) ≼
      symCappStepTime p q d_out c_b := ⟨2, fun st => by
    have h1 := linearPolyBox_mono (e₁ := (encSymCappState st).length) (n₁ := N st) (w₁ := W st)
      le_rfl le_rfl le_rfl (le_max_left d0 d_fin)
    have h2 := linearPolyBox_mono (e₁ := (encSymCappState st).length) (n₁ := N st) (w₁ := W st)
      le_rfl le_rfl le_rfl (le_max_right d0 d_fin)
    dsimp only [E, symCappStepTime, linearPolyBox, d_out, N, W] at h1 h2 ⊢; omega⟩
  exact ⟨d_out, c_b, hstep_box.weaken hweaken hweaken⟩

/-- Native `MultiTapeTM` `ComputableInOWithOutput` certificate for `symCappInit p q`. -/
theorem computableInO_symCappInit (p q : ℕ) (hq : q ≠ 0) :
    ∃ d, ComputableInOWithOutput (symCappInit p q) encXorSymThrCircuit encSymCappState
      (symCappInitTime p q d) (symCappInitTime p q d) := by
  let gsFn (C : XorSymThrCircuit) := C.leftGates ++ C.rightGates
  let IFn (C : XorSymThrCircuit) := findGoodPartition C.n (ctwPartK p q C.n) (gsFn C)
  let N (C : XorSymThrCircuit) :=
    findPartBoxN C.n (ctwPartK p q C.n) (gsFn C) + 2 ^ (C.n - (IFn C).length)
  let W (C : XorSymThrCircuit) :=
    (encXorSymThrCircuit C).length + (encList encNat (IFn C)).length + 1
  have hEncW : (fun C : XorSymThrCircuit => (encXorSymThrCircuit C).length) ≼ W :=
    BigOLe.of_le fun C => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨hn_pt, _, _, _, _, _, _, hgs_pt⟩ := xorSymThrCircuit_field_polyTime
  have hfp_arg : ComputableInPolyTime (fun C : XorSymThrCircuit =>
      ((C.n, ctwPartK p q C.n), gsFn C)) encXorSymThrCircuit
      (encProd (encProd encUnary encUnary) (encList encIntLTFCode)) :=
    ((hn_pt.prod ((computableInPolyTime_cappSchedule p q hq).1.comp hn_pt)).prod hgs_pt).of_enc_eq
      fun _ => rfl
  obtain ⟨d_fpIn, hfp_in⟩ := computableInO_of_polyTime_box
    (E := fun C => (encXorSymThrCircuit C).length) (N := N) hfp_arg hEncW
  obtain ⟨dfp, hfp_raw⟩ := computableInO_findGoodPartition_box
  have hfp_sz : (fun C : XorSymThrCircuit =>
      (encProd (encProd encUnary encUnary) (encList encIntLTFCode)
        ((C.n, ctwPartK p q C.n), gsFn C)).length) ≼ W :=
    ⟨8, fun C => by
      dsimp only; simp only [length_encProd, encUnary_apply, List.length_replicate]
      have hn := (xorSymThrCircuit_field_le_enc C).1
      have hk : ctwPartK p q C.n ≤ C.n := min_le_left _ _
      have hgs := (xorSymThrCircuit_field_le_enc C).2.2.2.2.2
      have hEW : (encXorSymThrCircuit C).length ≤ W C :=
        (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      change _ ≤ 8 * (W C + 1)
      generalize (encXorSymThrCircuit C).length = e at hn hgs hEW
      generalize (encList encIntLTFCode (gsFn C)).length = g at hgs
      generalize ctwPartK p q C.n = k at hk
      generalize W C = w at hEW ⊢
      omega⟩
  let d1 := max (max d_fpIn dfp) 1
  have hI_box : ComputableInOWithOutput IFn encXorSymThrCircuit (encList encNat)
      (fun C => linearPolyBox (encXorSymThrCircuit C).length (N C) (W C) d1)
      (fun C => linearPolyBox (encXorSymThrCircuit C).length (N C) (W C) d1) :=
    ((hfp_raw.comp hfp_in).of_enc_eq (g := IFn) fun _ => rfl).weaken
      (linearPolyBox_comp_weaken (fun _ => le_rfl) (fun _ => Nat.le_add_right _ _)
        (fun _ => le_rfl) hfp_sz (hfp_sz.add (BigOLe.const 1 W)))
      (linearPolyBox_comp_weaken (fun _ => le_rfl) (fun _ => Nat.le_add_right _ _)
        (fun _ => le_rfl) hfp_sz (hfp_sz.add (BigOLe.const 1 W)))
  obtain ⟨d_n, hn_box⟩ := computableInO_of_polyTime_box
    (E := fun C => (encXorSymThrCircuit C).length) (N := N) hn_pt hEncW
  obtain ⟨d_g, hgs_box⟩ := computableInO_of_polyTime_box
    (E := fun C => (encXorSymThrCircuit C).length) (N := N) hgs_pt hEncW
  have hcl_in := computableInO_prod_box (computableInO_prod_box hn_box hI_box) hgs_box
  obtain ⟨dcl, hcl_raw⟩ := computableInO_classifyAllColumns_box
  have hcl_sz : (fun C : XorSymThrCircuit =>
      (encProd (encProd encUnary (encList encNat)) (encList encIntLTFCode)
        ((C.n, IFn C), gsFn C)).length) ≼ W :=
    ⟨8, fun C => by
      dsimp only; simp only [length_encProd, encUnary_apply, List.length_replicate]
      have hn := (xorSymThrCircuit_field_le_enc C).1
      have hgs := (xorSymThrCircuit_field_le_enc C).2.2.2.2.2
      have hW_eq : W C = (encXorSymThrCircuit C).length + (encList encNat (IFn C)).length + 1 := rfl
      rw [hW_eq]
      generalize (encXorSymThrCircuit C).length = e at hn hgs
      generalize (encList encNat (IFn C)).length = il
      generalize (encList encIntLTFCode (gsFn C)).length = g at hgs
      omega⟩
  let d2 := max (max (max (max d_n d1) d_g) dcl) 1
  have hcols_box : ComputableInOWithOutput
      (fun C : XorSymThrCircuit => classifyAllColumns C.n (IFn C) (gsFn C))
      encXorSymThrCircuit (encList (encList (encSilentOption encBool)))
      (fun C => linearPolyBox (encXorSymThrCircuit C).length (N C) (W C) d2)
      (fun C => linearPolyBox (encXorSymThrCircuit C).length (N C) (W C) d2) :=
    ((hcl_raw.comp hcl_in).of_enc_eq
      (g := fun C : XorSymThrCircuit => classifyAllColumns C.n (IFn C) (gsFn C))
      fun _ => rfl).weaken
      (linearPolyBox_comp_weaken (fun _ => le_rfl) (fun _ => Nat.le_add_left _ _)
        (fun _ => le_rfl) hcl_sz (hcl_sz.add (BigOLe.const 1 W)))
      (linearPolyBox_comp_weaken (fun _ => le_rfl) (fun _ => Nat.le_add_left _ _)
        (fun _ => le_rfl) hcl_sz (hcl_sz.add (BigOLe.const 1 W)))
  have hC_box : ComputableInOWithOutput (fun C : XorSymThrCircuit => C)
      encXorSymThrCircuit encXorSymThrCircuit
      (fun C => linearPolyBox (encXorSymThrCircuit C).length (N C) (W C) 1)
      (fun C => linearPolyBox (encXorSymThrCircuit C).length (N C) (W C) 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h0_box := computableInO_const_box (encIn := encXorSymThrCircuit) (encA := encNat)
    (N := N) (W := W) 1 0
  exact ⟨_, (computableInO_prod_box hC_box (computableInO_prod_box hI_box
    (computableInO_prod_box hcols_box (computableInO_prod_box h0_box h0_box)))).of_enc_eq
      (encC := encSymCappState) (g := symCappInit p q) fun C => by
        rw [encSymCappState_apply]; rfl⟩

/-- Abstract arithmetic weakening helper for combining iteration and post-processing bounds into
`symCappEstTime`. -/
theorem symCappEst_weaken_arith {dn dp d_p eN iT nS rT bT sN stLen pLen sP : ℕ}
    (hdn : dn ≤ d_p) (hdp : dp ≤ d_p) (hst : stLen ≤ bT) (hp : pLen + 1 ≤ 2 * (sP + 1)) :
    (eN + 1) ^ dn + iT + (nS + 1) * (rT + bT + (sN + 1) ^ 2) + stLen + (pLen + 1) ^ dp ≤
      (2 ^ d_p + 8) * ((eN + 1) ^ d_p + iT + (nS + 1) * (rT + bT + (sN + 1) ^ 2) +
        (sP + 1) ^ d_p + 1) ∧
    (eN + 1) ^ dn + iT + rT + bT + sN + stLen + (pLen + 1) ^ dp ≤
      (2 ^ d_p + 8) * ((eN + 1) ^ d_p + iT + (nS + 1) * (rT + bT + (sN + 1) ^ 2) +
        (sP + 1) ^ d_p + 1) := by
  have hdn_bd : (eN + 1) ^ dn ≤ (eN + 1) ^ d_p := Nat.pow_le_pow_right (Nat.succ_pos _) hdn
  have hpost_bd : (pLen + 1) ^ dp ≤ 2 ^ d_p * (sP + 1) ^ d_p :=
    ((Nat.pow_le_pow_left hp dp).trans_eq (Nat.mul_pow _ _ _)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdp)
        (Nat.pow_le_pow_right (Nat.succ_pos _) hdp))
  set L := (nS + 1) * (rT + bT + (sN + 1) ^ 2)
  have h1B : bT ≤ L := (by omega : bT ≤ rT + bT + (sN + 1) ^ 2).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h1R : rT ≤ L := (by omega : rT ≤ rT + bT + (sN + 1) ^ 2).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h1S : sN ≤ L := ((Nat.le_succ sN).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (by omega : (sN + 1) ^ 2 ≤ rT + bT + (sN + 1) ^ 2))).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  set A := (eN + 1) ^ d_p + iT + L + (sP + 1) ^ d_p + 1
  have hmul : 2 ^ d_p * (sP + 1) ^ d_p ≤ 2 ^ d_p * A := Nat.mul_le_mul_left _ (by omega)
  have hfac : (2 ^ d_p + 8) * A = 2 ^ d_p * A + 8 * A := by ring
  rw [hfac]; constructor <;> omega

/-- Unconditional native `MultiTapeTM` `ComputableInOWithOutput` certificate for
`symCappEst p q`. -/
theorem computableInO_symCappEst (p q : ℕ) (hq : q ≠ 0) :
    ∃ d_i d_s c_b d_p, ComputableInOWithOutput (symCappEst p q) encXorSymThrCircuit encRat
      (symCappEstTime p q d_i d_s c_b d_p) (symCappEstTime p q d_i d_s c_b d_p) := by
  obtain ⟨dn, hn_o⟩ := (computableInPolyTime_symCappTotalSteps p q hq).exists_computableInO_pow
  obtain ⟨d_i, hinit⟩ := computableInO_symCappInit p q hq
  obtain ⟨d_s, c_b, hstep⟩ := computableInO_symCappStep p q hq
  let nSteps (C : XorSymThrCircuit) := symCappTotalSteps p q C
  let R (C : XorSymThrCircuit) := listMax
    (fun j => symCappStepTime p q d_s c_b ((symCappStep p q)^[j] (symCappInit p q C)))
    (List.range (nSteps C + 1))
  let B (C : XorSymThrCircuit) := listMax
    (fun j => (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length)
    (List.range (nSteps C + 1))
  have hiter := ComputableInOWithOutput.iterate hn_o hinit hstep (R := R) (Q := R) (B := B)
    (fun C _ hk => le_listMax
      (f := fun j => symCappStepTime p q d_s c_b ((symCappStep p q)^[j] (symCappInit p q C)))
      (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
    (fun C _ hk => le_listMax
      (f := fun j => symCappStepTime p q d_s c_b ((symCappStep p q)^[j] (symCappInit p q C)))
      (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
    (fun C _ hk => le_listMax
      (f := fun j => (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length)
      (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hC_n : ComputableInOWithOutput XorSymThrCircuit.n encXorSymThrCircuit encUnary
      (fun C => (encXorSymThrCircuit C).length) (fun C => (encXorSymThrCircuit C).length) :=
    (ComputableInOWithOutput.id'.of_enc_eq (encC := encXorSymThrCircuitFields)
      (g := fun C : XorSymThrCircuit => (C.n, C.leftGates, C.leftTable, C.rightGates, C.rightTable))
      fun C => (encXorSymThrCircuit_apply C).symm).fst'
  obtain ⟨hC_st, _, _, _, hacc_st⟩ := symCappState_field_projs
  have hproj : ComputableInOWithOutput (fun st : SymCappState => (st.C.n, st.acc))
      encSymCappState (encProd encUnary encNat)
      (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) := by
    have h1 : ComputableInOWithOutput (fun st : SymCappState => st.C.n) encSymCappState encUnary
        (fun st => (encSymCappState st).length) (fun st => (encSymCappState st).length) :=
      (hC_n.comp hC_st).weaken
        ⟨2, fun st => by
          dsimp only; rw [encSymCappState_apply, encSymCappStateFields, length_encProd]
          dsimp only; omega⟩
        ⟨2, fun st => by
          dsimp only; rw [encSymCappState_apply, encSymCappStateFields, length_encProd]
          dsimp only; omega⟩
    exact (h1.prod hacc_st).weaken ⟨2, fun _ => by dsimp only; omega⟩
      ⟨2, fun _ => by dsimp only; omega⟩
  have hpost_pt : ComputableInPolyTime
      (fun x : ℕ × ℕ =>
        Rat.divInt (x.2 : ℤ) ((2 ^ x.1 * 2 ^ (2 * ctwR p q x.1 * ctwL x.1) : ℕ) : ℤ))
      (encProd encUnary encNat) encRat := by
    obtain ⟨_, hL, hR, _⟩ := computableInPolyTime_ctwParams p q hq
    have hx1 : ComputableInPolyTime (fun x : ℕ × ℕ => x.1) (encProd encUnary encNat) encUnary :=
      fst _ _
    have hx2 : ComputableInPolyTime (fun x : ℕ × ℕ => x.2) (encProd encUnary encNat) encNat :=
      snd _ _
    have h2s := binary_two_pow.comp
      (unary_mul.comp ((unary_mul.comp ((const 2).prod (hR.comp hx1))).prod (hL.comp hx1)))
    exact rat_divInt' (intBin_natCast.comp hx2)
      (intBin_natCast.comp (binary_mul.comp ((binary_two_pow.comp hx1).prod h2s)))
  obtain ⟨dp, hpost_o⟩ := hpost_pt.exists_computableInO_pow
  have hraw := (hpost_o.comp (hproj.comp hiter)).of_enc_eq
    (encC := encRat) (g := symCappEst p q) fun C => by
      have hCeq := (symCappStep_iter_spec p q C (symCappTotalSteps p q C)).1
      simp only [Function.comp_def, symCappEst, hCeq]
  let d_p := max (max dn dp) 1
  have hpair (stF : SymCappState) :
      (encProd encUnary encNat (stF.C.n, stF.acc)).length + 1 ≤
        2 * (stF.C.n + (encNat stF.acc).length + 1) := by
    rw [length_encProd]; dsimp only; rw [encUnary_apply, List.length_replicate]; omega
  refine ⟨d_i, d_s, c_b, d_p, hraw.weaken ⟨2 ^ d_p + 8, fun C => ?_⟩ ⟨2 ^ d_p + 8, fun C => ?_⟩⟩
  · dsimp only [Function.comp_def, symCappEstTime, nSteps, R, B]
    exact (symCappEst_weaken_arith
      (hdn := le_trans (le_max_left _ _) (le_max_left _ _))
      (hdp := le_trans (le_max_right _ _) (le_max_left _ _))
      (hst := le_listMax (f := fun j =>
        (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length)
        (List.mem_range.mpr (Nat.lt_succ_self (symCappTotalSteps p q C))))
      (hp := hpair ((symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)))).1
  · dsimp only [Function.comp_def, symCappEstTime, nSteps, R, B]
    exact (symCappEst_weaken_arith
      (hdn := le_trans (le_max_left _ _) (le_max_left _ _))
      (hdp := le_trans (le_max_right _ _) (le_max_left _ _))
      (hst := le_listMax (f := fun j =>
        (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length)
        (List.mem_range.mpr (Nat.lt_succ_self (symCappTotalSteps p q C))))
      (hp := hpair ((symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)))).2

end Cslib.Circuits.Boolean.ChenTalWang
