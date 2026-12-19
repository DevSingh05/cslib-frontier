/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolyThrBatchSpec
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` complexity for batched `POLY_{𝔽₂} ∘ THR` column counting (Lemma 5.3)

Proves the deterministic native `MultiTapeTM` running-time and space bounds for
`polyThrColumnCounts` ([ChenTalWang2026], Lemma 5.3 / Appendix A.4), compiling an `n`-input
`POLY_{𝔽₂} ∘ THR` circuit `(gs, P)` and live-coordinate list `I ⊆ [n]` into a single
`SymAndThrInstance` (`AND_2 ∘ THR`) in streaming `linearPolyBox` time, evaluating its all-column
count table with one call to `SymAnd.computableInO_symAndThrCountList`, and reducing modulo
`2 ^ (|I| + 1)`.

Crucially, the width parameter `polyThrBatchBaseW` depends only polynomially on `n`, `|I|`, the
encoded length of `gs`, `P.degree`, `log |P.terms|`, and the maximum encoded monomial length —
never linearly on `|P.terms|` — so that super-polynomial-size polynomials `P` of degree
`n^{1 - ε/6}` are handled in time strictly linear in `|P.terms|` and `polyThrBatchN`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.PolyThrBatchIn`, `.encPolyThrBatchIn`: input tuple
  `((n, I), (gs, P))` and its binary-tape encoding (with unary `n`).
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrBatchBaseW`, `.polyThrBatchN`,
  `.polyThrColumnCountsTime`: width, streaming count, and combined time/space envelopes.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrBatchInst_box`: `linearPolyBox`
  certificate for compiling `polyThrBatchInst`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrColumnCounts`: unconditional native
  `MultiTapeTM` `ComputableInOWithOutput` certificate for `polyThrColumnCounts`.
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrColumnCountsTime_le_of_regime`: simplification of
  `polyThrColumnCountsTime` in Williams's rectangular matrix-multiplication regime.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-Quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  STOC 2026 / ECCC TR26-039, Lemma 5.3 & Appendix A.4][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Input type, envelopes, and size bounds -/

/-- Input tuple `((n, I), (gs, P))` for batched `POLY_{𝔽₂} ∘ THR` column counting. -/
abbrev PolyThrBatchIn := (ℕ × List ℕ) × (List IntLTFCode × F2Poly)

/-- Binary-tape encoding of `PolyThrBatchIn` (unary `n`, binary `I`, `gs`, `P`). -/
@[expose] def encPolyThrBatchIn : PolyThrBatchIn ↪ List Bool :=
  encProd (encProd encUnary (encList encNat)) (encProd (encList encIntLTFCode) encF2Poly)

/-- Polynomial-scale width parameter for `PolyThrBatchIn` (depends only logarithmically on
`P.terms.length`). -/
@[expose] def polyThrBatchBaseW : PolyThrBatchIn → ℕ
  | ((n, I), (gs, P)) =>
    n + (encList encNat I).length + (encList encIntLTFCode gs).length +
      P.degree + P.terms.length.size +
      listMax (fun mon => (encList encNat mon).length) P.terms + 2

/-- Streaming list-size envelope for building `polyThrBatchInst`. -/
@[expose] def polyThrBatchN : PolyThrBatchIn → ℕ
  | ((n, I), (gs, P)) =>
    (2 * I.length + 2) * 2 ^ (2 * I.length + 2) *
      (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 2)

/-- Combined time and space envelope for `polyThrColumnCounts`. -/
@[expose] def polyThrColumnCountsTime (c : ℕ) : PolyThrBatchIn → ℕ
  | ((n, I), (gs, P)) =>
    linearPolyBox (encPolyThrBatchIn ((n, I), (gs, P))).length
      (polyThrBatchN ((n, I), (gs, P)) + 2 ^ (compIndices n I).length)
      (polyThrBatchBaseW ((n, I), (gs, P))) c +
      symAndThrEvalTime c (polyThrBatchInst n I gs P)

/-- Encoding length of an `IntLTFCode` with at most `n` weights and bit-width at most `W`. -/
theorem length_encIntLTFCode_le_of_bits {n W : ℕ} {L : IntLTFCode}
    (hlen : L.weights.length ≤ n) (hW : ltfWeightBits L ≤ W) :
    (encIntLTFCode L).length ≤ (4 * n + 1) * (W + 1) := by
  have hws : (encList encIntBin L.weights).length ≤ n * (2 * W + 1) :=
    (length_encList_le encIntBin L.weights fun w hw => by
      rw [length_encIntBin]
      exact ((le_listMax (f := fun z : ℤ => z.natAbs.size + 1) hw).trans
        (le_max_right _ _)).trans hW).trans (Nat.mul_le_mul_right _ hlen)
  have hth : (encIntBin L.threshold).length ≤ W :=
    (length_encIntBin L.threshold).le.trans ((le_max_left _ _).trans hW)
  rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]
  dsimp only
  nlinarith

/-- `ltfWeightBits L` is at most `(encIntLTFCode L).length + 1`. -/
theorem ltfWeightBits_le_length_encIntLTFCode (L : IntLTFCode) :
    ltfWeightBits L ≤ (encIntLTFCode L).length + 1 := by
  rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]
  dsimp only
  have hth : L.threshold.natAbs.size + 1 ≤ (encIntBin L.threshold).length :=
    (length_encIntBin L.threshold).symm.le
  have hws : listMax (fun w : ℤ => w.natAbs.size + 1) L.weights ≤
      (encList encIntBin L.weights).length + 1 :=
    listMax_le fun w hw => by
      have h1 : (encIntBin w).length ≤ (encList encIntBin L.weights).length :=
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun z => (encIntBin z).length) hw)).trans
          (sum_length_le_length_encList encIntBin L.weights)
      rw [length_encIntBin] at h1
      omega
  unfold ltfWeightBits
  exact max_le (by omega) (by omega)

/-- Basic linear bounds relating components of `((n, I), (gs, P))` to `polyThrBatchBaseW`. -/
theorem polyThrBatchBaseW_bounds (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    let B := polyThrBatchBaseW ((n, I), (gs, P))
    n ≤ B ∧ I.length ≤ B ∧ gs.length ≤ B ∧ listMax ltfWeightBits gs ≤ B ∧
    polyThrBaseBits n gs ≤ 20 * B ∧ polyThrAmpBaseBits n gs P.degree ≤ 25 * B ^ 2 := by
  intro B
  have hB2 : 2 ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hn : n ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hI : I.length ≤ B :=
    (length_le_length_encList encNat I).trans (by dsimp only [B, polyThrBatchBaseW]; omega)
  have hgs : gs.length ≤ B :=
    (length_le_length_encList encIntLTFCode gs).trans
      (by dsimp only [B, polyThrBatchBaseW]; omega)
  have hwb : listMax ltfWeightBits gs ≤ B :=
    listMax_le fun g hg =>
      (ltfWeightBits_le_length_encIntLTFCode g).trans (by
        have h1 : (encIntLTFCode g).length ≤ (encList encIntLTFCode gs).length :=
          (List.le_sum_of_mem
            (List.mem_map_of_mem (f := fun z => (encIntLTFCode z).length) hg)).trans
            (sum_length_le_length_encList encIntLTFCode gs)
        dsimp only [B, polyThrBatchBaseW]; omega)
  have hbase : polyThrBaseBits n gs ≤ 20 * B := by
    have hsz : (n + 4).size ≤ n + 4 := Nat.size_le_self _
    unfold polyThrBaseBits; omega
  have hamp : polyThrAmpBaseBits n gs P.degree ≤ 25 * B ^ 2 := by
    have hdeg : P.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
    have hnsz : (n + 1).size ≤ n + 1 := Nat.size_le_self _
    have hmul : P.degree * polyThrBaseBits n gs ≤ B * (20 * B) :=
      Nat.mul_le_mul hdeg hbase
    unfold polyThrAmpBaseBits
    nlinarith
  exact ⟨hn, hI, hgs, hwb, hbase, hamp⟩

/-- `polyThrEsMaxLen` is bounded by `polyThrBatchN`. -/
theorem polyThrEsMaxLen_le_polyThrBatchN (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    polyThrEsMaxLen n gs P ≤ polyThrBatchN ((n, I), (gs, P)) := by
  have h1 : 1 ≤ (2 * I.length + 2) * 2 ^ (2 * I.length + 2) :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have h2 : polyThrEsMaxLen n gs P ≤ (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 2) :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  unfold polyThrBatchN
  calc polyThrEsMaxLen n gs P
      = 1 * polyThrEsMaxLen n gs P := (Nat.one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul h1 h2

/-- Binary size of `polyThrBatchN p` is `O((polyThrBatchBaseW p + 1) ^ 3)`. -/
theorem size_polyThrBatchN_le (p : PolyThrBatchIn) :
    (polyThrBatchN p).size ≤ 64 * (polyThrBatchBaseW p + 1) ^ 3 := by
  rcases p with ⟨⟨n, I⟩, ⟨gs, P⟩⟩
  set B := polyThrBatchBaseW ((n, I), (gs, P))
  obtain ⟨hn, hI, _, hwb, _, _⟩ := polyThrBatchBaseW_bounds n I gs P
  have hdeg : P.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have htsz : P.terms.length.size ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hdor_sz : (dorMaxLen n gs + 1).size ≤ 4 * B + 10 := by
    have h1 := Nat.size_add_le_max (dorMaxLen n gs) 1
    have h2 : (dorMaxLen n gs).size ≤
        max (2 : ℕ).size (listMax ltfWeightBits gs * ((n + 1) * (n + 2))).size + 1 :=
      Nat.size_add_le_max _ _
    have hm1 := Nat.size_mul_le (listMax ltfWeightBits gs) ((n + 1) * (n + 2))
    have hm2 := Nat.size_mul_le (n + 1) (n + 2)
    have hs1 : (listMax ltfWeightBits gs).size ≤ B := (Nat.size_le_self _).trans hwb
    have hs2 : (n + 1).size ≤ B + 1 := (Nat.size_le_self _).trans (by omega)
    have hs3 : (n + 2).size ≤ B + 2 := (Nat.size_le_self _).trans (by omega)
    have h2s : (2 : ℕ).size = 2 := by decide
    have h1s : (1 : ℕ).size = 1 := by decide
    omega
  have hes_sz : (polyThrEsMaxLen n gs P + 1).size ≤ 16 * (B + 1) ^ 2 := by
    have h1 := Nat.size_add_le_max (polyThrEsMaxLen n gs P) 1
    have h2 := Nat.size_mul_le (P.terms.length + 1) ((dorMaxLen n gs + 1) ^ P.degree)
    have h3 := Nat.size_add_le_max P.terms.length 1
    have h4 := Nat.size_pow_le (dorMaxLen n gs + 1) P.degree
    have h1s : (1 : ℕ).size = 1 := by decide
    have hmul : P.degree * (dorMaxLen n gs + 1).size ≤ B * (4 * B + 10) :=
      Nat.mul_le_mul hdeg hdor_sz
    have : (polyThrEsMaxLen n gs P + 1).size ≤ B + B * (4 * B + 10) + 5 := by
      unfold polyThrEsMaxLen at h1 ⊢; omega
    nlinarith
  have hm1 := Nat.size_mul_le ((2 * I.length + 2) * 2 ^ (2 * I.length + 2))
    ((polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 2))
  have hm2 := Nat.size_mul_le (2 * I.length + 2) (2 ^ (2 * I.length + 2))
  have h2p : (2 ^ (2 * I.length + 2)).size ≤ 2 * B + 3 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlin : (2 * I.length + 2).size ≤ 2 * B + 2 := (Nat.size_le_self _).trans (by omega)
  have hpow := Nat.size_pow_le (polyThrEsMaxLen n gs P + 1) (2 * I.length + 2)
  have hmul : (2 * I.length + 2) * (polyThrEsMaxLen n gs P + 1).size ≤
      (2 * B + 2) * (16 * (B + 1) ^ 2) := Nat.mul_le_mul (by omega) hes_sz
  unfold polyThrBatchN
  nlinarith

/-! ### 2. Polynomial-time building blocks -/

/-- Polynomial-time computability of `trivialEthr`. -/
@[fun_prop]
theorem computableInPolyTime_trivialEthr :
    ComputableInPolyTime trivialEthr encUnary encIntLTFCode := by
  have hw : ComputableInPolyTime (fun n : ℕ => List.replicate n (0 : ℤ))
      encUnary (encList encIntBin) :=
    ComputableInPolyTime.replicate id' (const (encOut := encIntBin) (0 : ℤ))
  have ht : ComputableInPolyTime (fun _ : ℕ => (0 : ℤ)) encUnary encIntBin := const 0
  have _ := hw; have _ := ht
  unfold trivialEthr
  polytime

/-- Polynomial-time computability of `combineEthrPair`. -/
@[fun_prop]
theorem computableInPolyTime_combineEthrPair :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (IntLTFCode × IntLTFCode) => combineEthrPair q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode))
      encIntLTFCode := by
  let Q := (ℕ × ℕ) × (IntLTFCode × IntLTFCode)
  let encQ := encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode)
  have hB : ComputableInPolyTime (fun q : Q => (q.1.2 : ℤ)) encQ encIntBin :=
    intBin_natCast.comp (by polytime : ComputableInPolyTime (fun q : Q => q.1.2) encQ encNat)
  have hRng : ComputableInPolyTime (fun q : Q => List.range q.1.1) encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp (by polytime)
  have hStep : ComputableInPolyTime
      (fun p : Q × ℕ => (p.1.1.2 : ℤ) * p.1.2.1.weights.getD p.2 0 + p.1.2.2.weights.getD p.2 0)
      (encProd encQ encUnary) encIntBin := by
    let encP := encProd encQ encUnary
    have hB' : ComputableInPolyTime (fun p : Q × ℕ => (p.1.1.2 : ℤ)) encP encIntBin :=
      hB.comp (fst _ _)
    have hw1 : ComputableInPolyTime (fun p : Q × ℕ => p.1.2.1.weights.getD p.2 0) encP encIntBin :=
      listGetDWithInput (by polytime) (snd _ _) 0
    have hw2 : ComputableInPolyTime (fun p : Q × ℕ => p.1.2.2.weights.getD p.2 0) encP encIntBin :=
      listGetDWithInput (by polytime) (snd _ _) 0
    exact intBin_add' (intBin_mul' hB' hw1) hw2
  have hws : ComputableInPolyTime
      (fun q : Q => (List.range q.1.1).map fun i =>
        (q.1.2 : ℤ) * q.2.1.weights.getD i 0 + q.2.2.weights.getD i 0)
      encQ (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput hRng hStep
  have hth : ComputableInPolyTime
      (fun q : Q => (q.1.2 : ℤ) * q.2.1.threshold + q.2.2.threshold) encQ encIntBin :=
    intBin_add' (intBin_mul' hB (by polytime)) (by polytime)
  have _ := hws; have _ := hth
  unfold combineEthrPair
  polytime

/-- Polynomial-time computability of `polyThrBaseBits` (unary output). -/
@[fun_prop]
theorem computableInPolyTime_polyThrBaseBits :
    ComputableInPolyTime (fun q : ℕ × List IntLTFCode => polyThrBaseBits q.1 q.2)
      (encProd encUnary (encList encIntLTFCode)) encUnary := by
  let encQ := encProd encUnary (encList encIntLTFCode)
  have hmap : ComputableInPolyTime (fun q : ℕ × List IntLTFCode => q.2.map ltfWeightBits)
      encQ (encList encUnary) :=
    (ComputableInPolyTime.map computableInPolyTime_ltfWeightBits).comp (snd _ _)
  have hmax : ComputableInPolyTime (fun q : ℕ × List IntLTFCode => listMax ltfWeightBits q.2)
      encQ encUnary :=
    ((unary_foldl_max 0).comp hmap).of_enc_eq fun q => congrArg encUnary (by
      have hfl : ∀ (l : List IntLTFCode) (acc : ℕ),
          (l.map ltfWeightBits).foldl max acc = max acc (listMax ltfWeightBits l) := fun l => by
        induction l with
        | nil => intro acc; simp [listMax]
        | cons a t ih => intro acc; simp [listMax, ih, max_assoc]
      simpa using (hfl q.2 0).symm)
  have hsz : ComputableInPolyTime (fun q : ℕ × List IntLTFCode => (q.1 + 4).size) encQ encUnary :=
    binary_size.comp (unary_to_binary.comp (by polytime))
  have _ := hmax; have _ := hsz
  unfold polyThrBaseBits
  polytime

/-- Polynomial-time computability of `polyThrBase` (binary output). -/
@[fun_prop]
theorem computableInPolyTime_polyThrBase :
    ComputableInPolyTime (fun q : ℕ × List IntLTFCode => polyThrBase q.1 q.2)
      (encProd encUnary (encList encIntLTFCode)) encNat :=
  (binary_two_pow.comp computableInPolyTime_polyThrBaseBits).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `polyThrAmpBaseBits` (unary output). -/
@[fun_prop]
theorem computableInPolyTime_polyThrAmpBaseBits :
    ComputableInPolyTime
      (fun q : (ℕ × List IntLTFCode) × ℕ => polyThrAmpBaseBits q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encIntLTFCode)) encUnary) encUnary := by
  let encQ := encProd (encProd encUnary (encList encIntLTFCode)) encUnary
  have hsz : ComputableInPolyTime (fun q : (ℕ × List IntLTFCode) × ℕ => (q.1.1 + 1).size)
      encQ encUnary := binary_size.comp (unary_to_binary.comp (by polytime))
  have hbb : ComputableInPolyTime
      (fun q : (ℕ × List IntLTFCode) × ℕ => polyThrBaseBits q.1.1 q.1.2) encQ encUnary :=
    computableInPolyTime_polyThrBaseBits.comp (fst _ _)
  have _ := hsz; have _ := hbb
  unfold polyThrAmpBaseBits
  polytime

/-- Polynomial-time computability of `polyThrAmpBase` (binary output). -/
@[fun_prop]
theorem computableInPolyTime_polyThrAmpBase :
    ComputableInPolyTime
      (fun q : (ℕ × List IntLTFCode) × ℕ => polyThrAmpBase q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encIntLTFCode)) encUnary) encNat :=
  (binary_two_pow.comp computableInPolyTime_polyThrAmpBaseBits).of_enc_eq fun _ => rfl

/-- Tagged element carried through `computableInO_iterFlatMap_box` for `polyThrToEthrList`. -/
abbrev PolyThrStepElem := (ℕ × (ℕ × List IntLTFCode)) × (List ℕ × IntLTFCode)

/-- Binary-tape encoding of `PolyThrStepElem`. -/
@[expose] def encPolyThrStepElem : PolyThrStepElem ↪ List Bool :=
  encProd (encProd encUnary (encProd encNat (encList encIntLTFCode)))
    (encProd (encList encNat) encIntLTFCode)

/-- Parameter-carrying single step for `polyThrToEthrList`. -/
@[expose] def polyThrToEthrTaggedStep : PolyThrStepElem → List PolyThrStepElem
  | ((n, (B, gs)), state) => (polyThrToEthrStep n B gs state).map ((n, (B, gs)), ·)

/-- Polynomial-time computability of `polyThrToEthrTaggedStep`. -/
@[fun_prop]
theorem computableInPolyTime_polyThrToEthrTaggedStep :
    ComputableInPolyTime polyThrToEthrTaggedStep encPolyThrStepElem
      (encList encPolyThrStepElem) := by
  let encE := encPolyThrStepElem
  have hEmpty : ComputableInPolyTime (fun e : PolyThrStepElem => e.2.1.isEmpty) encE encBool :=
    (listIsEmpty' encNat).comp (by polytime)
  have hHead : ComputableInPolyTime (fun e : PolyThrStepElem => e.2.1.headD 0) encE encNat :=
    listHeadDWithInput (by polytime) (const 0)
  have hTail : ComputableInPolyTime (fun e : PolyThrStepElem => e.2.1.tail) encE (encList encNat) :=
    (listTail encNat).comp (by polytime)
  have hLenGs : ComputableInPolyTime (fun e : PolyThrStepElem => e.1.2.2.length) encE encNat :=
    unary_to_binary.comp ((length_list encIntLTFCode).comp (by polytime))
  have hInRng : ComputableInPolyTime
      (fun e : PolyThrStepElem => decide (e.2.1.headD 0 < e.1.2.2.length)) encE encBool :=
    binary_lt' hHead hLenGs
  have hGate : ComputableInPolyTime
      (fun e : PolyThrStepElem => e.1.2.2.getD (e.2.1.headD 0) ⟨[], 0⟩) encE encIntLTFCode :=
    (optionGetDWithInput
      (listGetElem?_binary_with ((snd _ _).comp ((snd _ _).comp (fst _ _))) hHead)
      (const ⟨[], 0⟩)).of_enc_eq fun e =>
        congrArg encIntLTFCode (by simp [List.getD_eq_getElem?_getD])
  have hDor : ComputableInPolyTime
      (fun e : PolyThrStepElem => thrToDorEthr e.1.1 (e.1.2.2.getD (e.2.1.headD 0) ⟨[], 0⟩))
      encE (encList encIntLTFCode) :=
    computableInPolyTime_thrToDorEthr.comp
      ((by polytime : ComputableInPolyTime (fun e : PolyThrStepElem => e.1.1) encE encUnary).prod
        hGate)
  have hElem : ComputableInPolyTime
      (fun q : PolyThrStepElem × IntLTFCode =>
        (q.1.1, (q.1.2.1.tail, combineEthrPair q.1.1.1 q.1.1.2.1 q.1.2.2 q.2)))
      (encProd encE encIntLTFCode) encE := by
    have hq1 : ComputableInPolyTime (fun q : PolyThrStepElem × IntLTFCode => q.1.1)
        (encProd encE encIntLTFCode)
        (encProd encUnary (encProd encNat (encList encIntLTFCode))) :=
      (fst _ _).comp (fst _ _)
    have hqn : ComputableInPolyTime (fun q : PolyThrStepElem × IntLTFCode => q.1.1.1)
        (encProd encE encIntLTFCode) encUnary := (fst _ _).comp hq1
    have hqB : ComputableInPolyTime (fun q : PolyThrStepElem × IntLTFCode => q.1.1.2.1)
        (encProd encE encIntLTFCode) encNat := (fst _ _).comp ((snd _ _).comp hq1)
    have hqacc : ComputableInPolyTime (fun q : PolyThrStepElem × IntLTFCode => q.1.2.2)
        (encProd encE encIntLTFCode) encIntLTFCode := (snd _ _).comp ((snd _ _).comp (fst _ _))
    have hcomb : ComputableInPolyTime
        (fun q : PolyThrStepElem × IntLTFCode => combineEthrPair q.1.1.1 q.1.1.2.1 q.1.2.2 q.2)
        (encProd encE encIntLTFCode) encIntLTFCode :=
      computableInPolyTime_combineEthrPair.comp ((hqn.prod hqB).prod (hqacc.prod (snd _ _)))
    have htl : ComputableInPolyTime (fun q : PolyThrStepElem × IntLTFCode => q.1.2.1.tail)
        (encProd encE encIntLTFCode) (encList encNat) := hTail.comp (fst _ _)
    exact hq1.prod (htl.prod hcomb)
  have hConsBranch : ComputableInPolyTime
      (fun e : PolyThrStepElem =>
        if decide (e.2.1.headD 0 < e.1.2.2.length) then
          (thrToDorEthr e.1.1 (e.1.2.2.getD (e.2.1.headD 0) ⟨[], 0⟩)).map fun E =>
            (e.1, (e.2.1.tail, combineEthrPair e.1.1 e.1.2.1 e.2.2 E))
        else []) encE (encList encE) :=
    ComputableInPolyTime.ite hInRng (ComputableInPolyTime.mapWithInput hDor hElem) (const [])
  have hNilBranch : ComputableInPolyTime (fun e : PolyThrStepElem => [e]) encE (encList encE) :=
    (ComputableInPolyTime.cons encE).comp (id'.prod (const []))
  refine (ComputableInPolyTime.ite hEmpty hNilBranch hConsBranch).of_enc_eq fun e =>
    congrArg (encList encE) ?_
  rcases e with ⟨⟨n, ⟨B, gs⟩⟩, ⟨mon, acc⟩⟩
  cases mon with
  | nil => simp [polyThrToEthrTaggedStep, polyThrToEthrStep]
  | cons j rest =>
    by_cases hj : j < gs.length <;> simp [polyThrToEthrTaggedStep, polyThrToEthrStep, hj]

/-! ### 3. Streaming `polyThrToEthrList` stage -/

/-- Compute `p.2.2.degree` (unary output) in streaming `linearPolyBox` time (never taking
`poly(|P.terms|)`). -/
theorem computableInO_polyThrDegree_box :
    ∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => p.2.2.degree) encPolyThrBatchIn encUnary
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  have hid := ComputableInOWithOutput.id' (encMid := encPolyThrBatchIn)
  have hterms : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.2.2.terms)
      encPolyThrBatchIn (encList (encList encNat))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1) :=
    (hid.snd'.snd'.of_enc_eq fun p => by rw [encF2Poly_apply, encF2PolyFields]).weaken
      BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hstep : ComputableInPolyTime (fun q : ℕ × List ℕ => max q.1 q.2.length)
      (encProd encUnary (encList encNat)) encUnary :=
    unary_max.comp ((fst _ _).prod ((length_list encNat).comp (snd _ _)))
  have hlen_le : (fun p : PolyThrBatchIn => p.2.2.terms.length) ≼ N :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      have h1 : P.terms.length ≤ polyThrEsMaxLen n gs P := by
        unfold polyThrEsMaxLen
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
      have h2 := polyThrEsMaxLen_le_polyThrBatchN n I gs P
      dsimp only [N]; omega⟩
  have hmem : ∃ c, ∀ p : PolyThrBatchIn, ∀ mon ∈ p.2.2.terms,
      (encList encNat mon).length ≤ c * (B p + 1) :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ mon hmon => by
      dsimp only at hmon ⊢
      have h1 := le_listMax (f := fun m => (encList encNat m).length) hmon
      dsimp only [B, polyThrBatchBaseW]; omega⟩
  have hpref : ∃ c, ∀ p : PolyThrBatchIn, ∀ j ≤ p.2.2.terms.length,
      (encUnary ((p.2.2.terms.take j).foldl (fun a m => max a m.length) 0)).length ≤
        c * (B p + 1) := by
    refine ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ j _ => ?_⟩
    have hle : ∀ (l : List (List ℕ)) (acc : ℕ),
        (∀ m ∈ l, m.length ≤ P.degree) → acc ≤ P.degree →
        l.foldl (fun a m => max a m.length) acc ≤ P.degree := fun l => by
      induction l with
      | nil => intro acc _ ha; exact ha
      | cons m t ih =>
        intro acc hm ha
        exact ih _ (fun u hu => hm u (List.mem_cons_of_mem _ hu))
          (max_le ha (hm m List.mem_cons_self))
    have hval := hle (P.terms.take j) 0
      (fun m hm => le_listMax (f := List.length) (List.mem_of_mem_take hm)) (Nat.zero_le _)
    rw [encUnary_apply, List.length_replicate]
    exact hval.trans (by dsimp only [B, polyThrBatchBaseW]; omega)
  obtain ⟨d, hfold⟩ := computableInO_listFoldl_box (encIn := encPolyThrBatchIn) (N := N) (W := B)
    (computableInO_const_box 1 (0 : ℕ)) hterms hstep
    ⟨1, fun p => by simp [encUnary_apply]⟩ hlen_le hmem hpref
  refine ⟨d, hfold.of_enc_eq fun p => congrArg encUnary ?_⟩
  have heq : ∀ (l : List (List ℕ)) (acc : ℕ),
      l.foldl (fun a m => max a m.length) acc = max acc (listMax List.length l) := fun l => by
    induction l with
    | nil => intro acc; simp [listMax]
    | cons m t ih => intro acc; simp [listMax, ih, max_assoc]
  simpa [F2Poly.degree] using (heq p.2.2.terms 0).symm

/-- Encoding-length invariant for intermediate `PolyThrStepElem`s during `polyThrToEthrList`. -/
theorem polyThrToEthrTaggedStep_iter_bounds (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {k : ℕ} (hk : k ≤ P.degree) :
    let init := P.terms.map fun mon => ((n, (polyThrBase n gs, gs)), (mon, trivialEthr n))
    ((fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init) =
      ((fun L => L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs))^[k]
        (P.terms.map fun mon => (mon, trivialEthr n))).map ((n, (polyThrBase n gs, gs)), ·) ∧
    ((fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init).length ≤
      polyThrBatchN ((n, I), (gs, P)) ∧
    ∀ e ∈ (fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init,
      (encPolyThrStepElem e).length ≤
        500 * ((polyThrBatchBaseW ((n, I), (gs, P)) + 1) ^ 3 + 1) := by
  have htag_eq : ∀ j,
      (fun L => L.flatMap polyThrToEthrTaggedStep)^[j]
        (P.terms.map fun mon => ((n, (polyThrBase n gs, gs)), (mon, trivialEthr n))) =
      ((fun L => L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs))^[j]
        (P.terms.map fun mon => (mon, trivialEthr n))).map
          ((n, (polyThrBase n gs, gs)), ·) := fun j => by
    induction j with
    | zero => simp [List.map_map, Function.comp_def]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', List.flatMap_map,
        List.map_flatMap]
      rfl
  set B := polyThrBatchBaseW ((n, I), (gs, P))
  obtain ⟨hn, _, _, _, hbb, _⟩ := polyThrBatchBaseW_bounds n I gs P
  refine ⟨htag_eq k, ?_, ?_⟩
  · rw [htag_eq k, List.length_map]
    have h1 := length_polyThrToEthrStep_iter_le n gs k (P.terms.map fun mon => (mon, trivialEthr n))
    rw [List.length_map] at h1
    have h2 : P.terms.length * (dorMaxLen n gs + 1) ^ k ≤ polyThrEsMaxLen n gs P := by
      unfold polyThrEsMaxLen
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
    exact (h1.trans h2).trans (polyThrEsMaxLen_le_polyThrBatchN n I gs P)
  · intro e he
    rw [htag_eq k] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨orig, horig, hsuf⟩, hwl, hwb⟩ := mem_polyThrToEthrStep_iter_bounds n gs P k q hq
    have hmon_enc : (encList encNat q.1).length ≤ B := by
      obtain ⟨pref, hpref⟩ := hsuf
      have hsub : (encList encNat q.1).length ≤ (encList encNat orig).length := by
        rw [← hpref, encList_append, List.length_append]; omega
      exact hsub.trans ((le_listMax (f := fun m => (encList encNat m).length) horig).trans
        (by dsimp only [B, polyThrBatchBaseW]; omega))
    have hacc_enc : (encIntLTFCode q.2).length ≤ 100 * (B + 1) ^ 3 := by
      have hdegB : P.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
      have hkb : 1 + k * polyThrBaseBits n gs ≤ 20 * B ^ 2 + 1 := by
        have := Nat.mul_le_mul (hk.trans hdegB) hbb; nlinarith
      have h1 := length_encIntLTFCode_le_of_bits hwl.le (hwb.trans hkb)
      nlinarith
    have htag_enc : (encProd encUnary (encProd encNat (encList encIntLTFCode))
        (n, (polyThrBase n gs, gs))).length ≤ 50 * B + 10 := by
      rw [length_encProd, length_encProd]
      dsimp only
      rw [encUnary_apply, List.length_replicate]
      have hgs_enc : (encList encIntLTFCode gs).length ≤ B := by
        dsimp only [B, polyThrBatchBaseW]; omega
      have hbsz : (encNat (polyThrBase n gs)).length ≤ polyThrBaseBits n gs + 1 := by
        rw [length_encNat_eq_size, polyThrBase]
        exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      omega
    have hB3 : B ≤ (B + 1) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    dsimp only [encPolyThrStepElem]
    rw [length_encProd]
    dsimp only
    rw [length_encProd (encList encNat) encIntLTFCode]
    omega

/-- Compute the initial tagged list for `polyThrToEthrList` in streaming `linearPolyBox` time. -/
theorem computableInO_polyThrStepInit_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn =>
        p.2.2.terms.map fun mon =>
          ((p.1.1, (polyThrBase p.1.1 p.2.1, p.2.1)), (mon, trivialEthr p.1.1)))
      encPolyThrBatchIn (encList encPolyThrStepElem)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 3) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 3) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  have hBW3 (p : PolyThrBatchIn) : B p ≤ W3 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hid := ComputableInOWithOutput.id' (encMid := encPolyThrBatchIn)
  have h11 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.1.1) encPolyThrBatchIn encUnary
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) 1) :=
    hid.fst'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h21 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.2.1)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) 1) :=
    hid.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hterms : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.2.2.terms)
      encPolyThrBatchIn (encList (encList encNat))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) 1) :=
    (hid.snd'.snd'.of_enc_eq fun p => by rw [encF2Poly_apply, encF2PolyFields]).weaken
      BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hpar_sz : (fun p : PolyThrBatchIn =>
      (encProd encUnary (encList encIntLTFCode) (p.1.1, p.2.1)).length) ≼ W3 :=
    ⟨4, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [length_encProd]; dsimp only
      rw [encUnary_apply, List.length_replicate]
      have h1 : n ≤ B ((n, I), (gs, P)) := (polyThrBatchBaseW_bounds n I gs P).1
      have h2 : (encList encIntLTFCode gs).length ≤ B ((n, I), (gs, P)) := by
        dsimp only [B, polyThrBatchBaseW]; omega
      have hB := hBW3 ((n, I), (gs, P)); omega⟩
  obtain ⟨_, hbase⟩ := computableInO_comp_polyTime_box (computableInO_prod_box h11 h21)
    computableInPolyTime_polyThrBase hpar_sz
  have htag := computableInO_prod_box h11 (computableInO_prod_box hbase h21)
  have htag_sz : (fun p : PolyThrBatchIn =>
      (encProd encUnary (encProd encNat (encList encIntLTFCode))
        (p.1.1, (polyThrBase p.1.1 p.2.1, p.2.1))).length) ≼ W3 :=
    ⟨60, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [length_encProd, length_encProd]; dsimp only
      rw [encUnary_apply, List.length_replicate]
      have h1 : n ≤ B ((n, I), (gs, P)) := (polyThrBatchBaseW_bounds n I gs P).1
      have h2 : (encList encIntLTFCode gs).length ≤ B ((n, I), (gs, P)) := by
        dsimp only [B, polyThrBatchBaseW]; omega
      have h5 : polyThrBaseBits n gs ≤ 20 * B ((n, I), (gs, P)) :=
        (polyThrBatchBaseW_bounds n I gs P).2.2.2.2.1
      have hbsz : (encNat (polyThrBase n gs)).length ≤ polyThrBaseBits n gs + 1 := by
        rw [length_encNat_eq_size, polyThrBase]
        exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      have hB := hBW3 ((n, I), (gs, P)); omega⟩
  have htriv_map : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List IntLTFCode)) × List ℕ => (q.1, (q.2, trivialEthr q.1.1)))
      (encProd (encProd encUnary (encProd encNat (encList encIntLTFCode))) (encList encNat))
      encPolyThrStepElem :=
    (fst _ _).prod ((snd _ _).prod (computableInPolyTime_trivialEthr.comp (by polytime)))
  have hterms_len : (fun p : PolyThrBatchIn => p.2.2.terms.length) ≼ N :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      have h1 : P.terms.length ≤ polyThrEsMaxLen n gs P := by
        unfold polyThrEsMaxLen
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
      have h2 := polyThrEsMaxLen_le_polyThrBatchN n I gs P; dsimp only [N]; omega⟩
  have hterms_mem : ∃ c, ∀ p : PolyThrBatchIn, ∀ mon ∈ p.2.2.terms,
      (encList encNat mon).length ≤ c * (W3 p + 1) :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ mon hmon =>
      ((le_listMax (f := fun m => (encList encNat m).length) hmon).trans
        (by dsimp only [B, polyThrBatchBaseW]; omega)).trans
        ((hBW3 ((n, I), (gs, P))).trans (by omega))⟩
  exact computableInO_streamMapWith_box htag hterms htriv_map htag_sz hterms_len hterms_mem

/-- Compute `polyThrToEthrList p.1.1 p.2.1 p.2.2` in streaming `linearPolyBox` time. -/
theorem computableInO_polyThrToEthrList_box :
    ∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => polyThrToEthrList p.1.1 p.2.1 p.2.2)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  have hBW3 (p : PolyThrBatchIn) : B p ≤ W3 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨_, hinit⟩ := computableInO_polyThrStepInit_box
  obtain ⟨ddeg, hdeg0⟩ := computableInO_polyThrDegree_box
  obtain ⟨ddeg', hdegB⟩ := computableInO_comp_polyTime_box hdeg0 unary_to_binary
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [encUnary_apply, List.length_replicate]
      dsimp only [B, polyThrBatchBaseW]; omega⟩
  have hdeg : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.2.2.degree)
      encPolyThrBatchIn encNat
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) ddeg')
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W3 p) ddeg') :=
    hdegB.weaken
      (BigOLe.of_le fun p => linearPolyBox_mono le_rfl le_rfl (hBW3 p) le_rfl)
      (BigOLe.of_le fun p => linearPolyBox_mono le_rfl le_rfl (hBW3 p) le_rfl)
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box hdeg hinit
    computableInPolyTime_polyThrToEthrTaggedStep
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ =>
      (by dsimp only [B, polyThrBatchBaseW]; omega : P.degree ≤ B ((n, I), (gs, P))).trans
      ((hBW3 ((n, I), (gs, P))).trans (by omega))⟩
    ⟨500, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ k hk => by
      obtain ⟨_, hlen, hmem⟩ := polyThrToEthrTaggedStep_iter_bounds n I gs P hk
      exact ⟨by dsimp only [N]; omega, hmem⟩⟩
  obtain ⟨dfin, hfin⟩ := computableInO_streamMap_box hiter
    (by polytime : ComputableInPolyTime (fun e : PolyThrStepElem => e.2.2) encPolyThrStepElem
      encIntLTFCode)
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      have h := (polyThrToEthrTaggedStep_iter_bounds n I gs P le_rfl).2.1
      dsimp only [N]; omega⟩
    ⟨500, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ e he =>
      (polyThrToEthrTaggedStep_iter_bounds n I gs P le_rfl).2.2 e he⟩
  have hcol := BigOLe.linearPolyBox_of_pow_width
    (E₁ := fun p : PolyThrBatchIn => (encPolyThrBatchIn p).length)
    (E₂ := fun p : PolyThrBatchIn => (encPolyThrBatchIn p).length)
    (N₁ := N) (N₂ := N) (W₁ := W3) (W₂ := B) (k := 3) (d := dfin) (D := 3 * dfin + 1)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl W3) (by omega)
  refine ⟨3 * dfin + 1, (hfin.weaken hcol hcol).of_enc_eq fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ =>
    congrArg (encList encIntLTFCode) ?_⟩
  rw [(polyThrToEthrTaggedStep_iter_bounds n I gs P le_rfl).1, List.map_map, polyThrToEthrList]
  rfl

/-! ### 4. Streaming `ethrPowStep` and iterated `polyThrAmpEthrs` -/

/-- Step count envelope for one pass of `ethrPowStep`. -/
@[expose] def ethrPowStepN (st : EthrPowState) : ℕ :=
  st.acc.length +
    (st.curPow.length + 1) * (st.baseEthrs.length + 1) * (st.coeffs.getD (st.stepIdx + 1) 0 + 1)

/-- Step width envelope for one pass of `ethrPowStep`. -/
@[expose] def ethrPowStepW (st : EthrPowState) : ℕ :=
  st.n + (encNat st.base).length + (encNat st.stepIdx).length +
    (encList encNat st.coeffs).length + (ethrPowStepN st).size +
    listMax (fun E => (encIntLTFCode E).length) st.baseEthrs +
    listMax (fun E => (encIntLTFCode E).length) st.curPow +
    listMax (fun E => (encIntLTFCode E).length) st.acc + 2

/-- Encoding length bound for `combineEthrPair n B E1 E2` in terms of `n`, `B`, `E1`, `E2`. -/
theorem length_encIntLTFCode_combineEthrPair_le (n B : ℕ) (E1 E2 : IntLTFCode) :
    (encIntLTFCode (combineEthrPair n B E1 E2)).length ≤
      (4 * n + 1) * (B.size + ltfWeightBits E1 + ltfWeightBits E2 + 4) := by
  have hwb : ltfWeightBits (combineEthrPair n B E1 E2) ≤
      B.size + ltfWeightBits E1 + ltfWeightBits E2 + 3 := by
    have hcomb : ∀ w1 w2 : ℤ,
        w1.natAbs.size + 1 ≤ ltfWeightBits E1 → w2.natAbs.size + 1 ≤ ltfWeightBits E2 →
        ((B : ℤ) * w1 + w2).natAbs.size + 1 ≤ B.size + ltfWeightBits E1 + ltfWeightBits E2 + 3 :=
      fun w1 w2 h1 h2 => by
        have htri := Nat.size_le_size (Int.natAbs_add_le ((B : ℤ) * w1) w2)
        have hadd := Nat.size_add_le_max ((B : ℤ) * w1).natAbs w2.natAbs
        have hmul : ((B : ℤ) * w1).natAbs.size ≤ B.size + w1.natAbs.size := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.size_mul_le _ _
        omega
    have hget : ∀ (L : IntLTFCode) (i : ℕ),
        (L.weights.getD i 0).natAbs.size + 1 ≤ ltfWeightBits L := fun L i => by
      by_cases hi : i < L.weights.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact (le_listMax (f := fun w : ℤ => w.natAbs.size + 1) (List.getElem_mem hi)).trans
          (le_max_right _ _)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        simpa using one_le_ltfWeightBits L
    rw [ltfWeightBits]
    refine max_le (hcomb _ _ (le_max_left _ _) (le_max_left _ _)) (listMax_le fun w hw => ?_)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact hcomb _ _ (hget E1 i) (hget E2 i)
  exact length_encIntLTFCode_le_of_bits (weights_length_combineEthrPair n B E1 E2).le hwb

/-- Streaming `linearPolyBox` certificate for the `nextPow` Cartesian product of `ethrPowStep`. -/
theorem computableInO_ethrPowNextPow :
    ∃ d, ComputableInOWithOutput
      (fun st : EthrPowState => st.curPow.flatMap fun E1 =>
        st.baseEthrs.map fun E2 => combineEthrPair st.n st.base E1 E2)
      encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  let N := ethrPowStepN
  let W := ethrPowStepW
  let W2 (st : EthrPowState) := (W st + 1) ^ 2
  have hW_W2 (st : EthrPowState) : W st ≤ W2 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have htuple : ComputableInOWithOutput
      (fun st : EthrPowState =>
        (st.n, st.base, st.stepIdx, st.coeffs, st.baseEthrs, st.curPow, st.acc))
      encEthrPowState encEthrPowStateFields
      (fun st => (encEthrPowState st).length) (fun st => (encEthrPowState st).length) :=
    ComputableInOWithOutput.of_eq fun st => (encEthrPowState_apply st).symm
  have hn : ComputableInOWithOutput EthrPowState.n encEthrPowState encUnary
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hbase : ComputableInOWithOutput EthrPowState.base encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hEs : ComputableInOWithOutput EthrPowState.baseEthrs encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hcur : ComputableInOWithOutput EthrPowState.curPow encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hNsz : (fun st => (N st).size) ≼ W2 :=
    ⟨1, fun st => (by dsimp only [N, W, ethrPowStepW]; omega : (N st).size ≤ W st).trans
      ((hW_W2 st).trans (by omega))⟩
  have hpar_sz : (fun st => (encProd encUnary encNat (st.n, st.base)).length) ≼ W2 :=
    ⟨4, fun st => by
      dsimp only
      rw [length_encProd]
      dsimp only
      rw [encUnary_apply, List.length_replicate]
      have hW := hW_W2 st; dsimp only [W, ethrPowStepW] at hW; omega⟩
  have hcur_len : (fun st => st.curPow.length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      have h1 := Nat.le_mul_of_pos_right (st.curPow.length + 1)
        (Nat.mul_pos (by omega : 0 < st.baseEthrs.length + 1)
          (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
      rw [Nat.mul_assoc]; omega⟩
  have hEs_len : (fun st => st.baseEthrs.length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      have h1 := (Nat.le_mul_of_pos_left (st.baseEthrs.length + 1)
        (by omega : 0 < st.curPow.length + 1)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
      omega⟩
  have hprod_len : (fun st => st.curPow.length * st.baseEthrs.length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      have h1 := (Nat.mul_le_mul (by omega : st.curPow.length ≤ st.curPow.length + 1)
        (by omega : st.baseEthrs.length ≤ st.baseEthrs.length + 1)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
      omega⟩
  have hcur_mem : ∃ c, ∀ st, ∀ E ∈ st.curPow, (encIntLTFCode E).length ≤ c * (W2 st + 1) :=
    ⟨1, fun st E hE => ((le_listMax (f := fun L => (encIntLTFCode L).length) hE).trans
      (by dsimp only [W, ethrPowStepW]; omega)).trans ((hW_W2 st).trans (by omega))⟩
  have hEs_mem : ∃ c, ∀ st, ∀ E ∈ st.baseEthrs, (encIntLTFCode E).length ≤ c * (W2 st + 1) :=
    ⟨1, fun st E hE => ((le_listMax (f := fun L => (encIntLTFCode L).length) hE).trans
      (by dsimp only [W, ethrPowStepW]; omega)).trans ((hW_W2 st).trans (by omega))⟩
  obtain ⟨_, htagCur⟩ := computableInO_streamMapWith_box (computableInO_prod_box hn hbase) hcur id'
    hpar_sz hcur_len hcur_mem
  have htagCur_mem : ∃ c, ∀ st, ∀ q ∈ st.curPow.map ((st.n, st.base), ·),
      (encProd (encProd encUnary encNat) encIntLTFCode q).length ≤ c * (W2 st + 1) :=
    ⟨10, fun st q hq => by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hq
      rw [length_encProd, length_encProd]
      dsimp only
      rw [encUnary_apply, List.length_replicate]
      have h1 := le_listMax (f := fun L => (encIntLTFCode L).length) hE
      have hW := hW_W2 st; dsimp only [W, ethrPowStepW] at hW; omega⟩
  obtain ⟨d, hnext⟩ := computableInO_cartProd_box ((0, 0), ⟨[], 0⟩) ⟨[], 0⟩ htagCur hEs
    (computableInPolyTime_combineEthrPair.comp
      ((fst _ _).comp (fst _ _) |>.prod (((snd _ _).comp (fst _ _)).prod (snd _ _))))
    hNsz (by simpa using hcur_len) hEs_len (by simpa using hprod_len) htagCur_mem hEs_mem
  exact ⟨d, hnext.of_enc_eq fun st =>
    congrArg (encList encIntLTFCode) (by simp [List.flatMap_map])⟩

/-- Encoding-length bound for every `ETHR` gate in the next power list of `ethrPowStep`. -/
theorem ethrPowNextPow_enc_le (st : EthrPowState) {E : IntLTFCode}
    (hE : E ∈ st.curPow.flatMap fun E1 => st.baseEthrs.map fun E2 =>
      combineEthrPair st.n st.base E1 E2) :
    (encIntLTFCode E).length ≤ 24 * ((ethrPowStepW st + 1) ^ 2 + 1) := by
  simp only [List.mem_flatMap, List.mem_map] at hE
  obtain ⟨E1, hE1, E2, hE2, rfl⟩ := hE
  have h1 := length_encIntLTFCode_combineEthrPair_le st.n st.base E1 E2
  have hb1 := (ltfWeightBits_le_length_encIntLTFCode E1).trans (Nat.add_le_add_right
    (le_listMax (f := fun L => (encIntLTFCode L).length) hE1) 1)
  have hb2 := (ltfWeightBits_le_length_encIntLTFCode E2).trans (Nat.add_le_add_right
    (le_listMax (f := fun L => (encIntLTFCode L).length) hE2) 1)
  have hBsz : st.base.size = (encNat st.base).length := (length_encNat_eq_size st.base).symm
  have hnW : st.n ≤ ethrPowStepW st := by unfold ethrPowStepW; omega
  have hsumW : st.base.size + ltfWeightBits E1 + ltfWeightBits E2 + 4 ≤ 4 * ethrPowStepW st := by
    rw [hBsz]; unfold ethrPowStepW at hb1 hb2 ⊢; omega
  have hmul := Nat.mul_le_mul (show 4 * st.n + 1 ≤ 5 * (ethrPowStepW st + 1) by omega)
    (hsumW.trans (by omega : 4 * ethrPowStepW st ≤ 4 * (ethrPowStepW st + 1)))
  nlinarith

/-- Streaming `linearPolyBox` certificate for the replicated power list of `ethrPowStep`. -/
theorem computableInO_ethrPowReps_box :
    ∃ d, ComputableInOWithOutput
      (fun st : EthrPowState =>
        (List.range (st.coeffs.getD (st.stepIdx + 1) 0)).flatMap fun _ =>
          st.curPow.flatMap fun E1 => st.baseEthrs.map fun E2 => combineEthrPair st.n st.base E1 E2)
      encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  let N := ethrPowStepN
  let W := ethrPowStepW
  let W2 (st : EthrPowState) := (W st + 1) ^ 2
  have hW_W2 (st : EthrPowState) : W st ≤ W2 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have htuple : ComputableInOWithOutput
      (fun st : EthrPowState =>
        (st.n, st.base, st.stepIdx, st.coeffs, st.baseEthrs, st.curPow, st.acc))
      encEthrPowState encEthrPowStateFields
      (fun st => (encEthrPowState st).length) (fun st => (encEthrPowState st).length) :=
    ComputableInOWithOutput.of_eq fun st => (encEthrPowState_apply st).symm
  have hidx : ComputableInOWithOutput EthrPowState.stepIdx encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hcoeffs : ComputableInOWithOutput EthrPowState.coeffs encEthrPowState (encList encNat)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hNsz : (fun st => (N st).size) ≼ W2 :=
    ⟨1, fun st => (by dsimp only [N, W, ethrPowStepW]; omega : (N st).size ≤ W st).trans
      ((hW_W2 st).trans (by omega))⟩
  obtain ⟨_, hnext'⟩ := computableInO_ethrPowNextPow
  obtain ⟨_, hidx10⟩ := computableInO_comp_polyTime_box hidx (binary_add.comp (id'.prod (const 1)))
    ⟨1, fun st => (by dsimp only [W, ethrPowStepW]; omega : (encNat st.stepIdx).length ≤ W st).trans
      ((hW_W2 st).trans (by omega))⟩
  have hidx1 := hidx10.of_enc_eq (g := fun st : EthrPowState => st.stepIdx + 1) fun _ => rfl
  have hget_pt : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.getD q.2 0)
      (encProd (encList encNat) encNat) encNat :=
    (optionGetDWithInput (listGetElem?_binary_with (fst _ _) (snd _ _)) (const 0)).of_enc_eq
      fun q => congrArg encNat (by simp [List.getD_eq_getElem?_getD])
  obtain ⟨_, hcNext⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hcoeffs hidx1)
    hget_pt ⟨4, fun st => by
      dsimp only; rw [length_encProd]; dsimp only; rw [length_encNat_eq_size]
      have h1 : (st.stepIdx + 1).size ≤ (encNat st.stepIdx).length + 2 := by
        rw [length_encNat_eq_size]
        have := Nat.size_add_le_max st.stepIdx 1
        have h1s : (1 : ℕ).size = 1 := by decide
        omega
      have hW := hW_W2 st; dsimp only [W, ethrPowStepW] at hW; omega⟩
  have hcNext_len : (fun st => st.coeffs.getD (st.stepIdx + 1) 0) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      have h1 := Nat.le_mul_of_pos_left (st.coeffs.getD (st.stepIdx + 1) 0 + 1)
        (Nat.mul_pos (by omega : 0 < st.curPow.length + 1)
          (by omega : 0 < st.baseEthrs.length + 1))
      omega⟩
  have hcNext_sz : (fun st => (encNat (st.coeffs.getD (st.stepIdx + 1) 0)).length) ≼ W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hcNext_len hNsz)
  obtain ⟨_, hrng⟩ := computableInO_listRange_box hcNext hcNext_len hcNext_sz
  have hrng_mem : ∃ c, ∀ st, ∀ t ∈ List.range (st.coeffs.getD (st.stepIdx + 1) 0),
      (encNat t).length ≤ c * (W2 st + 1) :=
    ⟨hcNext_sz.choose, fun st t ht => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (List.mem_range.mp ht).le).trans
        ((length_encNat_eq_size _).symm.le.trans (hcNext_sz.choose_spec st))⟩
  have hnext_len : (fun st : EthrPowState => (st.curPow.flatMap fun E1 =>
      st.baseEthrs.map fun E2 => combineEthrPair st.n st.base E1 E2).length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
        smul_eq_mul]
      have h1 := (Nat.mul_le_mul (by omega : st.curPow.length ≤ st.curPow.length + 1)
        (by omega : st.baseEthrs.length ≤ st.baseEthrs.length + 1)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
      omega⟩
  have hreps_prod_len : (fun st : EthrPowState =>
      (List.range (st.coeffs.getD (st.stepIdx + 1) 0)).length *
        (st.curPow.flatMap fun E1 =>
          st.baseEthrs.map fun E2 => combineEthrPair st.n st.base E1 E2).length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      simp only [List.length_range, List.length_flatMap, List.length_map, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have h1 : st.coeffs.getD (st.stepIdx + 1) 0 * (st.curPow.length * st.baseEthrs.length) ≤
          (st.curPow.length + 1) * (st.baseEthrs.length + 1) *
            (st.coeffs.getD (st.stepIdx + 1) 0 + 1) := by
        calc _ = st.curPow.length * st.baseEthrs.length *
              st.coeffs.getD (st.stepIdx + 1) 0 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
      omega⟩
  obtain ⟨d, hreps⟩ := computableInO_cartProd_box 0 ⟨[], 0⟩ hrng hnext' (snd _ _) hNsz
    (by simpa using hcNext_len) hnext_len hreps_prod_len hrng_mem
    ⟨24, fun st _ hE => ethrPowNextPow_enc_le st hE⟩
  exact ⟨d, hreps.of_enc_eq fun st => congrArg (encList encIntLTFCode) (by simp)⟩

/-- Single step `ethrPowStep` runs in streaming `linearPolyBox` time linear in `ethrPowStepN st`. -/
theorem computableInO_ethrPowStep :
    ∃ d, ComputableInOWithOutput ethrPowStep encEthrPowState encEthrPowState
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st) (ethrPowStepW st) d)
      (fun st =>
        linearPolyBox (encEthrPowState st).length (ethrPowStepN st) (ethrPowStepW st) d) := by
  let N := ethrPowStepN
  let W := ethrPowStepW
  let W2 (st : EthrPowState) := (W st + 1) ^ 2
  have hW_W2 (st : EthrPowState) : W st ≤ W2 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have htuple : ComputableInOWithOutput
      (fun st : EthrPowState =>
        (st.n, st.base, st.stepIdx, st.coeffs, st.baseEthrs, st.curPow, st.acc))
      encEthrPowState encEthrPowStateFields
      (fun st => (encEthrPowState st).length) (fun st => (encEthrPowState st).length) :=
    ComputableInOWithOutput.of_eq fun st => (encEthrPowState_apply st).symm
  have hn : ComputableInOWithOutput EthrPowState.n encEthrPowState encUnary
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hbase : ComputableInOWithOutput EthrPowState.base encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hidx : ComputableInOWithOutput EthrPowState.stepIdx encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hcoeffs : ComputableInOWithOutput EthrPowState.coeffs encEthrPowState (encList encNat)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hEs : ComputableInOWithOutput EthrPowState.baseEthrs encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hacc : ComputableInOWithOutput EthrPowState.acc encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
    htuple.snd'.snd'.snd'.snd'.snd'.snd'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  obtain ⟨_, hnext'⟩ := computableInO_ethrPowNextPow
  obtain ⟨_, hreps'⟩ := computableInO_ethrPowReps_box
  obtain ⟨_, hidx10⟩ := computableInO_comp_polyTime_box hidx (binary_add.comp (id'.prod (const 1)))
    ⟨1, fun st => (by dsimp only [W, ethrPowStepW]; omega : (encNat st.stepIdx).length ≤ W st).trans
      ((hW_W2 st).trans (by omega))⟩
  have hidx1 := hidx10.of_enc_eq (g := fun st : EthrPowState => st.stepIdx + 1) fun _ => rfl
  have hacc' := computableInO_append_box hacc hreps'
  have hout := computableInO_prod_box hn (computableInO_prod_box hbase
    (computableInO_prod_box hidx1 (computableInO_prod_box hcoeffs
      (computableInO_prod_box hEs (computableInO_prod_box hnext' hacc')))))
  obtain ⟨d0, hres⟩ : ∃ d0, ComputableInOWithOutput ethrPowStep encEthrPowState encEthrPowState
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) d0)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) d0) :=
    ⟨_, hout.of_enc_eq (encOut := encEthrPowState) (g := ethrPowStep) fun st =>
      encEthrPowState_apply (ethrPowStep st)⟩
  have hcol := BigOLe.linearPolyBox_of_pow_width
    (E₁ := fun st : EthrPowState => (encEthrPowState st).length)
    (E₂ := fun st : EthrPowState => (encEthrPowState st).length)
    (N₁ := N) (N₂ := N) (W₁ := W2) (W₂ := W) (k := 2) (d := d0) (D := 2 * d0 + 1)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl W2) (by omega)
  exact ⟨2 * d0 + 1, hres.weaken hcol hcol⟩

/-- Uniform list-count bounds on `st.acc.length` and `ethrPowStepN st` across iterations
`j ≤ 2 * I.length + 1`. -/
theorem ethrPowStep_iter_count_bounds (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {j : ℕ} (hj : j ≤ 2 * I.length + 1) :
    let st := ethrPowStep^[j] (ethrPowInit n (polyThrAmpBase n gs P.degree)
      (parityAmpModTwoPow (I.length + 1)) (polyThrToEthrList n gs P))
    st.acc.length ≤ polyThrBatchN ((n, I), (gs, P)) ∧
    ethrPowStepN st ≤ 8 * polyThrBatchN ((n, I), (gs, P)) := by
  dsimp only; rw [polyThrAmpBase]
  have hsp := ethrPowStep_iter_spec (n := n)
    (bE := polyThrAmpBaseBits n gs P.degree)
    (coeffs := parityAmpModTwoPow (I.length + 1))
    (Es := polyThrToEthrList n gs P)
    (fun _ hE => ltfAbsSum_mem_polyThrToEthrList_lt_ampBase n gs P hE)
    (fun _ hE => ltfWeightBits_mem_polyThrToEthrList_le_ampBaseBits n gs P hE) j
  obtain ⟨_, _, _, hco, hes, hclen, halen, _, _, _⟩ := hsp
  generalize ethrPowStep^[j] (ethrPowInit n (2 ^ polyThrAmpBaseBits n gs P.degree)
    (parityAmpModTwoPow (I.length + 1)) (polyThrToEthrList n gs P)) = st at *
  set N := polyThrBatchN ((n, I), (gs, P))
  have hEs_le : (polyThrToEthrList n gs P).length ≤ polyThrEsMaxLen n gs P + 1 :=
    (length_polyThrToEthrList_le _ _ _).trans (Nat.le_succ _)
  have hcoeff_le : ∀ t, (parityAmpModTwoPow (I.length + 1)).getD t 0 ≤ 2 ^ (I.length + 1) :=
    fun t => by
    by_cases ht : t < (parityAmpModTwoPow (I.length + 1)).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      exact (mem_parityAmpModTwoPow_lt _ (List.getElem_mem ht)).le
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]; simp
  have hacc_N : st.acc.length ≤ N := by
    rw [halen]
    calc ∑ t ∈ Finset.range j,
          (parityAmpModTwoPow (I.length + 1)).getD (t + 1) 0 *
            (polyThrToEthrList n gs P).length ^ (t + 1)
        ≤ ∑ _t ∈ Finset.range j,
          2 ^ (I.length + 1) * (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 2) :=
          Finset.sum_le_sum fun t ht => Nat.mul_le_mul (hcoeff_le _)
            ((Nat.pow_le_pow_left hEs_le _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by have := Finset.mem_range.mp ht; omega)))
      _ = j * (2 ^ (I.length + 1) * (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 2)) := by simp
      _ ≤ N := by
          unfold N polyThrBatchN; rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _
            (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hN_st : ethrPowStepN st ≤ 8 * N := by
    unfold ethrPowStepN
    have hc1 : st.curPow.length + 1 ≤ 2 * (polyThrEsMaxLen n gs P + 1) ^ j := by
      rw [hclen]
      have h1 := Nat.pow_le_pow_left hEs_le j
      have h2 := Nat.one_le_pow j (polyThrEsMaxLen n gs P + 1) (Nat.succ_pos _)
      omega
    have hc2 : st.baseEthrs.length + 1 ≤ 2 * (polyThrEsMaxLen n gs P + 1) := by
      rw [hes]; omega
    have hcf : st.coeffs.getD (st.stepIdx + 1) 0 + 1 ≤ 2 ^ (I.length + 2) := by
      rw [hco]; have := hcoeff_le (st.stepIdx + 1)
      have := Nat.one_le_two_pow (n := I.length + 1); rw [pow_succ]; omega
    have hpow : (polyThrEsMaxLen n gs P + 1) ^ j * (polyThrEsMaxLen n gs P + 1) ≤
        (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h2le : 4 * 2 ^ (I.length + 2) ≤ 7 * ((2 * I.length + 2) * 2 ^ (2 * I.length + 2)) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (show I.length + 2 ≤ 2 * I.length + 2 by omega)
      nlinarith
    have hterm : (st.curPow.length + 1) * (st.baseEthrs.length + 1) *
        (st.coeffs.getD (st.stepIdx + 1) 0 + 1) ≤ 7 * N := calc
      _ ≤ (2 * (polyThrEsMaxLen n gs P + 1) ^ j) *
            (2 * (polyThrEsMaxLen n gs P + 1)) * 2 ^ (I.length + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hcf
      _ = (4 * 2 ^ (I.length + 2)) *
            ((polyThrEsMaxLen n gs P + 1) ^ j * (polyThrEsMaxLen n gs P + 1)) := by ring
      _ ≤ (7 * ((2 * I.length + 2) * 2 ^ (2 * I.length + 2))) *
            (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 2) :=
          Nat.mul_le_mul h2le hpow
      _ = 7 * N := by unfold N polyThrBatchN; ring
    omega
  exact ⟨hacc_N, hN_st⟩

/-- Encoding-length bound for any amplified `ETHR` gate generated during `polyThrAmpEthrs`. -/
theorem length_encIntLTFCode_amp_le (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {E : IntLTFCode} (hwl : E.weights.length = n)
    (hwb : ltfWeightBits E ≤ 1 + (2 * I.length + 1) * polyThrAmpBaseBits n gs P.degree) :
    (encIntLTFCode E).length ≤ 400 * (polyThrBatchBaseW ((n, I), (gs, P)) + 1) ^ 4 := by
  set B := polyThrBatchBaseW ((n, I), (gs, P))
  obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds n I gs P
  change n ≤ B at hnB; change I.length ≤ B at hIB
  change polyThrAmpBaseBits n gs P.degree ≤ 25 * B ^ 2 at hampB
  have hmul : (2 * I.length + 1) * polyThrAmpBaseBits n gs P.degree ≤
      (2 * B + 1) * (25 * B ^ 2) := Nat.mul_le_mul (by omega) hampB
  have h1 := length_encIntLTFCode_le_of_bits hwl.le (hwb.trans (Nat.add_le_add_left hmul 1))
  have hfac1 : 4 * n + 1 ≤ 4 * (B + 1) := by omega
  have hfac2 : 1 + (2 * B + 1) * (25 * B ^ 2) + 1 ≤ 100 * (B + 1) ^ 3 := by
    have hs : B ^ 2 ≤ (B + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ B) 2
    have hm : (2 * B + 1) * (25 * B ^ 2) ≤ (2 * (B + 1)) * (25 * (B + 1) ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 25 hs)
    have hp : (2 * (B + 1)) * (25 * (B + 1) ^ 2) = 50 * (B + 1) ^ 3 := by ring
    have hpos : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  exact h1.trans ((Nat.mul_le_mul hfac1 hfac2).trans_eq (by ring))

/-- Uniform per-element width bounds for `st.baseEthrs`, `st.curPow`, `st.acc`, `st.coeffs`,
`st.base`, and `ethrPowStepW st` across iterations `j ≤ 2 * I.length + 1`. -/
theorem ethrPowStep_iter_width_bounds (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {j : ℕ} (hj : j ≤ 2 * I.length + 1) :
    let st := ethrPowStep^[j] (ethrPowInit n (polyThrAmpBase n gs P.degree)
      (parityAmpModTwoPow (I.length + 1)) (polyThrToEthrList n gs P))
    let B := polyThrBatchBaseW ((n, I), (gs, P))
    listMax (fun E => (encIntLTFCode E).length) st.baseEthrs ≤ 400 * (B + 1) ^ 4 ∧
    listMax (fun E => (encIntLTFCode E).length) st.curPow ≤ 400 * (B + 1) ^ 4 ∧
    listMax (fun E => (encIntLTFCode E).length) st.acc ≤ 400 * (B + 1) ^ 4 ∧
    (encList encNat st.coeffs).length ≤ 10 * (B + 1) ^ 2 ∧
    (encNat st.base).length ≤ 25 * B ^ 2 + 1 ∧
    ethrPowStepW st ≤ 1600 * (B + 1) ^ 4 := by
  have hN_st := (ethrPowStep_iter_count_bounds n I gs P hj).2
  dsimp only at hN_st ⊢
  rw [polyThrAmpBase] at hN_st ⊢
  have hsp := ethrPowStep_iter_spec (n := n)
    (bE := polyThrAmpBaseBits n gs P.degree)
    (coeffs := parityAmpModTwoPow (I.length + 1))
    (Es := polyThrToEthrList n gs P)
    (fun _ hE => ltfAbsSum_mem_polyThrToEthrList_lt_ampBase n gs P hE)
    (fun _ hE => ltfWeightBits_mem_polyThrToEthrList_le_ampBaseBits n gs P hE) j
  obtain ⟨hn, hba, hstidx, hco, hes, _, _, hcmem, hamem, _⟩ := hsp
  generalize ethrPowStep^[j] (ethrPowInit n (2 ^ polyThrAmpBaseBits n gs P.degree)
    (parityAmpModTwoPow (I.length + 1)) (polyThrToEthrList n gs P)) = st at *
  set B := polyThrBatchBaseW ((n, I), (gs, P))
  set N := polyThrBatchN ((n, I), (gs, P))
  obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds n I gs P
  change n ≤ B at hnB; change I.length ≤ B at hIB
  change polyThrAmpBaseBits n gs P.degree ≤ 25 * B ^ 2 at hampB
  have hEs_max : listMax (fun E => (encIntLTFCode E).length) st.baseEthrs ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => by
      rw [hes] at hE
      refine length_encIntLTFCode_amp_le n I gs P (weights_length_mem_polyThrToEthrList _ _ _ hE) ?_
      have h1 := ltfWeightBits_mem_polyThrToEthrList_le_ampBaseBits n gs P hE
      have h2 := Nat.le_mul_of_pos_left (polyThrAmpBaseBits n gs P.degree)
        (by omega : 0 < 2 * I.length + 1)
      omega
  have hCur_max : listMax (fun E => (encIntLTFCode E).length) st.curPow ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le n I gs P (hcmem E hE).1 ((hcmem E hE).2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1))
  have hAcc_max : listMax (fun E => (encIntLTFCode E).length) st.acc ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le n I gs P (hamem E hE).1 ((hamem E hE).2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1))
  have hCoeffs_enc : (encList encNat st.coeffs).length ≤ 10 * (B + 1) ^ 2 := by
    rw [hco]
    have h1 := length_encList_le encNat (parityAmpModTwoPow (I.length + 1)) fun c hc => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le.mpr (mem_parityAmpModTwoPow_lt _ hc)).trans
        (by omega : I.length + 1 ≤ B + 1)
    rw [length_parityAmpModTwoPow] at h1
    have hmul : 2 * (I.length + 1) * (2 * (B + 1) + 1) ≤ (2 * (B + 1)) * (3 * (B + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact h1.trans (hmul.trans (by
      have : (2 * (B + 1)) * (3 * (B + 1)) = 6 * (B + 1) ^ 2 := by ring
      omega))
  have hBase_enc : (encNat st.base).length ≤ 25 * B ^ 2 + 1 := by
    rw [hba, length_encNat_eq_size]
    exact (Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))).trans (by omega)
  have hNsz : (ethrPowStepN st).size ≤ 64 * (B + 1) ^ 3 + 4 := by
    have h1 := (Nat.size_le_size hN_st).trans (Nat.size_mul_le 8 N)
    have h8 : (8 : ℕ).size = 4 := by decide
    have h2 : N.size ≤ 64 * (B + 1) ^ 3 := size_polyThrBatchN_le ((n, I), (gs, P))
    omega
  have hW_st : ethrPowStepW st ≤ 1600 * (B + 1) ^ 4 := by
    unfold ethrPowStepW
    have hidx_enc : (encNat st.stepIdx).length ≤ 2 * B + 1 := by
      rw [hstidx, length_encNat_eq_size]; exact (Nat.size_le_self _).trans (by omega)
    have hB1 : B ≤ (B + 1) ^ 4 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    have hB2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    have hB3 : (B + 1) ^ 3 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    have hBsq : B ^ 2 ≤ (B + 1) ^ 4 := (Nat.pow_le_pow_left (Nat.le_succ B) 2).trans hB2
    have hB4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [hn]; omega
  exact ⟨hEs_max, hCur_max, hAcc_max, hCoeffs_enc, hBase_enc, hW_st⟩

/-- Uniform bounds on `ethrPowStepN`, `ethrPowStepW`, and `(encEthrPowState st).length` across
all iterations `j ≤ 2 * I.length + 1`. -/
theorem ethrPowStep_iter_box_bounds (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {j : ℕ} (hj : j ≤ 2 * I.length + 1) :
    let st := ethrPowStep^[j] (ethrPowInit n (polyThrAmpBase n gs P.degree)
      (parityAmpModTwoPow (I.length + 1)) (polyThrToEthrList n gs P))
    ethrPowStepN st ≤ 8 * polyThrBatchN ((n, I), (gs, P)) ∧
    ethrPowStepW st ≤ 1600 * (polyThrBatchBaseW ((n, I), (gs, P)) + 1) ^ 4 ∧
    (encEthrPowState st).length ≤
      25000 * (polyThrBatchN ((n, I), (gs, P)) + 1) *
        (polyThrBatchBaseW ((n, I), (gs, P)) + 1) ^ 4 := by
  have ⟨hacc_N, hN_st⟩ := ethrPowStep_iter_count_bounds n I gs P hj
  have ⟨hEs_max, hCur_max, hAcc_max, hCoeffs_enc, hBase_enc, hW_st⟩ :=
    ethrPowStep_iter_width_bounds n I gs P hj
  dsimp only at hacc_N hN_st hEs_max hCur_max hAcc_max hCoeffs_enc hBase_enc hW_st ⊢
  rw [polyThrAmpBase] at hacc_N hN_st hEs_max hCur_max hAcc_max hCoeffs_enc hBase_enc hW_st ⊢
  have hsp := ethrPowStep_iter_spec (n := n)
    (bE := polyThrAmpBaseBits n gs P.degree)
    (coeffs := parityAmpModTwoPow (I.length + 1))
    (Es := polyThrToEthrList n gs P)
    (fun _ hE => ltfAbsSum_mem_polyThrToEthrList_lt_ampBase n gs P hE)
    (fun _ hE => ltfWeightBits_mem_polyThrToEthrList_le_ampBaseBits n gs P hE) j
  obtain ⟨hn, _, hstidx, _, hes, hclen, _, _, _, _⟩ := hsp
  generalize ethrPowStep^[j] (ethrPowInit n (2 ^ polyThrAmpBaseBits n gs P.degree)
    (parityAmpModTwoPow (I.length + 1)) (polyThrToEthrList n gs P)) = st at *
  set B := polyThrBatchBaseW ((n, I), (gs, P))
  set N := polyThrBatchN ((n, I), (gs, P))
  obtain ⟨hnB, hIB, _, _, _, _⟩ := polyThrBatchBaseW_bounds n I gs P
  change n ≤ B at hnB; change I.length ≤ B at hIB
  have hlist_enc : ∀ (L : List IntLTFCode), L.length ≤ N →
      listMax (fun E => (encIntLTFCode E).length) L ≤ 400 * (B + 1) ^ 4 →
      (encList encIntLTFCode L).length ≤ 801 * (N + 1) * (B + 1) ^ 4 := fun L hL hM => by
    have h1 := length_encList_le encIntLTFCode L fun E hE =>
      (le_listMax (f := fun a => (encIntLTFCode a).length) hE).trans hM
    have hB4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc (encList encIntLTFCode L).length
        ≤ L.length * (2 * (400 * (B + 1) ^ 4) + 1) := h1
      _ ≤ (N + 1) * (801 * (B + 1) ^ 4) := Nat.mul_le_mul (by omega) (by omega)
      _ = 801 * (N + 1) * (B + 1) ^ 4 := by ring
  have hEs_le : (polyThrToEthrList n gs P).length ≤ polyThrEsMaxLen n gs P + 1 :=
    (length_polyThrToEthrList_le _ _ _).trans (Nat.le_succ _)
  have hEsN : st.baseEthrs.length ≤ N := by
    rw [hes]; exact (length_polyThrToEthrList_le _ _ _).trans
      (polyThrEsMaxLen_le_polyThrBatchN n I gs P)
  have hCurN : st.curPow.length ≤ N := by
    rw [hclen]
    have h1 := (Nat.pow_le_pow_left hEs_le j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : j ≤ 2 * I.length + 2))
    unfold N polyThrBatchN
    exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _)))
  have hL1 := hlist_enc st.baseEthrs hEsN hEs_max
  have hL2 := hlist_enc st.curPow hCurN hCur_max
  have hL3 := hlist_enc st.acc hacc_N hAcc_max
  have hidx_enc : (encNat st.stepIdx).length ≤ 2 * B + 1 := by
    rw [hstidx, length_encNat_eq_size]; exact (Nat.size_le_self _).trans (by omega)
  have hB1 : B ≤ (B + 1) ^ 4 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hB2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hBsq : B ^ 2 ≤ (B + 1) ^ 4 := (Nat.pow_le_pow_left (Nat.le_succ B) 2).trans hB2
  have hB4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hprod1 : (B + 1) ^ 4 ≤ (N + 1) * (B + 1) ^ 4 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨hN_st, hW_st, ?_⟩
  rw [encEthrPowState_apply, encEthrPowStateFields]
  simp only [length_encProd, encUnary_apply, List.length_replicate, hn]
  rw [Nat.mul_assoc] at hL1 hL2 hL3 ⊢
  omega

/-- Compute the initial `EthrPowState` for `polyThrAmpEthrs` in streaming `linearPolyBox` time. -/
theorem computableInO_polyThrAmpInit_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn =>
        ethrPowInit p.1.1 (polyThrAmpBase p.1.1 p.2.1 p.2.2.degree)
          (parityAmpModTwoPow (p.1.2.length + 1)) (polyThrToEthrList p.1.1 p.2.1 p.2.2))
      encPolyThrBatchIn encEthrPowState
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  have hid := ComputableInOWithOutput.id' (encMid := encPolyThrBatchIn)
  have h11 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.1.1) encPolyThrBatchIn encUnary
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1) :=
    hid.fst'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h12 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.1.2)
      encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1) :=
    hid.fst'.snd'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h21 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.2.1)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1) :=
    hid.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  obtain ⟨_, hEs⟩ := computableInO_polyThrToEthrList_box
  obtain ⟨_, hdegU⟩ := computableInO_polyThrDegree_box
  have hI_sz : (fun p : PolyThrBatchIn => (encList encNat p.1.2).length) ≼ B :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by dsimp only [B, polyThrBatchBaseW]; omega⟩
  obtain ⟨_, hcoeffs⟩ := computableInO_comp_polyTime_box h12
    (computableInPolyTime_parityAmpModTwoPow.comp (by
      have hl : ComputableInPolyTime (fun I : List ℕ => I.length) (encList encNat) encUnary :=
        length_list encNat
      have _ := hl; polytime : ComputableInPolyTime (fun I : List ℕ => I.length + 1)
        (encList encNat) encUnary))
    hI_sz
  have hamp_arg_sz : (fun p : PolyThrBatchIn =>
      (encProd (encProd encUnary (encList encIntLTFCode)) encUnary
        ((p.1.1, p.2.1), p.2.2.degree)).length) ≼ B :=
    ⟨12, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only
      rw [length_encProd, length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]
      dsimp only [B, polyThrBatchBaseW]; omega⟩
  obtain ⟨_, hampBase⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box (computableInO_prod_box h11 h21) hdegU)
    computableInPolyTime_polyThrAmpBase hamp_arg_sz
  obtain ⟨_, htriv⟩ := computableInO_comp_polyTime_box h11
    ((ComputableInPolyTime.cons encIntLTFCode).comp
      (computableInPolyTime_trivialEthr.prod (const [])))
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [encUnary_apply, List.length_replicate]
      dsimp only [B, polyThrBatchBaseW]; omega⟩
  have hinit_raw := computableInO_prod_box h11 (computableInO_prod_box hampBase
    (computableInO_prod_box (computableInO_const_box (encA := encNat) 1 (0 : ℕ))
      (computableInO_prod_box hcoeffs
        (computableInO_prod_box hEs
          (computableInO_prod_box htriv
            (computableInO_const_box (encA := encList encIntLTFCode) 1 ([] : List IntLTFCode)))))))
  exact ⟨_, hinit_raw.of_enc_eq (encOut := encEthrPowState)
    (g := fun p : PolyThrBatchIn =>
      ethrPowInit p.1.1 (polyThrAmpBase p.1.1 p.2.1 p.2.2.degree)
        (parityAmpModTwoPow (p.1.2.length + 1)) (polyThrToEthrList p.1.1 p.2.1 p.2.2))
    fun p => encEthrPowState_apply _⟩

/-- Big-O collapse of the `ComputableInOWithOutput.iterate` time envelope for `polyThrAmpEthrs`
into a single `linearPolyBox`. -/
theorem polyThrAmp_iter_loop_le (ds D : ℕ) (hD : 4 * ds + 6 ≤ D) :
    let N := polyThrBatchN
    let B := polyThrBatchBaseW
    let R (p : PolyThrBatchIn) :=
      25000 * (N p + 1) * (B p + 1) ^ 4 + (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds
    let Bnd (p : PolyThrBatchIn) := 25000 * (N p + 1) * (B p + 1) ^ 4
    (fun ((n, I), (gs, P)) =>
      let p : PolyThrBatchIn := ((n, I), (gs, P))
      (2 * I.length + 1 + 1) * (R p + Bnd p + ((encNat (2 * I.length + 1)).length + 1) ^ 2)) ≼
    fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D := by
  intro N B R Bnd
  have hR_le : R ≼ fun p => (N p + 1) * (B p + 1) ^ (4 * ds + 4) := by
    refine ⟨25000 + 8 * 1601 ^ ds, fun p => ?_⟩
    dsimp only [R]
    have hB1 : 1 ≤ (B p + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h601 : 1600 * (B p + 1) ^ 4 + 1 ≤ 1601 * (B p + 1) ^ 4 := by omega
    have hpow : (1600 * (B p + 1) ^ 4 + 1) ^ ds ≤ 1601 ^ ds * (B p + 1) ^ (4 * ds) :=
      (Nat.pow_le_pow_left h601 ds).trans_eq (by rw [Nat.mul_pow, ← pow_mul])
    have h1 : (B p + 1) ^ 4 ≤ (B p + 1) ^ (4 * ds + 4) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h2 : (B p + 1) ^ (4 * ds) ≤ (B p + 1) ^ (4 * ds + 4) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h8 : 8 * N p + 1 ≤ 8 * (N p + 1) := by omega
    have hmul : (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds ≤
        8 * 1601 ^ ds * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) := by
      calc _ ≤ (8 * (N p + 1)) * (1601 ^ ds * (B p + 1) ^ (4 * ds + 4)) :=
            Nat.mul_le_mul h8 (hpow.trans (Nat.mul_le_mul_left _ h2))
        _ = _ := by ring
    have hA : 25000 * (N p + 1) * (B p + 1) ^ 4 ≤
        25000 * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    calc 25000 * (N p + 1) * (B p + 1) ^ 4 + (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds
        ≤ 25000 * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) +
            8 * 1601 ^ ds * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) := Nat.add_le_add hA hmul
      _ = (25000 + 8 * 1601 ^ ds) * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) := by ring
      _ ≤ (25000 + 8 * 1601 ^ ds) * ((N p + 1) * (B p + 1) ^ (4 * ds + 4) + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hBnd_le : Bnd ≼ fun p => (N p + 1) * (B p + 1) ^ (4 * ds + 4) :=
    ⟨25000, fun p => by
      dsimp only [Bnd]; rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have hcnt_sq : (fun p : PolyThrBatchIn => ((encNat (2 * p.1.2.length + 1)).length + 1) ^ 2) ≼
      fun p => (N p + 1) * (B p + 1) ^ (4 * ds + 4) :=
    ⟨16, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only
      have hI : I.length ≤ B ((n, I), (gs, P)) := (polyThrBatchBaseW_bounds n I gs P).2.1
      rw [length_encNat_eq_size]
      have hsz : (2 * I.length + 1).size + 1 ≤ 4 * (B ((n, I), (gs, P)) + 1) :=
        (Nat.add_le_add_right (Nat.size_le_self _) 1).trans (by omega)
      have hsq : ((2 * I.length + 1).size + 1) ^ 2 ≤ 16 * (B ((n, I), (gs, P)) + 1) ^ 2 :=
        (Nat.pow_le_pow_left hsz 2).trans_eq (by ring)
      have h2 : (B ((n, I), (gs, P)) + 1) ^ 2 ≤
          (N ((n, I), (gs, P)) + 1) * (B ((n, I), (gs, P)) + 1) ^ (4 * ds + 4) :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      nlinarith⟩
  obtain ⟨cS, hcS⟩ := (hR_le.add hBnd_le).add hcnt_sq
  refine ⟨6 * cS + 6, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => ?_⟩
  let p : PolyThrBatchIn := ((n, I), (gs, P))
  dsimp only
  have hI : I.length ≤ B p := (polyThrBatchBaseW_bounds n I gs P).2.1
  have h1 := hcS p; dsimp only [p] at h1
  have hmul : (2 * I.length + 1 + 1) *
      (R p + Bnd p + ((encNat (2 * I.length + 1)).length + 1) ^ 2) ≤
      (3 * (B p + 1)) * (cS * ((N p + 1) * (B p + 1) ^ (4 * ds + 4) + 1)) :=
    Nat.mul_le_mul (by omega) h1
  have hpow : (B p + 1) * (B p + 1) ^ (4 * ds + 4) ≤ (B p + 1) ^ D := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hB1 : B p + 1 ≤ (N p + 1) * (B p + 1) ^ D :=
    (Nat.le_self_pow (by omega : D ≠ 0) (B p + 1)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hlin : (N p + 1) * (B p + 1) ^ D ≤
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D := Nat.le_add_left _ _
  have hprod : (3 * (B p + 1)) * (cS * ((N p + 1) * (B p + 1) ^ (4 * ds + 4) + 1)) ≤
      3 * cS * ((N p + 1) * (B p + 1) ^ D + (B p + 1)) := by
    have : (B p + 1) * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) ≤ (N p + 1) * (B p + 1) ^ D := by
      calc _ = (N p + 1) * ((B p + 1) * (B p + 1) ^ (4 * ds + 4)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hpow
    nlinarith
  have hle : (N p + 1) * (B p + 1) ^ D + (B p + 1) ≤
      2 * (linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D + 1) := by omega
  have hstep1 := hmul.trans hprod
  nlinarith

/-- Compute `polyThrAmpEthrs p.1.1 p.1.2.length p.2.1 p.2.2` in streaming `linearPolyBox` time via
`ComputableInOWithOutput.iterate`. -/
theorem computableInO_polyThrAmpEthrs_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrAmpEthrs p.1.1 p.1.2.length p.2.1 p.2.2)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  have hid := ComputableInOWithOutput.id' (encMid := encPolyThrBatchIn)
  have h12 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.1.2)
      encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) 1) :=
    hid.fst'.snd'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hI_sz : (fun p : PolyThrBatchIn => (encList encNat p.1.2).length) ≼ B :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by dsimp only [B, polyThrBatchBaseW]; omega⟩
  obtain ⟨dcnt, hcnt0⟩ := computableInO_comp_polyTime_box h12
    (unary_to_binary.comp (by
      have hl : ComputableInPolyTime (fun I : List ℕ => I.length) (encList encNat) encUnary :=
        length_list encNat
      have _ := hl; polytime : ComputableInPolyTime (fun I : List ℕ => 2 * I.length + 1)
        (encList encNat) encUnary))
    hI_sz
  have hcnt := hcnt0.of_enc_eq (g := fun p : PolyThrBatchIn => 2 * p.1.2.length + 1) fun _ => rfl
  obtain ⟨dinit, hinit⟩ := computableInO_polyThrAmpInit_box
  obtain ⟨ds, hstep⟩ := computableInO_ethrPowStep
  let R (p : PolyThrBatchIn) :=
    25000 * (N p + 1) * (B p + 1) ^ 4 + (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds
  let Bnd (p : PolyThrBatchIn) := 25000 * (N p + 1) * (B p + 1) ^ 4
  have hiter := ComputableInOWithOutput.iterate hcnt hinit hstep (R := R) (Q := R) (B := Bnd)
    (fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ j hj => by
      obtain ⟨hN, hW, hE⟩ := ethrPowStep_iter_box_bounds n I gs P hj
      exact linearPolyBox_mono hE hN hW le_rfl)
    (fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ j hj => by
      obtain ⟨hN, hW, hE⟩ := ethrPowStep_iter_box_bounds n I gs P hj
      exact linearPolyBox_mono hE hN hW le_rfl)
    (fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ j hj => (ethrPowStep_iter_box_bounds n I gs P hj).2.2)
  have hacc := (hiter.of_enc_eq (encOut := encEthrPowStateFields)
    (g := fun p =>
      let st := ethrPowStep^[2 * p.1.2.length + 1]
        (ethrPowInit p.1.1 (polyThrAmpBase p.1.1 p.2.1 p.2.2.degree)
          (parityAmpModTwoPow (p.1.2.length + 1)) (polyThrToEthrList p.1.1 p.2.1 p.2.2))
      (st.n, st.base, st.stepIdx, st.coeffs, st.baseEthrs, st.curPow, st.acc))
    fun p => (encEthrPowState_apply _).symm).snd'.snd'.snd'.snd'.snd'.snd'
  let D := max (max dcnt dinit) (4 * ds + 6)
  have hloop : (fun p : PolyThrBatchIn => (2 * p.1.2.length + 1 + 1) *
      (R p + Bnd p + ((encNat (2 * p.1.2.length + 1)).length + 1) ^ 2)) ≼
      fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    (BigOLe.of_le fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => le_rfl).trans (polyThrAmp_iter_loop_le ds D (by omega))
  have hT : (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dcnt +
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinit +
      (2 * p.1.2.length + 1 + 1) *
        (R p + Bnd p + ((encNat (2 * p.1.2.length + 1)).length + 1) ^ 2)) ≼
      fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    ((BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega))).add hloop
  have hS : (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dcnt +
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinit + R p + Bnd p +
      (encNat (2 * p.1.2.length + 1)).length) ≼
      fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D := by
    refine (BigOLe.of_le fun p => ?_).trans hT
    have h1 : R p + Bnd p + (encNat (2 * p.1.2.length + 1)).length ≤
        (2 * p.1.2.length + 1 + 1) *
          (R p + Bnd p + ((encNat (2 * p.1.2.length + 1)).length + 1) ^ 2) := by
      have hsq : (encNat (2 * p.1.2.length + 1)).length ≤
          ((encNat (2 * p.1.2.length + 1)).length + 1) ^ 2 := by nlinarith
      exact (by omega : R p + Bnd p + (encNat (2 * p.1.2.length + 1)).length ≤
        R p + Bnd p + ((encNat (2 * p.1.2.length + 1)).length + 1) ^ 2).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    omega
  exact ⟨D, (hacc.weaken hT hS).of_enc_eq fun _ => rfl⟩

/-! ### 5. Batch instance compilation and Lemma 5.3 complexity -/

/-- List-length bounds for `polyThrAmpEthrs`, `allMasks`, and their Cartesian product against
`polyThrBatchN`. -/
theorem polyThrBatch_list_lengths_le (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    2 ^ I.length ≤ polyThrBatchN ((n, I), (gs, P)) ∧
    (polyThrAmpEthrs n I.length gs P).length ≤ polyThrBatchN ((n, I), (gs, P)) ∧
    (polyThrAmpEthrs n I.length gs P).length * 2 ^ I.length ≤
      polyThrBatchN ((n, I), (gs, P)) := by
  have h2I : 2 ^ I.length ≤ polyThrBatchN ((n, I), (gs, P)) := by
    have h1 : 2 ^ I.length ≤ 2 ^ (2 * I.length + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    unfold polyThrBatchN
    exact h1.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))))
  have hamp : (polyThrAmpEthrs n I.length gs P).length ≤ polyThrBatchN ((n, I), (gs, P)) := by
    have h1 := length_polyThrAmpEthrs_le n I.length gs P
    have h2 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega : 2 * I.length + 1 ≤ 2 * I.length + 2)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : I.length + 1 ≤ 2 * I.length + 2)))
      (Nat.pow_le_pow_right (Nat.succ_pos (polyThrEsMaxLen n gs P))
        (by omega : 2 * I.length + 1 ≤ 2 * I.length + 2))
    exact h1.trans h2
  have hprod : (polyThrAmpEthrs n I.length gs P).length * 2 ^ I.length ≤
      polyThrBatchN ((n, I), (gs, P)) := by
    have h1 := gates_length_polyThrBatchInst_le n I gs P
    simp only [polyThrBatchInst, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, length_allMasks] at h1
    have h2 : (2 * I.length + 1) * 2 ^ (2 * I.length + 1) *
        (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 1) ≤ polyThrBatchN ((n, I), (gs, P)) := by
      unfold polyThrBatchN
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    exact h1.trans h2
  exact ⟨h2I, hamp, hprod⟩

/-- Compile the gate list `(polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2).gates` in streaming
`linearPolyBox` time with width `(polyThrBatchBaseW p + 1) ^ 4`. -/
theorem computableInO_polyThrBatchGates_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => (polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2).gates)
      encPolyThrBatchIn (encList (encList encIntLTFCode))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 4) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 4) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W4 (p : PolyThrBatchIn) := (B p + 1) ^ 4
  have hBW4 (p : PolyThrBatchIn) : B p ≤ W4 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hid := ComputableInOWithOutput.id' (encMid := encPolyThrBatchIn)
  have h1 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.1)
      encPolyThrBatchIn (encProd encUnary (encList encNat))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) 1) :=
    hid.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h1_sz : (fun p : PolyThrBatchIn =>
      (encProd encUnary (encList encNat) p.1).length) ≼ W4 :=
    ⟨4, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [length_encProd]; dsimp only; rw [encUnary_apply, List.length_replicate]
      have hB := hBW4 ((n, I), (gs, P)); dsimp only [B, polyThrBatchBaseW] at hB; omega⟩
  obtain ⟨_, hIlen0⟩ := computableInO_comp_polyTime_box h1
    (unary_to_binary.comp ((length_list encNat).comp (snd _ _))) h1_sz
  have hIlen := hIlen0.of_enc_eq (g := fun p : PolyThrBatchIn => p.1.2.length) fun _ => rfl
  obtain ⟨_, hys⟩ := computableInO_allMasks_box hIlen
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ =>
      (polyThrBatch_list_lengths_le n I gs P).1.trans (by dsimp only [N]; omega)⟩
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ =>
      (polyThrBatchBaseW_bounds n I gs P).2.1.trans ((hBW4 ((n, I), (gs, P))).trans (by omega))⟩
  obtain ⟨damp, hamp0⟩ := computableInO_polyThrAmpEthrs_box
  have hamp : ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrAmpEthrs p.1.1 p.1.2.length p.2.1 p.2.2)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) damp)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) damp) :=
    hamp0.weaken
      (BigOLe.of_le fun p => linearPolyBox_mono le_rfl le_rfl (hBW4 p) le_rfl)
      (BigOLe.of_le fun p => linearPolyBox_mono le_rfl le_rfl (hBW4 p) le_rfl)
  have hamp_len : (fun p : PolyThrBatchIn =>
      (polyThrAmpEthrs p.1.1 p.1.2.length p.2.1 p.2.2).length) ≼ N :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ =>
      (polyThrBatch_list_lengths_le n I gs P).2.1.trans (by dsimp only [N]; omega)⟩
  have hamp_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ E ∈ polyThrAmpEthrs p.1.1 p.1.2.length p.2.1 p.2.2,
        (encIntLTFCode E).length ≤ c * (W4 p + 1) :=
    ⟨400, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ E hE =>
      (length_encIntLTFCode_amp_le n I gs P
        (weights_length_mem_polyThrAmpEthrs n I.length gs P hE)
        (ltfWeightBits_mem_polyThrAmpEthrs_le n I.length gs P hE)).trans
        (by dsimp only [W4, B]; omega)⟩
  obtain ⟨_, htagAmp⟩ := computableInO_streamMapWith_box h1 hamp id' h1_sz hamp_len hamp_mem
  have htagAmp_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ q ∈ (polyThrAmpEthrs p.1.1 p.1.2.length p.2.1 p.2.2).map (p.1, ·),
        (encProd (encProd encUnary (encList encNat)) encIntLTFCode q).length ≤ c * (W4 p + 1) := by
    obtain ⟨c1, hc1⟩ := h1_sz
    obtain ⟨c2, hc2⟩ := hamp_mem
    refine ⟨2 * c1 + c2 + 1, fun p q hq => ?_⟩
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hq
    rw [length_encProd]; have := hc1 p; have := hc2 p E hE; nlinarith
  have hys_len : (fun p : PolyThrBatchIn => (allMasks p.1.2.length).length) ≼ N :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [length_allMasks]
      exact (polyThrBatch_list_lengths_le n I gs P).1.trans (by dsimp only [N]; omega)⟩
  have hys_mem : ∃ c, ∀ p : PolyThrBatchIn, ∀ y ∈ allMasks p.1.2.length,
      (encBits y).length ≤ c * (W4 p + 1) :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ y hy => by
      rw [allMasks_eq, List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
      rw [encBits_apply, BitString.length_lowBits]
      exact (polyThrBatchBaseW_bounds n I gs P).2.1.trans
        ((hBW4 ((n, I), (gs, P))).trans (by omega))⟩
  have hprod_len : (fun p : PolyThrBatchIn =>
      ((polyThrAmpEthrs p.1.1 p.1.2.length p.2.1 p.2.2).map (p.1, ·)).length *
        (allMasks p.1.2.length).length) ≼ N :=
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [List.length_map, length_allMasks]
      exact (polyThrBatch_list_lengths_le n I gs P).2.2.trans (by dsimp only [N]; omega)⟩
  have hNsz : (fun p : PolyThrBatchIn => (N p).size) ≼ W4 :=
    ⟨64, fun p => (size_polyThrBatchN_le p).trans (Nat.mul_le_mul_left 64
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 3 ≤ 4)).trans (Nat.le_succ _)))⟩
  have hgate_pt : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × IntLTFCode) × List Bool =>
        ethrToTwoLTFs (reindexHardwireLTFCode q.1.1.1 q.1.1.2 q.1.2 q.2))
      (encProd (encProd (encProd encUnary (encList encNat)) encIntLTFCode) encBits)
      (encList encIntLTFCode) :=
    computableInPolyTime_ethrToTwoLTFs.comp (computableInPolyTime_reindexHardwireLTFCode.comp
      (((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _))))
  obtain ⟨d, hgates⟩ := computableInO_cartProd_box ((0, []), ⟨[], 0⟩) [] htagAmp hys hgate_pt
    hNsz (by simpa only [List.length_map] using hamp_len) hys_len hprod_len htagAmp_mem hys_mem
  refine ⟨d, hgates.of_enc_eq fun p => congrArg (encList (encList encIntLTFCode)) ?_⟩
  rw [polyThrBatchInst, List.flatMap_map]

/-- Compile `polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2` in streaming `linearPolyBox` time. -/
theorem computableInO_polyThrBatchInst_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2)
      encPolyThrBatchIn encSymAndThrInstance
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W4 (p : PolyThrBatchIn) := (B p + 1) ^ 4
  have hBW4 (p : PolyThrBatchIn) : B p ≤ W4 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hid := ComputableInOWithOutput.id' (encMid := encPolyThrBatchIn)
  have h1 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.1)
      encPolyThrBatchIn (encProd encUnary (encList encNat))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) 1) :=
    hid.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h1_sz : (fun p : PolyThrBatchIn =>
      (encProd encUnary (encList encNat) p.1).length) ≼ W4 :=
    ⟨4, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [length_encProd]; dsimp only; rw [encUnary_apply, List.length_replicate]
      have hB := hBW4 ((n, I), (gs, P)); dsimp only [B, polyThrBatchBaseW] at hB; omega⟩
  obtain ⟨_, hcompLen0⟩ := computableInO_comp_polyTime_box h1
    (unary_to_binary.comp ((length_list encNat).comp computableInPolyTime_compIndices)) h1_sz
  have hcompLen := hcompLen0.of_enc_eq
    (g := fun p : PolyThrBatchIn => (polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2).n) fun _ => rfl
  obtain ⟨_, hgates⟩ := computableInO_polyThrBatchGates_box
  obtain ⟨d0, hinst⟩ : ∃ d0, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2)
      encPolyThrBatchIn encSymAndThrInstance
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) d0)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) d0) :=
    ⟨_, (computableInO_prod_box hcompLen hgates).of_enc_eq
      (encOut := encSymAndThrInstance)
      (g := fun p : PolyThrBatchIn => polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2)
      fun p => encSymAndThrInstance_apply (polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2)⟩
  have hcol := BigOLe.linearPolyBox_of_pow_width
    (E₁ := fun p : PolyThrBatchIn => (encPolyThrBatchIn p).length)
    (E₂ := fun p : PolyThrBatchIn => (encPolyThrBatchIn p).length)
    (N₁ := N) (N₂ := N) (W₁ := W4) (W₂ := B) (k := 4) (d := d0) (D := 4 * d0 + 1)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl W4) (by omega)
  exact ⟨4 * d0 + 1, hinst.weaken hcol hcol⟩

/-- Big-O collapse of the post-evaluation `linearPolyBox` envelope into
`polyThrColumnCountsTime`. -/
theorem polyThrColumnCountsTime_box_weaken (dinst ceval dmap : ℕ) :
    let c := max (max dinst ceval) (3 * dmap + 1)
    (fun ((n, I), (gs, P)) =>
      let p : PolyThrBatchIn := ((n, I), (gs, P))
      linearPolyBox
        (linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p) (polyThrBatchBaseW p) dinst +
          symAndThrEvalTime ceval (polyThrBatchInst n I gs P))
        (polyThrBatchN p + 2 ^ (compIndices n I).length) ((polyThrBatchBaseW p + 1) ^ 3) dmap) ≼
      polyThrColumnCountsTime c := by
  intro c
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  let NTot : PolyThrBatchIn → ℕ := fun ((n, I), (gs, P)) =>
    N ((n, I), (gs, P)) + 2 ^ (compIndices n I).length
  have hE2 : (fun ((n, I), (gs, P)) =>
      let p : PolyThrBatchIn := ((n, I), (gs, P))
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinst +
        symAndThrEvalTime ceval (polyThrBatchInst n I gs P)) ≼ polyThrColumnCountsTime c := by
    refine ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => ?_⟩
    let p : PolyThrBatchIn := ((n, I), (gs, P))
    have h1 : linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinst ≤
        linearPolyBox (encPolyThrBatchIn p).length (NTot p) (B p) c :=
      linearPolyBox_mono le_rfl (Nat.le_add_right _ _) le_rfl (by omega)
    have h2 : symAndThrEvalTime ceval (polyThrBatchInst n I gs P) ≤
        symAndThrEvalTime c (polyThrBatchInst n I gs P) := by
      unfold symAndThrEvalTime
      split_ifs
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    dsimp only [polyThrColumnCountsTime, NTot, B, N, p] at h1 h2 ⊢; omega
  have htail : (fun p => (NTot p + 1) * (W3 p + 1) ^ dmap) ≼ polyThrColumnCountsTime c := by
    refine ⟨2 ^ dmap, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => ?_⟩
    let p : PolyThrBatchIn := ((n, I), (gs, P))
    have hw : W3 p + 1 ≤ 2 * (B p + 1) ^ 3 := by
      have := Nat.one_le_pow 3 (B p + 1) (Nat.succ_pos _); dsimp only [W3]; omega
    have hwp : (W3 p + 1) ^ dmap ≤ 2 ^ dmap * (B p + 1) ^ c :=
      ((Nat.pow_le_pow_left hw dmap).trans_eq (by rw [Nat.mul_pow, ← pow_mul])).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have h1 : (NTot p + 1) * (W3 p + 1) ^ dmap ≤ 2 ^ dmap * ((NTot p + 1) * (B p + 1) ^ c) := by
      calc _ ≤ (NTot p + 1) * (2 ^ dmap * (B p + 1) ^ c) := Nat.mul_le_mul_left _ hwp
        _ = _ := by ring
    have h2 : (NTot p + 1) * (B p + 1) ^ c ≤ polyThrColumnCountsTime c p :=
      (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    exact h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.le_succ _)))
  exact (BigOLe.of_le fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => le_rfl).trans (hE2.add htail)

/-- **Lemma 5.3 / Appendix A.4** ([ChenTalWang2026]): unconditional native `MultiTapeTM`
`ComputableInOWithOutput` certificate for `polyThrColumnCounts`. -/
theorem computableInO_polyThrColumnCounts :
    ∃ c, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrColumnCounts p.1.1 p.1.2 p.2.1 p.2.2)
      encPolyThrBatchIn (encList encNat)
      (polyThrColumnCountsTime c) (polyThrColumnCountsTime c) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  let NTot (p : PolyThrBatchIn) := N p + 2 ^ (compIndices p.1.1 p.1.2).length
  obtain ⟨dinst, hinst⟩ := computableInO_polyThrBatchInst_box
  obtain ⟨ceval, heval⟩ := SymAnd.computableInO_symAndThrCountList
  let E2 (p : PolyThrBatchIn) :=
    linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinst +
      symAndThrEvalTime ceval (polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2)
  have hcnt_raw := heval.comp hinst
  have hcnt_box : ComputableInOWithOutput
      (fun p : PolyThrBatchIn => (polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2).countList)
      encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1) :=
    hcnt_raw.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hid := ComputableInOWithOutput.id' (encMid := encPolyThrBatchIn)
  have h12 : ComputableInOWithOutput (fun p : PolyThrBatchIn => p.1.2)
      encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1) :=
    hid.fst'.snd'.weaken
      (BigOLe.of_le fun p => (Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      (BigOLe.of_le fun p => (Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  obtain ⟨_, hk1⟩ := computableInO_comp_polyTime_box h12
    (by
      have hl : ComputableInPolyTime (fun I : List ℕ => I.length) (encList encNat) encUnary :=
        length_list encNat
      have _ := hl; polytime : ComputableInPolyTime (fun I : List ℕ => I.length + 1)
        (encList encNat) encUnary)
    ⟨1, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only
      have h1 : (encList encNat I).length ≤ B ((n, I), (gs, P)) := by
        dsimp only [B, polyThrBatchBaseW]; omega
      have h2 : B ((n, I), (gs, P)) ≤ W3 ((n, I), (gs, P)) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
      omega⟩
  have hk1_sz : (fun p : PolyThrBatchIn => (encUnary (p.1.2.length + 1)).length) ≼ W3 :=
    ⟨2, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ => by
      dsimp only; rw [encUnary_apply, List.length_replicate]
      have hI := (polyThrBatchBaseW_bounds n I gs P).2.1
      have hB : B ((n, I), (gs, P)) ≤ W3 ((n, I), (gs, P)) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
      dsimp only [B] at hB; omega⟩
  have hcnt_len : (fun p : PolyThrBatchIn =>
      (polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2).countList.length) ≼ NTot :=
    ⟨1, fun p => by
      dsimp only; rw [SymAndThrInstance.length_countList]
      dsimp only [polyThrBatchInst, NTot]; omega⟩
  have hcnt_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ v ∈ (polyThrBatchInst p.1.1 p.1.2 p.2.1 p.2.2).countList,
        (encNat v).length ≤ c * (W3 p + 1) :=
    ⟨64, fun ⟨⟨n, I⟩, ⟨gs, P⟩⟩ v hv => by
      rw [length_encNat_eq_size]
      have h1 := SymAndThrInstance.countList_le_gates_length _ hv
      have h2 := gates_length_polyThrBatchInst_le n I gs P
      have h3 : (polyThrBatchInst n I gs P).gates.length ≤ N ((n, I), (gs, P)) := by
        refine h2.trans ?_
        unfold N polyThrBatchN
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      exact ((Nat.size_le_size (h1.trans h3)).trans (size_polyThrBatchN_le ((n, I), (gs, P)))).trans
        (Nat.mul_le_mul_left 64 (Nat.le_succ _))⟩
  obtain ⟨dmap, hmap⟩ := computableInO_streamMapWith_box hk1 hcnt_box
    (binary_mod_two_pow (snd encUnary encNat) (fst encUnary encNat)) hk1_sz hcnt_len hcnt_mem
  let c := max (max dinst ceval) (3 * dmap + 1)
  have hbound : (fun p : PolyThrBatchIn => linearPolyBox (E2 p) (NTot p) (W3 p) dmap) ≼
      polyThrColumnCountsTime c :=
    (BigOLe.of_le fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => le_rfl).trans
      (polyThrColumnCountsTime_box_weaken dinst ceval dmap)
  exact ⟨c, (hmap.weaken hbound hbound).of_enc_eq fun _ => rfl⟩

/-- Simplification of `polyThrColumnCountsTime c ((n, I), (gs, P))` in Williams's rectangular
matrix-multiplication regime: when `I.length ≤ n` and
`(4 * M * (max 1 (M * 2)) ^ 2) ^ 9 ≤ 2 ^ ((n' + 1) / 2)` for
`M = (polyThrBatchInst n I gs P).gates.length` and `n' = (compIndices n I).length`, the total
runtime is bounded by `O(E + (polyThrBatchN + 2 ^ n' + 1) * (polyThrBatchBaseW + 1) ^ (3c + 3))`.
-/
theorem polyThrColumnCountsTime_le_of_regime (c : ℕ) {n : ℕ} {I : List ℕ} {gs : List IntLTFCode}
    {P : F2Poly} (hI : I.length ≤ n)
    (hreg : let inst := polyThrBatchInst n I gs P
      (4 * inst.gates.length * (max 1 (inst.gates.length * 2)) ^ 2) ^ 9 ≤
        2 ^ (((compIndices n I).length + 1) / 2)) :
    let p : PolyThrBatchIn := ((n, I), (gs, P))
    polyThrColumnCountsTime c p ≤
      (46 * 11 ^ c * 80 ^ (c + 1) + 1) *
        ((encPolyThrBatchIn p).length +
          (polyThrBatchN p + 2 ^ (compIndices n I).length + 1) *
            (polyThrBatchBaseW p + 1) ^ (3 * c + 3)) := by
  intro p
  set inst := polyThrBatchInst n I gs P
  set B := polyThrBatchBaseW p
  have hK : inst.maxFanIn ≤ 2 := maxFanIn_polyThrBatchInst_le n I gs P
  have hreg' : (4 * inst.gates.length *
      (max 1 (inst.gates.length * inst.maxFanIn)) ^ inst.maxFanIn) ^ 9 ≤
      2 ^ ((inst.n + 1) / 2) := by
    have hm : max 1 (inst.gates.length * inst.maxFanIn) ≤ max 1 (inst.gates.length * 2) :=
      max_le_max_left 1 (Nat.mul_le_mul_left _ hK)
    have hp : (max 1 (inst.gates.length * inst.maxFanIn)) ^ inst.maxFanIn ≤
        (max 1 (inst.gates.length * 2)) ^ 2 :=
      (Nat.pow_le_pow_left hm _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) hK)
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hp) 9).trans hreg
  have hw : ∀ g ∈ inst.gates, ∀ L ∈ g, L.weights.length ≤ inst.n := fun g hg L hL =>
    (weights_length_polyThrBatchInst n I gs P hg hL).le
  have heval := symAndThrEvalTime_le_of_regime c hreg' hw
  have hP_le : inst.n + inst.maxFanIn + inst.maxWeightBits + 1 ≤ 80 * (B + 1) ^ 3 := by
    obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds n I gs P
    change n ≤ B at hnB; change I.length ≤ B at hIB
    change polyThrAmpBaseBits n gs P.degree ≤ 25 * B ^ 2 at hampB
    have hn_inst : inst.n ≤ B :=
      ((List.length_filter_le _ _).trans (by simp)).trans hnB
    have hW_inst := maxWeightBits_polyThrBatchInst_le hI gs P
    have hnsz : (n + 1).size ≤ B + 1 := (Nat.size_le_self _).trans (by omega)
    have hmul : (2 * I.length + 1) * polyThrAmpBaseBits n gs P.degree ≤
        (2 * B + 1) * (25 * B ^ 2) := Nat.mul_le_mul (by omega) hampB
    nlinarith
  have hP_pow : (inst.n + inst.maxFanIn + inst.maxWeightBits + 1) ^ (c + 1) ≤
      80 ^ (c + 1) * (B + 1) ^ (3 * c + 3) :=
    (Nat.pow_le_pow_left hP_le (c + 1)).trans_eq (by
      rw [Nat.mul_pow, ← pow_mul, show 3 * (c + 1) = 3 * c + 3 by ring])
  have heval2 : symAndThrEvalTime c inst ≤
      46 * 11 ^ c * 80 ^ (c + 1) *
        ((polyThrBatchN p + 2 ^ (compIndices n I).length + 1) * (B + 1) ^ (3 * c + 3)) := by
    have h2m : 2 ^ inst.n + 1 ≤ polyThrBatchN p + 2 ^ (compIndices n I).length + 1 := by
      dsimp only [inst, polyThrBatchInst]; omega
    calc symAndThrEvalTime c inst
        ≤ 46 * 11 ^ c * ((2 ^ inst.n + 1) *
            (inst.n + inst.maxFanIn + inst.maxWeightBits + 1) ^ (c + 1)) := heval
      _ ≤ 46 * 11 ^ c * ((polyThrBatchN p + 2 ^ (compIndices n I).length + 1) *
            (80 ^ (c + 1) * (B + 1) ^ (3 * c + 3))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2m hP_pow)
      _ = _ := by ring
  have hbox : linearPolyBox (encPolyThrBatchIn p).length
      (polyThrBatchN p + 2 ^ (compIndices n I).length) B c ≤
      (encPolyThrBatchIn p).length +
        (polyThrBatchN p + 2 ^ (compIndices n I).length + 1) * (B + 1) ^ (3 * c + 3) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))) _
  unfold polyThrColumnCountsTime
  have hC1 : 1 ≤ 46 * 11 ^ c * 80 ^ (c + 1) + 1 := Nat.succ_pos _
  nlinarith

end Cslib.Circuits.Boolean.ChenTalWang
