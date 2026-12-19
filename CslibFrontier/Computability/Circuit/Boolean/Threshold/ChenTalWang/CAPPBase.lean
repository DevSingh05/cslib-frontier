/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.AlgorithmicListApprox
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.FindPartition
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolyThrBatchEval
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Circuit Encodings and Streaming Primitives for Depth-2 Threshold CAPP

Provides the shared circuit representations, canonical semantic bridges to
`WeightedThreshold.depthTwo` and Muroga's theorem, column-partition identities, bijective base-`B`
tuple decoding, single-`(seed, adv)` streaming polynomial builders, modular dynamic-programming
polynomial convolution (`dpModStep`), and good-column count summation used by both
`CAPPSym.lean` (Theorem 5.4 of [ChenTalWang2026]) and `CAPP.lean` (Theorems 6.1 and 1.2).

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.XorSymThrCircuit`, `.encXorSymThrCircuit`:
  `⊕₂ ∘ SYM ∘ THR` circuit code, evaluation, and acceptance probability.
* `Cslib.Circuits.Boolean.ChenTalWang.DepthTwoThrCircuit`, `.encDepthTwoThrCircuit`,
  `.toWeightedThreshold`: `THR ∘ THR` circuit code and canonical bridge to
  `WeightedThreshold.depthTwo`.
* `Cslib.Circuits.Boolean.ChenTalWang.XorDepthTwoThrCircuit`, `.encXorDepthTwoThrCircuit`:
  `⊕₂ ∘ THR ∘ THR` circuit code, evaluation, acceptance probability, and exact `ETHR`
  decomposition (`xorDepthTwoThrEthrs`).
* `Cslib.Circuits.Boolean.ChenTalWang.baseDigits`: bijective polynomial-time index decoder for
  fixed-length base-`B` advice tuples.
* `Cslib.Circuits.Boolean.ChenTalWang.dpModStep`, `.remapTaggedPoly`: tagged `𝔽₂`-polynomial
  remapping and modular residue convolution.
* `Cslib.Circuits.Boolean.ChenTalWang.ctwPartK`, `.ctwFreeT`, `.ctwBaseDig`: computable CAPP
  parameter schedule.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.DepthTwoThrCircuit.eval_toWeightedThreshold`,
  `Cslib.Circuits.Boolean.ChenTalWang.exists_depthTwoThrCircuit_of_weightedThreshold`:
  semantic equivalence between `DepthTwoThrCircuit` and `WeightedThreshold.depthTwo`.
* `Cslib.Circuits.Boolean.ChenTalWang.satCount_eq_sum_columns`: exact column-partition identity.
* `Cslib.Circuits.Boolean.ChenTalWang.eval_layerPolyCoord_dpModStep`: exactness of modular
  polynomial convolution over `𝔽₂`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_listApproxPolyFor_box`,
  `Cslib.Circuits.Boolean.ChenTalWang.computableInO_dpModStep_box`,
  `Cslib.Circuits.Boolean.ChenTalWang.computableInO_sumMatchingCounts_box`:
  native `MultiTapeTM` `linearPolyBox` certificates.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-Quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  STOC 2026 / ECCC TR26-039, Sections 3–6][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib Cslib.BitString Cslib.BitString.PartialAssignment Cslib.BinaryField
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Circuit codes, encodings, and canonical `WeightedThreshold` bridge -/

/-- Evaluate a `SYM ∘ THR` layer `(gs, tab)` on `x : BitString n`: look up the number of
satisfied bottom threshold gates in the symmetric truth table `tab` (default `false`). -/
@[expose] def evalSymThr (n : ℕ) (gs : List IntLTFCode) (tab : List Bool)
    (x : BitString n) : Bool :=
  tab.getD (gs.countP fun L => evalIntLTFCode n L x) false

/-- Code of a `⊕₂ ∘ SYM ∘ THR` circuit on `n` Boolean inputs: XOR of two `SYM ∘ THR` subcircuits
`(leftGates, leftTable)` and `(rightGates, rightTable)`. -/
structure XorSymThrCircuit where
  /-- Number of Boolean inputs. -/
  n : ℕ
  /-- Bottom linear threshold gates feeding the left `SYM` gate. -/
  leftGates : List IntLTFCode
  /-- Truth table of the left `SYM` gate indexed by Hamming weight. -/
  leftTable : List Bool
  /-- Bottom linear threshold gates feeding the right `SYM` gate. -/
  rightGates : List IntLTFCode
  /-- Truth table of the right `SYM` gate indexed by Hamming weight. -/
  rightTable : List Bool
  deriving DecidableEq, Inhabited

/-- Weight-counting binary-tape encoding of `XorSymThrCircuit` with unary input length `n`. -/
enc_structure encXorSymThrCircuit : XorSymThrCircuit where
  n : encUnary, leftGates : (encList encIntLTFCode), leftTable : encBits,
  rightGates : (encList encIntLTFCode), rightTable : encBits

namespace XorSymThrCircuit

/-- Boolean evaluation of a `⊕₂ ∘ SYM ∘ THR` circuit. -/
@[expose] def eval (C : XorSymThrCircuit) (x : BitString C.n) : Bool :=
  evalSymThr C.n C.leftGates C.leftTable x ^^ evalSymThr C.n C.rightGates C.rightTable x

/-- Exact number of accepting inputs of `C`. -/
@[expose] def satCount (C : XorSymThrCircuit) : ℕ :=
  #(Finset.univ.filter fun x : BitString C.n => C.eval x = true)

/-- Exact acceptance probability of `C` over uniform `x ∈ {0, 1}^n`. -/
@[expose] noncomputable def accProb (C : XorSymThrCircuit) : ℝ :=
  (C.satCount : ℝ) / (2 : ℝ) ^ C.n

/-- Maximum weight bit-width across all bottom threshold gates of `C`. -/
@[expose] def maxWeightBits (C : XorSymThrCircuit) : ℕ :=
  max (listMax ltfWeightBits C.leftGates) (listMax ltfWeightBits C.rightGates)

end XorSymThrCircuit

/-- Code of a depth-2 integer-weight linear threshold circuit (`THR ∘ THR`) on `n` inputs. -/
structure DepthTwoThrCircuit where
  /-- Number of Boolean inputs. -/
  n : ℕ
  /-- Bottom layer of linear threshold gates on the `n` inputs. -/
  bottom : List IntLTFCode
  /-- Top linear threshold gate on the `bottom.length` bottom-gate outputs. -/
  top : IntLTFCode
  deriving DecidableEq

/-- Weight-counting binary-tape encoding of `DepthTwoThrCircuit` with unary input length `n`. -/
enc_structure encDepthTwoThrCircuit : DepthTwoThrCircuit where
  n : encUnary, bottom : (encList encIntLTFCode), top : encIntLTFCode

/-- Convert an `IntLTFCode` into a canonical `WeightedThreshold.Op` of arity `n`. -/
@[expose] noncomputable def opOfIntLTFCode (n : ℕ) (L : IntLTFCode) : WeightedThreshold.Op where
  arity := n
  weight i := (L.weights.getD i.val 0 : ℝ)
  threshold := (L.threshold : ℝ)

@[simp, scoped grind =]
theorem arity_opOfIntLTFCode (n : ℕ) (L : IntLTFCode) : (opOfIntLTFCode n L).arity = n := rfl

/-- Evaluating `opOfIntLTFCode n L` under `WeightedThreshold.interpretation` agrees with
`evalIntLTFCode n L`. -/
@[simp] theorem interpretation_opOfIntLTFCode (n : ℕ) (L : IntLTFCode) (x : BitString n) :
    WeightedThreshold.interpretation (opOfIntLTFCode n L) x = evalIntLTFCode n L x := by
  change WeightedThreshold.ltfEval (fun i : Fin n => (L.weights.getD i.val 0 : ℝ))
    (L.threshold : ℝ) x = evalIntLTFCode n L x
  rw [WeightedThreshold.ltfEval_intCast, WeightedThreshold.intLtfEval, evalIntLTFCode]
  congr 1
  refine congrArg (L.threshold ≤ ·) (Finset.sum_congr rfl fun i _ => ?_)
  cases x i <;> simp

namespace DepthTwoThrCircuit

/-- Boolean evaluation of a `DepthTwoThrCircuit`. -/
@[expose] def eval (C : DepthTwoThrCircuit) (x : BitString C.n) : Bool :=
  evalIntLTFCode C.bottom.length C.top fun j : Fin C.bottom.length =>
    evalIntLTFCode C.n C.bottom[j.val] x

/-- Canonical embedding of `DepthTwoThrCircuit` into `WeightedThreshold.depthTwo`. -/
@[expose] noncomputable def toWeightedThreshold (C : DepthTwoThrCircuit) :
    Circuit WeightedThreshold.signature C.n 1 :=
  WeightedThreshold.depthTwo (opOfIntLTFCode C.bottom.length C.top)
    (fun j => opOfIntLTFCode C.n C.bottom[j.val]) (fun _ => id)

/-- `DepthTwoThrCircuit.eval` agrees with `WeightedThreshold.depthTwo` evaluation. -/
@[simp] theorem eval_toWeightedThreshold (C : DepthTwoThrCircuit) (x : BitString C.n) :
    C.toWeightedThreshold.eval WeightedThreshold.interpretation x 0 = C.eval x := by
  simp only [toWeightedThreshold, WeightedThreshold.depthTwo, Circuit.eval_comp,
    Circuit.eval_oneGate, Circuit.eval_pi, id_eq, eval]
  change WeightedThreshold.interpretation (opOfIntLTFCode C.bottom.length C.top)
    (fun j : Fin C.bottom.length =>
      WeightedThreshold.interpretation (opOfIntLTFCode C.n C.bottom[j.val]) x) = _
  simp only [interpretation_opOfIntLTFCode]

end DepthTwoThrCircuit

/-- **Muroga normal form for `WeightedThreshold.depthTwo`**: every real-weight
`WeightedThreshold.depthTwo top bottom args` circuit on `n` inputs is equivalent to an
integer-weight `DepthTwoThrCircuit` with `bottom.length = top.arity` and all weights/thresholds
bounded in absolute value by `(max n top.arity + 1)!`. -/
theorem exists_depthTwoThrCircuit_of_weightedThreshold {n : ℕ} (top : WeightedThreshold.Op)
    (bottom : Fin top.arity → WeightedThreshold.Op)
    (args : ∀ j, Fin (bottom j).arity → Fin n) :
    ∃ (bot : List IntLTFCode) (topL : IntLTFCode), bot.length = top.arity ∧
      (∀ x : BitString n,
        (⟨n, bot, topL⟩ : DepthTwoThrCircuit).eval x =
          (WeightedThreshold.depthTwo top bottom args).eval
            WeightedThreshold.interpretation x 0) ∧
      (∀ L ∈ topL :: bot, L.weights.length ≤ max n top.arity ∧
        ltfWeightBits L ≤ (max n top.arity + 1).factorial.size + 1) := by
  have hltf_bot : ∀ j : Fin top.arity,
      ∃ L : IntLTFCode, L.weights.length = n ∧
        ltfWeightBits L ≤ (n + 1).factorial.size + 1 ∧
        ∀ x : BitString n, evalIntLTFCode n L x =
          WeightedThreshold.interpretation (bottom j) (fun a => x (args j a)) := by
    intro j
    let a' : Fin n → ℝ := fun i =>
      ∑ k : Fin (bottom j).arity, if args j k = i then (bottom j).weight k else 0
    have ha'_eq : ∀ x : BitString n,
        WeightedThreshold.ltfEval a' (bottom j).threshold x =
          WeightedThreshold.interpretation (bottom j) (fun a => x (args j a)) := by
      intro x
      rw [WeightedThreshold.interpretation_eq_ltfEval, WeightedThreshold.ltfEval,
        WeightedThreshold.ltfEval]
      congr 1; refine congrArg ((bottom j).threshold ≤ ·) ?_
      have h1 : ∑ i : Fin n, a' i * ((x i).toNat : ℝ) =
          ∑ k : Fin (bottom j).arity, ∑ i : Fin n,
            (if args j k = i then (bottom j).weight k else 0) * ((x i).toNat : ℝ) := by
        simp_rw [a', Finset.sum_mul]; exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (args j k)]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨w, θ, hweq, _, _, hwb, htb, _⟩ :=
      WeightedThreshold.exists_intLtfEval_eq_ltfEval a' (bottom j).threshold
    refine ⟨⟨List.ofFn w, θ⟩, by simp, ?_, fun x => ?_⟩
    · refine max_le (Nat.add_le_add_right (Nat.size_le_size htb) 1) (listMax_le fun z hz => ?_)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact Nat.add_le_add_right (Nat.size_le_size (hwb i)) 1
    · rw [← ha'_eq x, ← hweq x, evalIntLTFCode, WeightedThreshold.intLtfEval]
      congr 1; refine congrArg (θ ≤ ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp : i.val < (List.ofFn w).length),
        Option.getD_some, List.getElem_ofFn]
      cases x i <;> simp
  choose botL hbot_len hbot_bits hbot_eval using hltf_bot
  obtain ⟨wT, θT, hwTeq, _, _, hwTb, hθTb, _⟩ :=
    WeightedThreshold.exists_intLtfEval_eq_ltfEval top.weight top.threshold
  let topL : IntLTFCode := ⟨List.ofFn wT, θT⟩
  have htop_bits : ltfWeightBits topL ≤ (top.arity + 1).factorial.size + 1 := by
    refine max_le (Nat.add_le_add_right (Nat.size_le_size hθTb) 1) (listMax_le fun z hz => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact Nat.add_le_add_right (Nat.size_le_size (hwTb i)) 1
  refine ⟨List.ofFn botL, topL, by simp, fun x => ?_, fun L hL => ?_⟩
  · rw [DepthTwoThrCircuit.eval, WeightedThreshold.eval_depthTwo,
      WeightedThreshold.interpretation_eq_ltfEval, ← hwTeq, evalIntLTFCode,
      WeightedThreshold.intLtfEval]
    congr 1; refine congrArg (θT ≤ ·) ?_
    rw [← Equiv.sum_comp (finCongr (List.length_ofFn (f := botL))).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, List.getElem_ofFn, hbot_eval, topL]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : i.val < (List.ofFn wT).length),
      Option.getD_some, List.getElem_ofFn]
    cases WeightedThreshold.interpretation (bottom i) fun a => x (args i a) <;> simp
  · rcases List.mem_cons.mp hL with rfl | hb
    · refine ⟨by simp [topL], htop_bits.trans (Nat.add_le_add_right (Nat.size_le_size
        (Nat.factorial_le (by omega))) 1)⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨(hbot_len j).le.trans (le_max_left _ _), (hbot_bits j).trans
        (Nat.add_le_add_right (Nat.size_le_size (Nat.factorial_le (by omega))) 1)⟩

/-- Code of a `⊕₂ ∘ THR ∘ THR` circuit on `n` Boolean inputs: XOR of two `THR ∘ THR` circuits. -/
structure XorDepthTwoThrCircuit where
  /-- Number of Boolean inputs. -/
  n : ℕ
  /-- Bottom linear threshold gates of the left `THR ∘ THR` subcircuit. -/
  leftBottom : List IntLTFCode
  /-- Top linear threshold gate of the left `THR ∘ THR` subcircuit. -/
  leftTop : IntLTFCode
  /-- Bottom linear threshold gates of the right `THR ∘ THR` subcircuit. -/
  rightBottom : List IntLTFCode
  /-- Top linear threshold gate of the right `THR ∘ THR` subcircuit. -/
  rightTop : IntLTFCode
  deriving DecidableEq

instance : Inhabited XorDepthTwoThrCircuit :=
  ⟨⟨0, [], ⟨[], 0⟩, [], ⟨[], 0⟩⟩⟩

/-- Weight-counting binary-tape encoding of `XorDepthTwoThrCircuit` with unary input length `n`. -/
enc_structure encXorDepthTwoThrCircuit : XorDepthTwoThrCircuit where
  n : encUnary, leftBottom : (encList encIntLTFCode), leftTop : encIntLTFCode,
  rightBottom : (encList encIntLTFCode), rightTop : encIntLTFCode

namespace XorDepthTwoThrCircuit

/-- Left `THR ∘ THR` subcircuit. -/
@[expose] def left (C : XorDepthTwoThrCircuit) : DepthTwoThrCircuit :=
  ⟨C.n, C.leftBottom, C.leftTop⟩

/-- Right `THR ∘ THR` subcircuit. -/
@[expose] def right (C : XorDepthTwoThrCircuit) : DepthTwoThrCircuit :=
  ⟨C.n, C.rightBottom, C.rightTop⟩

/-- Boolean evaluation of a `⊕₂ ∘ THR ∘ THR` circuit. -/
@[expose] def eval (C : XorDepthTwoThrCircuit) (x : BitString C.n) : Bool :=
  C.left.eval x ^^ C.right.eval x

/-- Exact number of accepting inputs of `C`. -/
@[expose] def satCount (C : XorDepthTwoThrCircuit) : ℕ :=
  #(Finset.univ.filter fun x : BitString C.n => C.eval x = true)

/-- Exact acceptance probability of `C` over uniform `x ∈ {0, 1}^n`. -/
@[expose] noncomputable def accProb (C : XorDepthTwoThrCircuit) : ℝ :=
  (C.satCount : ℝ) / (2 : ℝ) ^ C.n

/-- Maximum weight bit-width across all bottom and top threshold gates of `C`. -/
@[expose] def maxWeightBits (C : XorDepthTwoThrCircuit) : ℕ :=
  max (max (ltfWeightBits C.leftTop) (ltfWeightBits C.rightTop))
    (max (listMax ltfWeightBits C.leftBottom) (listMax ltfWeightBits C.rightBottom))

end XorDepthTwoThrCircuit

/-! ### 2. Exact `ETHR` decomposition of `⊕₂ ∘ THR ∘ THR` -/

/-- Pad an `m₁`-input `IntLTFCode` on the right with `m₂` zero weights on `m₁ + m₂` inputs. -/
@[expose] def padLTFRight (m₁ m₂ : ℕ) (L : IntLTFCode) : IntLTFCode :=
  ⟨(List.range m₁).map (fun i => L.weights.getD i 0) ++ List.replicate m₂ 0, L.threshold⟩

/-- Pad an `m₂`-input `IntLTFCode` on the left with `m₁` zero weights on `m₁ + m₂` inputs. -/
@[expose] def padLTFLeft (m₁ m₂ : ℕ) (L : IntLTFCode) : IntLTFCode :=
  ⟨List.replicate m₁ 0 ++ (List.range m₂).map (fun i => L.weights.getD i 0), L.threshold⟩

@[simp, scoped grind =]
theorem weights_length_padLTFRight (m₁ m₂ : ℕ) (L : IntLTFCode) :
    (padLTFRight m₁ m₂ L).weights.length = m₁ + m₂ := by
  simp [padLTFRight]

@[simp, scoped grind =]
theorem weights_length_padLTFLeft (m₁ m₂ : ℕ) (L : IntLTFCode) :
    (padLTFLeft m₁ m₂ L).weights.length = m₁ + m₂ := by
  simp [padLTFLeft]

theorem ltfWeightBits_padLTFRight_le (m₁ m₂ : ℕ) (L : IntLTFCode) :
    ltfWeightBits (padLTFRight m₁ m₂ L) ≤ ltfWeightBits L := by
  refine max_le (le_max_left _ _) (listMax_le fun w hw => ?_)
  simp only [padLTFRight, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate] at hw
  rcases hw with ⟨i, _, rfl⟩ | ⟨_, rfl⟩
  · by_cases hi : i < L.weights.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact (le_listMax (f := fun z : ℤ => z.natAbs.size + 1) (List.getElem_mem hi)).trans
        (le_max_right _ _)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
      have : 1 ≤ ltfWeightBits L := le_trans (by omega) (le_max_left _ _)
      simpa using this
  · have : 1 ≤ ltfWeightBits L := le_trans (by omega) (le_max_left _ _)
    simpa using this

theorem ltfWeightBits_padLTFLeft_le (m₁ m₂ : ℕ) (L : IntLTFCode) :
    ltfWeightBits (padLTFLeft m₁ m₂ L) ≤ ltfWeightBits L := by
  refine max_le (le_max_left _ _) (listMax_le fun w hw => ?_)
  simp only [padLTFLeft, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate] at hw
  rcases hw with ⟨_, rfl⟩ | ⟨i, _, rfl⟩
  · have : 1 ≤ ltfWeightBits L := le_trans (by omega) (le_max_left _ _)
    simpa using this
  · by_cases hi : i < L.weights.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact (le_listMax (f := fun z : ℤ => z.natAbs.size + 1) (List.getElem_mem hi)).trans
        (le_max_right _ _)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
      have : 1 ≤ ltfWeightBits L := le_trans (by omega) (le_max_left _ _)
      simpa using this

/-- Evaluating `padLTFRight m₁ m₂ L` as an `ETHR` on `gs₁ ++ gs₂` equals evaluating `L` on `gs₁`. -/
theorem evalIntETHRCode_padLTFRight {n : ℕ} (gs₁ gs₂ : List IntLTFCode) (L : IntLTFCode)
    (x : BitString n) :
    evalIntETHRCode (gs₁ ++ gs₂).length (padLTFRight gs₁.length gs₂.length L)
        (fun j => evalIntLTFCode n (gs₁ ++ gs₂)[j.val] x) =
      evalIntETHRCode gs₁.length L (fun j => evalIntLTFCode n gs₁[j.val] x) := by
  unfold evalIntETHRCode
  congr 1; refine congrArg (· = L.threshold) ?_
  rw [← Equiv.sum_comp (finCongr List.length_append).symm, Fin.sum_univ_add]
  have h1 : (∑ i : Fin gs₁.length,
      if evalIntLTFCode n (gs₁ ++ gs₂)[((finCongr List.length_append).symm
          (Fin.castAdd gs₂.length i)).val] x
      then (padLTFRight gs₁.length gs₂.length L).weights.getD
          ((finCongr List.length_append).symm (Fin.castAdd gs₂.length i)).val 0
      else 0) =
      ∑ i : Fin gs₁.length,
        if evalIntLTFCode n gs₁[i.val] x then L.weights.getD i.val 0 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
      List.getElem_append_left i.isLt, padLTFRight]
    have hlt : i.val < ((List.range gs₁.length).map (fun k => L.weights.getD k 0)).length := by
      simp
    have hlt2 : i.val < ((List.range gs₁.length).map (fun k => L.weights.getD k 0) ++
        List.replicate gs₂.length (0 : ℤ)).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_left hlt, List.getElem_map, List.getElem_range]
  have h2 : (∑ i : Fin gs₂.length,
      if evalIntLTFCode n (gs₁ ++ gs₂)[((finCongr List.length_append).symm
          (Fin.natAdd gs₁.length i)).val] x
      then (padLTFRight gs₁.length gs₂.length L).weights.getD
          ((finCongr List.length_append).symm (Fin.natAdd gs₁.length i)).val 0
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd, padLTFRight]
    have hge : ((List.range gs₁.length).map (fun k => L.weights.getD k 0)).length ≤
        gs₁.length + i.val := by simp
    have hlt2 : gs₁.length + i.val < ((List.range gs₁.length).map (fun k => L.weights.getD k 0) ++
        List.replicate gs₂.length (0 : ℤ)).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_right hge]
    simp
  rw [h1, h2, add_zero]

/-- Evaluating `padLTFLeft m₁ m₂ L` as an `ETHR` on `gs₁ ++ gs₂` equals evaluating `L` on `gs₂`. -/
theorem evalIntETHRCode_padLTFLeft {n : ℕ} (gs₁ gs₂ : List IntLTFCode) (L : IntLTFCode)
    (x : BitString n) :
    evalIntETHRCode (gs₁ ++ gs₂).length (padLTFLeft gs₁.length gs₂.length L)
        (fun j => evalIntLTFCode n (gs₁ ++ gs₂)[j.val] x) =
      evalIntETHRCode gs₂.length L (fun j => evalIntLTFCode n gs₂[j.val] x) := by
  unfold evalIntETHRCode
  congr 1; refine congrArg (· = L.threshold) ?_
  rw [← Equiv.sum_comp (finCongr List.length_append).symm, Fin.sum_univ_add]
  have h1 : (∑ i : Fin gs₁.length,
      if evalIntLTFCode n (gs₁ ++ gs₂)[((finCongr List.length_append).symm
          (Fin.castAdd gs₂.length i)).val] x
      then (padLTFLeft gs₁.length gs₂.length L).weights.getD
          ((finCongr List.length_append).symm (Fin.castAdd gs₂.length i)).val 0
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd, padLTFLeft]
    have hlt : i.val < (List.replicate gs₁.length (0 : ℤ)).length := by simp
    have hlt2 : i.val < (List.replicate gs₁.length (0 : ℤ) ++
        (List.range gs₂.length).map (fun k => L.weights.getD k 0)).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_left hlt]
    simp
  have h2 : (∑ i : Fin gs₂.length,
      if evalIntLTFCode n (gs₁ ++ gs₂)[((finCongr List.length_append).symm
          (Fin.natAdd gs₁.length i)).val] x
      then (padLTFLeft gs₁.length gs₂.length L).weights.getD
          ((finCongr List.length_append).symm (Fin.natAdd gs₁.length i)).val 0
      else 0) =
      ∑ i : Fin gs₂.length,
        if evalIntLTFCode n gs₂[i.val] x then L.weights.getD i.val 0 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      List.getElem_append_right (Nat.le_add_right gs₁.length i.val),
      Nat.add_sub_cancel_left, padLTFLeft]
    have hge : (List.replicate gs₁.length (0 : ℤ)).length ≤ gs₁.length + i.val := by simp
    have hlt2 : gs₁.length + i.val < (List.replicate gs₁.length (0 : ℤ) ++
        (List.range gs₂.length).map (fun k => L.weights.getD k 0)).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_right hge]
    simp
  rw [h1, h2, zero_add]

/-- Decompose a `⊕₂ ∘ THR ∘ THR` circuit into positive (`L₁ ++ L₂`) and double-negative (`L₁₂`)
lists of `ETHR` gates over `C.leftBottom ++ C.rightBottom`, satisfying
`((C.eval x).toNat : ℤ) = countP pos - 2 * countP neg`. -/
@[expose] def xorDepthTwoThrEthrs (C : XorDepthTwoThrCircuit) :
    List IntLTFCode × List IntLTFCode :=
  let m₁ := C.leftBottom.length
  let m₂ := C.rightBottom.length
  let L₁ := (thrToDorEthr m₁ C.leftTop).map (padLTFRight m₁ m₂)
  let L₂ := (thrToDorEthr m₂ C.rightTop).map (padLTFLeft m₁ m₂)
  let L₁₂ := L₁.flatMap fun e₁ => L₂.map fun e₂ => andEthrToEthr (m₁ + m₂) [e₁, e₂]
  (L₁ ++ L₂, L₁₂)

/-- Exact signed `ETHR` count identity for `xorDepthTwoThrEthrs`:
`((C.eval x).toNat : ℤ) = countP pos - 2 * countP neg` for every input `x : BitString C.n`. -/
theorem eval_xorDepthTwoThr_toNat_eq_ethr (C : XorDepthTwoThrCircuit) (x : BitString C.n) :
    let gs := C.leftBottom ++ C.rightBottom
    let y : BitString gs.length := fun j => evalIntLTFCode C.n gs[j.val] x
    let p := xorDepthTwoThrEthrs C
    ((C.eval x).toNat : ℤ) =
      (p.1.countP (fun e => evalIntETHRCode gs.length e y) : ℤ) -
        2 * (p.2.countP (fun e => evalIntETHRCode gs.length e y) : ℤ) := by
  intro gs y p
  set m₁ := C.leftBottom.length
  set m₂ := C.rightBottom.length
  set y₁ : BitString m₁ := fun j => evalIntLTFCode C.n C.leftBottom[j.val] x
  set y₂ : BitString m₂ := fun j => evalIntLTFCode C.n C.rightBottom[j.val] x
  have hm : gs.length = m₁ + m₂ := List.length_append
  set L₁ := (thrToDorEthr m₁ C.leftTop).map (padLTFRight m₁ m₂)
  set L₂ := (thrToDorEthr m₂ C.rightTop).map (padLTFLeft m₁ m₂)
  have h1_cnt : L₁.countP (fun e => evalIntETHRCode gs.length e y) = (C.left.eval x).toNat := by
    rw [List.countP_map]
    have hfn : ((fun e => evalIntETHRCode gs.length e y) ∘ padLTFRight m₁ m₂) =
        fun e => evalIntETHRCode m₁ e y₁ := funext fun e =>
      evalIntETHRCode_padLTFRight C.leftBottom C.rightBottom e x
    rw [hfn]
    simpa [DepthTwoThrCircuit.eval, XorDepthTwoThrCircuit.left, y₁] using
      countP_evalIntETHRCode_thrToDorEthr m₁ C.leftTop y₁
  have h2_cnt : L₂.countP (fun e => evalIntETHRCode gs.length e y) = (C.right.eval x).toNat := by
    rw [List.countP_map]
    have hfn : ((fun e => evalIntETHRCode gs.length e y) ∘ padLTFLeft m₁ m₂) =
        fun e => evalIntETHRCode m₂ e y₂ := funext fun e =>
      evalIntETHRCode_padLTFLeft C.leftBottom C.rightBottom e x
    rw [hfn]
    simpa [DepthTwoThrCircuit.eval, XorDepthTwoThrCircuit.right, y₂] using
      countP_evalIntETHRCode_thrToDorEthr m₂ C.rightTop y₂
  have h12_cnt : (L₁.flatMap fun e₁ => L₂.map fun e₂ => andEthrToEthr (m₁ + m₂) [e₁, e₂]).countP
      (fun e => evalIntETHRCode gs.length e y) =
      (C.left.eval x).toNat * (C.right.eval x).toNat := by
    rw [List.countP_flatMap]
    have hinner : ∀ e₁ ∈ L₁,
        ((L₂.map fun e₂ => andEthrToEthr (m₁ + m₂) [e₁, e₂]).countP
          (fun e => evalIntETHRCode gs.length e y)) =
        if evalIntETHRCode gs.length e₁ y then L₂.countP (fun e => evalIntETHRCode gs.length e y)
        else 0 := by
      intro e₁ _
      rw [List.countP_map]
      have heq : ((fun e => evalIntETHRCode gs.length e y) ∘
          fun e₂ => andEthrToEthr (m₁ + m₂) [e₁, e₂]) =
          fun e₂ => evalIntETHRCode gs.length e₁ y && evalIntETHRCode gs.length e₂ y := by
        funext e₂; dsimp only [Function.comp_def]
        have h := evalIntETHRCode_andEthrToEthr gs.length [e₁, e₂] y
        simpa [hm] using h
      rw [heq]
      cases evalIntETHRCode gs.length e₁ y <;> simp
    have hmap : L₁.map ((List.countP fun e => evalIntETHRCode gs.length e y) ∘
        fun e₁ => L₂.map fun e₂ => andEthrToEthr (m₁ + m₂) [e₁, e₂]) =
        L₁.map fun e₁ =>
          if evalIntETHRCode gs.length e₁ y then L₂.countP (fun e => evalIntETHRCode gs.length e y)
          else 0 := List.map_congr_left hinner
    rw [hmap]
    have hsum : (L₁.map fun e₁ =>
        if evalIntETHRCode gs.length e₁ y then L₂.countP (fun e => evalIntETHRCode gs.length e y)
        else 0).sum =
        L₁.countP (fun e => evalIntETHRCode gs.length e y) *
          L₂.countP (fun e => evalIntETHRCode gs.length e y) := by
      induction L₁ with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases evalIntETHRCode gs.length a y <;> simp [Nat.add_mul, Nat.add_comm]
    rw [hsum, h1_cnt, h2_cnt]
  change ((C.left.eval x ^^ C.right.eval x).toNat : ℤ) =
    ((L₁ ++ L₂).countP (fun e => evalIntETHRCode gs.length e y) : ℤ) -
      2 * ((L₁.flatMap fun e₁ => L₂.map fun e₂ => andEthrToEthr (m₁ + m₂) [e₁, e₂]).countP
        (fun e => evalIntETHRCode gs.length e y) : ℤ)
  rw [List.countP_append, h1_cnt, h2_cnt, h12_cnt]
  cases C.left.eval x <;> cases C.right.eval x <;> decide

/-- Polynomial-time computability of `padLTFRight` and `padLTFLeft`. -/
theorem computableInPolyTime_padLTF :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => padLTFRight q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encIntLTFCode) encIntLTFCode ∧
    ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => padLTFLeft q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encIntLTFCode) encIntLTFCode := by
  let encQ := encProd (encProd encUnary encUnary) encIntLTFCode
  have hf1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => q.1.1) encQ encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hf2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => q.1.2) encQ encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hget : ComputableInPolyTime (fun r : ((ℕ × ℕ) × IntLTFCode) × ℕ => r.1.2.weights.getD r.2 0)
      (encProd encQ encUnary) encIntBin :=
    listGetDWithInput (by polytime) (snd _ _) 0
  have hmap1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × IntLTFCode => (List.range q.1.1).map fun i => q.2.weights.getD i 0)
      encQ (encList encIntBin) :=
    mapWithInput (ComputableInPolyTime.range.comp hf1) hget
  have hmap2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × IntLTFCode => (List.range q.1.2).map fun i => q.2.weights.getD i 0)
      encQ (encList encIntBin) :=
    mapWithInput (ComputableInPolyTime.range.comp hf2) hget
  have hrep1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => List.replicate q.1.1 (0 : ℤ))
      encQ (encList encIntBin) :=
    (mapWithInput (f := fun (_ : (ℕ × ℕ) × IntLTFCode) (_ : ℕ) => (0 : ℤ))
      (ComputableInPolyTime.range.comp hf1)
      (const (encIn := encProd encQ encUnary) (encOut := encIntBin) (0 : ℤ))).of_enc_eq fun q =>
      congrArg (encList encIntBin) (by simp)
  have hrep2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => List.replicate q.1.2 (0 : ℤ))
      encQ (encList encIntBin) :=
    (mapWithInput (f := fun (_ : (ℕ × ℕ) × IntLTFCode) (_ : ℕ) => (0 : ℤ))
      (ComputableInPolyTime.range.comp hf2)
      (const (encIn := encProd encQ encUnary) (encOut := encIntBin) (0 : ℤ))).of_enc_eq fun q =>
      congrArg (encList encIntBin) (by simp)
  refine ⟨?_, ?_⟩
  · have hws := (listAppend encIntBin).comp (hmap1.prod hrep2)
    have hth : ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => q.2.threshold)
        encQ encIntBin := by polytime
    exact (hws.prod hth).of_enc_eq fun q => encIntLTFCode_apply (padLTFRight q.1.1 q.1.2 q.2)
  · have hws := (listAppend encIntBin).comp (hrep1.prod hmap2)
    have hth : ComputableInPolyTime (fun q : (ℕ × ℕ) × IntLTFCode => q.2.threshold)
        encQ encIntBin := by polytime
    exact (hws.prod hth).of_enc_eq fun q => encIntLTFCode_apply (padLTFLeft q.1.1 q.1.2 q.2)

/-- Polynomial-time computability of `xorDepthTwoThrEthrs`. -/
@[fun_prop]
theorem computableInPolyTime_xorDepthTwoThrEthrs :
    ComputableInPolyTime xorDepthTwoThrEthrs encXorDepthTwoThrCircuit
      (encProd (encList encIntLTFCode) (encList encIntLTFCode)) := by
  let encC := encXorDepthTwoThrCircuit
  have hlb : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => C.leftBottom)
      encC (encList encIntLTFCode) := by polytime
  have hlt : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => C.leftTop)
      encC encIntLTFCode := by polytime
  have hrb : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => C.rightBottom)
      encC (encList encIntLTFCode) := by polytime
  have hrt : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => C.rightTop)
      encC encIntLTFCode := by polytime
  have hm1 : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => C.leftBottom.length)
      encC encUnary := (length_list encIntLTFCode).comp hlb
  have hm2 : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => C.rightBottom.length)
      encC encUnary := (length_list encIntLTFCode).comp hrb
  have hd1 := computableInPolyTime_thrToDorEthr.comp (hm1.prod hlt)
  have hd2 := computableInPolyTime_thrToDorEthr.comp (hm2.prod hrt)
  have hL1 : ComputableInPolyTime
      (fun C : XorDepthTwoThrCircuit =>
        (thrToDorEthr C.leftBottom.length C.leftTop).map
          (padLTFRight C.leftBottom.length C.rightBottom.length))
      encC (encList encIntLTFCode) :=
    mapWithInput hd1 (computableInPolyTime_padLTF.1.comp
      (((hm1.comp (fst _ _)).prod (hm2.comp (fst _ _))).prod (snd _ _)))
  have hL2 : ComputableInPolyTime
      (fun C : XorDepthTwoThrCircuit =>
        (thrToDorEthr C.rightBottom.length C.rightTop).map
          (padLTFLeft C.leftBottom.length C.rightBottom.length))
      encC (encList encIntLTFCode) :=
    mapWithInput hd2 (computableInPolyTime_padLTF.2.comp
      (((hm1.comp (fst _ _)).prod (hm2.comp (fst _ _))).prod (snd _ _)))
  have hpos : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => (xorDepthTwoThrEthrs C).1)
      encC (encList encIntLTFCode) := (listAppend encIntLTFCode).comp (hL1.prod hL2)
  let encR := encProd (encProd encC encIntLTFCode) encIntLTFCode
  have hm12 : ComputableInPolyTime
      (fun r : (XorDepthTwoThrCircuit × IntLTFCode) × IntLTFCode =>
        r.1.1.leftBottom.length + r.1.1.rightBottom.length) encR encUnary :=
    unary_add.comp ((hm1.comp ((fst encC encIntLTFCode).comp (fst _ _))).prod
      (hm2.comp ((fst encC encIntLTFCode).comp (fst _ _))))
  have he1 : ComputableInPolyTime
      (fun r : (XorDepthTwoThrCircuit × IntLTFCode) × IntLTFCode => r.1.2) encR encIntLTFCode :=
    (snd encC encIntLTFCode).comp (fst _ _)
  have he2 : ComputableInPolyTime
      (fun r : (XorDepthTwoThrCircuit × IntLTFCode) × IntLTFCode => r.2) encR encIntLTFCode :=
    snd _ _
  have h2 : ComputableInPolyTime
      (fun r : (XorDepthTwoThrCircuit × IntLTFCode) × IntLTFCode => [r.1.2, r.2])
      encR (encList encIntLTFCode) :=
    (ComputableInPolyTime.cons encIntLTFCode).comp
      (he1.prod ((ComputableInPolyTime.cons encIntLTFCode).comp (he2.prod (const []))))
  have hpair : ComputableInPolyTime
      (fun r : (XorDepthTwoThrCircuit × IntLTFCode) × IntLTFCode =>
        andEthrToEthr (r.1.1.leftBottom.length + r.1.1.rightBottom.length) [r.1.2, r.2])
      encR encIntLTFCode :=
    (computableInPolyTime_andEthrToEthr.comp (hm12.prod h2)).of_enc_eq fun _ => rfl
  have hinner := mapWithInput
    (f := fun (q : XorDepthTwoThrCircuit × IntLTFCode) (e₂ : IntLTFCode) =>
      andEthrToEthr (q.1.leftBottom.length + q.1.rightBottom.length) [q.2, e₂])
    (hL2.comp (fst encC encIntLTFCode)) hpair
  have hneg : ComputableInPolyTime (fun C : XorDepthTwoThrCircuit => (xorDepthTwoThrEthrs C).2)
      encC (encList encIntLTFCode) := flatMapWithInput hL1 hinner
  exact (hpos.prod hneg).of_enc_eq fun _ => rfl

/-! ### 3. Column partition identities and subcube slicing / expansion -/

/-- Exact column-partition counting identity: the accepting-input count of `f : BitString n → Bool`
equals the sum over all `2 ^ (compIndices n I).length` columns (in `BitString.equivFin` order) of
the column-local accepting counts. -/
theorem satCount_eq_sum_columns {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (f : BitString n → Bool) :
    #(Finset.univ.filter fun x : BitString n => f x = true) =
      ∑ idx : Fin (2 ^ (compIndices n I).length),
        #(Finset.univ.filter fun y : BitString I.length =>
          f (mergeAssign n I hnd hlt y
            ((BitString.equivFin (compIndices n I).length).symm idx)) = true) := by
  simp_rw [Finset.card_filter]
  rw [← Equiv.sum_comp (mergeAssignEquiv n I hnd hlt), Fintype.sum_prod_type_right]
  rw [← Equiv.sum_comp (BitString.equivFin (compIndices n I).length).symm]
  rfl

/-- Taking a prefix of a partial-assignment list preserves agreement and bounds free count. -/
theorem partialAssignment_take_props {m₁ m₂ : ℕ} {ρ : List (Option Bool)}
    (hρ : ρ.length = m₁ + m₂) :
    #(partialAssignmentOfList (m := m₁) (ρ.take m₁)).free ≤
      #(partialAssignmentOfList (m := m₁ + m₂) ρ).free ∧
    ∀ x : BitString (m₁ + m₂), (partialAssignmentOfList (m := m₁ + m₂) ρ).Agrees x →
      (partialAssignmentOfList (m := m₁) (ρ.take m₁)).Agrees
        (fun i : Fin m₁ => x (Fin.castAdd m₂ i)) := by
  have hget : ∀ i : Fin m₁, (ρ.take m₁).getD i.val none = ρ.getD (Fin.castAdd m₂ i).val none := by
    intro i
    have h1 : i.val < (ρ.take m₁).length := by simp [hρ]
    have h2 : (Fin.castAdd m₂ i).val < ρ.length := by simp [hρ]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    rfl
  refine ⟨?_, fun x hx i b hi => ?_⟩
  · refine Finset.card_le_card_of_injOn (Fin.castAdd m₂) (fun i hi => ?_)
      (fun _ _ _ _ h => Fin.castAdd_injective m₁ m₂ h)
    rw [Finset.mem_coe, mem_free] at hi ⊢
    change (ρ.take m₁).getD i.val none = none at hi
    change ρ.getD (Fin.castAdd m₂ i).val none = none
    rw [← hget i]; exact hi
  · change (ρ.take m₁).getD i.val none = some b at hi
    rw [hget i] at hi
    exact hx (Fin.castAdd m₂ i) b hi

/-- Dropping a prefix of a partial-assignment list preserves agreement and bounds free count. -/
theorem partialAssignment_drop_props {m₁ m₂ : ℕ} {ρ : List (Option Bool)}
    (hρ : ρ.length = m₁ + m₂) :
    #(partialAssignmentOfList (m := m₂) (ρ.drop m₁)).free ≤
      #(partialAssignmentOfList (m := m₁ + m₂) ρ).free ∧
    ∀ x : BitString (m₁ + m₂), (partialAssignmentOfList (m := m₁ + m₂) ρ).Agrees x →
      (partialAssignmentOfList (m := m₂) (ρ.drop m₁)).Agrees
        (fun i : Fin m₂ => x (Fin.natAdd m₁ i)) := by
  have hget : ∀ i : Fin m₂, (ρ.drop m₁).getD i.val none = ρ.getD (Fin.natAdd m₁ i).val none := by
    intro i
    have h1 : i.val < (ρ.drop m₁).length := by simp [hρ]
    have h2 : (Fin.natAdd m₁ i).val < ρ.length := by simp [hρ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    rfl
  refine ⟨?_, fun x hx i b hi => ?_⟩
  · refine Finset.card_le_card_of_injOn (Fin.natAdd m₁) (fun i hi => ?_)
      (fun _ _ _ _ h => Fin.natAdd_injective m₂ m₁ h)
    rw [Finset.mem_coe, mem_free] at hi ⊢
    change (ρ.drop m₁).getD i.val none = none at hi
    change ρ.getD (Fin.natAdd m₁ i).val none = none
    rw [← hget i]; exact hi
  · change (ρ.drop m₁).getD i.val none = some b at hi
    rw [hget i] at hi
    exact hx (Fin.natAdd m₁ i) b hi

/-- Free-coordinate cardinality of `partialAssignmentOfList ρ` equals `ρ.countP Option.isNone`. -/
theorem card_free_partialAssignmentOfList_eq_countP {m : ℕ} {ρ : List (Option Bool)}
    (hρ : ρ.length = m) :
    #(partialAssignmentOfList (m := m) ρ).free = ρ.countP Option.isNone := by
  subst hρ
  unfold PartialAssignment.free
  rw [Finset.card_filter, List.countP_eq_length_filter]
  have hsum : (∑ i : Fin ρ.length, if partialAssignmentOfList ρ i = none then 1 else 0) =
      ∑ i ∈ Finset.range ρ.length, if ρ.getD i none = none then 1 else 0 := by
    have h1 : (∑ i : Fin ρ.length, if partialAssignmentOfList ρ i = none then 1 else 0) =
        ∑ i : Fin ρ.length, if ρ.getD i.val none = none then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => if ρ.getD i none = none then 1 else 0)]
  rw [hsum]
  have hgen : ∀ l : List (Option Bool),
      (∑ i ∈ Finset.range l.length, if l.getD i none = none then 1 else 0) =
      (l.filter Option.isNone).length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
      have h0 : (a :: t).getD 0 none = a := rfl
      have hshift : ∀ k, (a :: t).getD (k + 1) none = t.getD k none := fun _ => rfl
      simp_rw [h0, hshift, ih]
      cases a <;> simp [Nat.add_comm]
  exact hgen ρ

/-- Expand a subcube `ρ` along a wire-index list `exp` (from `expandWeightIndices`). -/
@[expose] def expandSubcube (exp : List ℕ) (ρ : List (Option Bool)) : List (Option Bool) :=
  exp.map fun i => ρ.getD i none

@[simp, scoped grind =]
theorem length_expandSubcube (exp : List ℕ) (ρ : List (Option Bool)) :
    (expandSubcube exp ρ).length = exp.length := by
  simp [expandSubcube]

/-- Agreement and free-coordinate multiplicity bound for `expandSubcube` along
`expandWeightIndices m v` when every weight `v.getD i 0 ≤ B`. -/
theorem expandSubcube_props {m B : ℕ} (v : List ℕ) (hv : ∀ i < m, v.getD i 0 ≤ B)
    {ρ : List (Option Bool)} (hρ : ρ.length = m) :
    #(partialAssignmentOfList (m := (expandWeightIndices m v).length)
      (expandSubcube (expandWeightIndices m v) ρ)).free ≤
      B * #(partialAssignmentOfList (m := m) ρ).free ∧
    ∀ y : BitString m, (partialAssignmentOfList (m := m) ρ).Agrees y →
      (partialAssignmentOfList (m := (expandWeightIndices m v).length)
        (expandSubcube (expandWeightIndices m v) ρ)).Agrees
        (fun j : Fin (expandWeightIndices m v).length =>
          if h : (expandWeightIndices m v)[j.val] < m then
            y ⟨(expandWeightIndices m v)[j.val], h⟩
          else false) := by
  set exp := expandWeightIndices m v with hexp
  refine ⟨?_, fun y hy j b hb => ?_⟩
  · rw [card_free_partialAssignmentOfList_eq_countP (length_expandSubcube exp ρ),
      card_free_partialAssignmentOfList_eq_countP hρ]
    simp only [expandSubcube, List.countP_map, hexp, expandWeightIndices, List.countP_flatMap]
    have h1 : ∀ i ∈ List.range m,
        (List.replicate (v.getD i 0) i).countP (Option.isNone ∘ fun k => ρ.getD k none) ≤
          B * (if (ρ.getD i none).isNone then 1 else 0) := fun i hi => by
      have him : i < m := List.mem_range.mp hi
      rw [List.countP_replicate]
      dsimp only [Function.comp_def]
      split_ifs
      · simpa only [mul_one] using hv i him
      · simp
    have h2 := List.sum_le_sum h1
    refine h2.trans_eq ?_
    have hmul : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.map fun i => B * f i).sum = B * (l.map f).sum := by
      intro l f; induction l with
      | nil => simp
      | cons a t ih => simp [ih, Nat.mul_add]
    rw [hmul]
    congr 1
    rw [← hρ]
    clear hv hρ exp hexp h1 h2 hmul
    induction ρ with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        List.countP_cons]
      have h0 : (a :: t).getD 0 none = a := rfl
      have hshift : ((fun i => if ((a :: t).getD i none).isNone then 1 else 0) ∘ (· + 1)) =
          fun i => if (t.getD i none).isNone then 1 else 0 := rfl
      rw [h0, hshift, ih]
      cases a <;> simp [Nat.add_comm]
  · change (expandSubcube exp ρ).getD j.val none = some b at hb
    have hjl : j.val < (expandSubcube exp ρ).length := by rw [length_expandSubcube]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some] at hb
    simp only [expandSubcube, List.getElem_map] at hb
    have hlt : exp[j.val] < m := by
      have hmem := List.getElem_mem j.isLt
      simp only [expandWeightIndices, List.mem_flatMap, List.mem_range,
        List.mem_replicate] at hmem
      obtain ⟨i, him, _, rfl⟩ := hmem
      exact him
    dsimp only
    rw [dite_eq_left hlt]
    exact hy ⟨exp[j.val], hlt⟩ b hb

/-- Polynomial-time computability of `expandSubcube`. -/
@[fun_prop]
theorem computableInPolyTime_expandSubcube :
    ComputableInPolyTime (fun q : List ℕ × List (Option Bool) => expandSubcube q.1 q.2)
      (encProd (encList encNat) (encList (encSilentOption encBool)))
      (encList (encSilentOption encBool)) := by
  have hget : ComputableInPolyTime
      (fun r : (List ℕ × List (Option Bool)) × ℕ => r.1.2.getD r.2 none)
      (encProd (encProd (encList encNat) (encList (encSilentOption encBool))) encNat)
      (encSilentOption encBool) :=
    (optionGetDWithInput (listGetElem?_binary_with
      ((snd _ _).comp (fst _ _)) (snd _ _)) (const none)).of_enc_eq fun r =>
      congrArg (encSilentOption encBool) (by simp [List.getD_eq_getElem?_getD])
  exact mapWithInput (fst _ _) hget

/-! ### 4. Bijective `baseDigits` tuple decoder -/

/-- Decode `idx` into a length-`len` base-`base` digit list (most-significant digit first). -/
@[expose] def baseDigits (len base idx : ℕ) : List ℕ :=
  ((List.range len).foldl
    (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (idx, [])).2

/-- Exact value-reconstruction and digit-range invariant for `baseDigits`. -/
theorem baseDigits_spec (len base idx : ℕ) :
    let st := (List.range len).foldl
      (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (idx, [])
    st.1 = idx / base ^ len ∧ st.2.length = len ∧
    (0 < base → ∀ d ∈ st.2, d < base) ∧
    (0 < base → st.2.foldl (fun acc d => acc * base + d) 0 + st.1 * base ^ len = idx) := by
  induction len with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_concat]
    obtain ⟨hq, hlen, hlt, hval⟩ := ih
    refine ⟨by rw [hq, Nat.div_div_eq_div_mul, ← pow_succ], by simp [hlen], fun hb d hd => ?_,
      fun hb => ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hdt
      · exact Nat.mod_lt _ hb
      · exact hlt hb d hdt
    · set st := (List.range k).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (idx, [])
      have hfold : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun acc d => acc * base + d) a =
            a * base ^ l.length + l.foldl (fun acc d => acc * base + d) 0 := by
        intro l; induction l with
        | nil => intro a; simp
        | cons x xs ihx =>
          intro a
          simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
          rw [ihx (a * base + x), ihx x]
          have : (a * base + x) * base ^ xs.length =
              a * base ^ (xs.length + 1) + x * base ^ xs.length := by rw [pow_succ']; ring
          omega
      rw [List.foldl_cons, zero_mul, zero_add, hfold, hlen]
      have hdm : st.1 % base + (st.1 / base) * base = st.1 := by
        have := Nat.div_add_mod st.1 base; nlinarith
      calc (st.1 % base) * base ^ k + st.2.foldl (fun acc d => acc * base + d) 0 +
            (st.1 / base) * base ^ (k + 1)
          = st.2.foldl (fun acc d => acc * base + d) 0 +
              (st.1 % base + (st.1 / base) * base) * base ^ k := by rw [pow_succ']; ring
        _ = st.2.foldl (fun acc d => acc * base + d) 0 + st.1 * base ^ k := by rw [hdm]
        _ = idx := hval hb

@[simp, scoped grind =]
theorem length_baseDigits (len base idx : ℕ) : (baseDigits len base idx).length = len :=
  (baseDigits_spec len base idx).2.1

theorem mem_baseDigits_lt {len base idx d : ℕ} (hb : 0 < base) (hd : d ∈ baseDigits len base idx) :
    d < base :=
  (baseDigits_spec len base idx).2.2.1 hb d hd

/-- On `idx < base ^ len`, `baseDigits len base` is injective (exact left inverse via Horner). -/
theorem baseDigits_injOn {len base i₁ i₂ : ℕ} (hb : 0 < base)
    (h₁ : i₁ < base ^ len) (h₂ : i₂ < base ^ len)
    (heq : baseDigits len base i₁ = baseDigits len base i₂) : i₁ = i₂ := by
  have s1 := baseDigits_spec len base i₁
  have s2 := baseDigits_spec len base i₂
  have hq1 : i₁ / base ^ len = 0 := Nat.div_eq_of_lt h₁
  have hq2 : i₂ / base ^ len = 0 := Nat.div_eq_of_lt h₂
  have hv1 := s1.2.2.2 hb
  have hv2 := s2.2.2.2 hb
  rw [s1.1, hq1, zero_mul, add_zero] at hv1
  rw [s2.1, hq2, zero_mul, add_zero] at hv2
  dsimp only [baseDigits] at heq
  rw [← hv1, ← hv2, heq]

/-- Every list `a` of length `len` with entries `< base` has a unique preimage `idx < base ^ len`
under `baseDigits len base`. -/
theorem exists_unique_baseDigits_eq {len base : ℕ} (hb : 0 < base) {a : List ℕ}
    (hlen : a.length = len) (hlt : ∀ d ∈ a, d < base) :
    ∃! idx, idx < base ^ len ∧ baseDigits len base idx = a := by
  set idx := a.foldl (fun acc d => acc * base + d) 0
  have hidx_lt : idx < base ^ len := by
    subst hlen
    have hgen : ∀ l : List ℕ, (∀ d ∈ l, d < base) →
        l.foldl (fun acc d => acc * base + d) 0 < base ^ l.length := by
      intro l hl; induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l d ih =>
        rw [List.foldl_concat, List.length_append, List.length_singleton, pow_succ]
        have h1 := ih fun u hu => hl u (List.mem_append_left _ hu)
        have h2 := hl d (List.mem_append_right _ (List.mem_singleton_self d))
        nlinarith
    exact hgen a hlt
  have hbd_eq : baseDigits len base idx = a := by
    have hrec : ∀ (l : List ℕ) (k : ℕ), l.length = k → (∀ d ∈ l, d < base) →
        baseDigits k base (l.foldl (fun acc d => acc * base + d) 0) = l := by
      intro l k hk hl
      induction l using List.reverseRecOn generalizing k with
      | nil => cases hk; rfl
      | append_singleton l d ih =>
        rw [List.length_append, List.length_singleton] at hk
        subst hk
        have hd : d < base := hl d (List.mem_append_right _ (List.mem_singleton_self d))
        have hl' : ∀ u ∈ l, u < base := fun u hu => hl u (List.mem_append_left _ hu)
        set q := l.foldl (fun acc u => acc * base + u) 0
        have hstep : baseDigits (l.length + 1) base (q * base + d) =
            baseDigits l.length base q ++ [d] := by
          have hshift : ∀ (m q0 : ℕ) (acc : List ℕ),
              ((List.range m).foldl
                (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (q0, acc)).2 =
              ((List.range m).foldl
                (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (q0, [])).2 ++
                acc := by
            intro m; induction m with
            | zero => intro q0 acc; simp
            | succ m ihm =>
              intro q0 acc
              rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_cons]
              dsimp only
              have hmap (init : ℕ × List ℕ) :
                  ((List.range m).map (· + 1)).foldl
                    (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) init =
                  (List.range m).foldl
                    (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) init := by
                rw [List.foldl_map]
              rw [hmap, hmap, ihm, ihm (q0 / base) [q0 % base], List.append_assoc]; rfl
          unfold baseDigits
          rw [List.range_succ_eq_map, List.foldl_cons]
          dsimp only
          have hmap (init : ℕ × List ℕ) :
              ((List.range l.length).map (· + 1)).foldl
                (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) init =
              (List.range l.length).foldl
                (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) init := by
            rw [List.foldl_map]
          have hdiv : (q * base + d) / base = q := by
            rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hd, add_zero]
          have hmod : (q * base + d) % base = d := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
          rw [hmap, hdiv, hmod, hshift l.length q [d]]
        rw [List.foldl_concat, hstep, ih l.length rfl hl']
    exact hrec a len hlen hlt
  exact ⟨idx, ⟨hidx_lt, hbd_eq⟩, fun j ⟨hj_lt, hj_eq⟩ =>
    baseDigits_injOn hb hj_lt hidx_lt (hj_eq.trans hbd_eq.symm)⟩

/-- Polynomial-time computability of `baseDigits` in unary `len`, binary `base`, binary `idx`. -/
@[fun_prop]
theorem computableInPolyTime_baseDigits :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => baseDigits q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encNat) encNat) (encList encNat) := by
  let encQ := encProd (encProd encUnary encNat) encNat
  let encSt := encProd encNat (encList encNat)
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × List ℕ)) × ℕ => (r.1.2.1 / r.1.1, (r.1.2.1 % r.1.1) :: r.1.2.2))
      (encProd (encProd encNat encSt) encUnary) encSt := by polytime
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => (List.range q.1.1).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / q.1.2, (st.1 % q.1.2) :: st.2)) (q.2, []))
      encQ encSt := by
    refine foldlWith (encP := encNat) (encA := encUnary) (encB := encSt) (encL := encList encUnary)
      (par := fun q : (ℕ × ℕ) × ℕ => q.1.2) (list := fun q => List.range q.1.1)
      (init := fun q => (q.2, []))
      (step := fun base st _ => (st.1 / base, (st.1 % base) :: st.2))
      ((snd encUnary encNat).comp (fst _ _))
      (ComputableInPolyTime.range.comp ((fst encUnary encNat).comp (fst _ _)))
      ((snd (encProd encUnary encNat) encNat).prod (const [])) hstep
      (B := fun q => 2 * (encNat q.2).length + 1 + q.1.1 * (2 * (encNat q.2).length + 1))
      (PolyBounded.of_forall_le 16 2 fun q => by
        have hlen : (encQ q).length =
            2 * (2 * q.1.1 + 1 + (encNat q.1.2).length) + 1 + (encNat q.2).length := by
          dsimp only [encQ]; simp only [length_encProd, encUnary_apply, List.length_replicate]
        nlinarith)
      fun q k hk => ?_
    have hinv : ∀ j,
        let st := ((List.range q.1.1).take j).foldl
          (fun (st : ℕ × List ℕ) _ => (st.1 / q.1.2, (st.1 % q.1.2) :: st.2)) (q.2, [])
        st.1 ≤ q.2 ∧ st.2.length ≤ j ∧ ∀ d ∈ st.2, d ≤ q.2 := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        by_cases hj : j < (List.range q.1.1).length
        · rw [List.take_succ_eq_append_getElem hj, List.foldl_concat]
          refine ⟨(Nat.div_le_self _ _).trans ih.1, ?_, fun d hd => ?_⟩
          · dsimp only; rw [List.length_cons]; omega
          · rcases List.mem_cons.mp hd with rfl | hdt
            · exact (Nat.mod_le _ _).trans ih.1
            · exact ih.2.2 d hdt
        · rw [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.le_of_not_lt hj)]
          exact ⟨ih.1, ih.2.1.trans (by omega), ih.2.2⟩
    have h1 := hinv k
    have hk_le : k ≤ q.1.1 := by simp at hk; omega
    rw [length_encProd]
    have hs1 : (encNat (((List.range q.1.1).take k).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / q.1.2, (st.1 % q.1.2) :: st.2)) (q.2, [])).1).length ≤
        (encNat q.2).length := by
      rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size h1.1
    have hs2 := length_encList_le_mul encNat (b := (encNat q.2).length) (h1.2.1.trans hk_le)
      fun d hd => by
        rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size (h1.2.2 d hd)
    omega
  exact ((snd encNat (encList encNat)).comp hfold).of_enc_eq fun _ => rfl

/-! ### 5. Single-`(seed, adv)` `listApproxPolyFor` streaming builder -/

/-- Entry-count upper bound for a single `(seed, adv)` call to `listApproxPolyFor`. -/
@[expose] noncomputable def singlePolyBoxN (p q n m : ℕ) : ℕ :=
  ((m + 1) * (2 * ctwW p q n + 1) * (m + 1) ^ (2 * ctwW p q n)) ^ (ctwK n + 1)

/-- Length and element bounds on `listApproxPolyFor L r K m w seed adv`. -/
theorem listApproxPolyFor_bounds (L r K m w : ℕ) (seed : List Bool) (adv : List ℕ) :
    (listApproxPolyFor L r K m w seed adv).length ≤
      ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1) ∧
    ∀ e ∈ listApproxPolyFor L r K m w seed adv,
      e.1 ≤ m ∧ e.2.length ≤ (K + 1) * (2 * w) ∧ ∀ i ∈ e.2, i < m := by
  have hpr := polyHashLayerList_props L r K m (fieldTable L) seed
  set ctx : LayerBuildCtx :=
    ⟨m, w, (polyHashLayerList L r K m (fieldTable L) seed).reverse,
      (decodeAdviceList m adv).reverse⟩
  have hlenL : ∀ lay ∈ ctx.layersRev, lay.length ≤ ctx.m := fun lay hl =>
    hpr.2.1 lay (List.mem_reverse.mp hl)
  have helemL : ∀ lay ∈ ctx.layersRev, ∀ i ∈ lay, i < ctx.m := fun lay hl =>
    hpr.2.2 lay (List.mem_reverse.mp hl)
  have hcl : ctx.layersRev.length = K + 1 := by simp [ctx]
  have hb := layerBuildStep_iter_bounds ctx hlenL helemL ((K + 1) * (2 * w + 1))
  have hdiv : ((K + 1) * (2 * w + 1) + 2 * w) / (2 * w + 1) = K + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  rw [hdiv] at hb
  have heq : listApproxPolyFor L r K m w seed adv =
      ((fun M => M.flatMap layerBuildStep)^[(K + 1) * (2 * w + 1)]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]).map fun st => (st.s, st.mon) := by
    simp [listApproxPolyFor, layerPolyTagged, ctx]
  rw [heq]
  refine ⟨by rw [List.length_map]; exact hb.1, fun e he => ?_⟩
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, _, _, _, hs, _, _, hmon_len, hmon_lt⟩ := hb.2 st hst
  exact ⟨hs, hmon_len, hmon_lt⟩

/-- Polynomial-time construction of the single-`(seed, adv)` `LayerBuildCtx`. -/
theorem computableInPolyTime_ctwLayerBuildCtx (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime
      (fun r : (ℕ × ℕ) × (List Bool × List ℕ) =>
        (⟨r.1.2, ctwW p q r.1.1,
          (polyHashLayerList (ctwL r.1.1) (ctwR p q r.1.1) (ctwK r.1.1) r.1.2
            (fieldTable (ctwL r.1.1)) r.2.1).reverse,
          (decodeAdviceList r.1.2 r.2.2).reverse⟩ : LayerBuildCtx))
      (encProd (encProd encUnary encUnary) (encProd encBits (encList encNat)))
      encLayerBuildCtx := by
  obtain ⟨hK, hL, hR, hWpt⟩ := computableInPolyTime_ctwParams p q hq
  have htab := computableInPolyTime_ctwFieldTable
  let encR := encProd (encProd encUnary encUnary) (encProd encBits (encList encNat))
  have hnR : ComputableInPolyTime (fun r : (ℕ × ℕ) × (List Bool × List ℕ) => r.1.1)
      encR encUnary := (fst encUnary encUnary).comp (fst _ _)
  have hmR : ComputableInPolyTime (fun r : (ℕ × ℕ) × (List Bool × List ℕ) => r.1.2)
      encR encUnary := (snd encUnary encUnary).comp (fst _ _)
  have hsR : ComputableInPolyTime (fun r : (ℕ × ℕ) × (List Bool × List ℕ) => r.2.1)
      encR encBits := (fst encBits (encList encNat)).comp (snd _ _)
  have haR : ComputableInPolyTime (fun r : (ℕ × ℕ) × (List Bool × List ℕ) => r.2.2)
      encR (encList encNat) := (snd encBits (encList encNat)).comp (snd _ _)
  have hph : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × (List Bool × List ℕ) =>
        polyHashLayerList (ctwL r.1.1) (ctwR p q r.1.1) (ctwK r.1.1) r.1.2
          (fieldTable (ctwL r.1.1)) r.2.1)
      encR (encList (encList encNat)) :=
    computableInPolyTime_polyHashLayerList.comp
      ((((hL.comp hnR).prod (hR.comp hnR)).prod ((hK.comp hnR).prod hmR)).prod
        ((htab.comp hnR).prod hsR))
  have hmk := computableInPolyTime_mkCollectionInitState.comp
    (((hmR.prod (hWpt.comp hnR)).prod (hsR.prod hph)).prod haR)
  have hproj : ComputableInPolyTime (fun st : CollectionBuildState => st.inner.ctx)
      encCollectionBuildState encLayerBuildCtx := by polytime
  exact (hproj.comp hmk).of_enc_eq fun _ => rfl

/-- Native `MultiTapeTM` `linearPolyBox` certificate for computing a single `listApproxPolyFor`
tagged polynomial from `(n, m, seed, adv)`. -/
theorem computableInO_listApproxPolyFor_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dn dm ds da : ℕ} (p q : ℕ) (hq : q ≠ 0)
    {nFn mFn : ι → ℕ} {seedFn : ι → List Bool} {advFn : ι → List ℕ}
    (hn : ComputableInOWithOutput nFn encIn encUnary
      (fun x => linearPolyBox (E x) (N x) (W x) dn)
      (fun x => linearPolyBox (E x) (N x) (W x) dn))
    (hm : ComputableInOWithOutput mFn encIn encUnary
      (fun x => linearPolyBox (E x) (N x) (W x) dm)
      (fun x => linearPolyBox (E x) (N x) (W x) dm))
    (hseed : ComputableInOWithOutput seedFn encIn encBits
      (fun x => linearPolyBox (E x) (N x) (W x) ds)
      (fun x => linearPolyBox (E x) (N x) (W x) ds))
    (hadv : ComputableInOWithOutput advFn encIn (encList encNat)
      (fun x => linearPolyBox (E x) (N x) (W x) da)
      (fun x => linearPolyBox (E x) (N x) (W x) da))
    (hn_le : nFn ≼ W) (hm_le : mFn ≼ W)
    (hseed_le : (fun x => (seedFn x).length) ≼ W)
    (hadv_sz : (fun x => (encList encNat (advFn x)).length) ≼ W)
    (hadv_len : ∀ x, (advFn x).length = ctwK (nFn x) + 1)
    (hadv_lt : ∀ x, ∀ u ∈ advFn x, u < 4 * mFn x + 1)
    (hN_bound : ∃ c, ∀ x, singlePolyBoxN p q (nFn x) (mFn x) ≤ c * (N x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => listApproxPolyFor (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
        (mFn x) (ctwW p q (nFn x)) (seedFn x) (advFn x))
      encIn (encList (encProd encNat (encList encNat)))
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  let W4 (x : ι) := (W x + 1) ^ 4
  have hW_W4 (x : ι) : W x ≤ W4 x := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have harg := computableInO_prod_box (computableInO_prod_box hn hm)
    (computableInO_prod_box hseed hadv)
  have harg_sz : (fun x => (encProd (encProd encUnary encUnary) (encProd encBits (encList encNat))
      ((nFn x, mFn x), (seedFn x, advFn x))).length) ≼ W := by
    obtain ⟨cn, hcn⟩ := hn_le; obtain ⟨cm, hcm⟩ := hm_le
    obtain ⟨cs, hcs⟩ := hseed_le; obtain ⟨ca, hca⟩ := hadv_sz
    refine ⟨8 * cn + 8 * cm + 8 * cs + 8 * ca + 16, fun x => ?_⟩
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    have := hcn x; have := hcm x; have := hcs x; have := hca x; nlinarith
  obtain ⟨dctx, hctx0⟩ := computableInO_comp_polyTime_box harg
    (computableInPolyTime_ctwLayerBuildCtx p q hq) harg_sz
  have hctx := hctx0.weaken
    (BigOLe.of_le fun x => linearPolyBox_mono le_rfl le_rfl (hW_W4 x) le_rfl)
    (BigOLe.of_le fun x => linearPolyBox_mono le_rfl le_rfl (hW_W4 x) le_rfl)
  obtain ⟨cn, hcn⟩ := hn_le; obtain ⟨cm, hcm⟩ := hm_le
  have hK_W (x : ι) : ctwK (nFn x) + 1 ≤ 4 * (cn + 1) * (W x + 1) := by
    unfold ctwK
    have hlog : Nat.log 2 (nFn x) ≤ nFn x := Nat.log_le_self 2 _
    have := hcn x; nlinarith
  have hW_ctw (x : ι) : ctwW p q (nFn x) ≤ (cn + 3) * (W x + 1) := by
    unfold ctwW
    have hdiv : nFn x / max 1 ⌈(nFn x : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊ ≤ nFn x := Nat.div_le_self _ _
    have h1 := hcn x
    have h2 : max 3 (nFn x / max 1 ⌈(nFn x : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊) ≤ max 3 (nFn x) :=
      max_le_max_left 3 hdiv
    exact h2.trans (max_le (by nlinarith) (by nlinarith))
  have hctx_sz : (fun x => (encLayerBuildCtx ⟨mFn x, ctwW p q (nFn x),
      (polyHashLayerList (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x)) (mFn x)
        (fieldTable (ctwL (nFn x))) (seedFn x)).reverse,
      (decodeAdviceList (mFn x) (advFn x)).reverse⟩).length) ≼ W4 :=
    ⟨2048 * (cn + cm + 4) ^ 3, fun x => by
      have h1 := encLayerBuildCtx_collection_le (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
        (mFn x) (ctwW p q (nFn x)) (fieldTable (ctwL (nFn x))) (seedFn x) (advFn x)
        (hadv_len x) (hadv_lt x)
      set C := cn + cm + 4
      have hK1 : ctwK (nFn x) + 1 + 1 ≤ 5 * C * (W x + 1) := by
        have := hK_W x; dsimp only [C]; nlinarith
      have hm1 : mFn x + 1 ≤ C * (W x + 1) := by have := hcm x; dsimp only [C]; nlinarith
      have hmsq : (mFn x + 1) ^ 2 ≤ C ^ 2 * (W x + 1) ^ 2 :=
        (Nat.pow_le_pow_left hm1 2).trans_eq (by ring)
      have hprod : (ctwK (nFn x) + 1 + 1) * (mFn x + 1) ^ 2 ≤ 5 * C ^ 3 * (W x + 1) ^ 3 :=
        (Nat.mul_le_mul hK1 hmsq).trans_eq (by ring)
      have hw1 : ctwW p q (nFn x) ≤ C * (W x + 1) := by
        have := hW_ctw x; dsimp only [C]; nlinarith
      have hpow1 : W x + 1 ≤ W4 x := Nat.le_self_pow (by decide) _
      have hpow3 : (W x + 1) ^ 3 ≤ W4 x := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hC1 : 1 ≤ C ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hC2 : C ≤ C ^ 3 := Nat.le_self_pow (by decide) _
      nlinarith⟩
  have hcnt_le : (fun x => (polyHashLayerList (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
      (mFn x) (fieldTable (ctwL (nFn x))) (seedFn x)).reverse.length *
      (2 * ctwW p q (nFn x) + 1)) ≼ W4 :=
    ⟨32 * (cn + 4) ^ 2, fun x => by
      simp only [List.length_reverse, length_polyHashLayerList]
      have h1 : ctwK (nFn x) + 1 ≤ 4 * (cn + 4) * (W x + 1) := by have := hK_W x; nlinarith
      have h2 : 2 * ctwW p q (nFn x) + 1 ≤ 3 * (cn + 4) * (W x + 1) := by
        have := hW_ctw x; nlinarith
      have h3 : (ctwK (nFn x) + 1) * (2 * ctwW p q (nFn x) + 1) ≤
          12 * (cn + 4) ^ 2 * (W x + 1) ^ 2 := (Nat.mul_le_mul h1 h2).trans_eq (by ring)
      have hsq : (W x + 1) ^ 2 ≤ W4 x := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      nlinarith⟩
  obtain ⟨d0, hpoly⟩ := computableInO_layerPolyTagged_box hctx hctx_sz hcnt_le
    (fun x lay hl => (polyHashLayerList_props _ _ _ _ _ _).2.1 lay (List.mem_reverse.mp hl))
    (fun x lay hl => (polyHashLayerList_props _ _ _ _ _ _).2.2 lay (List.mem_reverse.mp hl))
    (by
      obtain ⟨cN, hcN⟩ := hN_bound
      exact ⟨cN, fun x => by
        simp only [List.length_reverse, length_polyHashLayerList]
        exact hcN x⟩)
  have hcol := BigOLe.linearPolyBox_of_pow_width (E₁ := E) (E₂ := E) (N₁ := N) (N₂ := N)
    (W₁ := W4) (W₂ := W) (k := 4) (d := d0) (D := 4 * d0 + 1)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl W4) (by omega)
  refine ⟨4 * d0 + 1, (hpoly.weaken hcol hcol).of_enc_eq fun x => ?_⟩
  simp only [listApproxPolyFor, List.reverse_reverse]

/-! ### 6. Tagged-polynomial remapping, `dpModStep`, and matching-column summation -/

/-- Shift every variable index in a tagged `𝔽₂`-polynomial by `off`. -/
@[expose] def shiftTaggedPoly (off : ℕ) (T : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  T.map fun e => (e.1, e.2.map (· + off))

/-- Remap every variable index `j` in a tagged `𝔽₂`-polynomial to `idxMap.getD j 0`. -/
@[expose] def remapTaggedPoly (idxMap : List ℕ) (T : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  T.map fun e => (e.1, e.2.map fun j => idxMap.getD j 0)

/-- Evaluating `layerPolyCoord (remapTaggedPoly idxMap T) s` on `y : BitString m` equals evaluating
`layerPolyCoord T s` on the pulled-back vector `fun j => y ⟨idxMap[j], _⟩`, provided every monomial
index in `T` is `< idxMap.length` and every entry of `idxMap` is `< m`. -/
theorem eval_layerPolyCoord_remapTaggedPoly {m : ℕ} (idxMap : List ℕ)
    (hmap : ∀ i ∈ idxMap, i < m) (T : List (ℕ × List ℕ))
    (hT : ∀ e ∈ T, ∀ j ∈ e.2, j < idxMap.length) (s : ℕ) (y : BitString m) :
    (layerPolyCoord (remapTaggedPoly idxMap T) s).eval y =
      (layerPolyCoord T s).eval
        (fun j : Fin idxMap.length =>
          if h : idxMap[j.val] < m then y ⟨idxMap[j.val], h⟩ else false) := by
  unfold layerPolyCoord remapTaggedPoly F2Poly.eval
  rw [F2Poly.foldl_evalMonomial_eq_map, F2Poly.foldl_evalMonomial_eq_map,
    List.filter_map, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hmem := (List.mem_filter.mp he).1
  simp only [Function.comp_def, F2Poly.evalMonomial, List.all_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hjl : j < idxMap.length := hT e hmem j hj
  have him : idxMap[j]'hjl < m := hmap _ (List.getElem_mem hjl)
  simp only [hjl, ↓reduceDIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjl, Option.getD_some, him]

/-- One modular residue-DP convolution step on tagged `𝔽₂`-polynomials: combines residue `e1.1`
with digit weight `e2.1` via `(e1.1 + weight * e2.1) % p` and concatenates monomials. -/
@[expose] def dpModStep (p weight : ℕ) (dp P : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  dp.flatMap fun e1 => P.map fun e2 => ((e1.1 + weight * e2.1) % p, e1.2 ++ e2.2)

@[simp, scoped grind =]
theorem length_dpModStep (p weight : ℕ) (dp P : List (ℕ × List ℕ)) :
    (dpModStep p weight dp P).length = dp.length * P.length := by
  simp [dpModStep, List.length_flatMap]

/-- Helper expressing `bitEquiv.symm ((layerPolyCoord T a).eval y)` as a `ZMod 2` sum over `T`. -/
theorem bitEquiv_eval_layerPolyCoord {m : ℕ} (T : List (ℕ × List ℕ)) (a : ℕ) (y : BitString m) :
    bitEquiv.symm ((layerPolyCoord T a).eval y) =
      (T.map fun e => if e.1 = a then bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0).sum := by
  unfold layerPolyCoord F2Poly.eval
  rw [F2Poly.foldl_evalMonomial_eq_map, bitEquiv_symm_foldl_xor]
  induction T with
  | nil => simp
  | cons e t ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases he : e.1 = a
    · simp only [he, decide_true, List.map_cons, List.sum_cons, ↓reduceIte, ih]
    · simp only [he, decide_false, ite_false, zero_add]
      exact ih

/-- Partition a tag-weighted `ZMod 2` sum over `L` by its distinct tag values. -/
theorem sum_tagWeighted_eq_finset {m : ℕ} (L : List (ℕ × List ℕ)) (y : BitString m)
    (f : ℕ → ZMod 2) :
    (L.map fun e => f e.1 * bitEquiv.symm (F2Poly.evalMonomial y e.2)).sum =
      ∑ a ∈ (L.map Prod.fst).toFinset, f a * bitEquiv.symm ((layerPolyCoord L a).eval y) := by
  have hsplit : ∀ e ∈ L,
      f e.1 * bitEquiv.symm (F2Poly.evalMonomial y e.2) =
        ∑ a ∈ (L.map Prod.fst).toFinset,
          if e.1 = a then f a * bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0 := fun e he => by
    rw [Finset.sum_eq_single e.1]
    · simp
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) he)) h
  rw [List.map_congr_left hsplit]
  have hswap : ∀ (xs : List (ℕ × List ℕ)) (g : ℕ × List ℕ → ℕ → ZMod 2) (S : Finset ℕ),
      (xs.map fun e => ∑ a ∈ S, g e a).sum = ∑ a ∈ S, (xs.map fun e => g e a).sum := by
    intro xs g S; induction xs with
    | nil => simp
    | cons x xs' ih => simp [ih, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bitEquiv_eval_layerPolyCoord]
  have hmul : ∀ (xs : List (ℕ × List ℕ)),
      (xs.map fun e => if e.1 = a then f a * bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0).sum =
        f a * (xs.map fun e =>
          if e.1 = a then bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs' ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
      split_ifs <;> simp
  exact hmul L

/-- **Exactness of `dpModStep` over `𝔽₂`**: if `dp` represents the one-hot indicator of residue `r₀`
and `P` represents the one-hot indicator of digit sum `s₀`, then `dpModStep p weight dp P`
represents the one-hot indicator of `(r₀ + weight * s₀) % p`. -/
theorem eval_layerPolyCoord_dpModStep (p weight : ℕ) (dp P : List (ℕ × List ℕ))
    {m : ℕ} (y : BitString m) {r₀ s₀ : ℕ}
    (hdp : ∀ a, (layerPolyCoord dp a).eval y = decide (a = r₀))
    (hP : ∀ b, (layerPolyCoord P b).eval y = decide (b = s₀)) (t : ℕ) :
    (layerPolyCoord (dpModStep p weight dp P) t).eval y =
      decide (t = (r₀ + weight * s₀) % p) := by
  apply bitEquiv.symm.injective
  rw [bitEquiv_eval_layerPolyCoord]
  have hflat : ((dpModStep p weight dp P).map fun e =>
      if e.1 = t then bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0).sum =
      (dp.map fun e1 =>
        (P.map fun e2 =>
          if (e1.1 + weight * e2.1) % p = t then
            bitEquiv.symm (F2Poly.evalMonomial y e1.2) * bitEquiv.symm (F2Poly.evalMonomial y e2.2)
          else 0).sum).sum := by
    unfold dpModStep
    have hsum_flat : ∀ (xs : List (ℕ × List ℕ)) (f : ℕ × List ℕ → List (ZMod 2)),
        (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
      intro xs f; induction xs with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [List.map_flatMap, hsum_flat]
    congr 1; refine List.map_congr_left fun e1 _ => ?_
    rw [List.map_map]
    congr 1; refine List.map_congr_left fun e2 _ => ?_
    simp only [Function.comp_def, F2Poly.evalMonomial_append, ← Bool.mul_eq_and, map_mul]
  rw [hflat]
  let S1 : Finset ℕ := (dp.map Prod.fst).toFinset
  let S2 : Finset ℕ := (P.map Prod.fst).toFinset
  have hstep1 : (dp.map fun e1 =>
      (P.map fun e2 =>
        if (e1.1 + weight * e2.1) % p = t then
          bitEquiv.symm (F2Poly.evalMonomial y e1.2) * bitEquiv.symm (F2Poly.evalMonomial y e2.2)
        else 0).sum).sum =
      (dp.map fun e1 =>
        (∑ b ∈ S2,
          (if (e1.1 + weight * b) % p = t then (1 : ZMod 2) else 0) *
            bitEquiv.symm ((layerPolyCoord P b).eval y)) *
          bitEquiv.symm (F2Poly.evalMonomial y e1.2)).sum := by
    congr 1; refine List.map_congr_left fun e1 _ => ?_
    rw [← sum_tagWeighted_eq_finset P y (fun b => if (e1.1 + weight * b) % p = t then 1 else 0)]
    have h2 : ∀ (xs : List (ℕ × List ℕ)) (c : ZMod 2),
        (xs.map fun e2 => if (e1.1 + weight * e2.1) % p = t then
            c * bitEquiv.symm (F2Poly.evalMonomial y e2.2) else 0).sum =
        (xs.map fun e2 => (if (e1.1 + weight * e2.1) % p = t then (1 : ZMod 2) else 0) *
            bitEquiv.symm (F2Poly.evalMonomial y e2.2)).sum * c := by
      intro xs c; induction xs with
      | nil => simp
      | cons x xs' ih =>
        simp only [List.map_cons, List.sum_cons, ih, add_mul]
        split_ifs <;> ring
    exact h2 P (bitEquiv.symm (F2Poly.evalMonomial y e1.2))
  rw [hstep1, sum_tagWeighted_eq_finset dp y (fun a =>
    ∑ b ∈ S2, (if (a + weight * b) % p = t then (1 : ZMod 2) else 0) *
      bitEquiv.symm ((layerPolyCoord P b).eval y))]
  have hmem_of_eval : ∀ (L : List (ℕ × List ℕ)) (u : ℕ),
      (layerPolyCoord L u).eval y = true → u ∈ (L.map Prod.fst).toFinset := fun L u hu => by
    by_contra hnot
    have hz : bitEquiv.symm ((layerPolyCoord L u).eval y) = 0 := by
      rw [bitEquiv_eval_layerPolyCoord]
      have h0 : ∀ e ∈ L, (if e.1 = u then bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0) = 0 :=
        fun e he => ite_eq_right fun (h : e.1 = u) =>
          hnot (List.mem_toFinset.mpr (h ▸ List.mem_map_of_mem (f := Prod.fst) he))
      rw [List.map_congr_left h0]; simp
    rw [hu] at hz; revert hz; decide
  have hr0_mem : r₀ ∈ S1 := hmem_of_eval dp r₀ (by simp [hdp])
  have hs0_mem : s₀ ∈ S2 := hmem_of_eval P s₀ (by simp [hP])
  simp_rw [hdp, hP]
  rw [Finset.sum_eq_single r₀]
  · rw [Finset.sum_eq_single s₀]
    · by_cases heq : (r₀ + weight * s₀) % p = t
      · simp [heq]
      · simp [heq, Ne.symm heq]
    · intro b _ hne; simp [hne]
    · intro h; exact absurd hs0_mem h
  · intro a _ hne; simp [hne]
  · intro h; exact absurd hr0_mem h

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `dpModStep`. -/
theorem computableInO_dpModStep_box {ι : Type} {encIn : ι ↪ List Bool}
    {N W : ι → ℕ} {dp1 dw d1 d2 : ℕ}
    {pFn wFn : ι → ℕ} {dpFn PFn : ι → List (ℕ × List ℕ)}
    (hp : ComputableInOWithOutput pFn encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dp1)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dp1))
    (hw : ComputableInOWithOutput wFn encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dw)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) dw))
    (hdp : ComputableInOWithOutput dpFn encIn (encList (encProd encNat (encList encNat)))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1))
    (hP : ComputableInOWithOutput PFn encIn (encList (encProd encNat (encList encNat)))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2))
    (hpw_sz : (fun x => (encProd encNat encNat (pFn x, wFn x)).length) ≼ W)
    (hNsz : (fun x => (N x).size) ≼ W)
    (hdp_len : (fun x => (dpFn x).length) ≼ N)
    (hP_len : (fun x => (PFn x).length) ≼ N)
    (hprod_len : (fun x => (dpFn x).length * (PFn x).length) ≼ N)
    (hdp_mem : ∃ c, ∀ x, ∀ e ∈ dpFn x, (encProd encNat (encList encNat) e).length ≤ c * (W x + 1))
    (hP_mem : ∃ c, ∀ x, ∀ e ∈ PFn x, (encProd encNat (encList encNat) e).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => dpModStep (pFn x) (wFn x) (dpFn x) (PFn x))
      encIn (encList (encProd encNat (encList encNat)))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  let encE := encProd encNat (encList encNat)
  have hpw := computableInO_prod_box hp hw
  obtain ⟨_, htag⟩ := computableInO_streamMapWith_box hpw hdp id' hpw_sz hdp_len hdp_mem
  have htag_mem : ∃ c, ∀ x, ∀ q ∈ (dpFn x).map ((pFn x, wFn x), ·),
      (encProd (encProd encNat encNat) encE q).length ≤ c * (W x + 1) := by
    obtain ⟨c1, hc1⟩ := hpw_sz; obtain ⟨c2, hc2⟩ := hdp_mem
    refine ⟨2 * c1 + c2 + 1, fun x q hq => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    rw [length_encProd]; have := hc1 x; have := hc2 x e he; nlinarith
  have hcomb : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
        ((q.1.2.1 + q.1.1.2 * q.2.1) % q.1.1.1, q.1.2.2 ++ q.2.2))
      (encProd (encProd (encProd encNat encNat) encE) encE) encE := by polytime
  obtain ⟨d, hres⟩ := computableInO_cartProd_box ((0, 0), (0, [])) (0, []) htag hP hcomb
    hNsz (by simpa only [List.length_map] using hdp_len) hP_len
    (by simpa only [List.length_map] using hprod_len) htag_mem hP_mem
  refine ⟨d, hres.of_enc_eq fun x => congrArg (encList encE) ?_⟩
  rw [dpModStep, List.flatMap_map]

/-- Sum those entries of `cnts` whose aligned column subcube `ρ ∈ cols` satisfies `keep ρ`. -/
@[expose] def sumMatchingCounts (cols : List (List (Option Bool))) (cnts : List ℕ)
    (keep : List (Option Bool) → Bool) : ℕ :=
  (List.zipWith (fun ρ c => if keep ρ then c else 0) cols cnts).sum

/-- Exact `Fin`-indexed sum formula for `sumMatchingCounts`. -/
theorem sumMatchingCounts_eq_sum_fin {cols : List (List (Option Bool))} {cnts : List ℕ}
    (hlen : cols.length = cnts.length) (keep : List (Option Bool) → Bool) :
    sumMatchingCounts cols cnts keep =
      ∑ idx : Fin cols.length,
        if keep cols[idx.val] then cnts[idx.val]'(hlen ▸ idx.isLt) else 0 := by
  unfold sumMatchingCounts
  induction cols generalizing cnts with
  | nil => cases cnts with | nil => simp | cons _ _ => simp at hlen
  | cons ρ t ih =>
    cases cnts with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.zipWith_cons_cons, List.sum_cons, ih hlen]
      symm
      change (∑ idx : Fin (t.length + 1),
        if keep (ρ :: t)[idx.val] then
          (c :: cs)[idx.val]'(by rw [List.length_cons, ← hlen]; exact idx.isLt)
        else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rfl

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `sumMatchingCounts` with parameterized
polynomial-time predicate `keepFn`. -/
theorem computableInO_sumMatchingCounts_box {ι σ : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool}
    {E N W : ι → ℕ} {dP d1 d2 : ℕ}
    {pFn : ι → σ} {colsFn : ι → List (List (Option Bool))} {cntsFn : ι → List ℕ}
    {keepFn : σ × List (Option Bool) → Bool}
    (hP : ComputableInOWithOutput pFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dP)
      (fun x => linearPolyBox (E x) (N x) (W x) dP))
    (hcols : ComputableInOWithOutput colsFn encIn (encList (encList (encSilentOption encBool)))
      (fun x => linearPolyBox (E x) (N x) (W x) d1)
      (fun x => linearPolyBox (E x) (N x) (W x) d1))
    (hcnts : ComputableInOWithOutput cntsFn encIn (encList encNat)
      (fun x => linearPolyBox (E x) (N x) (W x) d2)
      (fun x => linearPolyBox (E x) (N x) (W x) d2))
    (hkeep : ComputableInPolyTime keepFn
      (encProd encS (encList (encSilentOption encBool))) encBool)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (hNsz : (fun x => (N x).size) ≼ W)
    (hcols_len : (fun x => (colsFn x).length) ≼ N)
    (hcnts_len : (fun x => (cntsFn x).length) ≼ N)
    (hcols_mem : ∃ c, ∀ x, ∀ ρ ∈ colsFn x,
      (encList (encSilentOption encBool) ρ).length ≤ c * (W x + 1))
    (hcnts_mem : ∃ c, ∀ x, ∀ cval ∈ cntsFn x, (encNat cval).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => sumMatchingCounts (colsFn x) (cntsFn x) (fun ρ => keepFn (pFn x, ρ)))
      encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  let encRow := encList (encSilentOption encBool)
  have hstep : ComputableInPolyTime
      (fun q : σ × (List (Option Bool) × ℕ) => if keepFn (q.1, q.2.1) then q.2.2 else 0)
      (encProd encS (encProd encRow encNat)) encNat :=
    ComputableInPolyTime.ite (hkeep.comp ((fst _ _).prod ((fst _ _).comp (snd _ _))))
      ((snd _ _).comp (snd _ _)) (const 0)
  obtain ⟨_, hzip⟩ := computableInO_zipWithPar_box hP hcols hcnts hstep
    hNsz hP_sz hcols_len hcols_mem hcnts_len hcnts_mem
  have hzip_len : (fun x => (List.zipWith (fun ρ c =>
      if keepFn (pFn x, ρ) then c else 0) (colsFn x) (cntsFn x)).length) ≼ N :=
    (BigOLe.of_le fun x => by rw [List.length_zipWith]; exact min_le_left _ _).trans hcols_len
  obtain ⟨cC, hcC⟩ := hcnts_mem
  have hzip_mem : ∃ c, ∀ x, ∀ v ∈ List.zipWith (fun ρ c =>
      if keepFn (pFn x, ρ) then c else 0) (colsFn x) (cntsFn x),
      (encNat v).length ≤ c * (W x + 1) :=
    ⟨cC + 1, fun x v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      rw [List.getElem_zipWith]
      split_ifs
      · exact (hcC x _ (List.getElem_mem (by rw [List.length_zipWith] at hj; omega))).trans
          (Nat.mul_le_mul_right _ (by omega))
      · simp⟩
  exact computableInO_streamSum_box hzip hzip_len (BigOLe.size_of_le_bound hzip_len hNsz) hzip_mem

/-! ### 7. Computable CAPP parameter schedule -/

/-- Partition size `k(n) = min n (max 1 ⌈n^(p / (20 q))⌉₊)` (`≈ n^(ε/20)`). -/
@[expose] noncomputable def ctwPartK (p q n : ℕ) : ℕ :=
  min n (max 1 ⌈(n : ℝ) ^ ((p : ℝ) / (20 * q))⌉₊)

/-- Good-column free-gate threshold `T(n) = n^2 / max 1 ⌈n^(3p / (5q))⌉₊` (`≈ n^(2 - 0.6 ε)`). -/
@[expose] noncomputable def ctwFreeT (p q n : ℕ) : ℕ :=
  n ^ 2 / max 1 ⌈(n : ℝ) ^ ((3 * p : ℝ) / (5 * q))⌉₊

/-- Base-`B` digit radix `B(n) = max 2 ⌈n^(p / (4 q))⌉₊` (`≈ n^(ε/4)`). -/
@[expose] noncomputable def ctwBaseDig (p q n : ℕ) : ℕ :=
  max 2 ⌈(n : ℝ) ^ ((p : ℝ) / (4 * q))⌉₊

/-- Polynomial-time computability of `ctwPartK`, `ctwFreeT`, and `ctwBaseDig` in unary `n`. -/
theorem computableInPolyTime_cappSchedule (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime (ctwPartK p q) encUnary encUnary ∧
    ComputableInPolyTime (ctwFreeT p q) encUnary encNat ∧
    ComputableInPolyTime (ctwBaseDig p q) encUnary encUnary := by
  have hk0 : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / (20 * q))⌉₊)
      encUnary encUnary :=
    (unary_ceil_rpow p (20 * q) (by omega)).of_enc_eq fun n => by congr 1; push_cast; rfl
  have ht0 : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((3 * p : ℝ) / (5 * q))⌉₊)
      encUnary encUnary :=
    (unary_ceil_rpow (3 * p) (5 * q) (by omega)).of_enc_eq fun n => by congr 1; push_cast; rfl
  have hb0 : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / (4 * q))⌉₊)
      encUnary encUnary :=
    (unary_ceil_rpow p (4 * q) (by omega)).of_enc_eq fun n => by congr 1; push_cast; rfl
  refine ⟨by have _ := hk0; unfold ctwPartK; polytime, ?_,
    by have _ := hb0; unfold ctwBaseDig; polytime⟩
  have hnum : ComputableInPolyTime (fun n : ℕ => n ^ 2) encUnary encNat := by
    have hnB : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := unary_to_binary
    exact (binary_mul.comp (hnB.prod hnB)).of_enc_eq fun n =>
      congrArg encNat (by dsimp only [Function.comp_def]; ring)
  have hden : ComputableInPolyTime (fun n : ℕ => max 1 ⌈(n : ℝ) ^ ((3 * p : ℝ) / (5 * q))⌉₊)
      encUnary encNat := unary_to_binary.comp (by have _ := ht0; polytime)
  exact (binary_div.comp (hnum.prod hden)).of_enc_eq fun _ => rfl

/-! ### Checked concrete non-vacuity witnesses -/

private example : baseDigits 3 2 5 = [1, 0, 1] := by decide

private example :
    let C : XorDepthTwoThrCircuit := ⟨2, [⟨[1, 0], 1⟩], ⟨[1], 1⟩, [⟨[0, 1], 1⟩], ⟨[1], 1⟩⟩
    C.satCount = 2 := by
  decide

private example :
    let C : XorSymThrCircuit := ⟨2, [⟨[1, 0], 1⟩], [false, true], [⟨[0, 1], 1⟩], [false, true]⟩
    C.satCount = 2 := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
