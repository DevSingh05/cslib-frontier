/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Asymptotic
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformBase
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform Strict-PPT Asymptotic Security of Forward Gilboa Base-VOLE

Lifts the concrete characteristic-2 Forward-Gilboa Base-VOLE protocol from
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE.lean` to uniform asymptotic families
(`GilboaVOLEFamily`) over `BitRingFamily` and `BaseOTFamily`
(`CslibFrontier/Crypto/Protocols/OT/BaseOT/Uniform.lean`,
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformBase.lean`):

1. **Uniform reductions (`gilboaWordToOTSenderDist`, `gilboaWordToOTRecvDist`,
   `gilboaWordToPRGDist`):** directly apply the concrete reductions `gilboaToOTSenderDist`,
   `gilboaToOTRecvDist`, and `gilboaToPRGDist` (with bounded-rejection slot sampling
   `ProbComp.sampleUniformInterval (F.otFam.d n) n`) and are certified uniform strict-PPT via
   `IsPPTOn` (`isPPTOn_gilboaWordToOTSenderDist`, `isPPTOn_gilboaWordToOTRecvDist`,
   `isPPTOn_gilboaWordToPRGDist`).
2. **Uniform simulators (`wordGilboaSenderSim`, `wordGilboaReceiverSim`):** word-level
   realizations proved distributionally equal to `gilboaSenderSim` and `gilboaReceiverSim` and
   certified uniform strict-PPT (`isPPTOn_wordGilboaSenderSim`, `isPPTOn_wordGilboaReceiverSim`).
3. **Asymptotic headlines (`negligible_corruptSenderAdvantage_of_randSeedOTSenderInd`,
   `negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true`):** along every
   deterministic polynomial-time input schedule `(δ, u)`, derive `Negligible` distinguishing
   advantages in the declared-transcript / declared-state comparison games from the novel
   randomized-seed Base-OT assumptions (`BaseOTFamily.RandSeedOTSenderInd`,
   `BaseOTFamily.RandSeedOTRecvInd`) and `PRG.Family.Secure` (against word-realized uniform
   strict-PPT distinguishers). An inline growing-parameter non-vacuity witness at the end of this
   file instantiates both headlines and both simulator certificates.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.encodeCorr`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.encodeSenderView`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.encodeReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedDelta`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedU`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedRecvDist`: uniform forward family and bridges.
* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.gilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.gilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.gilboaWordToPRGDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.wordGilboaSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.wordGilboaReceiverSim`: uniform forward reductions
  and word simulators.

## Main results

* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.eval_wordGilboaSenderSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.eval_wordGilboaReceiverSim_eq`: distributional
  agreement of the word simulators with `gilboaSenderSim` and `gilboaReceiverSim`.
* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_gilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_gilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_gilboaWordToPRGDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_wordGilboaSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_wordGilboaReceiverSim`: uniform strict-PPT
  certificates for all three forward reductions and both simulators.
* `GilboaVOLEFamily.negligible_corruptSenderAdvantage_of_randSeedOTSenderInd`,
  `GilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true`:
  uniform asymptotic Forward-Gilboa Base-VOLE security headlines.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-- Uniform asymptotic Forward-Gilboa Base-VOLE family over a characteristic-2 `BitRingFamily`,
a growing `BaseOTFamily`, and a word-realized PRG family `G`. -/
structure GilboaVOLEFamily where
  /-- Growing characteristic-2 dyadic ring family. -/
  R : BitRingFamily
  /-- Characteristic-2 proof at every parameter `n`. -/
  [charTwo : ∀ n, CharP (R.Carrier n) 2]
  /-- PRG seed / OT message type family. -/
  Seed : ℕ → Type
  /-- Finiteness of `Seed n`. -/
  [seedFintype : ∀ n, Fintype (Seed n)]
  /-- Seed bit-length at parameter `n`. -/
  seedLen : ℕ → ℕ
  /-- Canonical bijection `Seed n ≃ BitString (seedLen n)`. -/
  seedEquiv : ∀ n, Seed n ≃ BitString (seedLen n)
  /-- Batch Base-OT family over `Seed n`. -/
  otFam : BaseOTFamily Seed seedLen seedEquiv
  /-- VOLE length `t n`. -/
  t : ℕ → ℕ
  /-- Bit-basis vector `pow2 n : Fin (d n) → R.Carrier n`. -/
  pow2 : ∀ n, Fin (otFam.d n) → R.Carrier n
  /-- Word-level basis list matching `pow2 n`. -/
  wordPow2 : ℕ → List (List Bool)
  /-- Agreement of `wordPow2` with `pow2`. -/
  wordPow2_eq : ∀ n, wordPow2 n = R.encodeVec n (pow2 n)
  /-- PRG family mapping `Seed n` to `Fin (t n) → R.Carrier n`. -/
  G : PRG.Family Seed (fun n => Fin (t n) → R.Carrier n)
  /-- Word-level PRG evaluation on canonical seed words. -/
  wordG : ℕ → List Bool → List (List Bool)
  /-- Agreement of `wordG` with `G`. -/
  wordG_eq : ∀ n (s : Seed n),
    wordG n (List.ofFn (seedEquiv n s)) = R.encodeVec n (G n s)

attribute [instance] GilboaVOLEFamily.charTwo GilboaVOLEFamily.seedFintype

namespace GilboaVOLEFamily

/-- `F.Seed n` is nonempty at every parameter `n`, via `F.seedEquiv n`. -/
instance instNonemptySeed (F : GilboaVOLEFamily) (n : ℕ) : Nonempty (F.Seed n) :=
  ⟨(F.seedEquiv n).symm 0⟩

/-- Uniform strict-PPT efficiency bundle for a `GilboaVOLEFamily`. -/
structure IsEfficient (F : GilboaVOLEFamily) : Prop where
  /-- Ring arithmetic is polynomial-time. -/
  ring : F.R.IsEfficient
  /-- Base-OT family is uniform strict-PPT. -/
  ot : F.otFam.IsEfficient
  /-- `t` is unary-polytime computable. -/
  t : ComputableInPolyTime F.t encUnary encUnary
  /-- `wordPow2` is polytime computable. -/
  wordPow2 : ComputableInPolyTime F.wordPow2 encUnary (encList encBits)
  /-- `wordG` is polytime computable. -/
  wordG : ComputableInPolyTime (fun p : ℕ × List Bool => F.wordG p.1 p.2)
    (encProd encUnary encBits) (encList encBits)

/-- Encode a typed `VOLECorrelation` into `WordVOLECorr`. -/
@[expose] def encodeCorr (F : GilboaVOLEFamily) (n : ℕ)
    (c : VOLECorrelation (F.R.Carrier n) (F.t n)) : WordVOLECorr :=
  ⟨F.R.encodeVec n c.u, F.R.encodeVec n c.v, F.R.encodeElem n c.delta, F.R.encodeVec n c.w⟩

/-- Encode a typed `GilboaSenderView` into `WordGilboaSenderView`. -/
@[expose] def encodeSenderView (F : GilboaVOLEFamily) (n : ℕ)
    (v : GilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool)) :
    WordGilboaSenderView :=
  ⟨F.R.encodeVec n v.u, F.otFam.encodePairs n v.otPairs, v.trOT, F.R.encodeVec n v.v⟩

/-- Encode a typed `GilboaReceiverView` into `WordGilboaReceiverView`. -/
@[expose] def encodeReceiverView (F : GilboaVOLEFamily) (n : ℕ)
    (v : GilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool)) :
    WordGilboaReceiverView :=
  ⟨List.ofFn v.deltaBits, List.ofFn fun i => List.ofFn (F.seedEquiv n (v.otChosen i)),
    v.trOT, List.ofFn fun i => F.R.encodeVec n (v.cw i), F.R.encodeVec n v.w⟩

/-- Typed choice bits decoded from a word schedule `δ : ℕ → List Bool`. -/
@[expose] def typedDelta (F : GilboaVOLEFamily) (δ : ℕ → List Bool) (n : ℕ) :
    Fin (F.otFam.d n) → Bool :=
  fun i => (δ n).getD i.val false

/-- Typed sender vector decoded from a word schedule `u : ℕ → List (List Bool)`. -/
@[expose] def typedU (F : GilboaVOLEFamily) (u : ℕ → List (List Bool)) (n : ℕ) :
    Fin (F.t n) → F.R.Carrier n :=
  F.R.decodeVec n (F.t n) (u n)

/-- Bridge from a word-level sender distinguisher `D` to a typed `GilboaBaseVOLE` distinguisher. -/
@[expose] def typedSenderDist (F : GilboaVOLEFamily)
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool) (n : ℕ) :
    GilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool) ×
      VOLECorrelation (F.R.Carrier n) (F.t n) → ProbComp Bool :=
  fun p => D n (F.encodeSenderView n p.1, F.encodeCorr n p.2)

/-- Bridge from a word-level receiver distinguisher `D` to a typed `GilboaBaseVOLE` distinguisher.
-/
@[expose] def typedRecvDist (F : GilboaVOLEFamily)
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool) (n : ℕ) :
    VOLECorrelation (F.R.Carrier n) (F.t n) ×
      GilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool) →
      ProbComp Bool :=
  fun p => D n (F.encodeCorr n p.1, F.encodeReceiverView n p.2)

/-- Uniform corrupted-Sender OT reduction directly applying `gilboaToOTSenderDist`. -/
@[expose] def gilboaWordToOTSenderDist (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (chal : WordOTSenderChal) : ProbComp Bool :=
  gilboaToOTSenderDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
    (F.typedSenderDist D n) (F.otFam.decodePairs n chal.m)
    (chal.trS, F.otFam.decodeMsgs n chal.chosen)

/-- Uniform corrupted-Receiver OT reduction directly applying `gilboaToOTRecvDist`. -/
@[expose] def gilboaWordToOTRecvDist (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordOTRecvChal) : ProbComp Bool :=
  gilboaToOTRecvDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
    (F.typedRecvDist D n) (F.otFam.decodePairs n chal.m)
    (F.otFam.decodeMsgs n chal.chosen, chal.trR)

/-- Uniform randomized-index PRG reduction directly applying `gilboaToPRGDist` at a slot drawn by
`ProbComp.sampleUniformInterval (F.otFam.d n) n`. -/
@[expose] noncomputable def gilboaWordToPRGDist (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (vWord : List (List Bool)) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (F.otFam.d n) n
  match j? with
  | none => pure false
  | some j =>
    if hj : j < F.otFam.d n then
      gilboaToPRGDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
        (F.otFam.simOTR n) (F.typedRecvDist D n) ⟨j, hj⟩ (F.R.decodeVec n (F.t n) vWord)
    else pure false

private def wordGilboaComputeV (F : GilboaVOLEFamily) (n : ℕ) (k : List WordMsgPair) :
    List (List Bool) :=
  let evals := (List.range (F.otFam.d n)).map fun i => F.wordG n (k.getD i ⟨[], []⟩).m0
  (List.range (F.t n)).map fun j =>
    F.R.wordSum n (evals.map fun row => row.getD j (F.R.wordZero n))

private def wordGilboaCW (F : GilboaVOLEFamily) (n : ℕ) (k : List WordMsgPair)
    (u : List (List Bool)) : List (List (List Bool)) :=
  let pow2W := F.wordPow2 n
  (List.range (F.otFam.d n)).map fun i =>
    let pair := k.getD i ⟨[], []⟩
    let g0 := F.wordG n pair.m0
    let g1 := F.wordG n pair.m1
    let p2i := pow2W.getD i (F.R.wordZero n)
    (List.range (F.t n)).map fun j =>
      F.R.wordAdd n (F.R.wordAdd n (g0.getD j (F.R.wordZero n)) (g1.getD j (F.R.wordZero n)))
        (F.R.wordMul n p2i (u.getD j (F.R.wordZero n)))

private def wordGilboaComputeW (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (chosen : List (List Bool)) (cw : List (List (List Bool))) : List (List Bool) :=
  let evals := (List.range (F.otFam.d n)).map fun i => F.wordG n (chosen.getD i [])
  (List.range (F.t n)).map fun j =>
    F.R.wordSum n ((List.range (F.otFam.d n)).map fun i =>
      let gi := (evals.getD i []).getD j (F.R.wordZero n)
      if δ.getD i false then F.R.wordAdd n gi ((cw.getD i []).getD j (F.R.wordZero n)) else gi)

private def wordGilboaSimCWStarRow (F : GilboaVOLEFamily) (n iStar : ℕ) (δ : List Bool)
    (evals : List (List (List Bool))) (w : List (List Bool)) (cwRand : List (List (List Bool))) :
    List (List Bool) :=
  (List.range (F.t n)).map fun j =>
    let rest := F.R.wordSum n ((List.range (F.otFam.d n)).map fun r =>
      let gr := (evals.getD r []).getD j (F.R.wordZero n)
      if r = iStar then gr
      else if δ.getD r false then
        F.R.wordAdd n gr ((cwRand.getD r []).getD j (F.R.wordZero n))
      else gr)
    F.R.wordAdd n (w.getD j (F.R.wordZero n)) rest

private def wordGilboaSimCW (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (kAct : List (List Bool)) (w : List (List Bool)) (cwRand : List (List (List Bool))) :
    List (List (List Bool)) :=
  ((List.range (F.otFam.d n)).find? fun i => δ.getD i false).elim cwRand fun iStar =>
    let evals := (List.range (F.otFam.d n)).map fun i => F.wordG n (kAct.getD i [])
    let starRow := wordGilboaSimCWStarRow F n iStar δ evals w cwRand
    (List.range (F.otFam.d n)).map fun i => if i = iStar then starRow else cwRand.getD i []

/-- Word-level corrupted VOLE-Sender simulator matching `gilboaSenderSim`. -/
noncomputable def wordGilboaSenderSim (F : GilboaVOLEFamily) (n : ℕ) (u : List (List Bool)) :
    ProbComp WordGilboaSenderView := do
  let k ← (List.range (F.otFam.d n)).mapM fun _ => do
    let s0 ← BitString.sampleList (F.seedLen n)
    let s1 ← BitString.sampleList (F.seedLen n)
    return WordMsgPair.mk s0 s1
  let trS ← F.otFam.wordSimOTS n k
  return ⟨F.R.wordCanonVec n (F.t n) u, k, trS, wordGilboaComputeV F n k⟩

/-- Word-level corrupted VOLE-Receiver simulator matching `gilboaReceiverSim`. -/
noncomputable def wordGilboaReceiverSim (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (w : List (List Bool)) : ProbComp WordGilboaReceiverView := do
  let kAct ← (List.range (F.otFam.d n)).mapM fun _ => BitString.sampleList (F.seedLen n)
  let δCanon := wordCanonBits (F.otFam.d n) δ
  let trR ← F.otFam.wordSimOTR n δCanon kAct
  let cwRand ← (List.range (F.otFam.d n)).mapM fun _ =>
    (List.range (F.t n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)
  let wCanon := F.R.wordCanonVec n (F.t n) w
  return ⟨δCanon, kAct, trR, wordGilboaSimCW F n δCanon kAct wCanon cwRand, wCanon⟩

private def wordGilboaHybCW (F : GilboaVOLEFamily) (n : ℕ) (uCanon : List (List Bool))
    (actEvals oppVecs : List (List (List Bool))) : List (List (List Bool)) :=
  let pow2W := F.wordPow2 n
  (List.range (F.otFam.d n)).map fun i =>
    let ai := actEvals.getD i []
    let oi := oppVecs.getD i []
    let p2i := pow2W.getD i (F.R.wordZero n)
    (List.range (F.t n)).map fun j =>
      F.R.wordAdd n (F.R.wordAdd n (ai.getD j (F.R.wordZero n)) (oi.getD j (F.R.wordZero n)))
        (F.R.wordMul n p2i (uCanon.getD j (F.R.wordZero n)))

private def wordGilboaHybV (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (actEvals oppVecs : List (List (List Bool))) : List (List Bool) :=
  (List.range (F.t n)).map fun j =>
    F.R.wordSum n ((List.range (F.otFam.d n)).map fun i =>
      if δ.getD i false then (oppVecs.getD i []).getD j (F.R.wordZero n)
      else (actEvals.getD i []).getD j (F.R.wordZero n))

private def wordGilboaHybOut (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (u : List (List Bool)) (kAct : List (List Bool)) (trR : List Bool)
    (oppVecs : List (List (List Bool))) : WordVOLECorr × WordGilboaReceiverView :=
  let δCanon := wordCanonBits (F.otFam.d n) δ
  let uCanon := F.R.wordCanonVec n (F.t n) u
  let actEvals := (List.range (F.otFam.d n)).map fun i => F.wordG n (kAct.getD i [])
  let cw := wordGilboaHybCW F n uCanon actEvals oppVecs
  let v := wordGilboaHybV F n δCanon actEvals oppVecs
  let w := wordGilboaComputeW F n δCanon kAct cw
  (⟨uCanon, v, F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) δCanon, w⟩,
    ⟨δCanon, kAct, trR, cw, w⟩)

private def wordGilboaOTSenderReduction (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool))
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (chal : WordOTSenderChal) : ProbComp Bool :=
  let kCanon := F.otFam.wordCanonPairs n chal.m
  let chosenCanon := F.otFam.wordCanonMsgs n chal.chosen
  let uCanon := F.R.wordCanonVec n (F.t n) (u n)
  let δCanon := wordCanonBits (F.otFam.d n) (δ n)
  let v := wordGilboaComputeV F n kCanon
  let cw := wordGilboaCW F n kCanon uCanon
  let w := wordGilboaComputeW F n δCanon chosenCanon cw
  D n (⟨uCanon, kCanon, chal.trS, v⟩,
    ⟨uCanon, v, F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) δCanon, w⟩)

private def wordGilboaOTRecvReduction (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordOTRecvChal) : ProbComp Bool :=
  let kCanon := F.otFam.wordCanonPairs n chal.m
  let chosenCanon := F.otFam.wordCanonMsgs n chal.chosen
  let uCanon := F.R.wordCanonVec n (F.t n) (u n)
  let δCanon := wordCanonBits (F.otFam.d n) (δ n)
  let v := wordGilboaComputeV F n kCanon
  let cw := wordGilboaCW F n kCanon uCanon
  let w := wordGilboaComputeW F n δCanon chosenCanon cw
  D n (⟨uCanon, v, F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) δCanon, w⟩,
    ⟨δCanon, chosenCanon, chal.trR, cw, w⟩)

private noncomputable def wordGilboaPRGBranch (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (vWord : List (List Bool)) (j : ℕ) : ProbComp Bool := do
  let kAct ← (List.range (F.otFam.d n)).mapM fun _ => BitString.sampleList (F.seedLen n)
  let δCanon := wordCanonBits (F.otFam.d n) (δ n)
  let trR ← F.otFam.wordSimOTR n δCanon kAct
  let vCanon := F.R.wordCanonVec n (F.t n) vWord
  let oppVecs ← (List.range (F.otFam.d n)).mapM fun i =>
    if i < j then
      (List.range (F.t n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)
    else if i = j then
      pure vCanon
    else do
      let s ← BitString.sampleList (F.seedLen n)
      return F.wordG n s
  D n (wordGilboaHybOut F n δCanon (u n) kAct trR oppVecs)

private noncomputable def wordGilboaPRGReduction (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (vWord : List (List Bool)) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (F.otFam.d n) n
  match j? with
  | none => pure false
  | some j => if j < F.otFam.d n then wordGilboaPRGBranch F δ u D n vWord j else pure false

private theorem wordGilboaComputeV_eq (F : GilboaVOLEFamily) (n : ℕ)
    (k : Fin (F.otFam.d n) → Bool → F.Seed n) :
    wordGilboaComputeV F n (F.otFam.encodePairs n k) =
      F.R.encodeVec n (gilboaComputeV (F.G n) k) := by
  apply List.ext_getElem (by simp [wordGilboaComputeV, BitRingFamily.encodeVec])
  intro j hj _
  simp only [wordGilboaComputeV, List.length_map, List.length_range] at hj
  simp only [wordGilboaComputeV, BitRingFamily.encodeVec, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  have hcol :
      (((List.range (F.otFam.d n)).map fun i =>
          F.wordG n ((F.otFam.encodePairs n k).getD i ⟨[], []⟩).m0).map
        fun row => row.getD j (F.R.wordZero n)) =
      F.R.encodeVec n (fun i : Fin (F.otFam.d n) => F.G n (k i false) ⟨j, hj⟩) := by
    apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, BaseOTFamily.encodePairs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some,
      F.wordG_eq, BitRingFamily.encodeVec, hj, List.getElem_ofFn]
  rw [hcol, F.R.wordSum_encodeVec]
  rfl

private theorem wordGilboaCW_eq (F : GilboaVOLEFamily) (n : ℕ)
    (k : Fin (F.otFam.d n) → Bool → F.Seed n) (u : Fin (F.t n) → F.R.Carrier n) :
    wordGilboaCW F n (F.otFam.encodePairs n k) (F.R.encodeVec n u) =
      List.ofFn fun i => F.R.encodeVec n (gilboaCorrectionWords (F.pow2 n) (F.G n) k u i) := by
  apply List.ext_getElem (by simp [wordGilboaCW])
  intro i hi _
  simp only [wordGilboaCW, List.length_map, List.length_range] at hi
  simp only [wordGilboaCW, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range, BaseOTFamily.encodePairs,
    F.wordPow2_eq, BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    hi, hj, ↓reduceDIte, Option.getD_some, F.wordG_eq, List.getElem_ofFn,
    BitRingFamily.encodeElem, F.R.wordAdd_eq, F.R.wordMul_eq, gilboaCorrectionWords]

private theorem wordGilboaComputeW_eq (F : GilboaVOLEFamily) (n : ℕ)
    (δ : Fin (F.otFam.d n) → Bool) (chosen : Fin (F.otFam.d n) → F.Seed n)
    (cw : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaComputeW F n (List.ofFn δ)
      (List.ofFn fun i => List.ofFn (F.seedEquiv n (chosen i)))
      (List.ofFn fun i => F.R.encodeVec n (cw i)) =
      F.R.encodeVec n (gilboaComputeW (F.G n) δ chosen cw) := by
  apply List.ext_getElem (by simp [wordGilboaComputeW, BitRingFamily.encodeVec])
  intro j hj _
  simp only [wordGilboaComputeW, List.length_map, List.length_range] at hj
  conv_lhs => simp only [wordGilboaComputeW, List.getElem_map, List.getElem_range]
  conv_rhs => simp only [BitRingFamily.encodeVec, List.getElem_ofFn]
  have hcol :
      ((List.range (F.otFam.d n)).map fun i =>
        let gi := (((List.range (F.otFam.d n)).map fun r =>
          F.wordG n ((List.ofFn fun l =>
            List.ofFn (F.seedEquiv n (chosen l))).getD r [])).getD i
          []).getD j (F.R.wordZero n)
        if (List.ofFn δ).getD i false then
          F.R.wordAdd n gi (((List.ofFn fun l => F.R.encodeVec n (cw l)).getD i []).getD j
            (F.R.wordZero n))
        else gi) =
      F.R.encodeVec n (fun i : Fin (F.otFam.d n) =>
        F.G n (chosen i) ⟨j, hj⟩ + if δ i then cw i ⟨j, hj⟩ else 0) := by
    apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_ofFn, hi,
      ↓reduceDIte, Option.getD_some, F.wordG_eq, BitRingFamily.encodeVec, hj, List.getElem_ofFn]
    cases δ ⟨i, hi⟩ <;> simp [BitRingFamily.encodeElem, F.R.wordAdd_eq]
  rw [hcol, F.R.wordSum_encodeVec]
  rfl

private theorem find?_range_eq_find?_finRange {d : ℕ} (δ : Fin d → Bool) :
    ((List.range d).find? fun i => (List.ofFn δ).getD i false) =
      ((List.finRange d).find? fun i => δ i).map Fin.val := by
  have hrg : List.range d = (List.finRange d).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hrg, List.find?_map]
  have heq : (fun i : Fin d => (List.ofFn δ).getD i.val false) = δ := by
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  simp only [Function.comp_def]
  rw [heq]

private theorem wordGilboaSimCWStarRow_eq (F : GilboaVOLEFamily) (n : ℕ)
    (iStar : Fin (F.otFam.d n)) (δ : Fin (F.otFam.d n) → Bool)
    (kAct : Fin (F.otFam.d n) → F.Seed n) (w : Fin (F.t n) → F.R.Carrier n)
    (cwRand : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaSimCWStarRow F n iStar.val (List.ofFn δ)
      ((List.range (F.otFam.d n)).map fun l =>
        F.wordG n ((List.ofFn fun m => List.ofFn (F.seedEquiv n (kAct m))).getD l []))
      (F.R.encodeVec n w) (List.ofFn fun l => F.R.encodeVec n (cwRand l)) =
      F.R.encodeVec n (fun j => w j + (∑ l : Fin (F.otFam.d n), F.G n (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, if δ l then cwRand l j else 0) := by
  apply List.ext_getElem (by simp [wordGilboaSimCWStarRow, BitRingFamily.encodeVec])
  intro j hj _
  simp only [wordGilboaSimCWStarRow, List.length_map, List.length_range] at hj
  conv_lhs => simp only [wordGilboaSimCWStarRow, List.getElem_map, List.getElem_range]
  conv_rhs => simp only [BitRingFamily.encodeVec, List.getElem_ofFn]
  have hwj : (F.R.encodeVec n w).getD j (F.R.wordZero n) = F.R.encodeElem n (w ⟨j, hj⟩) := by
    simp [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, hj]
  have hcol :
      ((List.range (F.otFam.d n)).map fun r =>
        let gr := (((List.range (F.otFam.d n)).map fun l =>
          F.wordG n ((List.ofFn fun m => List.ofFn (F.seedEquiv n (kAct m))).getD l [])).getD r
          []).getD j (F.R.wordZero n)
        if r = iStar.val then gr
        else if (List.ofFn δ).getD r false then
          F.R.wordAdd n gr (((List.ofFn fun l => F.R.encodeVec n (cwRand l)).getD r []).getD j
            (F.R.wordZero n))
        else gr) =
      F.R.encodeVec n (fun r : Fin (F.otFam.d n) =>
        if r = iStar then F.G n (kAct r) ⟨j, hj⟩
        else F.G n (kAct r) ⟨j, hj⟩ + if δ r then cwRand r ⟨j, hj⟩ else 0) := by
    apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
    intro r hr _
    simp only [List.length_map, List.length_range] at hr
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hr, Option.map_some, List.getElem?_ofFn, hr,
      ↓reduceDIte, Option.getD_some, F.wordG_eq, BitRingFamily.encodeVec, hj, List.getElem_ofFn]
    by_cases hri : r = iStar.val
    · have hr' : (⟨r, hr⟩ : Fin (F.otFam.d n)) = iStar := Fin.ext hri
      simp [hri]
    · have hr' : (⟨r, hr⟩ : Fin (F.otFam.d n)) ≠ iStar := fun h => hri (congrArg Fin.val h)
      cases δ ⟨r, hr⟩ <;> simp [hri, hr', BitRingFamily.encodeElem, F.R.wordAdd_eq]
  rw [hwj, hcol, F.R.wordSum_encodeVec]
  simp only [BitRingFamily.encodeElem, F.R.wordAdd_eq]
  congr 1
  have hsum : (∑ r : Fin (F.otFam.d n),
      if r = iStar then F.G n (kAct r) ⟨j, hj⟩
      else F.G n (kAct r) ⟨j, hj⟩ + if δ r then cwRand r ⟨j, hj⟩ else 0) =
      (∑ l : Fin (F.otFam.d n), F.G n (kAct l) ⟨j, hj⟩) +
        ∑ l ∈ Finset.univ.erase iStar, if δ l then cwRand l ⟨j, hj⟩ else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar),
      ← Finset.add_sum_erase Finset.univ (fun l => F.G n (kAct l) ⟨j, hj⟩) (Finset.mem_univ iStar)]
    simp only [↓reduceIte, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
  rw [hsum, add_assoc]

private theorem wordGilboaSimCW_eq (F : GilboaVOLEFamily) (n : ℕ)
    (δ : Fin (F.otFam.d n) → Bool) (kAct : Fin (F.otFam.d n) → F.Seed n)
    (w : Fin (F.t n) → F.R.Carrier n) (cwRand : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaSimCW F n (List.ofFn δ)
      (List.ofFn fun i => List.ofFn (F.seedEquiv n (kAct i)))
      (F.R.encodeVec n w) (List.ofFn fun i => F.R.encodeVec n (cwRand i)) =
      List.ofFn fun i => F.R.encodeVec n (gilboaSimCW (F.G n) δ kAct w cwRand i) := by
  unfold wordGilboaSimCW gilboaSimCW
  rw [find?_range_eq_find?_finRange]
  cases hfind : (List.finRange (F.otFam.d n)).find? fun i => δ i with
  | none => rfl
  | some iStar =>
    simp only [Option.map_some, Option.elim_some]
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    by_cases hEq : i = iStar.val
    · have hi' : (⟨i, hi⟩ : Fin (F.otFam.d n)) = iStar := Fin.ext hEq
      simp only [hEq, ↓reduceIte]
      exact wordGilboaSimCWStarRow_eq F n iStar δ kAct w cwRand
    · have hi' : (⟨i, hi⟩ : Fin (F.otFam.d n)) ≠ iStar := fun h => hEq (congrArg Fin.val h)
      simp [hEq, hi', List.getD_eq_getElem?_getD, hi]

private theorem wordGilboaHybCW_eq (F : GilboaVOLEFamily) (n : ℕ)
    (u : Fin (F.t n) → F.R.Carrier n) (kAct : Fin (F.otFam.d n) → F.Seed n)
    (oppVecs : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaHybCW F n (F.R.encodeVec n u)
      ((List.range (F.otFam.d n)).map fun r =>
        F.wordG n ((List.ofFn fun l => List.ofFn (F.seedEquiv n (kAct l))).getD r []))
      (List.ofFn fun l => F.R.encodeVec n (oppVecs l)) =
      List.ofFn fun i => F.R.encodeVec n (fun j =>
        F.G n (kAct i) j + oppVecs i j + F.pow2 n i * u j) := by
  apply List.ext_getElem (by simp [wordGilboaHybCW])
  intro i hi _
  simp only [wordGilboaHybCW, List.length_map, List.length_range] at hi
  simp only [wordGilboaHybCW, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_ofFn, hi, hj,
    ↓reduceDIte, Option.getD_some, F.wordG_eq, F.wordPow2_eq, BitRingFamily.encodeVec,
    List.getElem_ofFn, BitRingFamily.encodeElem, F.R.wordAdd_eq, F.R.wordMul_eq]

private theorem wordGilboaHybV_eq (F : GilboaVOLEFamily) (n : ℕ)
    (δ : Fin (F.otFam.d n) → Bool) (kAct : Fin (F.otFam.d n) → F.Seed n)
    (oppVecs : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaHybV F n (List.ofFn δ)
      ((List.range (F.otFam.d n)).map fun r =>
        F.wordG n ((List.ofFn fun l => List.ofFn (F.seedEquiv n (kAct l))).getD r []))
      (List.ofFn fun l => F.R.encodeVec n (oppVecs l)) =
      F.R.encodeVec n (fun j => ∑ i : Fin (F.otFam.d n),
        if δ i then oppVecs i j else F.G n (kAct i) j) := by
  apply List.ext_getElem (by simp [wordGilboaHybV, BitRingFamily.encodeVec])
  intro j hj _
  simp only [wordGilboaHybV, List.length_map, List.length_range] at hj
  conv_lhs => simp only [wordGilboaHybV, List.getElem_map, List.getElem_range]
  conv_rhs => simp only [BitRingFamily.encodeVec, List.getElem_ofFn]
  have hcol :
      ((List.range (F.otFam.d n)).map fun i =>
        if (List.ofFn δ).getD i false then
          ((List.ofFn fun l => F.R.encodeVec n (oppVecs l)).getD i []).getD j (F.R.wordZero n)
        else
          (((List.range (F.otFam.d n)).map fun r =>
            F.wordG n ((List.ofFn fun l =>
              List.ofFn (F.seedEquiv n (kAct l))).getD r [])).getD i
            []).getD j (F.R.wordZero n)) =
      F.R.encodeVec n (fun i : Fin (F.otFam.d n) =>
        if δ i then oppVecs i ⟨j, hj⟩ else F.G n (kAct i) ⟨j, hj⟩) := by
    apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_ofFn, hi, hj,
      ↓reduceDIte, Option.getD_some, F.wordG_eq, BitRingFamily.encodeVec, List.getElem_ofFn]
    cases δ ⟨i, hi⟩ <;> rfl
  rw [hcol, F.R.wordSum_encodeVec]

private theorem wordGilboaHybOut_eq (F : GilboaVOLEFamily) (n : ℕ)
    (δ : Fin (F.otFam.d n) → Bool) (u : Fin (F.t n) → F.R.Carrier n)
    (kAct : Fin (F.otFam.d n) → F.Seed n) (trR : List Bool)
    (oppVecs : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaHybOut F n (List.ofFn δ) (F.R.encodeVec n u)
      (List.ofFn fun i => List.ofFn (F.seedEquiv n (kAct i))) trR
      (List.ofFn fun i => F.R.encodeVec n (oppVecs i)) =
    let h := gilboaHybOut (F.pow2 n) (F.G n) δ u kAct trR oppVecs
    (F.encodeCorr n h.1, F.encodeReceiverView n h.2) := by
  unfold wordGilboaHybOut gilboaHybOut encodeCorr encodeReceiverView
  dsimp only
  rw [wordCanonBits_ofFn, F.R.wordCanonVec_encodeVec, wordGilboaHybCW_eq, wordGilboaHybV_eq,
    wordGilboaComputeW_eq, F.wordPow2_eq, F.R.wordToDelta_eq]
  have hv : (fun j => ∑ i : Fin (F.otFam.d n), if δ i then oppVecs i j else F.G n (kAct i) j) =
      fun j => gilboaComputeW (F.G n) δ kAct
        (fun i j => F.G n (kAct i) j + oppVecs i j + F.pow2 n i * u j) j +
        u j * toDelta (F.pow2 n) δ := by
    funext j
    simp only [gilboaComputeW, toDelta, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases δ i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    linear_combination -CharTwo.add_self_eq_zero (F.G n (kAct i) j) -
      CharTwo.add_self_eq_zero (F.pow2 n i * u j)
  rw [hv]

private theorem eval_wordGilboaOTSenderReduction_eq (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (chal : WordOTSenderChal) :
    ProbComp.eval (wordGilboaOTSenderReduction F δ u D n chal) =
      ProbComp.eval (F.gilboaWordToOTSenderDist δ u D n chal) := by
  unfold wordGilboaOTSenderReduction gilboaWordToOTSenderDist gilboaToOTSenderDist
    typedSenderDist encodeSenderView encodeCorr
  dsimp only
  rw [F.otFam.wordCanonPairs_eq, F.otFam.wordCanonMsgs_eq, F.R.wordCanonVec_eq, wordCanonBits_eq,
    wordGilboaComputeV_eq, wordGilboaCW_eq, wordGilboaComputeW_eq, F.wordPow2_eq,
    F.R.wordToDelta_eq]
  rfl

private theorem eval_wordGilboaOTRecvReduction_eq (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordOTRecvChal) :
    ProbComp.eval (wordGilboaOTRecvReduction F δ u D n chal) =
      ProbComp.eval (F.gilboaWordToOTRecvDist δ u D n chal) := by
  unfold wordGilboaOTRecvReduction gilboaWordToOTRecvDist gilboaToOTRecvDist
    typedRecvDist encodeReceiverView encodeCorr
  dsimp only
  rw [F.otFam.wordCanonPairs_eq, F.otFam.wordCanonMsgs_eq, F.R.wordCanonVec_eq, wordCanonBits_eq,
    wordGilboaComputeV_eq, wordGilboaCW_eq, wordGilboaComputeW_eq, F.wordPow2_eq,
    F.R.wordToDelta_eq]
  rfl

private theorem eval_wordGilboaPRG_realSlot (F : GilboaVOLEFamily) (n : ℕ) :
    ProbComp.eval (do
      let s ← BitString.sampleList (F.seedLen n)
      return F.wordG n s) =
      (ProbComp.eval (F.G n <$> ProbComp.uniform (F.Seed n))).map (F.R.encodeVec n) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform,
    PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [show (fun x => PMF.pure (F.wordG n (List.ofFn x))) =
      PMF.pure ∘ (fun x => F.wordG n (List.ofFn x)) from rfl, PMF.bind_pure_comp]
  relabel_uniform (F.seedEquiv n) with s
  simp [F.wordG_eq]

private theorem eval_wordGilboaPRGReduction_eq (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (vWord : List (List Bool)) :
    ProbComp.eval (wordGilboaPRGReduction F δ u D n vWord) =
      ProbComp.eval (F.gilboaWordToPRGDist δ u D n vWord) := by
  unfold wordGilboaPRGReduction wordGilboaPRGBranch gilboaWordToPRGDist
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun j? => ?_)
  cases j? with
  | none => rfl
  | some j =>
    by_cases hj : j < F.otFam.d n
    · simp only [hj, ↓reduceIte, ↓reduceDIte, gilboaToPRGDist, ProbComp.eval_bind]
      rw [F.otFam.eval_sampleMsgs_eq_uniform, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun kAct => ?_)
      dsimp only [Function.comp_def]
      rw [wordCanonBits_eq]
      change (ProbComp.eval (F.otFam.wordSimOTR n (List.ofFn (F.typedDelta δ n)) _)).bind _ = _
      rw [F.otFam.eval_wordSimOTR_eq]
      refine congrArg (PMF.bind _) (funext fun trR => ?_)
      let realS := fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n)
      let idealS := fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
      have hopp := Game.eval_mapM_range_hybrid_eq_pi_update hj
        (wSim := fun _ => (List.range (F.t n)).mapM fun _ => BitString.sampleList (F.R.bitLen n))
        (wChal := fun _ => pure (F.R.wordCanonVec n (F.t n) vWord))
        (wReal := fun _ => do
          let s ← BitString.sampleList (F.seedLen n)
          return F.wordG n s)
        (tReal := realS) (tSim := idealS)
        (tChal := pure (F.R.decodeVec n (F.t n) vWord))
        (enc := F.R.encodeVec n)
        (hSim := fun _ => F.R.eval_sampleVec_eq_uniform n (F.t n))
        (hChal := by simp only [F.R.wordCanonVec_eq, ProbComp.eval_pure, PMF.pure_map])
        (hReal := fun _ => eval_wordGilboaPRG_realSlot F n)
      rw [hopp, PMF.bind_map]
      have hslot := Game.eval_piSlotDistinguisher realS idealS
        (fun opp => F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n)
          (F.typedU u n) kAct trR opp)) ⟨j, hj⟩ (pure (F.R.decodeVec n (F.t n) vWord))
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hslot
      rw [show ProbComp.eval (Game.piSlotDistinguisher _ _ _ _ _) = _ from hslot]
      refine congrArg (PMF.bind _) (funext fun opp => ?_)
      dsimp only [Function.comp_def]
      have hhyb : wordGilboaHybOut F n (List.ofFn (F.typedDelta δ n)) (u n)
          (List.ofFn fun i => List.ofFn (F.seedEquiv n (kAct i))) trR
          (List.ofFn fun i => F.R.encodeVec n (opp i)) =
          wordGilboaHybOut F n (List.ofFn (F.typedDelta δ n)) (F.R.encodeVec n (F.typedU u n))
          (List.ofFn fun i => List.ofFn (F.seedEquiv n (kAct i))) trR
          (List.ofFn fun i => F.R.encodeVec n (opp i)) := by
        unfold wordGilboaHybOut
        rw [F.R.wordCanonVec_encodeVec, F.R.wordCanonVec_eq]; rfl
      rw [show (fun i => (δ n).getD i.val false) = F.typedDelta δ n from rfl, hhyb,
        wordGilboaHybOut_eq]
      rfl
    · simp [hj]

/-- Distributional equality of `wordGilboaSenderSim` with `gilboaSenderSim`. -/
theorem eval_wordGilboaSenderSim_eq (F : GilboaVOLEFamily) (n : ℕ) (u : List (List Bool)) :
    ProbComp.eval (F.wordGilboaSenderSim n u) =
      (ProbComp.eval (gilboaSenderSim (F.G n) (F.otFam.simOTS n) (F.R.decodeVec n (F.t n) u))).map
        (F.encodeSenderView n) := by
  unfold wordGilboaSenderSim gilboaSenderSim
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.otFam.eval_samplePairs_eq_uniform, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  dsimp only [Function.comp_def]
  have hsim : ProbComp.eval (F.otFam.wordSimOTS n (F.otFam.encodePairs n k)) =
      ProbComp.eval (F.otFam.simOTS n k) := F.otFam.eval_wordSimOTS_eq n k
  rw [hsim]
  refine congrArg (PMF.bind _) (funext fun trS => ?_)
  simp only [PMF.pure_map, F.R.wordCanonVec_eq, wordGilboaComputeV_eq, encodeSenderView]

/-- Distributional equality of `wordGilboaReceiverSim` with `gilboaReceiverSim`. -/
theorem eval_wordGilboaReceiverSim_eq (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (w : List (List Bool)) :
    ProbComp.eval (F.wordGilboaReceiverSim n δ w) =
      (ProbComp.eval (gilboaReceiverSim (F.G n) (F.otFam.simOTR n)
        (fun i => δ.getD i.val false) (F.R.decodeVec n (F.t n) w))).map
        (F.encodeReceiverView n) := by
  unfold wordGilboaReceiverSim gilboaReceiverSim
  have hcw : ProbComp.eval ((List.range (F.otFam.d n)).mapM fun _ =>
        (List.range (F.t n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)) =
      (ProbComp.eval (ProbComp.uniform (Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n))).map
        fun f => List.ofFn fun i => F.R.encodeVec n (f i) := by
    rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin (F.otFam.d n) =>
          ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)) (F.R.encodeVec n) fun _ =>
          F.R.eval_sampleVec_eq_uniform n (F.t n)]
    simp [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.otFam.eval_sampleMsgs_eq_uniform, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun kAct => ?_)
  dsimp only [Function.comp_def]
  rw [wordCanonBits_eq, F.otFam.eval_wordSimOTR_eq]
  refine congrArg (PMF.bind _) (funext fun trR => ?_)
  rw [hcw, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cwRand => ?_)
  simp only [Function.comp_def, PMF.pure_map, F.R.wordCanonVec_eq, wordGilboaSimCW_eq,
    encodeReceiverView]

private theorem poly_wordGilboaComputeV {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {k : α → List WordMsgPair}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hk : ComputableInPolyTime k encIn (encList encWordMsgPair)) :
    ComputableInPolyTime (fun a => wordGilboaComputeV F (param a) (k a))
      encIn (encList encBits) := by
  have _ := hF.wordG; have _ := hF.ring.wordZero; have _ := hF.ot.d; have _ := hF.t
  have hevals : ComputableInPolyTime (fun a => (List.range (F.otFam.d (param a))).map fun i =>
      F.wordG (param a) ((k a).getD i ⟨[], []⟩).m0) encIn (encList (encList encBits)) := by
    have hstep : ComputableInPolyTime (fun p : α × ℕ =>
        F.wordG (param p.1) ((k p.1).getD p.2 ⟨[], []⟩).m0)
        (encProd encIn encUnary) (encList encBits) := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hstep
  have hcol : ComputableInPolyTime (fun p : α × ℕ =>
      F.R.wordSum (param p.1)
        (((List.range (F.otFam.d (param p.1))).map fun i =>
            F.wordG (param p.1) ((k p.1).getD i ⟨[], []⟩).m0).map
          fun row => row.getD p.2 (F.R.wordZero (param p.1))))
      (encProd encIn encUnary) encBits := by
    have hrows : ComputableInPolyTime (fun p : α × ℕ =>
        ((List.range (F.otFam.d (param p.1))).map fun i =>
            F.wordG (param p.1) ((k p.1).getD i ⟨[], []⟩).m0).map
          fun row => row.getD p.2 (F.R.wordZero (param p.1)))
        (encProd encIn encUnary) (encList encBits) := by
      have hstep : ComputableInPolyTime (fun q : (α × ℕ) × List (List Bool) =>
          q.2.getD q.1.2 (F.R.wordZero (param q.1.1)))
          (encProd (encProd encIn encUnary) (encList encBits)) encBits := by polytime
      exact ComputableInPolyTime.mapWithInput (hevals.comp (by polytime)) hstep
    exact BitRingFamily.poly_wordSum hF.ring (by polytime) hrows
  exact ComputableInPolyTime.mapWithInput (by polytime) hcol

private theorem poly_wordGilboaCW {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {k : α → List WordMsgPair}
    {u : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hk : ComputableInPolyTime k encIn (encList encWordMsgPair))
    (hu : ComputableInPolyTime u encIn (encList encBits)) :
    ComputableInPolyTime (fun a => wordGilboaCW F (param a) (k a) (u a))
      encIn (encList (encList encBits)) := by
  have _ := hF.wordG; have _ := hF.wordPow2; have _ := hF.ring.wordZero
  have _ := hF.ring.wordAdd; have _ := hF.ring.wordMul; have _ := hF.ot.d; have _ := hF.t
  have hrow : ComputableInPolyTime (fun p : α × ℕ =>
      let pair := (k p.1).getD p.2 ⟨[], []⟩
      let g0 := F.wordG (param p.1) pair.m0
      let g1 := F.wordG (param p.1) pair.m1
      let p2i := (F.wordPow2 (param p.1)).getD p.2 (F.R.wordZero (param p.1))
      (List.range (F.t (param p.1))).map fun j =>
        F.R.wordAdd (param p.1)
          (F.R.wordAdd (param p.1) (g0.getD j (F.R.wordZero (param p.1)))
            (g1.getD j (F.R.wordZero (param p.1))))
          (F.R.wordMul (param p.1) p2i ((u p.1).getD j (F.R.wordZero (param p.1)))))
      (encProd encIn encUnary) (encList encBits) := by
    have hcell : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
        let pair := (k q.1.1).getD q.1.2 ⟨[], []⟩
        let g0 := F.wordG (param q.1.1) pair.m0
        let g1 := F.wordG (param q.1.1) pair.m1
        let p2i := (F.wordPow2 (param q.1.1)).getD q.1.2 (F.R.wordZero (param q.1.1))
        F.R.wordAdd (param q.1.1)
          (F.R.wordAdd (param q.1.1) (g0.getD q.2 (F.R.wordZero (param q.1.1)))
            (g1.getD q.2 (F.R.wordZero (param q.1.1))))
          (F.R.wordMul (param q.1.1) p2i ((u q.1.1).getD q.2 (F.R.wordZero (param q.1.1)))))
        (encProd (encProd encIn encUnary) encUnary) encBits := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hcell
  exact ComputableInPolyTime.mapWithInput (by polytime) hrow

private theorem poly_wordGilboaComputeW {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool}
    {chosen : α → List (List Bool)} {cw : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hchosen : ComputableInPolyTime chosen encIn (encList encBits))
    (hcw : ComputableInPolyTime cw encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaComputeW F (param a) (δ a) (chosen a) (cw a))
      encIn (encList encBits) := by
  have _ := hF.wordG; have _ := hF.ring.wordZero; have _ := hF.ring.wordAdd
  have _ := hF.ot.d; have _ := hF.t
  have hevals : ComputableInPolyTime (fun a => (List.range (F.otFam.d (param a))).map fun i =>
      F.wordG (param a) ((chosen a).getD i [])) encIn (encList (encList encBits)) := by
    have hstep : ComputableInPolyTime (fun p : α × ℕ =>
        F.wordG (param p.1) ((chosen p.1).getD p.2 []))
        (encProd encIn encUnary) (encList encBits) := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hstep
  have hcol : ComputableInPolyTime (fun p : α × ℕ =>
      F.R.wordSum (param p.1) ((List.range (F.otFam.d (param p.1))).map fun i =>
        let gi := (((List.range (F.otFam.d (param p.1))).map fun r =>
          F.wordG (param p.1) ((chosen p.1).getD r [])).getD i []).getD p.2
          (F.R.wordZero (param p.1))
        if (δ p.1).getD i false then
          F.R.wordAdd (param p.1) gi (((cw p.1).getD i []).getD p.2 (F.R.wordZero (param p.1)))
        else gi)) (encProd encIn encUnary) encBits := by
    have hterms : ComputableInPolyTime (fun p : α × ℕ =>
        (List.range (F.otFam.d (param p.1))).map fun i =>
          let gi := (((List.range (F.otFam.d (param p.1))).map fun r =>
            F.wordG (param p.1) ((chosen p.1).getD r [])).getD i []).getD p.2
            (F.R.wordZero (param p.1))
          if (δ p.1).getD i false then
            F.R.wordAdd (param p.1) gi (((cw p.1).getD i []).getD p.2 (F.R.wordZero (param p.1)))
          else gi) (encProd encIn encUnary) (encList encBits) := by
      have hstep : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
          let gi := (((List.range (F.otFam.d (param q.1.1))).map fun r =>
            F.wordG (param q.1.1) ((chosen q.1.1).getD r [])).getD q.2 []).getD q.1.2
            (F.R.wordZero (param q.1.1))
          if (δ q.1.1).getD q.2 false then
            F.R.wordAdd (param q.1.1) gi
              (((cw q.1.1).getD q.2 []).getD q.1.2 (F.R.wordZero (param q.1.1)))
          else gi) (encProd (encProd encIn encUnary) encUnary) encBits := by
        have _ := hevals; polytime
      exact ComputableInPolyTime.mapWithInput (by polytime) hstep
    exact BitRingFamily.poly_wordSum hF.ring (by polytime) hterms
  exact ComputableInPolyTime.mapWithInput (by polytime) hcol

private theorem poly_wordGilboaSimCWStarRow {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param iStar : α → ℕ} {δ : α → List Bool}
    {evals : α → List (List (List Bool))} {w : α → List (List Bool)}
    {cwRand : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hiStar : ComputableInPolyTime iStar encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hevals : ComputableInPolyTime evals encIn (encList (encList encBits)))
    (hw : ComputableInPolyTime w encIn (encList encBits))
    (hcwRand : ComputableInPolyTime cwRand encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaSimCWStarRow F (param a) (iStar a) (δ a)
      (evals a) (w a) (cwRand a)) encIn (encList encBits) := by
  have _ := hF.ot.d; have _ := hF.t; have _ := hF.ring.wordZero; have _ := hF.ring.wordAdd
  have hcol : ComputableInPolyTime (fun p : α × ℕ =>
      let rest := F.R.wordSum (param p.1) ((List.range (F.otFam.d (param p.1))).map fun r =>
        let gr := ((evals p.1).getD r []).getD p.2 (F.R.wordZero (param p.1))
        if r = iStar p.1 then gr
        else if (δ p.1).getD r false then
          F.R.wordAdd (param p.1) gr
            (((cwRand p.1).getD r []).getD p.2 (F.R.wordZero (param p.1)))
        else gr)
      F.R.wordAdd (param p.1) ((w p.1).getD p.2 (F.R.wordZero (param p.1))) rest)
      (encProd encIn encUnary) encBits := by
    have hterms : ComputableInPolyTime (fun p : α × ℕ =>
        (List.range (F.otFam.d (param p.1))).map fun r =>
          let gr := ((evals p.1).getD r []).getD p.2 (F.R.wordZero (param p.1))
          if r = iStar p.1 then gr
          else if (δ p.1).getD r false then
            F.R.wordAdd (param p.1) gr
              (((cwRand p.1).getD r []).getD p.2 (F.R.wordZero (param p.1)))
          else gr) (encProd encIn encUnary) (encList encBits) := by
      have hs : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
          let gr := ((evals q.1.1).getD q.2 []).getD q.1.2 (F.R.wordZero (param q.1.1))
          if q.2 = iStar q.1.1 then gr
          else if (δ q.1.1).getD q.2 false then
            F.R.wordAdd (param q.1.1) gr
              (((cwRand q.1.1).getD q.2 []).getD q.1.2 (F.R.wordZero (param q.1.1)))
          else gr) (encProd (encProd encIn encUnary) encUnary) encBits := by polytime
      exact ComputableInPolyTime.mapWithInput (by polytime) hs
    have hsum := BitRingFamily.poly_wordSum hF.ring (hparam.comp (.fst _ _)) hterms
    have _ := hsum
    polytime
  exact ComputableInPolyTime.mapWithInput (by polytime) hcol

private theorem poly_wordGilboaSimCW {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool} {kAct : α → List (List Bool)}
    {w : α → List (List Bool)} {cwRand : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hkAct : ComputableInPolyTime kAct encIn (encList encBits))
    (hw : ComputableInPolyTime w encIn (encList encBits))
    (hcwRand : ComputableInPolyTime cwRand encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaSimCW F (param a) (δ a) (kAct a) (w a) (cwRand a))
      encIn (encList (encList encBits)) := by
  have _ := hF.ot.d; have _ := hF.wordG
  have hfind : ComputableInPolyTime (fun a =>
      (List.range (F.otFam.d (param a))).find? fun i => (δ a).getD i false)
      encIn (encSilentOption encUnary) := by
    have hs : ComputableInPolyTime (fun p : α × ℕ => (δ p.1).getD p.2 false)
        (encProd encIn encUnary) encBool := by polytime
    exact ComputableInPolyTime.findWithInput (by polytime) hs
  have hevals : ComputableInPolyTime (fun a => (List.range (F.otFam.d (param a))).map fun i =>
      F.wordG (param a) ((kAct a).getD i [])) encIn (encList (encList encBits)) := by
    have hs : ComputableInPolyTime (fun p : α × ℕ =>
        F.wordG (param p.1) ((kAct p.1).getD p.2 []))
        (encProd encIn encUnary) (encList encBits) := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hs
  have hstar : ComputableInPolyTime (fun p : α × ℕ =>
      let evals := (List.range (F.otFam.d (param p.1))).map fun i =>
        F.wordG (param p.1) ((kAct p.1).getD i [])
      let starRow := wordGilboaSimCWStarRow F (param p.1) p.2 (δ p.1) evals (w p.1) (cwRand p.1)
      (List.range (F.otFam.d (param p.1))).map fun i =>
        if i = p.2 then starRow else (cwRand p.1).getD i [])
      (encProd encIn encUnary) (encList (encList encBits)) := by
    have hrow := poly_wordGilboaSimCWStarRow hF (encIn := encProd encIn encUnary)
      (hparam.comp (.fst _ _)) (.snd _ _) (hδ.comp (.fst _ _)) (hevals.comp (.fst _ _))
      (hw.comp (.fst _ _)) (hcwRand.comp (.fst _ _))
    have hstep : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
        let evals := (List.range (F.otFam.d (param q.1.1))).map fun i =>
          F.wordG (param q.1.1) ((kAct q.1.1).getD i [])
        let starRow := wordGilboaSimCWStarRow F (param q.1.1) q.1.2 (δ q.1.1) evals (w q.1.1)
          (cwRand q.1.1)
        if q.2 = q.1.2 then starRow else (cwRand q.1.1).getD q.2 [])
        (encProd (encProd encIn encUnary) encUnary) (encList encBits) := by
      have _ := hrow; polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hstep
  exact ComputableInPolyTime.optionElimWithInput hfind hcwRand hstar

private theorem poly_wordGilboaHybCW {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {uCanon : α → List (List Bool)}
    {actEvals oppVecs : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hu : ComputableInPolyTime uCanon encIn (encList encBits))
    (hact : ComputableInPolyTime actEvals encIn (encList (encList encBits)))
    (hopp : ComputableInPolyTime oppVecs encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaHybCW F (param a) (uCanon a) (actEvals a) (oppVecs a))
      encIn (encList (encList encBits)) := by
  have _ := hF.ring.wordZero; have _ := hF.ring.wordAdd; have _ := hF.ring.wordMul
  have _ := hF.ot.d; have _ := hF.t; have _ := hF.wordPow2
  have hrow : ComputableInPolyTime (fun p : α × ℕ =>
      let ai := (actEvals p.1).getD p.2 []
      let oi := (oppVecs p.1).getD p.2 []
      let p2i := (F.wordPow2 (param p.1)).getD p.2 (F.R.wordZero (param p.1))
      (List.range (F.t (param p.1))).map fun j =>
        F.R.wordAdd (param p.1)
          (F.R.wordAdd (param p.1) (ai.getD j (F.R.wordZero (param p.1)))
            (oi.getD j (F.R.wordZero (param p.1))))
          (F.R.wordMul (param p.1) p2i ((uCanon p.1).getD j (F.R.wordZero (param p.1)))))
      (encProd encIn encUnary) (encList encBits) := by
    have hcell : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
        let ai := (actEvals q.1.1).getD q.1.2 []
        let oi := (oppVecs q.1.1).getD q.1.2 []
        let p2i := (F.wordPow2 (param q.1.1)).getD q.1.2 (F.R.wordZero (param q.1.1))
        F.R.wordAdd (param q.1.1)
          (F.R.wordAdd (param q.1.1) (ai.getD q.2 (F.R.wordZero (param q.1.1)))
            (oi.getD q.2 (F.R.wordZero (param q.1.1))))
          (F.R.wordMul (param q.1.1) p2i ((uCanon q.1.1).getD q.2 (F.R.wordZero (param q.1.1)))))
        (encProd (encProd encIn encUnary) encUnary) encBits := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hcell
  exact ComputableInPolyTime.mapWithInput (by polytime) hrow

private theorem poly_wordGilboaHybV {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool}
    {actEvals oppVecs : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hact : ComputableInPolyTime actEvals encIn (encList (encList encBits)))
    (hopp : ComputableInPolyTime oppVecs encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaHybV F (param a) (δ a) (actEvals a) (oppVecs a))
      encIn (encList encBits) := by
  have _ := hF.ring.wordZero; have _ := hF.ot.d; have _ := hF.t
  have hcol : ComputableInPolyTime (fun p : α × ℕ =>
      F.R.wordSum (param p.1) ((List.range (F.otFam.d (param p.1))).map fun i =>
        if (δ p.1).getD i false then ((oppVecs p.1).getD i []).getD p.2 (F.R.wordZero (param p.1))
        else ((actEvals p.1).getD i []).getD p.2 (F.R.wordZero (param p.1))))
      (encProd encIn encUnary) encBits := by
    have hterms : ComputableInPolyTime (fun p : α × ℕ =>
        (List.range (F.otFam.d (param p.1))).map fun i =>
          if (δ p.1).getD i false then
            ((oppVecs p.1).getD i []).getD p.2 (F.R.wordZero (param p.1))
          else ((actEvals p.1).getD i []).getD p.2 (F.R.wordZero (param p.1)))
        (encProd encIn encUnary) (encList encBits) := by
      have hs : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
          if (δ q.1.1).getD q.2 false then
            ((oppVecs q.1.1).getD q.2 []).getD q.1.2 (F.R.wordZero (param q.1.1))
          else ((actEvals q.1.1).getD q.2 []).getD q.1.2 (F.R.wordZero (param q.1.1)))
          (encProd (encProd encIn encUnary) encUnary) encBits := by polytime
      exact ComputableInPolyTime.mapWithInput (by polytime) hs
    exact BitRingFamily.poly_wordSum hF.ring (by polytime) hterms
  exact ComputableInPolyTime.mapWithInput (by polytime) hcol

private theorem poly_wordGilboaHybOut {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool} {u : α → List (List Bool)}
    {kAct : α → List (List Bool)} {trR : α → List Bool}
    {oppVecs : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hu : ComputableInPolyTime u encIn (encList encBits))
    (hkAct : ComputableInPolyTime kAct encIn (encList encBits))
    (htrR : ComputableInPolyTime trR encIn encBits)
    (hopp : ComputableInPolyTime oppVecs encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaHybOut F (param a) (δ a) (u a) (kAct a) (trR a)
      (oppVecs a)) encIn (encProd encWordVOLECorr encWordGilboaReceiverView) := by
  have _ := hF.ot.d; have _ := hF.t; have _ := hF.wordPow2; have _ := hF.wordG
  have hδC := poly_wordCanonBits (hF.ot.d.comp hparam) hδ
  have huC := BitRingFamily.poly_wordCanonVec hF.ring hparam (hF.t.comp hparam) hu
  have hact : ComputableInPolyTime (fun a => (List.range (F.otFam.d (param a))).map fun i =>
      F.wordG (param a) ((kAct a).getD i [])) encIn (encList (encList encBits)) := by
    have hs : ComputableInPolyTime (fun p : α × ℕ =>
        F.wordG (param p.1) ((kAct p.1).getD p.2 []))
        (encProd encIn encUnary) (encList encBits) := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hs
  have hcw := poly_wordGilboaHybCW hF hparam huC hact hopp
  have hv := poly_wordGilboaHybV hF hparam hδC hact hopp
  have hw := poly_wordGilboaComputeW hF hparam hδC hkAct hcw
  have htd := BitRingFamily.poly_wordToDelta hF.ring hparam (hF.ot.d.comp hparam)
    (hF.wordPow2.comp hparam) hδC
  unfold wordGilboaHybOut
  dsimp only
  polytime

/-- Uniform strict-PPT certificate for `gilboaWordToOTSenderDist`. -/
theorem isPPTOn_gilboaWordToOTSenderDist {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    {D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hD : IsPPTOn encGilboaSenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encOTSenderChalInput encBool fun p => F.gilboaWordToOTSenderDist δ u D p.1 p.2 := by
  refine (?_ : IsPPTOn encOTSenderChalInput encBool fun p =>
      wordGilboaOTSenderReduction F δ u D p.1 p.2).congr
    fun p => eval_wordGilboaOTSenderReduction_eq F δ u D p.1 p.2
  have _ := hF.ot.d; have _ := hF.t; have _ := hF.wordPow2
  have hn : ComputableInPolyTime (fun p : ℕ × WordOTSenderChal => p.1)
      encOTSenderChalInput encUnary := .fst _ _
  have hkC := BaseOTFamily.poly_wordCanonPairs hF.ot (encIn := encOTSenderChalInput)
    hn (by polytime : ComputableInPolyTime (fun p : ℕ × WordOTSenderChal => p.2.m) _ _)
  have hchC := BaseOTFamily.poly_wordCanonMsgs hF.ot (encIn := encOTSenderChalInput)
    hn (by polytime : ComputableInPolyTime (fun p : ℕ × WordOTSenderChal => p.2.chosen) _ _)
  have huC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := encOTSenderChalInput)
    hn (hF.t.comp hn) (hu.comp hn)
  have hδC := poly_wordCanonBits (encIn := encOTSenderChalInput) (hF.ot.d.comp hn) (hδ.comp hn)
  have hv := poly_wordGilboaComputeV hF hn hkC
  have hcw := poly_wordGilboaCW hF hn hkC huC
  have hw := poly_wordGilboaComputeW hF hn hδC hchC hcw
  have htd := BitRingFamily.poly_wordToDelta hF.ring hn (hF.ot.d.comp hn) (hF.wordPow2.comp hn) hδC
  realize_ppt [wordGilboaOTSenderReduction]

/-- Uniform strict-PPT certificate for `gilboaWordToOTRecvDist`. -/
theorem isPPTOn_gilboaWordToOTRecvDist {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    {D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hD : IsPPTOn encGilboaRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encOTRecvChalInput encBool fun p => F.gilboaWordToOTRecvDist δ u D p.1 p.2 := by
  refine (?_ : IsPPTOn encOTRecvChalInput encBool fun p =>
      wordGilboaOTRecvReduction F δ u D p.1 p.2).congr
    fun p => eval_wordGilboaOTRecvReduction_eq F δ u D p.1 p.2
  have _ := hF.ot.d; have _ := hF.t; have _ := hF.wordPow2
  have hn : ComputableInPolyTime (fun p : ℕ × WordOTRecvChal => p.1)
      encOTRecvChalInput encUnary := .fst _ _
  have hkC := BaseOTFamily.poly_wordCanonPairs hF.ot (encIn := encOTRecvChalInput)
    hn (by polytime : ComputableInPolyTime (fun p : ℕ × WordOTRecvChal => p.2.m) _ _)
  have hchC := BaseOTFamily.poly_wordCanonMsgs hF.ot (encIn := encOTRecvChalInput)
    hn (by polytime : ComputableInPolyTime (fun p : ℕ × WordOTRecvChal => p.2.chosen) _ _)
  have huC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := encOTRecvChalInput)
    hn (hF.t.comp hn) (hu.comp hn)
  have hδC := poly_wordCanonBits (encIn := encOTRecvChalInput) (hF.ot.d.comp hn) (hδ.comp hn)
  have hv := poly_wordGilboaComputeV hF hn hkC
  have hcw := poly_wordGilboaCW hF hn hkC huC
  have hw := poly_wordGilboaComputeW hF hn hδC hchC hcw
  have htd := BitRingFamily.poly_wordToDelta hF.ring hn (hF.ot.d.comp hn) (hF.wordPow2.comp hn) hδC
  realize_ppt [wordGilboaOTRecvReduction]

private theorem isPPTOn_sampleVec {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ}
    (hparam : ComputableInPolyTime param encIn encUnary) :
    IsPPTOn encIn (encList encBits) fun a =>
      (List.range (F.t (param a))).mapM fun _ => BitString.sampleList (F.R.bitLen (param a)) := by
  have _ := hF.ring.bitLen; have _ := hF.t
  have hs : IsPPTOn (encProd encIn encUnary) encBits fun p =>
      BitString.sampleList (F.R.bitLen (param p.1)) := by realize_ppt
  exact hs.mapMWith (by polytime)

private theorem isPPTOn_wordGilboaPRGOpp {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param j : α → ℕ} {vWord : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hvWord : ComputableInPolyTime vWord encIn (encList encBits)) :
    IsPPTOn encIn (encList (encList encBits)) fun q =>
      let vCanon := F.R.wordCanonVec (param q) (F.t (param q)) (vWord q)
      (List.range (F.otFam.d (param q))).mapM fun i =>
        if i < j q then
          (List.range (F.t (param q))).mapM fun _ => BitString.sampleList (F.R.bitLen (param q))
        else if i = j q then pure vCanon
        else do
          let s ← BitString.sampleList (F.seedLen (param q))
          return F.wordG (param q) s := by
  have _ := hF.ot.d; have _ := hF.ot.msgLen; have _ := hF.t; have _ := hF.wordG
  have hvC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := encProd encIn encUnary)
    (hparam.comp (.fst _ _)) (hF.t.comp (hparam.comp (.fst _ _))) (hvWord.comp (.fst _ _))
  have hrand := isPPTOn_sampleVec hF (encIn := encProd encIn encUnary) (hparam.comp (.fst _ _))
  have hprg : IsPPTOn (encProd encIn encUnary) (encList encBits) fun p => do
      let s ← BitString.sampleList (F.seedLen (param p.1))
      return F.wordG (param p.1) s := by realize_ppt
  have hstep : IsPPTOn (encProd encIn encUnary) (encList encBits) fun p =>
      if p.2 < j p.1 then
        (List.range (F.t (param p.1))).mapM fun _ => BitString.sampleList (F.R.bitLen (param p.1))
      else if p.2 = j p.1 then
        pure (F.R.wordCanonVec (param p.1) (F.t (param p.1)) (vWord p.1))
      else do
        let s ← BitString.sampleList (F.seedLen (param p.1))
        return F.wordG (param p.1) s :=
    IsPPTOn.ite (by polytime) hrand (IsPPTOn.ite (by polytime) hvC.isPPTOn hprg)
  exact hstep.mapMWith (by polytime)

private theorem isPPTOn_sampleActSeeds {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ}
    (hparam : ComputableInPolyTime param encIn encUnary) :
    IsPPTOn encIn (encList encBits) fun a =>
      (List.range (F.otFam.d (param a))).mapM fun _ =>
        BitString.sampleList (F.seedLen (param a)) := by
  have _ := hF.ot.d; have _ := hF.ot.msgLen
  have hs : IsPPTOn (encProd encIn encUnary) encBits fun p =>
      BitString.sampleList (F.seedLen (param p.1)) := by realize_ppt
  exact hs.mapMWith (by polytime)

private theorem isPPTOn_wordGilboaPRGBranch {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    {D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hD : IsPPTOn encGilboaRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn (encProd encWordVecInput encUnary) encBool fun q =>
      wordGilboaPRGBranch F δ u D q.1.1 q.1.2 q.2 := by
  have _ := hF.ot.d; have _ := hF.ot.msgLen
  let eIn := encWordVecInput
  let eJ := encProd eIn encUnary
  let eK := encProd eJ (encList encBits)
  let eTr := encProd eK encBits
  let eOut := encProd eTr (encList (encList encBits))
  have hkAct := isPPTOn_sampleActSeeds hF (encIn := eJ)
    (ComputableInPolyTime.comp (.fst _ _) (.fst _ _))
  have hnK : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × ℕ) × List (List Bool) => p.1.1.1) eK encUnary :=
    ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
  have hδK := poly_wordCanonBits (encIn := eK) (hF.ot.d.comp hnK) (hδ.comp hnK)
  have htr : IsPPTOn eK encBits fun p =>
      F.otFam.wordSimOTR p.1.1.1 (wordCanonBits (F.otFam.d p.1.1.1) (δ p.1.1.1)) p.2 :=
    hF.ot.wordSimOTR.preprocess (hnK.prod (hδK.prod (.snd _ _)))
  have heInTr : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × ℕ) × List (List Bool)) × List Bool => q.1.1.1)
      eTr eIn := ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
  have hopp := isPPTOn_wordGilboaPRGOpp hF (encIn := eTr)
    (ComputableInPolyTime.comp (.fst _ _) heInTr)
    (ComputableInPolyTime.comp (.snd _ _) (.comp (.fst _ _) (.fst _ _)))
    (ComputableInPolyTime.comp (.snd _ _) heInTr)
  have hnO : ComputableInPolyTime
      (fun p : ((((ℕ × List (List Bool)) × ℕ) × List (List Bool)) × List Bool) ×
        List (List (List Bool)) => p.1.1.1.1.1) eOut encUnary :=
    ComputableInPolyTime.comp (.fst _ _)
      (.comp (.fst _ _) (.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))))
  have hδ1 := poly_wordCanonBits (encIn := eOut) (hF.ot.d.comp hnO) (hδ.comp hnO)
  have hhyb := poly_wordGilboaHybOut hF (encIn := eOut)
    hnO hδ1 (hu.comp hnO) (ComputableInPolyTime.comp (.snd _ _) (.comp (.fst _ _) (.fst _ _)))
    (ComputableInPolyTime.comp (.snd _ _) (.fst _ _)) (.snd _ _)
  have hcall : IsPPTOn eOut encBool fun p =>
      D p.1.1.1.1.1 (wordGilboaHybOut F p.1.1.1.1.1 (wordCanonBits (F.otFam.d p.1.1.1.1.1)
        (δ p.1.1.1.1.1)) (u p.1.1.1.1.1) p.1.1.2 p.1.2 p.2) :=
    hD.preprocess (hnO.prod hhyb)
  exact hkAct.bind_pair (htr.bind_pair (hopp.bind_pair hcall))

/-- Uniform strict-PPT certificate for `gilboaWordToPRGDist`. -/
theorem isPPTOn_gilboaWordToPRGDist {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    {D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hD : IsPPTOn encGilboaRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordVecInput encBool fun p =>
      F.gilboaWordToPRGDist δ u D p.1 p.2 := by
  refine (?_ : IsPPTOn encWordVecInput encBool fun p =>
      wordGilboaPRGReduction F δ u D p.1 p.2).congr
    fun p => eval_wordGilboaPRGReduction_eq F δ u D p.1 p.2
  have _ := hF.ot.d
  have _ := isPPTOn_wordGilboaPRGBranch hF hδ hu hD
  realize_ppt [wordGilboaPRGReduction]

/-- Uniform strict-PPT certificate for `wordGilboaSenderSim`. -/
theorem isPPTOn_wordGilboaSenderSim {F : GilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encWordVecInput encWordGilboaSenderView fun p =>
      F.wordGilboaSenderSim p.1 p.2 := by
  have _ := hF.ot.d; have _ := hF.ot.msgLen; have _ := hF.ot.wordSimOTS; have _ := hF.t
  let eIn := encWordVecInput
  have hk : IsPPTOn eIn (encList encWordMsgPair) fun p =>
      (List.range (F.otFam.d p.1)).mapM fun _ => do
        let s0 ← BitString.sampleList (F.seedLen p.1)
        let s1 ← BitString.sampleList (F.seedLen p.1)
        return WordMsgPair.mk s0 s1 := by
    have hstep : IsPPTOn (encProd eIn encUnary) encWordMsgPair fun q => do
        let s0 ← BitString.sampleList (F.seedLen q.1.1)
        let s1 ← BitString.sampleList (F.seedLen q.1.1)
        return WordMsgPair.mk s0 s1 := by realize_ppt
    exact hstep.mapMWith (by polytime)
  let ePost := encProd (encProd eIn (encList encWordMsgPair)) encBits
  have hp1 : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × List WordMsgPair) × List Bool => q.1.1.1)
      ePost encUnary := ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
  have huC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := ePost)
    hp1 (hF.t.comp hp1) (ComputableInPolyTime.comp (.snd _ _) (.comp (.fst _ _) (.fst _ _)))
  have hv := poly_wordGilboaComputeV hF (encIn := ePost) hp1
    (ComputableInPolyTime.comp (.snd _ _) (.fst _ _))
  realize_ppt [wordGilboaSenderSim]

/-- Uniform strict-PPT certificate for `wordGilboaReceiverSim`. -/
theorem isPPTOn_wordGilboaReceiverSim {F : GilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordGilboaReceiverView
      fun p => F.wordGilboaReceiverSim p.1 p.2.1 p.2.2 := by
  have _ := hF.ot.d; have _ := hF.ot.msgLen; have _ := hF.ot.wordSimOTR
  have _ := hF.t; have _ := hF.ring.bitLen
  let eIn := encProd encUnary (encProd encBits (encList encBits))
  let eTr := encProd eIn (encList encBits)
  let eMid := encProd eTr encBits
  let eAll := encProd eMid (encList (encList encBits))
  have hkAct := isPPTOn_sampleActSeeds hF (encIn := eIn) (.fst _ _)
  have hnTr : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List (List Bool)) × List (List Bool) => q.1.1) eTr encUnary :=
    ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
  have hδTr := poly_wordCanonBits (encIn := eTr) (hF.ot.d.comp hnTr)
    (ComputableInPolyTime.comp (.fst _ _) (.comp (.snd _ _) (.fst _ _)))
  have htr : IsPPTOn eTr encBits fun q =>
      F.otFam.wordSimOTR q.1.1 (wordCanonBits (F.otFam.d q.1.1) q.1.2.1) q.2 := by realize_ppt
  have hcwR : IsPPTOn eMid (encList (encList encBits)) fun q =>
      (List.range (F.otFam.d q.1.1.1)).mapM fun _ =>
        (List.range (F.t q.1.1.1)).mapM fun _ => BitString.sampleList (F.R.bitLen q.1.1.1) := by
    have hnM : ComputableInPolyTime
        (fun r : (((ℕ × List Bool × List (List Bool)) × List (List Bool)) × List Bool) × ℕ =>
          r.1.1.1.1) (encProd eMid encUnary) encUnary :=
      ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _)))
    exact (isPPTOn_sampleVec hF hnM).mapMWith (by polytime)
  have heInAll : ComputableInPolyTime
      (fun q : (((ℕ × List Bool × List (List Bool)) × List (List Bool)) × List Bool) ×
        List (List (List Bool)) => q.1.1.1) eAll eIn :=
    ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
  have hnAll : ComputableInPolyTime
      (fun q : (((ℕ × List Bool × List (List Bool)) × List (List Bool)) × List Bool) ×
        List (List (List Bool)) => q.1.1.1.1) eAll encUnary :=
    ComputableInPolyTime.comp (.fst _ _) heInAll
  have hwC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eAll)
    hnAll (hF.t.comp hnAll) (ComputableInPolyTime.comp (.snd _ _) (.comp (.snd _ _) heInAll))
  have hδAll := poly_wordCanonBits (encIn := eAll)
    (hF.ot.d.comp hnAll) (ComputableInPolyTime.comp (.fst _ _) (.comp (.snd _ _) heInAll))
  have hsimCW := poly_wordGilboaSimCW hF (encIn := eAll)
    hnAll hδAll (ComputableInPolyTime.comp (.snd _ _) (.comp (.fst _ _) (.fst _ _))) hwC (.snd _ _)
  have hret := encWordGilboaReceiverView_mk_polyTime hδAll
    (ComputableInPolyTime.comp (.snd _ _) (.comp (.fst _ _) (.fst _ _)))
    (ComputableInPolyTime.comp (.snd _ _) (.fst _ _)) hsimCW hwC
  exact hkAct.bind_pair (htr.bind_pair (hcwR.map_pair hret))

/-- Along every deterministic polynomial-time input schedule `(δ, u)`, if `F.otFam` satisfies the
novel randomized-seed Base-OT sender assumption `F.otFam.RandSeedOTSenderInd δ`, then every uniform
strict-PPT distinguisher `D` has `Negligible` advantage in the declared-transcript / declared-state
Forward Gilboa corrupted VOLE-Sender comparison game against `gilboaSenderSim` (which samples the
sender share `v` as a sum of `d n` generator outputs). -/
theorem negligible_corruptSenderAdvantage_of_randSeedOTSenderInd {F : GilboaVOLEFamily}
    (hF : F.IsEfficient) {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hOT : F.otFam.RandSeedOTSenderInd δ)
    {D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hD : IsPPTOn encGilboaSenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (F.pow2 n) (F.G n) (F.otFam.ot n) (F.typedDelta δ n)
            (F.typedU u n)
          F.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim (F.G n) (F.otFam.simOTS n) (F.typedU u n)
          F.typedSenderDist D n
            (viewS, voleSample (F.typedU u n) viewS.v
              (toDelta (F.pow2 n) (F.typedDelta δ n)))) := by
  have hRed := hOT (F.gilboaWordToOTSenderDist δ u D)
    (isPPTOn_gilboaWordToOTSenderDist hF hδ hu hD)
  refine negligible_of_le hRed fun n => ?_
  rw [gilboaBaseVole_eval_sender_real_eq, gilboaBaseVole_eval_sender_sim_eq]
  have h1 : (PMF.uniformOfFintype (Fin (F.otFam.d n) → Bool → F.Seed n)).bind (fun k =>
        ProbComp.eval ((F.otFam.ot n).exec k (F.typedDelta δ n) >>= fun r =>
          gilboaToOTSenderDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
            (F.typedSenderDist D n) k (r.senderTranscript, r.chosen))) =
      F.otFam.otSenderRealGame δ (F.gilboaWordToOTSenderDist δ u D) n := by
    simp only [BaseOTFamily.otSenderRealGame, gilboaWordToOTSenderDist,
      BaseOTFamily.decodePairs_encodePairs, BaseOTFamily.decodeMsgs_ofFn, pmf_norm,
      ProbComp.eval_uniform]
    rfl
  have h2 : (PMF.uniformOfFintype (Fin (F.otFam.d n) → Bool → F.Seed n)).bind (fun k =>
        ProbComp.eval (F.otFam.simOTS n k >>= fun trS =>
          gilboaToOTSenderDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
            (F.typedSenderDist D n) k (trS, fun i => k i (F.typedDelta δ n i)))) =
      F.otFam.otSenderIdealGame δ (F.gilboaWordToOTSenderDist δ u D) n := by
    simp only [BaseOTFamily.otSenderIdealGame, BaseOTFamily.typedChoices, typedDelta,
      gilboaWordToOTSenderDist, BaseOTFamily.decodePairs_encodePairs,
      BaseOTFamily.decodeMsgs_ofFn, pmf_norm, ProbComp.eval_uniform]
  rw [h1, h2]

private theorem eval_gilboaWordPRG_hybrid_le (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool)) (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) :
    let realS := fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n)
    let idealS := fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
    let gPRG : ℕ → Game := fun k =>
      ProbComp.eval do
        let kAct ← ProbComp.uniform (Fin (F.otFam.d n) → F.Seed n)
        let trR ← F.otFam.simOTR n (F.typedDelta δ n) kAct
        let opp ← OracleComp.pi (Game.hybridFamily realS idealS k)
        F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
          kAct trR opp)
    let advPRG : PRG.Adversary (Fin (F.t n) → F.R.Carrier n) := fun v =>
      ProbComp.eval (F.gilboaWordToPRGDist δ u D n (F.R.encodeVec n v))
    Game.advantage (gPRG 0) (gPRG (F.otFam.d n)) ≤
      (F.otFam.d n : ℝ≥0) * Game.advantage ((F.G n).realExperiment advPRG)
        (PRG.Generator.idealExperiment advPRG) + ((2 : ℝ≥0) ^ n)⁻¹ := by
  intro realS idealS gPRG advPRG
  have hPRGReal : (F.G n).realExperiment advPRG =
      (ProbComp.eval (ProbComp.sampleUniformInterval (F.otFam.d n) n)).bind fun j? =>
        j?.elim (PMF.pure false) gPRG := by
    simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, advPRG,
      gilboaWordToPRGDist, BitRingFamily.decodeVec_encodeVec, PMF.bind_map, Function.comp_def]
    refine Game.eval_bind_sampleUniformInterval_elim n (PMF.uniformOfFintype (F.Seed n)) _ gPRG
      (fun _ => rfl) fun j => ?_
    simp only [gilboaToPRGDist, gPRG, realS, idealS, j.isLt, ↓reduceDIte, ProbComp.eval_bind]
    pmf_swap with kAct
    pmf_swap with trR
    simpa only [realS, idealS, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform,
        PMF.bind_map, Function.comp_def] using
      Game.eval_piSlotDistinguisher_real realS idealS
        (fun opp => F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n)
          (F.typedU u n) kAct trR opp)) j
  have hPRGIdeal : PRG.Generator.idealExperiment advPRG =
      (ProbComp.eval (ProbComp.sampleUniformInterval (F.otFam.d n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => gPRG (j + 1) := by
    simp only [PRG.Generator.idealExperiment, advPRG, gilboaWordToPRGDist,
      BitRingFamily.decodeVec_encodeVec]
    refine Game.eval_bind_sampleUniformInterval_elim n
      (PMF.uniformOfFintype (Fin (F.t n) → F.R.Carrier n)) _ (fun j => gPRG (j + 1))
      (fun _ => rfl) fun j => ?_
    simp only [gilboaToPRGDist, gPRG, realS, idealS, j.isLt, ↓reduceDIte, ProbComp.eval_bind]
    pmf_swap with kAct
    pmf_swap with trR
    simpa only [realS, idealS, ProbComp.eval_bind, ProbComp.eval_uniform] using
      Game.eval_piSlotDistinguisher_ideal realS idealS
        (fun opp => F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n)
          (F.typedU u n) kAct trR opp)) j
  exact hPRGReal ▸ hPRGIdeal ▸ Game.advantage_hybrid_interval_le (F.otFam.d n) n gPRG

/-- Along every deterministic polynomial-time active-bit input schedule `(δ, u)` (`∀ n, ∃ i,
F.typedDelta δ n i = true`), if `F.otFam` satisfies the novel randomized-seed Base-OT receiver
assumption `F.otFam.RandSeedOTRecvInd δ` and `F.G` satisfies `PRG.Family.Secure` against
word-realized uniform strict-PPT distinguishers, then every uniform strict-PPT distinguisher `D`
has `Negligible` advantage in the declared-transcript / declared-state Forward Gilboa corrupted
VOLE-Receiver comparison game against `gilboaReceiverSim`. -/
theorem negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true
    {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hActive : ∀ n, ∃ i : Fin (F.otFam.d n), F.typedDelta δ n i = true)
    (hOT : F.otFam.RandSeedOTRecvInd δ)
    (hPRG : F.G.Secure (fun A =>
      ∃ W : ℕ → List (List Bool) → ProbComp Bool,
        IsPPTOn encWordVecInput encBool (fun p => W p.1 p.2) ∧
        ∀ n v, A n v = ProbComp.eval (W n (F.R.encodeVec n v))))
    {D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool}
    (hD : IsPPTOn encGilboaRecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (F.pow2 n) (F.G n) (F.otFam.ot n) (F.typedDelta δ n)
            (F.typedU u n)
          F.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewR ← gilboaReceiverSim (F.G n) (F.otFam.simOTR n) (F.typedDelta δ n) w
          F.typedRecvDist D n
            (⟨F.typedU u n, fun j => w j + F.typedU u n j * toDelta (F.pow2 n) (F.typedDelta δ n),
              toDelta (F.pow2 n) (F.typedDelta δ n), w⟩, viewR)) := by
  let advPRG : ∀ n, PRG.Adversary (Fin (F.t n) → F.R.Carrier n) := fun n v =>
    ProbComp.eval (F.gilboaWordToPRGDist δ u D n (F.R.encodeVec n v))
  have _ := hOT (F.gilboaWordToOTRecvDist δ u D) (isPPTOn_gilboaWordToOTRecvDist hF hδ hu hD)
  have _ := (PRG.Family.secure_iff_indistinguishable F.G _).mp hPRG advPRG
    ⟨F.gilboaWordToPRGDist δ u D, isPPTOn_gilboaWordToPRGDist hF hδ hu hD, fun _ _ => rfl⟩
  have _ : PolynomiallyBounded F.otFam.d := hF.ot.d.polynomiallyBounded
  have _ := negligible_inv_two_pow
  have hbound : ∀ n,
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (F.pow2 n) (F.G n) (F.otFam.ot n) (F.typedDelta δ n)
            (F.typedU u n)
          F.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewR ← gilboaReceiverSim (F.G n) (F.otFam.simOTR n) (F.typedDelta δ n) w
          F.typedRecvDist D n
            (⟨F.typedU u n, fun j => w j + F.typedU u n j * toDelta (F.pow2 n) (F.typedDelta δ n),
              toDelta (F.pow2 n) (F.typedDelta δ n), w⟩, viewR)) ≤
      Game.advantage (F.otFam.otRecvRealGame δ (F.gilboaWordToOTRecvDist δ u D) n)
        (F.otFam.otRecvIdealGame δ (F.gilboaWordToOTRecvDist δ u D) n) +
      ((F.otFam.d n : ℝ≥0) * Game.advantage ((F.G n).realExperiment (advPRG n))
        (PRG.Generator.idealExperiment (advPRG n)) + ((2 : ℝ≥0) ^ n)⁻¹) := by
    intro n
    have hHyb := eval_gilboaWordPRG_hybrid_le F δ u D n
    dsimp only at hHyb
    have hRealEq : (ProbComp.eval do
        let out ← gilboaBaseVoleExec (F.pow2 n) (F.G n) (F.otFam.ot n) (F.typedDelta δ n)
          (F.typedU u n)
        F.typedRecvDist D n (out.corr, out.receiverView)) =
        F.otFam.otRecvRealGame δ (F.gilboaWordToOTRecvDist δ u D) n := by
      rw [gilboaBaseVole_eval_recv_real_eq]
      simp only [BaseOTFamily.otRecvRealGame, gilboaWordToOTRecvDist,
        BaseOTFamily.decodePairs_encodePairs, BaseOTFamily.decodeMsgs_ofFn, pmf_norm,
        ProbComp.eval_uniform]
      rfl
    have hMidEq : F.otFam.otRecvIdealGame δ (F.gilboaWordToOTRecvDist δ u D) n =
        ProbComp.eval (do
          let kAct ← ProbComp.uniform (Fin (F.otFam.d n) → F.Seed n)
          let trR ← F.otFam.simOTR n (F.typedDelta δ n) kAct
          let opp ← OracleComp.pi (Game.hybridFamily
            (fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n))
            (fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)) 0)
          F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
            kAct trR opp)) := by
      rw [Game.hybridFamily_zero, ← gilboaBaseVole_eval_recv_otSim_eq]
      simp only [BaseOTFamily.otRecvIdealGame, BaseOTFamily.typedChoices, typedDelta,
        gilboaWordToOTRecvDist, BaseOTFamily.decodePairs_encodePairs,
        BaseOTFamily.decodeMsgs_ofFn, pmf_norm, ProbComp.eval_uniform]
      rfl
    have hEndEq : (ProbComp.eval do
        let kAct ← ProbComp.uniform (Fin (F.otFam.d n) → F.Seed n)
        let trR ← F.otFam.simOTR n (F.typedDelta δ n) kAct
        let opp ← OracleComp.pi (Game.hybridFamily
          (fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n))
          (fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n))
          (F.otFam.d n))
        F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
          kAct trR opp)) =
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewR ← gilboaReceiverSim (F.G n) (F.otFam.simOTR n) (F.typedDelta δ n) w
          F.typedRecvDist D n
            (⟨F.typedU u n, fun j => w j + F.typedU u n j * toDelta (F.pow2 n) (F.typedDelta δ n),
              toDelta (F.pow2 n) (F.typedDelta δ n), w⟩, viewR)) := by
      simpa only [Game.hybridFamily_self] using
        gilboaHyb_ideal_eq_sim (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
          (F.otFam.simOTR n) (hActive n) (F.typedRecvDist D n)
    rw [hRealEq]
    exact (Game.advantage_triangle _ _ _).trans
      (add_le_add (by rw [hMidEq]) (by rw [hEndEq] at hHyb; exact hHyb))
  negligible using hbound

end GilboaVOLEFamily

/-! ## Growing-Parameter Non-Vacuity Witness (Forward Gilboa) -/

section ForwardWitness

private noncomputable def witnessFwdFam : GilboaVOLEFamily where
  R := bitVecRingFamily
  charTwo := bitVecRingFamily_charTwo
  Seed n := bitVecRingFamily.Carrier n
  seedLen n := n + 1
  seedEquiv := bitVecRingFamily.equiv
  otFam :=
    { d := fun n => n + 1
      ot := fun n => idealBaseOTScheme (n + 1) ([] : List Bool) ([] : List Bool)
      simOTS := fun _ _ => pure []
      simOTR := fun _ _ _ => pure []
      wordSimOTS := fun _ _ => pure []
      wordSimOTR := fun _ _ _ => pure []
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl }
  t _ := 1
  pow2 _ _ := 1
  wordPow2 := bitVecWordPow2
  wordPow2_eq := bitVecWordPow2_eq
  G _ := ⟨fun s _ => s⟩
  wordG n s := [BitString.listXor (n + 1) [s]]
  wordG_eq n s := by
    apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
    intro i hi _
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    simp only [List.getElem_cons_zero, BitRingFamily.encodeVec, List.getElem_ofFn,
      BitRingFamily.encodeElem, bitVecRingFamily]
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [BitString.length_listXor] at hj
    simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, List.getElem?_ofFn, hj, ↓reduceDIte,
      Option.getD_some, Bool.false_xor, List.getElem_ofFn]
    rfl

private theorem witnessFwdFam_isEfficient : witnessFwdFam.IsEfficient where
  ring := bitVecRingFamily_isEfficient
  ot :=
    { d := by unfold witnessFwdFam; polytime
      msgLen := by unfold witnessFwdFam; polytime
      wordSimOTS := by unfold witnessFwdFam; realize_ppt
      wordSimOTR := by unfold witnessFwdFam; realize_ppt }
  t := by unfold witnessFwdFam; polytime
  wordPow2 := by unfold witnessFwdFam bitVecWordPow2; polytime
  wordG := by unfold witnessFwdFam; polytime

/-- Growing-parameter uniform non-vacuity witness (`d n = n + 1`, ring `Fin (n + 1) → ZMod 2`)
instantiating both Forward-Gilboa asymptotic headlines and both strict-PPT simulators. -/
private example :
    let δAct : ℕ → List Bool := fun n => List.replicate (n + 1) true
    let uOne : ℕ → List (List Bool) := fun n => [List.replicate (n + 1) true]
    (IsPPTOn encWordVecInput encWordGilboaSenderView fun p =>
      witnessFwdFam.wordGilboaSenderSim p.1 p.2) ∧
    (IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordGilboaReceiverView
      fun p => witnessFwdFam.wordGilboaReceiverSim p.1 p.2.1 p.2.2) ∧
    (∀ D, IsPPTOn encGilboaSenderInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (witnessFwdFam.pow2 n) (witnessFwdFam.G n)
            (witnessFwdFam.otFam.ot n) (witnessFwdFam.typedDelta δAct n)
            (witnessFwdFam.typedU uOne n)
          witnessFwdFam.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim (witnessFwdFam.G n) (witnessFwdFam.otFam.simOTS n)
            (witnessFwdFam.typedU uOne n)
          witnessFwdFam.typedSenderDist D n
            (viewS, voleSample (witnessFwdFam.typedU uOne n) viewS.v
              (toDelta (witnessFwdFam.pow2 n) (witnessFwdFam.typedDelta δAct n))))) ∧
    (∀ D, IsPPTOn encGilboaRecvInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (witnessFwdFam.pow2 n) (witnessFwdFam.G n)
            (witnessFwdFam.otFam.ot n) (witnessFwdFam.typedDelta δAct n)
            (witnessFwdFam.typedU uOne n)
          witnessFwdFam.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (witnessFwdFam.t n) → witnessFwdFam.R.Carrier n)
          let viewR ← gilboaReceiverSim (witnessFwdFam.G n) (witnessFwdFam.otFam.simOTR n)
            (witnessFwdFam.typedDelta δAct n) w
          witnessFwdFam.typedRecvDist D n
            (⟨witnessFwdFam.typedU uOne n, fun j => w j + witnessFwdFam.typedU uOne n j *
                toDelta (witnessFwdFam.pow2 n) (witnessFwdFam.typedDelta δAct n),
              toDelta (witnessFwdFam.pow2 n) (witnessFwdFam.typedDelta δAct n), w⟩, viewR))) := by
  intro δAct uOne
  have hδAct : ComputableInPolyTime δAct encUnary encBits := by polytime
  have huOne : ComputableInPolyTime uOne encUnary (encList encBits) := by polytime
  have hFwdOTS : witnessFwdFam.otFam.RandSeedOTSenderInd δAct :=
    BaseOTFamily.randSeedOTSenderInd_of_ideal (fun _ => rfl) (fun _ _ => rfl) δAct
  have hFwdOTR : witnessFwdFam.otFam.RandSeedOTRecvInd δAct :=
    BaseOTFamily.randSeedOTRecvInd_of_ideal (fun _ => rfl) (fun _ _ _ => rfl) δAct
  have hFwdPRG : witnessFwdFam.G.Secure (fun A =>
      ∃ W : ℕ → List (List Bool) → ProbComp Bool,
        IsPPTOn encWordVecInput encBool (fun p => W p.1 p.2) ∧
        ∀ n v, A n v = ProbComp.eval (W n (witnessFwdFam.R.encodeVec n v))) := by
    rw [PRG.Family.secure_iff_indistinguishable]
    intro A _
    have heq : ∀ n, (witnessFwdFam.G n).realExperiment (A n) =
        PRG.Generator.idealExperiment (A n) := fun n => by
      simp only [PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
        PRG.Generator.outputDist, PMF.bind_map, Function.comp_def]
      relabel_uniform (Equiv.funUnique (Fin 1) (bitVecRingFamily.Carrier n)).symm with s
    simp [heq]
  exact ⟨GilboaVOLEFamily.isPPTOn_wordGilboaSenderSim witnessFwdFam_isEfficient,
    GilboaVOLEFamily.isPPTOn_wordGilboaReceiverSim witnessFwdFam_isEfficient,
    fun D hD => GilboaVOLEFamily.negligible_corruptSenderAdvantage_of_randSeedOTSenderInd
      witnessFwdFam_isEfficient hδAct huOne hFwdOTS hD,
    fun D hD =>
      GilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true
        witnessFwdFam_isEfficient hδAct huOne
        (fun n => ⟨⟨0, Nat.succ_pos n⟩, by simp [GilboaVOLEFamily.typedDelta, δAct]⟩)
        hFwdOTR hFwdPRG hD⟩

end ForwardWitness

end Cslib.Crypto.Protocols.VOLE
