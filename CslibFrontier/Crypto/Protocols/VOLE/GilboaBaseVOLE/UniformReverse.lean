/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformBase
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Asymptotic Security of Reverse-Gilboa Base-VOLE

Lifts the concrete Reverse-Gilboa Base-VOLE protocol from
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE.lean` (working over any dyadic finite
commutative ring `BitRingFamily`, with no `CharP _ 2` restriction and no `Δ ≠ 0` side condition)
to uniform asymptotic families (`RevGilboaVOLEFamily`) holding an `ExecBaseOTFamily`
(`CslibFrontier/Crypto/Protocols/OT/BaseOT/Uniform.lean`):

1. **Uniform randomized-block reductions (`revGilboaWordToOTSenderDist`,
   `revGilboaWordToOTRecvDist`):** directly apply the concrete reductions `revGilboaToOTSenderDist`
   and `revGilboaToOTRecvDist` on named `WordBlockOTSenderChal` / `WordBlockOTRecvChal` inputs and
   are certified uniform strict-PPT via `IsPPTOn` (`isPPTOn_revGilboaWordToOTSenderDist`,
   `isPPTOn_revGilboaWordToOTRecvDist`).
2. **Uniform simulators (`wordRevGilboaReceiverSim`, `wordRevGilboaSenderSim`):** word-level
   realizations using `BitRingFamily.wordSampleAdditiveShares`, proved distributionally equal to
   `revGilboaReceiverSim` and `revGilboaSenderSim` and certified uniform strict-PPT
   (`isPPTOn_wordRevGilboaReceiverSim`, `isPPTOn_wordRevGilboaSenderSim`).
3. **Asymptotic headlines (`negligible_corruptReceiverAdvantage_of_blockOTSenderInd`,
   `negligible_corruptSenderAdvantage_of_blockOTRecvInd`):** along every deterministic
   polynomial-time input schedule `(delta, γ)`, derive `Negligible` distinguishing advantages in
   the declared-transcript / declared-state comparison games from the novel randomized-block
   Base-OT assumptions (`BlockOTSenderInd`, `BlockOTRecvInd`) via
   `Game.advantage_hybrid_interval_le`.
4. **Growing-parameter non-vacuity witness:** constructs a growing dyadic ring family
   `Fin (n + 1) → ZMod 2` and growing-batch ideal `ExecBaseOTFamily` exercising both Reverse-Gilboa
   headlines (at `Δ = 0`) and both strict-PPT simulator certificates.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.encodeCorr`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.encodeReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.encodeSenderView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.typedDelta`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.typedGamma`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.typedRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.typedSenderDist`: uniform Reverse-Gilboa family
  and bridges.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.revGilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.revGilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordRevGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordRevGilboaSenderSim`: uniform Reverse-Gilboa
  reductions and word simulators.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.blockOTSenderRealGame`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.blockOTSenderIdealGame`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.blockOTRecvRealGame`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.blockOTRecvIdealGame`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.BlockOTSenderInd`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.BlockOTRecvInd`: explicit randomized-block
  Base-OT games and novel randomized-block semi-honest Base-OT security assumptions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevGilboaReceiverSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevGilboaSenderSim_eq`: distributional
  agreement of the word simulators with `revGilboaReceiverSim` and `revGilboaSenderSim`.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_revGilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_revGilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_wordRevGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_wordRevGilboaSenderSim`: uniform
  strict-PPT certificates for both reductions and both simulators.
* `RevGilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_blockOTSenderInd`,
  `RevGilboaVOLEFamily.negligible_corruptSenderAdvantage_of_blockOTRecvInd`:
  uniform asymptotic Reverse-Gilboa Base-VOLE security headlines.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-- Uniform asymptotic Reverse-Gilboa Base-VOLE family over an arbitrary dyadic finite commutative
ring family `R` (no `CharP _ 2` restriction) and a growing-batch `ExecBaseOTFamily` over
`R.Carrier n`. -/
structure RevGilboaVOLEFamily where
  /-- Growing dyadic commutative ring family. -/
  R : BitRingFamily
  /-- Growing-batch Base-OT family over `R.Carrier n` with word-level execution. -/
  otFam : ExecBaseOTFamily R.Carrier R.bitLen R.equiv
  /-- Nonzero batch size at every parameter `n`. -/
  [dNeZero : ∀ n, NeZero (otFam.d n)]
  /-- VOLE length `t n`. -/
  t : ℕ → ℕ
  /-- Additive basis `pow2 n : Fin (otFam.d n) → R.Carrier n`. -/
  pow2 : ∀ n, Fin (otFam.d n) → R.Carrier n
  /-- Word-level basis list matching `pow2 n`. -/
  wordPow2 : ℕ → List (List Bool)
  /-- Agreement of `wordPow2` with `pow2`. -/
  wordPow2_eq : ∀ n, wordPow2 n = R.encodeVec n (pow2 n)

attribute [instance] RevGilboaVOLEFamily.dNeZero

namespace RevGilboaVOLEFamily

/-- Uniform strict-PPT efficiency bundle for a `RevGilboaVOLEFamily`. -/
structure IsEfficient (F : RevGilboaVOLEFamily) : Prop where
  /-- Ring arithmetic is polynomial-time. -/
  ring : F.R.IsEfficient
  /-- Underlying `ExecBaseOTFamily` is uniform strict-PPT. -/
  ot : F.otFam.IsEfficient
  /-- `t` is unary-polytime computable. -/
  t : ComputableInPolyTime F.t encUnary encUnary
  /-- `wordPow2` is polytime computable. -/
  wordPow2 : ComputableInPolyTime F.wordPow2 encUnary (encList encBits)

/-- Encode a typed `VOLECorrelation` into `WordVOLECorr`. -/
@[expose] def encodeCorr (F : RevGilboaVOLEFamily) (n : ℕ)
    (c : VOLECorrelation (F.R.Carrier n) (F.t n)) : WordVOLECorr :=
  ⟨F.R.encodeVec n c.u, F.R.encodeVec n c.v, F.R.encodeElem n c.delta, F.R.encodeVec n c.w⟩

/-- Encode a typed `RevGilboaReceiverView` into `WordRevGilboaReceiverView`. -/
@[expose] def encodeReceiverView (F : RevGilboaVOLEFamily) (n : ℕ)
    (v : RevGilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool)) :
    WordRevGilboaReceiverView :=
  ⟨F.R.encodeElem n v.delta, List.ofFn fun j => F.R.encodeVec n (v.masks j),
    List.ofFn v.trOT, F.R.encodeVec n v.w⟩

/-- Encode a typed `RevGilboaSenderView` into `WordRevGilboaSenderView`. -/
@[expose] def encodeSenderView (F : RevGilboaVOLEFamily) (n : ℕ)
    (v : RevGilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool)) :
    WordRevGilboaSenderView :=
  ⟨List.ofFn fun j => List.ofFn (v.uBits j), List.ofFn fun j => F.R.encodeVec n (v.otChosen j),
    List.ofFn v.trOT, F.R.encodeVec n v.v⟩

/-- Typed scalar `Δ` decoded from a word schedule `delta : ℕ → List Bool`. -/
@[expose] def typedDelta (F : RevGilboaVOLEFamily) (delta : ℕ → List Bool) (n : ℕ) :
    F.R.Carrier n :=
  F.R.decodeElem n (delta n)

/-- Typed per-block choice bit vectors decoded from `γ : ℕ → List (List Bool)`. -/
@[expose] def typedGamma (F : RevGilboaVOLEFamily) (γ : ℕ → List (List Bool)) (n : ℕ) :
    Fin (F.t n) → Fin (F.otFam.d n) → Bool :=
  fun j i => ((γ n).getD j.val []).getD i.val false

/-- Bridge from a word-level Reverse-Gilboa receiver distinguisher to a typed distinguisher. -/
@[expose] def typedRecvDist (F : RevGilboaVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool) (n : ℕ) :
    VOLECorrelation (F.R.Carrier n) (F.t n) ×
      RevGilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool) → ProbComp Bool :=
  fun p => D n (F.encodeCorr n p.1, F.encodeReceiverView n p.2)

/-- Bridge from a word-level Reverse-Gilboa sender distinguisher to a typed distinguisher. -/
@[expose] def typedSenderDist (F : RevGilboaVOLEFamily)
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool) (n : ℕ) :
    RevGilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool) ×
      VOLECorrelation (F.R.Carrier n) (F.t n) → ProbComp Bool :=
  fun p => D n (F.encodeSenderView n p.1, F.encodeCorr n p.2)

/-- Uniform block-indexed corrupted-Receiver OT-Sender reduction directly applying
`revGilboaToOTSenderDist`. -/
@[expose] noncomputable def revGilboaWordToOTSenderDist (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTSenderChal) : ProbComp Bool :=
  if hj : input.blockIdx < F.t n then
    revGilboaToOTSenderDist (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTS n) (F.typedDelta delta n)
      (F.typedGamma γ n) (F.typedRecvDist D n) ⟨input.blockIdx, hj⟩
      (F.R.decodeVec n (F.otFam.d n) input.masks)
      (input.chal.trS, F.R.decodeVec n (F.otFam.d n) input.chal.chosen)
  else pure false

/-- Uniform block-indexed corrupted-Sender OT-Receiver reduction directly applying
`revGilboaToOTRecvDist`. -/
@[expose] noncomputable def revGilboaWordToOTRecvDist (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTRecvChal) : ProbComp Bool :=
  if hj : input.blockIdx < F.t n then
    revGilboaToOTRecvDist (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTR n) (F.typedDelta delta n)
      (F.typedGamma γ n) (F.typedSenderDist D n) ⟨input.blockIdx, hj⟩
      (F.R.decodeVec n (F.otFam.d n) input.masks)
      (F.R.decodeVec n (F.otFam.d n) input.chal.chosen, input.chal.trR)
  else pure false

private def wordOtMul2BasisPairs (F : RevGilboaVOLEFamily) (n : ℕ)
    (deltaW : List Bool) (rW : List (List Bool)) : List WordMsgPair :=
  let pow2W := F.wordPow2 n
  (List.range (F.otFam.d n)).map fun i =>
    let ri := rW.getD i (F.R.wordZero n)
    let p2i := pow2W.getD i (F.R.wordZero n)
    WordMsgPair.mk (F.R.wordNeg n ri) (F.R.wordSub n (F.R.wordMul n deltaW p2i) ri)

/-- Word-level corrupted VOLE-Receiver simulator matching `revGilboaReceiverSim`. -/
noncomputable def wordRevGilboaReceiverSim (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : List Bool) (w : List (List Bool)) : ProbComp WordRevGilboaReceiverView := do
  let deltaC := BitString.listXor (F.R.bitLen n) [delta]
  let wC := F.R.wordCanonVec n (F.t n) w
  let r ← (List.range (F.t n)).mapM fun j =>
    F.R.wordSampleAdditiveShares n (F.otFam.d n) (wC.getD j (F.R.wordZero n))
  let trOT ← (List.range (F.t n)).mapM fun j =>
    F.otFam.wordSimOTS n (wordOtMul2BasisPairs F n deltaC (r.getD j []))
  return ⟨deltaC, r, trOT, wC⟩

/-- Word-level corrupted VOLE-Sender simulator matching `revGilboaSenderSim`. -/
noncomputable def wordRevGilboaSenderSim (F : RevGilboaVOLEFamily) (n : ℕ)
    (γ : List (List Bool)) (v : List (List Bool)) : ProbComp WordRevGilboaSenderView := do
  let γC := (List.range (F.t n)).map fun j => wordCanonBits (F.otFam.d n) (γ.getD j [])
  let vC := F.R.wordCanonVec n (F.t n) v
  let chosen ← (List.range (F.t n)).mapM fun j =>
    F.R.wordSampleAdditiveShares n (F.otFam.d n) (F.R.wordNeg n (vC.getD j (F.R.wordZero n)))
  let trOT ← (List.range (F.t n)).mapM fun j =>
    F.otFam.wordSimOTR n (γC.getD j []) (chosen.getD j [])
  return ⟨γC, chosen, trOT, vC⟩

private noncomputable def wordRevBlockReal (F : RevGilboaVOLEFamily) (isSender : Bool) (n : ℕ)
    (deltaC : List Bool) (γk : List Bool) : ProbComp WordRevGilboaBlock := do
  let rk ← (List.range (F.otFam.d n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)
  let res ← F.otFam.wordExec n (wordOtMul2BasisPairs F n deltaC rk) γk
  return if isSender then ⟨res.chosen, res.trR, F.R.wordSum n rk⟩
    else ⟨rk, res.trS, F.R.wordNeg n (F.R.wordSum n res.chosen)⟩

private noncomputable def wordRevBlockSim (F : RevGilboaVOLEFamily) (isSender : Bool) (n : ℕ)
    (deltaC : List Bool) (γk : List Bool) : ProbComp WordRevGilboaBlock :=
  if isSender then do
    let vk ← BitString.sampleList (F.R.bitLen n)
    let chosenk ← F.R.wordSampleAdditiveShares n (F.otFam.d n) (F.R.wordNeg n vk)
    let trR ← F.otFam.wordSimOTR n γk chosenk
    let uK := F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk
    return ⟨chosenk, trR, F.R.wordAdd n (F.R.wordMul n uK deltaC) vk⟩
  else do
    let wk ← BitString.sampleList (F.R.bitLen n)
    let rk ← F.R.wordSampleAdditiveShares n (F.otFam.d n) wk
    let trS ← F.otFam.wordSimOTS n (wordOtMul2BasisPairs F n deltaC rk)
    let uK := F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk
    return ⟨rk, trS, F.R.wordSub n wk (F.R.wordMul n uK deltaC)⟩

private noncomputable def wordRevHybridBlocks (F : RevGilboaVOLEFamily) (isSender : Bool)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool)) (n j : ℕ)
    (chalBlock : WordRevGilboaBlock) : ProbComp (List WordRevGilboaBlock) :=
  let deltaC := BitString.listXor (F.R.bitLen n) [delta n]
  (List.range (F.t n)).mapM fun k =>
    let γk := wordCanonBits (F.otFam.d n) ((γ n).getD k [])
    if k < j then wordRevBlockSim F isSender n deltaC γk
    else if k = j then pure chalBlock
    else wordRevBlockReal F isSender n deltaC γk

private noncomputable def wordRevOTSenderReduction (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTSenderChal) : ProbComp Bool :=
  if input.blockIdx < F.t n then do
    let deltaC := BitString.listXor (F.R.bitLen n) [delta n]
    let rjC := F.R.wordCanonVec n (F.otFam.d n) input.masks
    let chC := F.R.wordCanonVec n (F.otFam.d n) input.chal.chosen
    let chalBlock : WordRevGilboaBlock :=
      ⟨rjC, input.chal.trS, F.R.wordNeg n (F.R.wordSum n chC)⟩
    let blocks ← wordRevHybridBlocks F false delta γ n input.blockIdx chalBlock
    let rMat := blocks.map WordRevGilboaBlock.row
    let wVec := rMat.map (F.R.wordSum n)
    let uVec := (List.range (F.t n)).map fun k =>
      F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) (wordCanonBits (F.otFam.d n) ((γ n).getD k []))
    let vVec := blocks.map WordRevGilboaBlock.share
    let trOT := blocks.map WordRevGilboaBlock.trOT
    D n (⟨uVec, vVec, deltaC, wVec⟩, ⟨deltaC, rMat, trOT, wVec⟩)
  else pure false

private noncomputable def wordRevOTRecvReduction (F : RevGilboaVOLEFamily) (delta : ℕ → List Bool)
    (γ : ℕ → List (List Bool))
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTRecvChal) : ProbComp Bool :=
  if input.blockIdx < F.t n then do
    let deltaC := BitString.listXor (F.R.bitLen n) [delta n]
    let rjC := F.R.wordCanonVec n (F.otFam.d n) input.masks
    let chC := F.R.wordCanonVec n (F.otFam.d n) input.chal.chosen
    let chalBlock : WordRevGilboaBlock := ⟨chC, input.chal.trR, F.R.wordSum n rjC⟩
    let blocks ← wordRevHybridBlocks F true delta γ n input.blockIdx chalBlock
    let γC := (List.range (F.t n)).map fun k => wordCanonBits (F.otFam.d n) ((γ n).getD k [])
    let chosenMat := blocks.map WordRevGilboaBlock.row
    let vVec := chosenMat.map fun row => F.R.wordNeg n (F.R.wordSum n row)
    let uVec := γC.map fun γk => F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk
    let wVec := blocks.map WordRevGilboaBlock.share
    let trOT := blocks.map WordRevGilboaBlock.trOT
    D n (⟨γC, chosenMat, trOT, vVec⟩, ⟨uVec, vVec, deltaC, wVec⟩)
  else pure false

private theorem wordOtMul2BasisPairs_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (r : Fin (F.otFam.d n) → F.R.Carrier n) :
    wordOtMul2BasisPairs F n (F.R.encodeElem n delta) (F.R.encodeVec n r) =
      F.otFam.encodePairs n (otMul2BasisPairs (R := F.R.Carrier n) (F.pow2 n) delta r) := by
  apply List.ext_getElem (by simp [wordOtMul2BasisPairs, BaseOTFamily.encodePairs])
  intro i hi _
  simp only [wordOtMul2BasisPairs, List.length_map, List.length_range] at hi
  simp only [wordOtMul2BasisPairs, BaseOTFamily.encodePairs, List.getElem_map,
    List.getElem_range, List.getElem_ofFn, F.wordPow2_eq, BitRingFamily.encodeVec,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
  congr 1
  · simp only [BitRingFamily.encodeElem, otMul2BasisPairs, Bool.false_eq_true, ↓reduceIte,
      zero_sub]
    exact F.R.wordNeg_eq n (r ⟨i, hi⟩)
  · simp only [BitRingFamily.encodeElem, F.R.wordMul_eq, otMul2BasisPairs, ↓reduceIte]
    exact F.R.wordSub_eq n (delta * F.pow2 n ⟨i, hi⟩) (r ⟨i, hi⟩)

private theorem eval_wordRevBlockReal_false_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockReal F false n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaRecvBlockReal (F.pow2 n) (F.otFam.ot n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.masks, b.trOT, F.R.encodeElem n b.shareV⟩ := by
  unfold wordRevBlockReal revGilboaRecvBlockReal
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.R.eval_sampleVec_eq_uniform n (F.otFam.d n), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun rk => ?_)
  dsimp only [Function.comp_def]
  rw [wordOtMul2BasisPairs_eq]
  change (ProbComp.eval (F.otFam.wordExec n (List.ofFn fun i =>
      ⟨List.ofFn (F.R.equiv n (otMul2BasisPairs (F.pow2 n) delta rk i false)),
       List.ofFn (F.R.equiv n (otMul2BasisPairs (F.pow2 n) delta rk i true))⟩)
      (List.ofFn γk))).bind _ = _
  rw [F.otFam.eval_wordExec_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  simp only [Function.comp_def, PMF.pure_map]
  change PMF.pure (WordRevGilboaBlock.mk _ _
      (F.R.wordNeg n (F.R.wordSum n (F.R.encodeVec n res.chosen)))) = _
  rw [F.R.wordSum_encodeVec]
  simp only [BitRingFamily.encodeElem, F.R.wordNeg_eq]

private theorem eval_wordRevBlockSim_false_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockSim F false n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaRecvBlockSim (F.pow2 n) (F.otFam.simOTS n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.masks, b.trOT, F.R.encodeElem n b.shareV⟩ := by
  unfold wordRevBlockSim revGilboaRecvBlockSim
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.R.eval_sampleList_eq_uniform n, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun wk => ?_)
  dsimp only [Function.comp_def]
  rw [F.R.eval_wordSampleAdditiveShares_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun rk => ?_)
  dsimp only [Function.comp_def]
  rw [wordOtMul2BasisPairs_eq]
  change (ProbComp.eval (F.otFam.wordSimOTS n (List.ofFn fun i =>
      ⟨List.ofFn (F.R.equiv n (otMul2BasisPairs (F.pow2 n) delta rk i false)),
       List.ofFn (F.R.equiv n (otMul2BasisPairs (F.pow2 n) delta rk i true))⟩))).bind _ = _
  rw [F.otFam.eval_wordSimOTS_eq]
  refine congrArg (PMF.bind _) (funext fun trS => ?_)
  simp only [PMF.pure_map, F.wordPow2_eq, F.R.wordToDelta_eq, BitRingFamily.encodeElem,
    F.R.wordMul_eq]
  change PMF.pure (WordRevGilboaBlock.mk _ _ (F.R.wordSub n (F.R.encodeElem n wk)
      (F.R.encodeElem n (toDelta (F.pow2 n) γk * delta)))) = _
  rw [F.R.wordSub_eq]
  rfl

private theorem eval_wordRevBlockReal_true_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockReal F true n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaSendBlockReal (F.pow2 n) (F.otFam.ot n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.chosen, b.trOT, F.R.encodeElem n b.shareW⟩ := by
  unfold wordRevBlockReal revGilboaSendBlockReal
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.R.eval_sampleVec_eq_uniform n (F.otFam.d n), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun rk => ?_)
  dsimp only [Function.comp_def]
  rw [wordOtMul2BasisPairs_eq]
  change (ProbComp.eval (F.otFam.wordExec n (List.ofFn fun i =>
      ⟨List.ofFn (F.R.equiv n (otMul2BasisPairs (F.pow2 n) delta rk i false)),
       List.ofFn (F.R.equiv n (otMul2BasisPairs (F.pow2 n) delta rk i true))⟩)
      (List.ofFn γk))).bind _ = _
  rw [F.otFam.eval_wordExec_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  simp only [Function.comp_def, PMF.pure_map]
  rw [F.R.wordSum_encodeVec]
  rfl

private theorem eval_wordRevBlockSim_true_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockSim F true n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaSendBlockSim (F.pow2 n) (F.otFam.simOTR n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.chosen, b.trOT, F.R.encodeElem n b.shareW⟩ := by
  unfold wordRevBlockSim revGilboaSendBlockSim
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.R.eval_sampleList_eq_uniform n, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun vk => ?_)
  dsimp only [Function.comp_def]
  have hneg : F.R.wordNeg n (F.R.encodeElem n vk) = F.R.encodeElem n (-vk) := F.R.wordNeg_eq n vk
  rw [hneg, F.R.eval_wordSampleAdditiveShares_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun chosenk => ?_)
  dsimp only [Function.comp_def]
  change (ProbComp.eval (F.otFam.wordSimOTR n (List.ofFn γk)
      (List.ofFn fun i => List.ofFn (F.R.equiv n (chosenk i))))).bind _ = _
  rw [F.otFam.eval_wordSimOTR_eq]
  refine congrArg (PMF.bind _) (funext fun trR => ?_)
  simp only [PMF.pure_map, F.wordPow2_eq, F.R.wordToDelta_eq, BitRingFamily.encodeElem,
    F.R.wordMul_eq, F.R.wordAdd_eq]

private theorem eval_wordRevOTSenderReduction_eq (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTSenderChal) :
    ProbComp.eval (wordRevOTSenderReduction F delta γ D n input) =
      ProbComp.eval (F.revGilboaWordToOTSenderDist delta γ D n input) := by
  rcases input with ⟨j, rj, chal⟩
  unfold wordRevOTSenderReduction wordRevHybridBlocks revGilboaWordToOTSenderDist
  by_cases hj : j < F.t n
  · simp only [hj, ↓reduceIte, ↓reduceDIte, revGilboaToOTSenderDist, ProbComp.eval_bind]
    have hdel : BitString.listXor (F.R.bitLen n) [delta n] =
        F.R.encodeElem n (F.typedDelta delta n) := (F.R.encodeElem_decodeElem_eq_listXor n _).symm
    let tReal := fun k => revGilboaRecvBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let tSim := fun k => revGilboaRecvBlockSim (F.pow2 n) (F.otFam.simOTS n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let blk : RevGilboaRecvBlock (F.otFam.d n) (F.R.Carrier n) (List Bool) :=
      ⟨F.R.decodeVec n (F.otFam.d n) rj, chal.trS,
        -(∑ i : Fin (F.otFam.d n), F.R.decodeVec n (F.otFam.d n) chal.chosen i)⟩
    have hblocks := Game.eval_mapM_range_hybrid_eq_pi_update hj
      (wSim := fun k => wordRevBlockSim F false n (F.R.encodeElem n (F.typedDelta delta n))
        (wordCanonBits (F.otFam.d n) ((γ n).getD k [])))
      (wChal := fun _ => pure ⟨F.R.wordCanonVec n (F.otFam.d n) rj, chal.trS,
        F.R.wordNeg n (F.R.wordSum n (F.R.wordCanonVec n (F.otFam.d n) chal.chosen))⟩)
      (wReal := fun k => wordRevBlockReal F false n (F.R.encodeElem n (F.typedDelta delta n))
        (wordCanonBits (F.otFam.d n) ((γ n).getD k [])))
      (tReal := tReal) (tSim := tSim) (tChal := pure blk)
      (enc := fun b => ⟨F.R.encodeVec n b.masks, b.trOT, F.R.encodeElem n b.shareV⟩)
      (hSim := fun k => by
        rw [wordCanonBits_eq]
        exact eval_wordRevBlockSim_false_eq F n _ _)
      (hChal := by
        simp only [blk, F.R.wordCanonVec_eq, F.R.wordSum_encodeVec, ProbComp.eval_pure,
          PMF.pure_map, BitRingFamily.encodeElem, F.R.wordNeg_eq])
      (hReal := fun k => by
        rw [wordCanonBits_eq]
        exact eval_wordRevBlockReal_false_eq F n _ _)
    rw [hdel, hblocks, PMF.bind_map]
    have hslot := Game.eval_piSlotDistinguisher tReal tSim
      (fun blocks =>
        let r : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (blocks k).masks
        let w := revGilboaComputeW r
        F.typedRecvDist D n (⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
          fun k => (blocks k).shareV, F.typedDelta delta n, w⟩,
          ⟨F.typedDelta delta n, r, fun k => (blocks k).trOT, w⟩)) ⟨j, hj⟩ (pure blk)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hslot
    rw [show ProbComp.eval (Game.piSlotDistinguisher _ _ _ _ _) = _ from hslot]
    refine congrArg (PMF.bind _) (funext fun blocks => ?_)
    have hu : ((List.range (F.t n)).map fun k =>
        F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n)
          (wordCanonBits (F.otFam.d n) ((γ n).getD k []))) =
        F.R.encodeVec n (fun k => toDelta (F.pow2 n) (F.typedGamma γ n k)) := by
      apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
      intro k hk _
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range, wordCanonBits_eq, F.wordPow2_eq,
        F.R.wordToDelta_eq]
      simp only [BitRingFamily.encodeVec, List.getElem_ofFn]
      rfl
    have hw : ((List.ofFn fun k => WordRevGilboaBlock.mk (F.R.encodeVec n (blocks k).masks)
        (blocks k).trOT (F.R.encodeElem n (blocks k).shareV)).map WordRevGilboaBlock.row).map
        (F.R.wordSum n) = F.R.encodeVec n (revGilboaComputeW fun k => (blocks k).masks) := by
      simp only [List.map_ofFn, Function.comp_def, F.R.wordSum_encodeVec]
      rfl
    dsimp only [Function.comp_def]
    rw [hu, hw]
    simp only [typedRecvDist, encodeCorr, encodeReceiverView, List.map_ofFn,
      Function.comp_def, BitRingFamily.encodeVec]
  · simp [hj]

private theorem eval_wordRevOTRecvReduction_eq (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTRecvChal) :
    ProbComp.eval (wordRevOTRecvReduction F delta γ D n input) =
      ProbComp.eval (F.revGilboaWordToOTRecvDist delta γ D n input) := by
  rcases input with ⟨j, rj, chal⟩
  unfold wordRevOTRecvReduction wordRevHybridBlocks revGilboaWordToOTRecvDist
  by_cases hj : j < F.t n
  · simp only [hj, ↓reduceIte, ↓reduceDIte, revGilboaToOTRecvDist, ProbComp.eval_bind]
    have hdel : BitString.listXor (F.R.bitLen n) [delta n] =
        F.R.encodeElem n (F.typedDelta delta n) := (F.R.encodeElem_decodeElem_eq_listXor n _).symm
    let tReal := fun k => revGilboaSendBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let tSim := fun k => revGilboaSendBlockSim (F.pow2 n) (F.otFam.simOTR n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let blk : RevGilboaSendBlock (F.otFam.d n) (F.R.Carrier n) (List Bool) :=
      ⟨F.R.decodeVec n (F.otFam.d n) chal.chosen, chal.trR,
        ∑ i : Fin (F.otFam.d n), F.R.decodeVec n (F.otFam.d n) rj i⟩
    have hblocks := Game.eval_mapM_range_hybrid_eq_pi_update hj
      (wSim := fun k => wordRevBlockSim F true n (F.R.encodeElem n (F.typedDelta delta n))
        (wordCanonBits (F.otFam.d n) ((γ n).getD k [])))
      (wChal := fun _ => pure ⟨F.R.wordCanonVec n (F.otFam.d n) chal.chosen, chal.trR,
        F.R.wordSum n (F.R.wordCanonVec n (F.otFam.d n) rj)⟩)
      (wReal := fun k => wordRevBlockReal F true n (F.R.encodeElem n (F.typedDelta delta n))
        (wordCanonBits (F.otFam.d n) ((γ n).getD k [])))
      (tReal := tReal) (tSim := tSim) (tChal := pure blk)
      (enc := fun b => ⟨F.R.encodeVec n b.chosen, b.trOT, F.R.encodeElem n b.shareW⟩)
      (hSim := fun k => by rw [wordCanonBits_eq]; exact eval_wordRevBlockSim_true_eq F n _ _)
      (hChal := by
        simp only [blk, F.R.wordCanonVec_eq, F.R.wordSum_encodeVec, ProbComp.eval_pure,
          PMF.pure_map])
      (hReal := fun k => by rw [wordCanonBits_eq]; exact eval_wordRevBlockReal_true_eq F n _ _)
    rw [hdel, hblocks, PMF.bind_map]
    have hslot := Game.eval_piSlotDistinguisher tReal tSim
      (fun blocks =>
        let chosen : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (blocks k).chosen
        F.typedSenderDist D n (⟨F.typedGamma γ n, chosen, fun k => (blocks k).trOT,
          revGilboaComputeV chosen⟩, ⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
          revGilboaComputeV chosen, F.typedDelta delta n, fun k => (blocks k).shareW⟩))
      ⟨j, hj⟩ (pure blk)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hslot
    rw [show ProbComp.eval (Game.piSlotDistinguisher _ _ _ _ _) = _ from hslot]
    refine congrArg (PMF.bind _) (funext fun blocks => ?_)
    have hγ : ((List.range (F.t n)).map fun k => wordCanonBits (F.otFam.d n) ((γ n).getD k [])) =
        List.ofFn fun k => List.ofFn (F.typedGamma γ n k) := by
      apply List.ext_getElem (by simp)
      intro k hk _
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, wordCanonBits_eq]
      rfl
    have hu : (List.ofFn fun k => List.ofFn (F.typedGamma γ n k)).map
        (fun γk => F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk) =
        F.R.encodeVec n (fun k => toDelta (F.pow2 n) (F.typedGamma γ n k)) := by
      simp only [List.map_ofFn, Function.comp_def, F.wordPow2_eq, F.R.wordToDelta_eq]
      rfl
    have hv : ((List.ofFn fun k => WordRevGilboaBlock.mk (F.R.encodeVec n (blocks k).chosen)
        (blocks k).trOT (F.R.encodeElem n (blocks k).shareW)).map WordRevGilboaBlock.row).map
        (fun row => F.R.wordNeg n (F.R.wordSum n row)) =
        F.R.encodeVec n (revGilboaComputeV fun k => (blocks k).chosen) := by
      simp only [List.map_ofFn, Function.comp_def, F.R.wordSum_encodeVec]
      simp only [BitRingFamily.encodeElem, F.R.wordNeg_eq]
      rfl
    dsimp only [Function.comp_def]
    rw [hγ, hu, hv]
    simp only [typedSenderDist, encodeSenderView, encodeCorr, List.map_ofFn,
      Function.comp_def, BitRingFamily.encodeVec]
  · simp [hj]

/-- Distributional equality of `wordRevGilboaReceiverSim` with `revGilboaReceiverSim`. -/
theorem eval_wordRevGilboaReceiverSim_eq (F : RevGilboaVOLEFamily) (n : ℕ) (delta : List Bool)
    (w : List (List Bool)) :
    ProbComp.eval (F.wordRevGilboaReceiverSim n delta w) =
      (ProbComp.eval (revGilboaReceiverSim (F.pow2 n) (F.otFam.simOTS n) (F.R.decodeElem n delta)
        (F.R.decodeVec n (F.t n) w))).map (F.encodeReceiverView n) := by
  unfold wordRevGilboaReceiverSim revGilboaReceiverSim
  have hdel : BitString.listXor (F.R.bitLen n) [delta] =
      F.R.encodeElem n (F.R.decodeElem n delta) := (F.R.encodeElem_decodeElem_eq_listXor n _).symm
  have hr : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.R.wordSampleAdditiveShares n (F.otFam.d n)
          ((F.R.wordCanonVec n (F.t n) w).getD j (F.R.wordZero n))) =
      (ProbComp.eval (OracleComp.pi fun j =>
        ProbComp.sampleAdditiveShares (F.otFam.d n) (F.R.decodeVec n (F.t n) w j))).map
        fun r => List.ofFn fun j => F.R.encodeVec n (r j) := by
    rw [F.R.wordCanonVec_eq]
    refine Game.eval_mapM_range_eq_pi_map _ _ (F.R.encodeVec n) fun j => ?_
    simp only [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.getD_some, F.R.eval_wordSampleAdditiveShares_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, hr, PMF.bind_map, hdel]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_def]
  have htr : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.otFam.wordSimOTS n (wordOtMul2BasisPairs F n (F.R.encodeElem n (F.R.decodeElem n delta))
          ((List.ofFn fun k => F.R.encodeVec n (r k)).getD j []))) =
      (ProbComp.eval (OracleComp.pi fun j =>
        F.otFam.simOTS n (otMul2BasisPairs (F.pow2 n) (F.R.decodeElem n delta) (r j)))).map
        List.ofFn := by
    refine Game.eval_mapM_range_eq_pi_map _ _ id fun j => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, wordOtMul2BasisPairs_eq, PMF.map_id]
    exact F.otFam.eval_wordSimOTS_eq n _
  rw [htr, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  simp only [Function.comp_def, PMF.pure_map, F.R.wordCanonVec_eq, encodeReceiverView]

/-- Distributional equality of `wordRevGilboaSenderSim` with `revGilboaSenderSim`. -/
theorem eval_wordRevGilboaSenderSim_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (γ : List (List Bool)) (v : List (List Bool)) :
    ProbComp.eval (F.wordRevGilboaSenderSim n γ v) =
      (ProbComp.eval (revGilboaSenderSim (F.otFam.simOTR n)
        (fun j i => (γ.getD j.val []).getD i.val false) (F.R.decodeVec n (F.t n) v))).map
        (F.encodeSenderView n) := by
  unfold wordRevGilboaSenderSim revGilboaSenderSim
  have hγ : ((List.range (F.t n)).map fun j => wordCanonBits (F.otFam.d n) (γ.getD j [])) =
      List.ofFn fun j : Fin (F.t n) => List.ofFn fun i : Fin (F.otFam.d n) =>
        (γ.getD j.val []).getD i.val false := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, wordCanonBits_eq]
  have hch : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.R.wordSampleAdditiveShares n (F.otFam.d n)
          (F.R.wordNeg n ((F.R.wordCanonVec n (F.t n) v).getD j (F.R.wordZero n)))) =
      (ProbComp.eval (OracleComp.pi fun j =>
        ProbComp.sampleAdditiveShares (F.otFam.d n) (-F.R.decodeVec n (F.t n) v j))).map
        fun chosen => List.ofFn fun j => F.R.encodeVec n (chosen j) := by
    rw [F.R.wordCanonVec_eq]
    refine Game.eval_mapM_range_eq_pi_map _ _ (F.R.encodeVec n) fun j => ?_
    simp only [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.getD_some]
    have hneg : F.R.wordNeg n (F.R.encodeElem n (F.R.decodeVec n (F.t n) v j)) =
        F.R.encodeElem n (-F.R.decodeVec n (F.t n) v j) := F.R.wordNeg_eq n _
    rw [hneg, F.R.eval_wordSampleAdditiveShares_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, hch, PMF.bind_map, hγ]
  refine congrArg (PMF.bind _) (funext fun chosen => ?_)
  dsimp only [Function.comp_def]
  have htr : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.otFam.wordSimOTR n
          ((List.ofFn fun k : Fin (F.t n) => List.ofFn fun i : Fin (F.otFam.d n) =>
            (γ.getD k.val []).getD i.val false).getD j [])
          ((List.ofFn fun k => F.R.encodeVec n (chosen k)).getD j [])) =
      (ProbComp.eval (OracleComp.pi fun j =>
        F.otFam.simOTR n (fun i => (γ.getD j.val []).getD i.val false) (chosen j))).map
        List.ofFn := by
    refine Game.eval_mapM_range_eq_pi_map _ _ id fun j => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, PMF.map_id]
    change ProbComp.eval (F.otFam.wordSimOTR n (List.ofFn _)
        (List.ofFn fun i => List.ofFn (F.R.equiv n (chosen j i)))) = _
    exact F.otFam.eval_wordSimOTR_eq n _ _
  rw [htr, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  simp only [Function.comp_def, PMF.pure_map, F.R.wordCanonVec_eq, encodeSenderView]

private theorem poly_wordOtMul2BasisPairs {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ} {deltaW : α → List Bool}
    {rW : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hdel : ComputableInPolyTime deltaW encIn encBits)
    (hr : ComputableInPolyTime rW encIn (encList encBits)) :
    ComputableInPolyTime (fun a => wordOtMul2BasisPairs F (param a) (deltaW a) (rW a))
      encIn (encList encWordMsgPair) := by
  have _ := hF.ot.toBase.d; have _ := hF.wordPow2; have _ := hF.ring.wordZero
  have _ := hF.ring.wordNeg; have _ := hF.ring.wordAdd; have _ := hF.ring.wordMul
  have hri : ComputableInPolyTime
      (fun p : α × ℕ => (rW p.1).getD p.2 (F.R.wordZero (param p.1)))
      (encProd encIn encUnary) encBits := by polytime
  have hp2i : ComputableInPolyTime
      (fun p : α × ℕ => (F.wordPow2 (param p.1)).getD p.2 (F.R.wordZero (param p.1)))
      (encProd encIn encUnary) encBits := by polytime
  have hneg : ComputableInPolyTime
      (fun p : α × ℕ => F.R.wordNeg (param p.1) ((rW p.1).getD p.2 (F.R.wordZero (param p.1))))
      (encProd encIn encUnary) encBits :=
    hF.ring.wordNeg.comp ((hparam.comp (.fst _ _)).prod hri)
  have hmul : ComputableInPolyTime
      (fun p : α × ℕ => F.R.wordMul (param p.1) (deltaW p.1)
        ((F.wordPow2 (param p.1)).getD p.2 (F.R.wordZero (param p.1))))
      (encProd encIn encUnary) encBits :=
    hF.ring.wordMul.comp (((hparam.comp (.fst _ _)).prod (hdel.comp (.fst _ _))).prod hp2i)
  have hsub : ComputableInPolyTime
      (fun p : α × ℕ => F.R.wordSub (param p.1)
        (F.R.wordMul (param p.1) (deltaW p.1)
          ((F.wordPow2 (param p.1)).getD p.2 (F.R.wordZero (param p.1))))
        ((rW p.1).getD p.2 (F.R.wordZero (param p.1))))
      (encProd encIn encUnary) encBits :=
    hF.ring.wordAdd.comp (((hparam.comp (.fst _ _)).prod hmul).prod hneg)
  have hstep : ComputableInPolyTime (fun p : α × ℕ =>
      let ri := (rW p.1).getD p.2 (F.R.wordZero (param p.1))
      let p2i := (F.wordPow2 (param p.1)).getD p.2 (F.R.wordZero (param p.1))
      WordMsgPair.mk (F.R.wordNeg (param p.1) ri)
        (F.R.wordSub (param p.1) (F.R.wordMul (param p.1) (deltaW p.1) p2i) ri))
      (encProd encIn encUnary) encWordMsgPair := by polytime
  exact ComputableInPolyTime.mapWithInput (by polytime) hstep

private theorem isPPTOn_wordRevBlockReal {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    (isSender : Bool) {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ}
    {deltaC γk : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hdel : ComputableInPolyTime deltaC encIn encBits)
    (hγk : ComputableInPolyTime γk encIn encBits) :
    IsPPTOn encIn encWordRevGilboaBlock fun a =>
      wordRevBlockReal F isSender (param a) (deltaC a) (γk a) := by
  have _ := hF.ot.toBase.d; have _ := hF.ring.bitLen
  have _ := hF.ot.wordExec; have _ := hF.ring.wordNeg
  have hrk : IsPPTOn encIn (encList encBits) fun a =>
      (List.range (F.otFam.d (param a))).mapM fun _ =>
        BitString.sampleList (F.R.bitLen (param a)) := by
    have hs : IsPPTOn (encProd encIn encUnary) encBits fun p =>
        BitString.sampleList (F.R.bitLen (param p.1)) := by realize_ppt
    exact hs.mapMWith (by polytime)
  have hpairs := poly_wordOtMul2BasisPairs hF (encIn := encProd encIn (encList encBits))
    (hparam.comp (.fst _ _)) (hdel.comp (.fst _ _)) (.snd _ _)
  let eOut := encProd (encProd encIn (encList encBits)) encWordBaseOTExecResult
  cases isSender
  · have hsum := BitRingFamily.poly_wordSum hF.ring (encIn := eOut)
      (hparam.comp (.comp (.fst _ _) (.fst _ _)))
      (by polytime : ComputableInPolyTime (fun p : (α × List (List Bool)) × WordBaseOTExecResult =>
        p.2.chosen) eOut (encList encBits))
    simp only [wordRevBlockReal, Bool.false_eq_true, ↓reduceIte]
    realize_ppt
  · have hsum := BitRingFamily.poly_wordSum hF.ring (encIn := eOut)
      (hparam.comp (.comp (.fst _ _) (.fst _ _))) (ComputableInPolyTime.comp (.snd _ _) (.fst _ _))
    simp only [wordRevBlockReal, ↓reduceIte]
    realize_ppt

private theorem isPPTOn_wordRevBlockSim {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    (isSender : Bool) {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ}
    {deltaC γk : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hdel : ComputableInPolyTime deltaC encIn encBits)
    (hγk : ComputableInPolyTime γk encIn encBits) :
    IsPPTOn encIn encWordRevGilboaBlock fun a =>
      wordRevBlockSim F isSender (param a) (deltaC a) (γk a) := by
  have _ := hF.ot.toBase.d; have _ := hF.ring.bitLen; have _ := hF.ot.toBase.wordSimOTS
  have _ := hF.ot.toBase.wordSimOTR; have _ := hF.wordPow2; have _ := hF.ring.wordMul
  have _ := hF.ring.wordAdd; have _ := hF.ring.wordNeg
  have hp1 := hparam.comp (.fst encIn encBits)
  let e2 := encProd (encProd encIn encBits) (encList encBits)
  have heIn2 : ComputableInPolyTime (fun p : (α × List Bool) × List (List Bool) => p.1.1)
      e2 encIn := ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
  let e3 := encProd e2 encBits
  have heIn3 : ComputableInPolyTime
      (fun p : ((α × List Bool) × List (List Bool)) × List Bool => p.1.1.1) e3 encIn :=
    heIn2.comp (.fst _ _)
  have hp3 := hparam.comp heIn3
  have huK := BitRingFamily.poly_wordToDelta hF.ring (encIn := e3)
    hp3 (hF.ot.toBase.d.comp hp3) (hF.wordPow2.comp hp3) (hγk.comp heIn3)
  cases isSender
  · have hrk := BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring
      (encIn := encProd encIn encBits) hp1 (hF.ot.toBase.d.comp hp1) (.snd _ _)
    have hpairs := poly_wordOtMul2BasisPairs hF (encIn := e2)
      (hparam.comp heIn2) (hdel.comp heIn2) (.snd _ _)
    simp only [wordRevBlockSim, Bool.false_eq_true, ↓reduceIte, BitRingFamily.wordSub]
    realize_ppt
  · have hch := BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring
      (encIn := encProd encIn encBits) hp1 (hF.ot.toBase.d.comp hp1)
      (by polytime : ComputableInPolyTime (fun p : α × List Bool => F.R.wordNeg (param p.1) p.2)
        (encProd encIn encBits) encBits)
    simp only [wordRevBlockSim, ↓reduceIte]
    realize_ppt

private theorem isPPTOn_wordRevHybridBlocks {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    (isSender : Bool) {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    {α : Type} {encIn : α ↪ List Bool} {param blockIdx : α → ℕ}
    {chalBlock : α → WordRevGilboaBlock}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hidx : ComputableInPolyTime blockIdx encIn encUnary)
    (hchal : ComputableInPolyTime chalBlock encIn encWordRevGilboaBlock) :
    IsPPTOn encIn (encList encWordRevGilboaBlock) fun a =>
      wordRevHybridBlocks F isSender delta γ (param a) (blockIdx a) (chalBlock a) := by
  have _ := hF.ot.toBase.d; have _ := hF.t; have _ := hF.ring.bitLen
  let eL := encProd encIn encUnary
  have hnL : ComputableInPolyTime (fun q : α × ℕ => param q.1) eL encUnary :=
    hparam.comp (.fst _ _)
  have hdelC : ComputableInPolyTime
      (fun q : α × ℕ => BitString.listXor (F.R.bitLen (param q.1)) [delta (param q.1)])
      eL encBits := by polytime
  have hγk := poly_wordCanonBits (encIn := eL) (hF.ot.toBase.d.comp hnL)
    (by polytime : ComputableInPolyTime (fun q : α × ℕ => (γ (param q.1)).getD q.2 []) eL encBits)
  have hsim := isPPTOn_wordRevBlockSim hF isSender (encIn := eL) hnL hdelC hγk
  have hreal := isPPTOn_wordRevBlockReal hF isSender (encIn := eL) hnL hdelC hγk
  have hstep : IsPPTOn eL encWordRevGilboaBlock fun q =>
      let deltaC := BitString.listXor (F.R.bitLen (param q.1)) [delta (param q.1)]
      let γk := wordCanonBits (F.otFam.d (param q.1)) ((γ (param q.1)).getD q.2 [])
      if q.2 < blockIdx q.1 then wordRevBlockSim F isSender (param q.1) deltaC γk
      else if q.2 = blockIdx q.1 then pure (chalBlock q.1)
      else wordRevBlockReal F isSender (param q.1) deltaC γk := by realize_ppt
  exact hstep.mapMWith (by polytime)

/-- Uniform strict-PPT certificate for `revGilboaWordToOTSenderDist`. -/
theorem isPPTOn_revGilboaWordToOTSenderDist {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    {D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hD : IsPPTOn encRevGilboaRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encBlockOTSenderChalInput encBool fun p =>
      F.revGilboaWordToOTSenderDist delta γ D p.1 p.2 := by
  refine (?_ : IsPPTOn encBlockOTSenderChalInput encBool fun p =>
      wordRevOTSenderReduction F delta γ D p.1 p.2).congr
    fun p => eval_wordRevOTSenderReduction_eq F delta γ D p.1 p.2
  have _ := hF.ot.toBase.d; have _ := hF.t; have _ := hF.ring.bitLen
  have _ := hF.ring.wordNeg; have _ := hF.wordPow2
  let eIn := encBlockOTSenderChalInput
  let ePost := encProd eIn (encList encWordRevGilboaBlock)
  have hchal : ComputableInPolyTime (fun p : ℕ × WordBlockOTSenderChal =>
      WordRevGilboaBlock.mk (F.R.wordCanonVec p.1 (F.otFam.d p.1) p.2.masks) p.2.chal.trS
        (F.R.wordNeg p.1 (F.R.wordSum p.1 (F.R.wordCanonVec p.1 (F.otFam.d p.1) p.2.chal.chosen))))
      eIn encWordRevGilboaBlock := by
    have hmasks := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eIn) (.fst _ _)
      (hF.ot.toBase.d.comp (.fst _ _))
      (by polytime : ComputableInPolyTime (fun p : ℕ × WordBlockOTSenderChal => p.2.masks)
        eIn (encList encBits))
    have hch := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eIn) (.fst _ _)
      (hF.ot.toBase.d.comp (.fst _ _))
      (by polytime : ComputableInPolyTime (fun p : ℕ × WordBlockOTSenderChal => p.2.chal.chosen)
        eIn (encList encBits))
    have _ := BitRingFamily.poly_wordSum hF.ring (encIn := eIn) (.fst _ _) hch
    exact encWordRevGilboaBlock_mk_polyTime hmasks (by polytime) (by polytime)
  have hblocks := isPPTOn_wordRevHybridBlocks hF false hdel hγ (.fst _ _)
    (by polytime : ComputableInPolyTime (fun p : ℕ × WordBlockOTSenderChal => p.2.blockIdx)
      eIn encUnary) hchal
  have hnP : ComputableInPolyTime (fun q : ((ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock) × ℕ => q.1.1.1) (encProd ePost encUnary) encUnary :=
    ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
  have hwVec : ComputableInPolyTime (fun p : (ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock => (p.2.map WordRevGilboaBlock.row).map (F.R.wordSum p.1.1))
      ePost (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (BitRingFamily.poly_wordSum hF.ring (encIn := encProd ePost (encList encBits))
        (ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))) (.snd _ _))
  have huVec : ComputableInPolyTime (fun p : (ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock => (List.range (F.t p.1.1)).map fun k =>
        F.R.wordToDelta p.1.1 (F.otFam.d p.1.1) (F.wordPow2 p.1.1)
          (wordCanonBits (F.otFam.d p.1.1) ((γ p.1.1).getD k []))) ePost (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (BitRingFamily.poly_wordToDelta hF.ring (encIn := encProd ePost encUnary)
        hnP (hF.ot.toBase.d.comp hnP) (hF.wordPow2.comp hnP)
        (poly_wordCanonBits (encIn := encProd ePost encUnary) (hF.ot.toBase.d.comp hnP)
          (by polytime)))
  have hdelP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock => BitString.listXor (F.R.bitLen p.1.1) [delta p.1.1])
      ePost encBits := by polytime
  have hshareP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock => p.2.map WordRevGilboaBlock.share) ePost (encList encBits) := by
    polytime
  have hrowP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock => p.2.map WordRevGilboaBlock.row)
      ePost (encList (encList encBits)) := by polytime
  have htrP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock => p.2.map WordRevGilboaBlock.trOT) ePost (encList encBits) := by
    polytime
  have hcorr := encWordVOLECorr_mk_polyTime huVec hshareP hdelP hwVec
  have hview := encWordRevGilboaReceiverView_mk_polyTime hdelP hrowP htrP hwVec
  have hcall : IsPPTOn ePost encBool fun p =>
      let deltaC := BitString.listXor (F.R.bitLen p.1.1) [delta p.1.1]
      let rMat := p.2.map WordRevGilboaBlock.row
      let wVec := rMat.map (F.R.wordSum p.1.1)
      let uVec := (List.range (F.t p.1.1)).map fun k =>
        F.R.wordToDelta p.1.1 (F.otFam.d p.1.1) (F.wordPow2 p.1.1)
          (wordCanonBits (F.otFam.d p.1.1) ((γ p.1.1).getD k []))
      D p.1.1 (⟨uVec, p.2.map WordRevGilboaBlock.share, deltaC, wVec⟩,
        ⟨deltaC, rMat, p.2.map WordRevGilboaBlock.trOT, wVec⟩) :=
    hD.preprocess ((ComputableInPolyTime.comp (.fst _ _) (.fst _ _)).prod (hcorr.prod hview))
  exact IsPPTOn.ite (by polytime) (hblocks.bind_pair hcall) (by realize_ppt)

/-- Uniform strict-PPT certificate for `revGilboaWordToOTRecvDist`. -/
theorem isPPTOn_revGilboaWordToOTRecvDist {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    {D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hD : IsPPTOn encRevGilboaSenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encBlockOTRecvChalInput encBool fun p =>
      F.revGilboaWordToOTRecvDist delta γ D p.1 p.2 := by
  refine (?_ : IsPPTOn encBlockOTRecvChalInput encBool fun p =>
      wordRevOTRecvReduction F delta γ D p.1 p.2).congr
    fun p => eval_wordRevOTRecvReduction_eq F delta γ D p.1 p.2
  have _ := hF.ot.toBase.d; have _ := hF.t; have _ := hF.ring.bitLen
  have _ := hF.ring.wordNeg; have _ := hF.wordPow2
  let eIn := encBlockOTRecvChalInput
  let ePost := encProd eIn (encList encWordRevGilboaBlock)
  have hchal : ComputableInPolyTime (fun p : ℕ × WordBlockOTRecvChal =>
      WordRevGilboaBlock.mk (F.R.wordCanonVec p.1 (F.otFam.d p.1) p.2.chal.chosen) p.2.chal.trR
        (F.R.wordSum p.1 (F.R.wordCanonVec p.1 (F.otFam.d p.1) p.2.masks)))
      eIn encWordRevGilboaBlock := by
    have hch := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eIn) (.fst _ _)
      (hF.ot.toBase.d.comp (.fst _ _))
      (by polytime : ComputableInPolyTime (fun p : ℕ × WordBlockOTRecvChal => p.2.chal.chosen)
        eIn (encList encBits))
    have hrj := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eIn) (.fst _ _)
      (hF.ot.toBase.d.comp (.fst _ _))
      (by polytime : ComputableInPolyTime (fun p : ℕ × WordBlockOTRecvChal => p.2.masks)
        eIn (encList encBits))
    have hsum := BitRingFamily.poly_wordSum hF.ring (encIn := eIn) (.fst _ _) hrj
    exact encWordRevGilboaBlock_mk_polyTime hch (by polytime) hsum
  have hblocks := isPPTOn_wordRevHybridBlocks hF true hdel hγ (.fst _ _)
    (by polytime : ComputableInPolyTime (fun p : ℕ × WordBlockOTRecvChal => p.2.blockIdx)
      eIn encUnary) hchal
  have hnP : ComputableInPolyTime (fun q : ((ℕ × WordBlockOTRecvChal) ×
      List WordRevGilboaBlock) × ℕ => q.1.1.1) (encProd ePost encUnary) encUnary :=
    ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
  have hγC : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) × List WordRevGilboaBlock =>
      (List.range (F.t p.1.1)).map fun k => wordCanonBits (F.otFam.d p.1.1) ((γ p.1.1).getD k []))
      ePost (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (poly_wordCanonBits (encIn := encProd ePost encUnary) (hF.ot.toBase.d.comp hnP) (by polytime))
  have hvVec : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) × List WordRevGilboaBlock =>
      (p.2.map WordRevGilboaBlock.row).map fun row => F.R.wordNeg p.1.1 (F.R.wordSum p.1.1 row))
      ePost (encList encBits) := by
    have _ := BitRingFamily.poly_wordSum hF.ring (encIn := encProd ePost (encList encBits))
      (ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))) (.snd _ _)
    exact ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  have huVec : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) × List WordRevGilboaBlock =>
      ((List.range (F.t p.1.1)).map fun k =>
        wordCanonBits (F.otFam.d p.1.1) ((γ p.1.1).getD k [])).map
        fun γk => F.R.wordToDelta p.1.1 (F.otFam.d p.1.1) (F.wordPow2 p.1.1) γk)
      ePost (encList encBits) := by
    have hnB : ComputableInPolyTime (fun q : ((ℕ × WordBlockOTRecvChal) ×
        List WordRevGilboaBlock) × List Bool => q.1.1.1) (encProd ePost encBits) encUnary :=
      ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
    exact ComputableInPolyTime.mapWithInput hγC
      (BitRingFamily.poly_wordToDelta hF.ring (encIn := encProd ePost encBits)
        hnB (hF.ot.toBase.d.comp hnB) (hF.wordPow2.comp hnB) (.snd _ _))
  have hdelP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) ×
      List WordRevGilboaBlock => BitString.listXor (F.R.bitLen p.1.1) [delta p.1.1])
      ePost encBits := by polytime
  have hrowP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) ×
      List WordRevGilboaBlock => p.2.map WordRevGilboaBlock.row)
      ePost (encList (encList encBits)) := by polytime
  have htrP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) ×
      List WordRevGilboaBlock => p.2.map WordRevGilboaBlock.trOT) ePost (encList encBits) := by
    polytime
  have hshareP : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) ×
      List WordRevGilboaBlock => p.2.map WordRevGilboaBlock.share) ePost (encList encBits) := by
    polytime
  have hview := encWordRevGilboaSenderView_mk_polyTime hγC hrowP htrP hvVec
  have hcorr := encWordVOLECorr_mk_polyTime huVec hvVec hdelP hshareP
  have hcall : IsPPTOn ePost encBool fun p =>
      let deltaC := BitString.listXor (F.R.bitLen p.1.1) [delta p.1.1]
      let γC := (List.range (F.t p.1.1)).map fun k =>
        wordCanonBits (F.otFam.d p.1.1) ((γ p.1.1).getD k [])
      let chosenMat := p.2.map WordRevGilboaBlock.row
      let vVec := chosenMat.map fun row => F.R.wordNeg p.1.1 (F.R.wordSum p.1.1 row)
      let uVec := γC.map fun γk => F.R.wordToDelta p.1.1 (F.otFam.d p.1.1) (F.wordPow2 p.1.1) γk
      D p.1.1 (⟨γC, chosenMat, p.2.map WordRevGilboaBlock.trOT, vVec⟩,
        ⟨uVec, vVec, deltaC, p.2.map WordRevGilboaBlock.share⟩) :=
    hD.preprocess ((ComputableInPolyTime.comp (.fst _ _) (.fst _ _)).prod (hview.prod hcorr))
  exact IsPPTOn.ite (by polytime) (hblocks.bind_pair hcall) (by realize_ppt)

/-- Uniform strict-PPT certificate for `wordRevGilboaReceiverSim`. -/
theorem isPPTOn_wordRevGilboaReceiverSim {F : RevGilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordRevGilboaReceiverView
      fun p => F.wordRevGilboaReceiverSim p.1 p.2.1 p.2.2 := by
  have _ := hF.ot.toBase.d; have _ := hF.t; have _ := hF.ring.bitLen
  have _ := hF.ring.wordZero; have _ := hF.ot.toBase.wordSimOTS
  let eIn := encProd encUnary (encProd encBits (encList encBits))
  have hwC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eIn)
    (.fst _ _) (hF.t.comp (.fst _ _)) (ComputableInPolyTime.comp (.snd _ _) (.snd _ _))
  have hr : IsPPTOn eIn (encList (encList encBits)) fun p =>
      let wC := F.R.wordCanonVec p.1 (F.t p.1) p.2.2
      (List.range (F.t p.1)).mapM fun j =>
        F.R.wordSampleAdditiveShares p.1 (F.otFam.d p.1) (wC.getD j (F.R.wordZero p.1)) := by
    have hnL : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List (List Bool)) × ℕ => q.1.1)
        (encProd eIn encUnary) encUnary := ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
    have _ := BitRingFamily.poly_wordCanonVec hF.ring (encIn := encProd eIn encUnary)
      hnL (hF.t.comp hnL) (ComputableInPolyTime.comp (.snd _ _) (.comp (.snd _ _) (.fst _ _)))
    have hstep := BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring
      (encIn := encProd eIn encUnary) hnL (hF.ot.toBase.d.comp hnL)
      (by polytime : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List (List Bool)) × ℕ =>
          (F.R.wordCanonVec q.1.1 (F.t q.1.1) q.1.2.2).getD q.2 (F.R.wordZero q.1.1))
        (encProd eIn encUnary) encBits)
    exact hstep.mapMWith (by polytime)
  have htr : IsPPTOn (encProd eIn (encList (encList encBits))) (encList encBits) fun q =>
      let deltaC := BitString.listXor (F.R.bitLen q.1.1) [q.1.2.1]
      (List.range (F.t q.1.1)).mapM fun j =>
        F.otFam.wordSimOTS q.1.1 (wordOtMul2BasisPairs F q.1.1 deltaC (q.2.getD j [])) := by
    let eL := encProd (encProd eIn (encList (encList encBits))) encUnary
    have hnL : ComputableInPolyTime
        (fun r : ((ℕ × List Bool × List (List Bool)) × List (List (List Bool))) × ℕ => r.1.1.1)
        eL encUnary := ComputableInPolyTime.comp (.fst _ _) (.comp (.fst _ _) (.fst _ _))
    have hdelL : ComputableInPolyTime
        (fun r : ((ℕ × List Bool × List (List Bool)) × List (List (List Bool))) × ℕ =>
          BitString.listXor (F.R.bitLen r.1.1.1) [r.1.1.2.1]) eL encBits := by polytime
    have hrowL : ComputableInPolyTime
        (fun r : ((ℕ × List Bool × List (List Bool)) × List (List (List Bool))) × ℕ =>
          r.1.2.getD r.2 []) eL (encList encBits) := by polytime
    have hpairs := poly_wordOtMul2BasisPairs hF (encIn := eL) hnL hdelL hrowL
    have hstep : IsPPTOn eL encBits fun r =>
        let deltaC := BitString.listXor (F.R.bitLen r.1.1.1) [r.1.1.2.1]
        F.otFam.wordSimOTS r.1.1.1 (wordOtMul2BasisPairs F r.1.1.1 deltaC (r.1.2.getD r.2 [])) :=
      hF.ot.toBase.wordSimOTS.preprocess (hnL.prod hpairs)
    exact hstep.mapMWith (by polytime)
  let eAll := encProd (encProd eIn (encList (encList encBits))) (encList encBits)
  have heInAll : ComputableInPolyTime
      (fun q : ((ℕ × List Bool × List (List Bool)) × List (List (List Bool))) × List (List Bool) =>
        q.1.1) eAll eIn := ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
  have hdelA : ComputableInPolyTime
      (fun q : ((ℕ × List Bool × List (List Bool)) × List (List (List Bool))) × List (List Bool) =>
        BitString.listXor (F.R.bitLen q.1.1.1) [q.1.1.2.1]) eAll encBits := by polytime
  have hret := encWordRevGilboaReceiverView_mk_polyTime hdelA
    (ComputableInPolyTime.comp (.snd _ _) (.fst _ _)) (.snd _ _) (hwC.comp heInAll)
  exact hr.bind_pair (htr.map_pair hret)

private theorem isPPTOn_wordRevSenderSimTr {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    (hγC : ComputableInPolyTime (fun p : ℕ × List (List Bool) × List (List Bool) =>
      (List.range (F.t p.1)).map fun j => wordCanonBits (F.otFam.d p.1) (p.2.1.getD j []))
      (encProd encUnary (encProd (encList encBits) (encList encBits))) (encList encBits)) :
    IsPPTOn (encProd (encProd encUnary (encProd (encList encBits) (encList encBits)))
      (encList (encList encBits))) (encList encBits) fun q =>
      let γC := (List.range (F.t q.1.1)).map fun j =>
        wordCanonBits (F.otFam.d q.1.1) (q.1.2.1.getD j [])
      (List.range (F.t q.1.1)).mapM fun j =>
        F.otFam.wordSimOTR q.1.1 (γC.getD j []) (q.2.getD j []) := by
  have _ := hF.ot.toBase.d; have _ := hF.t
  let eIn := encProd encUnary (encProd (encList encBits) (encList encBits))
  let eL := encProd (encProd eIn (encList (encList encBits))) encUnary
  have heInL : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool) × List (List Bool)) × List (List (List Bool))) × ℕ =>
        r.1.1) eL eIn := ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
  have hnL : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool) × List (List Bool)) × List (List (List Bool))) × ℕ =>
        r.1.1.1) eL encUnary := ComputableInPolyTime.comp (.fst _ _) heInL
  have _ := hγC.comp heInL
  have hγElem : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool) × List (List Bool)) × List (List (List Bool))) × ℕ =>
        ((List.range (F.t r.1.1.1)).map fun j =>
          wordCanonBits (F.otFam.d r.1.1.1) (r.1.1.2.1.getD j [])).getD r.2 [])
      eL encBits := by polytime
  have hchElem : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool) × List (List Bool)) × List (List (List Bool))) × ℕ =>
        r.1.2.getD r.2 []) eL (encList encBits) := by polytime
  have hstep : IsPPTOn eL encBits fun r =>
      let γC := (List.range (F.t r.1.1.1)).map fun j =>
        wordCanonBits (F.otFam.d r.1.1.1) (r.1.1.2.1.getD j [])
      F.otFam.wordSimOTR r.1.1.1 (γC.getD r.2 []) (r.1.2.getD r.2 []) :=
    hF.ot.toBase.wordSimOTR.preprocess (hnL.prod (hγElem.prod hchElem))
  exact hstep.mapMWith (by polytime)

/-- Uniform strict-PPT certificate for `wordRevGilboaSenderSim`. -/
theorem isPPTOn_wordRevGilboaSenderSim {F : RevGilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encBits)))
      encWordRevGilboaSenderView fun p => F.wordRevGilboaSenderSim p.1 p.2.1 p.2.2 := by
  have _ := hF.ot.toBase.d; have _ := hF.t; have _ := hF.ring.wordZero; have _ := hF.ring.wordNeg
  let eIn := encProd encUnary (encProd (encList encBits) (encList encBits))
  have hγC : ComputableInPolyTime (fun p : ℕ × List (List Bool) × List (List Bool) =>
      (List.range (F.t p.1)).map fun j => wordCanonBits (F.otFam.d p.1) (p.2.1.getD j []))
      eIn (encList encBits) := by
    have hnL : ComputableInPolyTime
        (fun q : (ℕ × List (List Bool) × List (List Bool)) × ℕ => q.1.1)
        (encProd eIn encUnary) encUnary := ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
    exact ComputableInPolyTime.mapWithInput (by polytime)
      (poly_wordCanonBits (encIn := encProd eIn encUnary) (hF.ot.toBase.d.comp hnL) (by polytime))
  have hvC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eIn)
    (.fst _ _) (hF.t.comp (.fst _ _)) (ComputableInPolyTime.comp (.snd _ _) (.snd _ _))
  have hch : IsPPTOn eIn (encList (encList encBits)) fun p =>
      let vC := F.R.wordCanonVec p.1 (F.t p.1) p.2.2
      (List.range (F.t p.1)).mapM fun j =>
        F.R.wordSampleAdditiveShares p.1 (F.otFam.d p.1)
          (F.R.wordNeg p.1 (vC.getD j (F.R.wordZero p.1))) := by
    have hnL : ComputableInPolyTime
        (fun q : (ℕ × List (List Bool) × List (List Bool)) × ℕ => q.1.1)
        (encProd eIn encUnary) encUnary := ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
    have _ := BitRingFamily.poly_wordCanonVec hF.ring (encIn := encProd eIn encUnary)
      hnL (hF.t.comp hnL) (ComputableInPolyTime.comp (.snd _ _) (.comp (.snd _ _) (.fst _ _)))
    have hstep := BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring
      (encIn := encProd eIn encUnary) hnL (hF.ot.toBase.d.comp hnL)
      (by polytime : ComputableInPolyTime
        (fun q : (ℕ × List (List Bool) × List (List Bool)) × ℕ =>
          F.R.wordNeg q.1.1 ((F.R.wordCanonVec q.1.1 (F.t q.1.1) q.1.2.2).getD q.2
            (F.R.wordZero q.1.1)))
        (encProd eIn encUnary) encBits)
    exact hstep.mapMWith (by polytime)
  let eAll := encProd (encProd eIn (encList (encList encBits))) (encList encBits)
  have heInAll : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool) × List (List Bool)) × List (List (List Bool))) ×
        List (List Bool) => q.1.1) eAll eIn := ComputableInPolyTime.comp (.fst _ _) (.fst _ _)
  have hret := encWordRevGilboaSenderView_mk_polyTime (hγC.comp heInAll)
    (ComputableInPolyTime.comp (.snd _ _) (.fst _ _)) (.snd _ _) (hvC.comp heInAll)
  exact hch.bind_pair ((isPPTOn_wordRevSenderSimTr hF hγC).map_pair hret)

/-- Real randomized-block OT-Sender game for `RevGilboaVOLEFamily` against word distinguisher `A`.
-/
@[expose] noncomputable def blockOTSenderRealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let out ← (F.otFam.ot n).exec m (F.typedGamma γ n ⟨j, hj⟩)
        A n ⟨j, F.R.encodeVec n rj,
          ⟨F.otFam.encodePairs n m, out.senderTranscript, F.R.encodeVec n out.chosen⟩⟩
      else pure false

/-- Ideal randomized-block OT-Sender game for `RevGilboaVOLEFamily` against word distinguisher `A`.
-/
@[expose] noncomputable def blockOTSenderIdealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let trS ← F.otFam.simOTS n m
        A n ⟨j, F.R.encodeVec n rj,
          ⟨F.otFam.encodePairs n m, trS,
            F.R.encodeVec n fun i => m i (F.typedGamma γ n ⟨j, hj⟩ i)⟩⟩
      else pure false

/-- Real randomized-block OT-Receiver game for `RevGilboaVOLEFamily` against word distinguisher `A`.
-/
@[expose] noncomputable def blockOTRecvRealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let out ← (F.otFam.ot n).exec m (F.typedGamma γ n ⟨j, hj⟩)
        A n ⟨j, F.R.encodeVec n rj,
          ⟨F.otFam.encodePairs n m, F.R.encodeVec n out.chosen, out.receiverTranscript⟩⟩
      else pure false

/-- Ideal randomized-block OT-Receiver game for `RevGilboaVOLEFamily` against word distinguisher
`A`. -/
@[expose] noncomputable def blockOTRecvIdealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let chosen : Fin (F.otFam.d n) → F.R.Carrier n := fun i => m i (F.typedGamma γ n ⟨j, hj⟩ i)
        let trR ← F.otFam.simOTR n (F.typedGamma γ n ⟨j, hj⟩) chosen
        A n ⟨j, F.R.encodeVec n rj, ⟨F.otFam.encodePairs n m, F.R.encodeVec n chosen, trR⟩⟩
      else pure false

/-- Randomized-block semi-honest Base-OT sender security for `RevGilboaVOLEFamily`, novel to this
library: along schedules `(delta, γ)`, every uniform strict-PPT distinguisher reading `(1ⁿ, chal)`
via `encBlockOTSenderChalInput` has negligible advantage distinguishing `F.blockOTSenderRealGame`
from `F.blockOTSenderIdealGame` (sampling a block index `j` via `ProbComp.sampleUniformInterval`,
a fresh uniform mask vector `r_j`, and feeding `otMul2BasisPairs pow2 Δ r_j` into `otFam`,
inheriting `BaseOTScheme`'s declared-transcript / declared-state semantics). Because the
distinguisher receives the sampled `(j, r_j)` and OT inputs, this notion follows from textbook
non-uniform all-inputs semi-honest OT security (for a scheme whose declared transcripts are the
parties' views, via averaging over `(j, r_j)` and fixing a worst-case pair as advice), which makes
it plausible for any standard semi-honest batch OT scheme. It is not known to follow from the
library's uniform fixed-schedule theorem
`ObliviousKEMFamily.negligible_corruptSenderAdvantage_of_obliviousPkInd` because a uniform
reduction cannot fix a worst-case `(j, r_j)` ahead of time; bridging KEM-OT to randomized-input OT
is tracked under #13167. -/
@[expose] def BlockOTSenderInd (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool)) : Prop :=
  Game.Indistinguishable (F.blockOTSenderRealGame delta γ) (F.blockOTSenderIdealGame delta γ)
    (fun A => IsPPTOn encBlockOTSenderChalInput encBool fun p => A p.1 p.2)

/-- Randomized-block semi-honest Base-OT receiver security for `RevGilboaVOLEFamily`, novel to this
library: along schedules `(delta, γ)`, every uniform strict-PPT distinguisher reading `(1ⁿ, chal)`
via `encBlockOTRecvChalInput` has negligible advantage distinguishing `F.blockOTRecvRealGame` from
`F.blockOTRecvIdealGame` (sampling a block index `j` via `ProbComp.sampleUniformInterval`, a
fresh uniform mask vector `r_j`, and feeding `otMul2BasisPairs pow2 Δ r_j` into `otFam`,
inheriting `BaseOTScheme`'s declared-transcript / declared-state semantics). Because the
distinguisher receives the sampled `(j, r_j)` and OT inputs, this notion follows from textbook
non-uniform all-inputs semi-honest OT security (for a scheme whose declared transcripts are the
parties' views, via averaging over `(j, r_j)` and fixing a worst-case pair as advice), which makes
it plausible for any standard semi-honest batch OT scheme. It is not known to follow from the
library's uniform fixed-schedule theorem
`ObliviousKEMFamily.negligible_corruptReceiverAdvantage_of_obliviousEncapsInd` because a uniform
reduction cannot fix a worst-case `(j, r_j)` ahead of time; bridging KEM-OT to randomized-input OT
is tracked under #13167. -/
@[expose] def BlockOTRecvInd (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool)) : Prop :=
  Game.Indistinguishable (F.blockOTRecvRealGame delta γ) (F.blockOTRecvIdealGame delta γ)
    (fun A => IsPPTOn encBlockOTRecvChalInput encBool fun p => A p.1 p.2)

private theorem revGilboa_blockHybrid_negligible {t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    {realGame idealGame blockReal blockIdeal : ℕ → Game}
    (hBlock : Negligible fun n => Game.advantage (blockReal n) (blockIdeal n))
    (hStep : ∀ n, ∃ (α : Type) (fReal fSim : Fin (t n) → ProbComp α)
        (K : (Fin (t n) → α) → ProbComp Bool)
        (rSlot iSlot : Fin (t n) → ProbComp Bool),
      realGame n = ProbComp.eval (OracleComp.pi fReal >>= K) ∧
      idealGame n = ProbComp.eval (OracleComp.pi fSim >>= K) ∧
      blockReal n = ProbComp.eval (do
        let j? ← ProbComp.sampleUniformInterval (t n) n
        match j? with
        | none => pure false
        | some j => if hj : j < t n then rSlot ⟨j, hj⟩ else pure false) ∧
      blockIdeal n = ProbComp.eval (do
        let j? ← ProbComp.sampleUniformInterval (t n) n
        match j? with
        | none => pure false
        | some j => if hj : j < t n then iSlot ⟨j, hj⟩ else pure false) ∧
      (∀ j : Fin (t n), ProbComp.eval (rSlot j) =
        ProbComp.eval (OracleComp.pi (Game.hybridFamily fReal fSim j.val) >>= K)) ∧
      (∀ j : Fin (t n), ProbComp.eval (iSlot j) =
        ProbComp.eval (OracleComp.pi (Game.hybridFamily fReal fSim (j.val + 1)) >>= K))) :
    Negligible fun n => Game.advantage (realGame n) (idealGame n) := by
  have _ := negligible_inv_two_pow
  have hbound : ∀ n, Game.advantage (realGame n) (idealGame n) ≤
      (t n : ℝ≥0) * Game.advantage (blockReal n) (blockIdeal n) + ((2 : ℝ≥0) ^ n)⁻¹ := by
    intro n
    obtain ⟨α, fReal, fSim, K, rSlot, iSlot, hrEq, hiEq, hbr, hbi, hrSlot, hiSlot⟩ := hStep n
    let g : ℕ → Game := fun k =>
      ProbComp.eval (OracleComp.pi (Game.hybridFamily fReal fSim k) >>= K)
    have hR : blockReal n = (ProbComp.eval (ProbComp.sampleUniformInterval (t n) n)).bind
        fun j? => j?.elim (PMF.pure false) g := by
      rw [hbr]
      have h := Game.eval_bind_sampleUniformInterval_elim n (PMF.pure ())
        (fun j? _ => match j? with
          | none => pure false
          | some j => if hj : j < t n then rSlot ⟨j, hj⟩ else pure false)
        g (fun _ => ProbComp.eval_pure false)
        (fun j => by dsimp only; rw [dite_eq_left j.isLt, PMF.pure_bind]; exact hrSlot j)
      simpa only [PMF.pure_bind] using h
    have hI : blockIdeal n = (ProbComp.eval (ProbComp.sampleUniformInterval (t n) n)).bind
        fun j? => j?.elim (PMF.pure false) fun k => g (k + 1) := by
      rw [hbi]
      have h := Game.eval_bind_sampleUniformInterval_elim n (PMF.pure ())
        (fun j? _ => match j? with
          | none => pure false
          | some j => if hj : j < t n then iSlot ⟨j, hj⟩ else pure false)
        (fun k => g (k + 1)) (fun _ => ProbComp.eval_pure false)
        (fun j => by dsimp only; rw [dite_eq_left j.isLt, PMF.pure_bind]; exact hiSlot j)
      simpa only [PMF.pure_bind] using h
    rw [hrEq, hiEq]
    simpa only [g, Game.hybridFamily_zero, Game.hybridFamily_self, hR, hI] using
      Game.advantage_hybrid_interval_le (t n) n g
  negligible using hbound

/-- Along every deterministic polynomial-time input schedule `(delta, γ)` (with no `Δ ≠ 0` side
condition), if `F` satisfies the novel randomized-block Base-OT sender assumption
`F.BlockOTSenderInd delta γ`, then every uniform strict-PPT distinguisher `D` has `Negligible`
advantage in the declared-transcript / declared-state Reverse-Gilboa corrupted VOLE-Receiver
comparison game against `revGilboaReceiverSim`. -/
theorem negligible_corruptReceiverAdvantage_of_blockOTSenderInd {F : RevGilboaVOLEFamily}
    (hF : F.IsEfficient) {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hOT : F.BlockOTSenderInd delta γ)
    {D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool}
    (hD : IsPPTOn encRevGilboaRecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
            (F.typedGamma γ n)
          F.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewR ← revGilboaReceiverSim (F.pow2 n) (F.otFam.simOTS n) (F.typedDelta delta n) w
          let u : Fin (F.t n) → F.R.Carrier n := fun j => toDelta (F.pow2 n) (F.typedGamma γ n j)
          F.typedRecvDist D n (⟨u, fun j => w j - u j * F.typedDelta delta n,
            F.typedDelta delta n, w⟩, viewR)) := by
  refine revGilboa_blockHybrid_negligible hF.t.polynomiallyBounded
    (hOT (F.revGilboaWordToOTSenderDist delta γ D)
      (isPPTOn_revGilboaWordToOTSenderDist hF hdel hγ hD)) fun n => ?_
  let fReal := fun k => revGilboaRecvBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let fSim := fun k => revGilboaRecvBlockSim (F.pow2 n) (F.otFam.simOTS n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let K : (Fin (F.t n) → RevGilboaRecvBlock (F.otFam.d n) (F.R.Carrier n) (List Bool)) →
      ProbComp Bool := fun p =>
    let r : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (p k).masks
    let w := revGilboaComputeW r
    F.typedRecvDist D n (⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
      fun k => (p k).shareV, F.typedDelta delta n, w⟩, ⟨F.typedDelta delta n, r,
      fun k => (p k).trOT, w⟩)
  refine ⟨_, fReal, fSim, K,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let out ← (F.otFam.ot n).exec m (F.typedGamma γ n j)
      F.revGilboaWordToOTSenderDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        ⟨F.otFam.encodePairs n m, out.senderTranscript, F.R.encodeVec n out.chosen⟩⟩,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let trS ← F.otFam.simOTS n m
      F.revGilboaWordToOTSenderDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        ⟨F.otFam.encodePairs n m, trS,
          F.R.encodeVec n fun i => m i (F.typedGamma γ n j i)⟩⟩,
    revGilboaRecv_eval_real_eq _ _ _ _ _, revGilboaRecv_eval_sim_eq _ _ _ _ _, rfl, rfl,
    fun j => by
      simp only [revGilboaWordToOTSenderDist, j.isLt, ↓reduceDIte,
        BitRingFamily.decodeVec_encodeVec, revGilboaToOTSenderDist]
      rw [← Game.eval_piSlotDistinguisher_real fReal fSim K j]
      simp only [fReal, revGilboaRecvBlockReal, pmf_norm, ProbComp.eval_uniform]; rfl,
    fun j => by
      simp only [revGilboaWordToOTSenderDist, j.isLt, ↓reduceDIte,
        BitRingFamily.decodeVec_encodeVec]
      rw [← Game.eval_piSlotDistinguisher_ideal fReal fSim K j]
      simpa only [pmf_norm, ProbComp.eval_uniform] using
        (revGilboaRecv_slot_sim_eq (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTS n)
          (F.typedDelta delta n) (F.typedGamma γ n) (F.typedRecvDist D n) j).symm⟩

/-- Along every deterministic polynomial-time input schedule `(delta, γ)` (with no `Δ ≠ 0` side
condition), if `F` satisfies the novel randomized-block Base-OT receiver assumption
`F.BlockOTRecvInd delta γ`, then every uniform strict-PPT distinguisher `D` has `Negligible`
advantage in the declared-transcript / declared-state Reverse-Gilboa corrupted VOLE-Sender
comparison game against `revGilboaSenderSim`. -/
theorem negligible_corruptSenderAdvantage_of_blockOTRecvInd {F : RevGilboaVOLEFamily}
    (hF : F.IsEfficient) {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hOT : F.BlockOTRecvInd delta γ)
    {D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hD : IsPPTOn encRevGilboaSenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
            (F.typedGamma γ n)
          F.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let v ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewS ← revGilboaSenderSim (F.otFam.simOTR n) (F.typedGamma γ n) v
          F.typedSenderDist D n
            (viewS, voleSample (fun j => toDelta (F.pow2 n) (F.typedGamma γ n j)) v
              (F.typedDelta delta n))) := by
  refine revGilboa_blockHybrid_negligible hF.t.polynomiallyBounded
    (hOT (F.revGilboaWordToOTRecvDist delta γ D)
      (isPPTOn_revGilboaWordToOTRecvDist hF hdel hγ hD)) fun n => ?_
  let fReal := fun k => revGilboaSendBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let fSim := fun k => revGilboaSendBlockSim (F.pow2 n) (F.otFam.simOTR n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let K : (Fin (F.t n) → RevGilboaSendBlock (F.otFam.d n) (F.R.Carrier n) (List Bool)) →
      ProbComp Bool := fun p =>
    let chosen : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (p k).chosen
    F.typedSenderDist D n (⟨F.typedGamma γ n, chosen, fun k => (p k).trOT,
      revGilboaComputeV chosen⟩, ⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
      revGilboaComputeV chosen, F.typedDelta delta n, fun k => (p k).shareW⟩)
  refine ⟨_, fReal, fSim, K,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let out ← (F.otFam.ot n).exec m (F.typedGamma γ n j)
      F.revGilboaWordToOTRecvDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        ⟨F.otFam.encodePairs n m, F.R.encodeVec n out.chosen, out.receiverTranscript⟩⟩,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let chosen : Fin (F.otFam.d n) → F.R.Carrier n := fun i => m i (F.typedGamma γ n j i)
      let trR ← F.otFam.simOTR n (F.typedGamma γ n j) chosen
      F.revGilboaWordToOTRecvDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        ⟨F.otFam.encodePairs n m, F.R.encodeVec n chosen, trR⟩⟩,
    revGilboaSend_eval_real_eq _ _ _ _ _, revGilboaSend_eval_sim_eq _ _ _ _ _, rfl, rfl,
    fun j => by
      simp only [revGilboaWordToOTRecvDist, j.isLt, ↓reduceDIte, BitRingFamily.decodeVec_encodeVec,
        revGilboaToOTRecvDist]
      rw [← Game.eval_piSlotDistinguisher_real fReal fSim K j]
      simp only [fReal, revGilboaSendBlockReal, pmf_norm, ProbComp.eval_uniform]; rfl,
    fun j => by
      simp only [revGilboaWordToOTRecvDist, j.isLt, ↓reduceDIte, BitRingFamily.decodeVec_encodeVec]
      rw [← Game.eval_piSlotDistinguisher_ideal fReal fSim K j]
      simpa only [pmf_norm, ProbComp.eval_uniform] using
        (revGilboaSend_slot_sim_eq (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTR n)
          (F.typedDelta delta n) (F.typedGamma γ n) (F.typedSenderDist D n) j).symm⟩

end RevGilboaVOLEFamily

/-! ## Growing-Parameter Non-Vacuity Witness (Reverse Gilboa) -/

section ReverseWitness

private def revWitnessIdealWordExec (n : ℕ) (m : List WordMsgPair) (γ : List Bool) :
    ProbComp WordBaseOTExecResult :=
  pure ⟨[], (List.range (n + 1)).map fun i =>
    let p := m.getD i ⟨[], []⟩
    if γ.getD i false then p.m1 else p.m0, []⟩

private noncomputable def witnessRevFam : RevGilboaVOLEFamily where
  R := bitVecRingFamily
  otFam :=
    { d := fun n => n + 1
      ot := fun n => idealBaseOTScheme (n + 1) ([] : List Bool) ([] : List Bool)
      simOTS := fun _ _ => pure []
      simOTR := fun _ _ _ => pure []
      wordSimOTS := fun _ _ => pure []
      wordSimOTR := fun _ _ _ => pure []
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl
      wordExec := revWitnessIdealWordExec
      eval_wordExec_eq := fun n m γ => by
        simp only [revWitnessIdealWordExec, idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map]
        congr 1; congr 1
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
        cases γ ⟨i, hi⟩ <;> rfl }
  t n := n + 1
  pow2 _ _ := 1
  wordPow2 := bitVecWordPow2
  wordPow2_eq := bitVecWordPow2_eq

private theorem witnessRevFam_isEfficient : witnessRevFam.IsEfficient where
  ring := bitVecRingFamily_isEfficient
  ot :=
    { toBase :=
        { d := by unfold witnessRevFam; polytime
          msgLen := bitVecRingFamily_isEfficient.bitLen
          wordSimOTS := by unfold witnessRevFam; realize_ppt
          wordSimOTR := by unfold witnessRevFam; realize_ppt }
      wordExec := by
        unfold witnessRevFam revWitnessIdealWordExec
        have hch : ComputableInPolyTime (fun p : ℕ × List WordMsgPair × List Bool =>
            (List.range (p.1 + 1)).map fun i =>
              let pair := p.2.1.getD i ⟨[], []⟩
              if p.2.2.getD i false then pair.m1 else pair.m0)
            encWordBaseOTExecInput (encList encBits) := by
          have hs : ComputableInPolyTime (fun q : (ℕ × List WordMsgPair × List Bool) × ℕ =>
              let pair := q.1.2.1.getD q.2 ⟨[], []⟩
              if q.1.2.2.getD q.2 false then pair.m1 else pair.m0)
              (encProd encWordBaseOTExecInput encUnary) encBits := by polytime
          exact ComputableInPolyTime.mapWithInput (by polytime) hs
        realize_ppt }
  t := by unfold witnessRevFam; polytime
  wordPow2 := by unfold witnessRevFam bitVecWordPow2; polytime

/-- Growing-parameter uniform non-vacuity witness (`d n = t n = n + 1`, ring `Fin (n + 1) → ZMod 2`,
at `Δ = 0`) instantiating both Reverse-Gilboa asymptotic headlines and both strict-PPT simulator
certificates. -/
private example :
    let delZero : ℕ → List Bool := fun n => List.replicate (n + 1) false
    let γOne : ℕ → List (List Bool) := fun n => List.replicate (n + 1) (List.replicate (n + 1) true)
    (IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordRevGilboaReceiverView
      fun p => witnessRevFam.wordRevGilboaReceiverSim p.1 p.2.1 p.2.2) ∧
    (IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encBits)))
      encWordRevGilboaSenderView fun p => witnessRevFam.wordRevGilboaSenderSim p.1 p.2.1 p.2.2) ∧
    (∀ D, IsPPTOn encRevGilboaRecvInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (witnessRevFam.pow2 n) (witnessRevFam.otFam.ot n)
            (witnessRevFam.typedDelta delZero n) (witnessRevFam.typedGamma γOne n)
          witnessRevFam.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (witnessRevFam.t n) → witnessRevFam.R.Carrier n)
          let viewR ← revGilboaReceiverSim (witnessRevFam.pow2 n) (witnessRevFam.otFam.simOTS n)
            (witnessRevFam.typedDelta delZero n) w
          let u : Fin (witnessRevFam.t n) → witnessRevFam.R.Carrier n :=
            fun j => toDelta (witnessRevFam.pow2 n) (witnessRevFam.typedGamma γOne n j)
          witnessRevFam.typedRecvDist D n
            (⟨u, fun j => w j - u j * witnessRevFam.typedDelta delZero n,
              witnessRevFam.typedDelta delZero n, w⟩, viewR))) ∧
    (∀ D, IsPPTOn encRevGilboaSenderInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (witnessRevFam.pow2 n) (witnessRevFam.otFam.ot n)
            (witnessRevFam.typedDelta delZero n) (witnessRevFam.typedGamma γOne n)
          witnessRevFam.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let v ← ProbComp.uniform (Fin (witnessRevFam.t n) → witnessRevFam.R.Carrier n)
          let viewS ← revGilboaSenderSim (witnessRevFam.otFam.simOTR n)
            (witnessRevFam.typedGamma γOne n) v
          witnessRevFam.typedSenderDist D n
            (viewS, voleSample
              (fun j => toDelta (witnessRevFam.pow2 n) (witnessRevFam.typedGamma γOne n j)) v
              (witnessRevFam.typedDelta delZero n)))) := by
  intro delZero γOne
  have hdelZero : ComputableInPolyTime delZero encUnary encBits := by polytime
  have hγOne : ComputableInPolyTime γOne encUnary (encList encBits) := by polytime
  have hRevOTS : witnessRevFam.BlockOTSenderInd delZero γOne := fun A _ => by
    have heq : ∀ n, witnessRevFam.blockOTSenderRealGame delZero γOne A n =
        witnessRevFam.blockOTSenderIdealGame delZero γOne A n := fun n => by
      simp [RevGilboaVOLEFamily.blockOTSenderRealGame, RevGilboaVOLEFamily.blockOTSenderIdealGame,
        witnessRevFam, idealBaseOTScheme]
    simp [heq]
  have hRevOTR : witnessRevFam.BlockOTRecvInd delZero γOne := fun A _ => by
    have heq : ∀ n, witnessRevFam.blockOTRecvRealGame delZero γOne A n =
        witnessRevFam.blockOTRecvIdealGame delZero γOne A n := fun n => by
      simp [RevGilboaVOLEFamily.blockOTRecvRealGame, RevGilboaVOLEFamily.blockOTRecvIdealGame,
        witnessRevFam, idealBaseOTScheme]
    simp [heq]
  exact ⟨RevGilboaVOLEFamily.isPPTOn_wordRevGilboaReceiverSim witnessRevFam_isEfficient,
    RevGilboaVOLEFamily.isPPTOn_wordRevGilboaSenderSim witnessRevFam_isEfficient,
    fun D hD => RevGilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_blockOTSenderInd
      witnessRevFam_isEfficient hdelZero hγOne hRevOTS hD,
    fun D hD => RevGilboaVOLEFamily.negligible_corruptSenderAdvantage_of_blockOTRecvInd
      witnessRevFam_isEfficient hdelZero hγOne hRevOTR hD⟩

end ReverseWitness

end Cslib.Crypto.Protocols.VOLE
