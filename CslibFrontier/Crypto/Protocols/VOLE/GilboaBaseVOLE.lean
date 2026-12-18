/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Basic
public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Basis
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Basic -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Interactive Gilboa and Reverse-Gilboa Base-VOLE from Batched Base-OT

Formalizes two complementary semi-honest interactive Base-VOLE protocols producing a length-`t`
`Cslib.Crypto.Protocols.VOLE.VOLECorrelation F t`
(`∀ j, corr.w j = corr.u j * corr.delta + corr.v j`) from
`Cslib.Crypto.Protocols.OT.BaseOTScheme`, matching the party roles of
`CslibFrontier/Crypto/Protocols/VOLE/Basic.lean`: the **VOLE Sender** holds `(u, v)`
(`corr.senderView`) and the **VOLE Receiver** holds `(Δ, w)` (`corr.receiverView`). Uniform
strict-PPT efficiency certificates and asymptotic security headlines over growing bit-string
carriers live in `CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformBase.lean`,
`UniformForward.lean`, and `UniformReverse.lean`.

1. **Forward Gilboa Base-VOLE (VOLE Sender acts as OT-Sender, `d`-OT reuse; `[Gilboa1999]`,
   extended across `t` coordinates with a generator `G : PRG.Generator Seed (Fin t → F)`
   over a characteristic-2 commutative ring `F`):**
   * The VOLE Sender (OT-Sender) holds `u : Fin t → F`, samples `d` seed pairs
     `k : Fin d → Bool → Seed`, sets `v j = ∑ i, G (k i false) j`, and sends correction words
     `cw i j = G (k i false) j + G (k i true) j + pow2 i * u j`. Because `gilboaCorrectionWords`
     adds rather than subtracts `G (k i true) j`, correctness and simulation of this additive
     form rely on `CharP F 2` (whereas Reverse Gilboa below works over any finite commutative
     ring).
   * The VOLE Receiver (OT-Receiver) uses bit-decomposed `δ : Fin d → Bool`
     (`Δ = toDelta pow2 δ`) as OT choice bits and computes
     `w j = ∑ i, (G (chosen i) j + if δ i then cw i j else 0)`.
   * Correctness fails with probability at most `ot.failProb` (`gilboaBaseVole_correct_prob`, exact
     when `ot.failProb = 0` via `gilboaBaseVole_correct`).
   * **Separate view-and-output comparison games** (fixed-parameter concrete reductions; note that
     Forward Gilboa's sender and receiver theorems are separate comparison
     games rather than a two-sided realization of independent uniform-`v` `voleIdealDist`):
     - Corrupted VOLE Sender (`gilboaBaseVole_corruptSenderAdvantage_le`): compares the real
       execution against `gilboaSenderSim`, which chooses the sender's share `v` as a sum of `d`
       generator outputs (`gilboaComputeV G k`), bounded by the uniform average of
       `ot.corruptSenderAdvantage` on `gilboaToOTSenderDist`.
     - Corrupted VOLE Receiver when `∃ i, δ i = true`
       (`gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`): compares the real execution
       against an independent uniform `w ←$ (Fin t → F)` handed to `gilboaReceiverSim`, bounded by
       the uniform average of `ot.corruptReceiverAdvantage` on `gilboaToOTRecvDist` plus
       `∑ j : Fin d, G.advantage (fun v => ProbComp.eval (gilboaToPRGDist ... j v))`.
     - All-false choice-vector lower bound (`gilboaBaseVole_allFalse_lower_bound`): when
       `δ = fun _ => false`, the explicit test `gilboaAllFalseDist` achieves advantage at least
       `1 - |Seed| ^ d / |F| ^ t` against every simulator, separating the all-false choice vector
       from the active-bit reduction for length-increasing generators (`|Seed| ^ d ≪ |F| ^ t`).
       (Because a non-canonical basis `pow2` may admit an active-bit representation of scalar `0`,
       this obstruction is stated specifically for `δ = fun _ => false`.)

2. **Reverse-Gilboa Base-VOLE (VOLE Receiver acts as OT-Sender; arbitrary finite commutative ring
   `F`, no PRG and no `CharP F 2` restriction):**
   * Reuses `Cslib.Crypto.Protocols.MPC.otMul2BasisPairs`, `MPC.otMul2Basis_correct`,
     `MPC.otMul2BasisMaskEquiv`, and `MPC.otMul2Basis_share0_maskEquiv` from
     `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication/Basis.lean`, and
     `ProbComp.sampleAdditiveShares` from `CslibFrontier/Languages/Probabilistic/Sharing.lean`.
   * Runs `t` parallel `d`-bit Base-OT instances with the VOLE Receiver as OT-Sender sampling fresh
     uniform masks `r : Fin t → Fin d → F`, setting `w j = ∑ i, r j i`, and feeding
     `MPC.otMul2BasisPairs pow2 delta (r j)` into block `j`; the VOLE Sender acts as OT-Receiver
     holding choice bits `γ : Fin t → Fin d → Bool` (`u j = toDelta pow2 (γ j)`) and sets
     `v j = -(∑ i, otChosen j i)`.
   * Because `BaseOTScheme.exec` is schedule-free, it identifies which party supplies the OT pairs
     rather than which party sends the first network message (for example, instantiating the
     concrete bounds below with the Receiver-first 2-message KEM-OT in `BaseOTFromKEM.lean` has the
     VOLE Sender, as OT-Receiver, send the first message; for uniform asymptotic composition with
     `CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM/Uniform.lean`, see the randomized-input OT
     assumptions in `UniformForward.lean` and `UniformReverse.lean`, tracked under #13167). All
     security games here inherit `BaseOTScheme`'s declared-transcript / declared-state semi-honest
     model.
   * Correctness fails with probability at most `t * ot.failProb`
     (`revGilboaBaseVole_correct_prob`, exact via `revGilboaBaseVole_correct`).
   * Separate corrupted-party comparison games against ideal uniform-share VOLE correlations
     (`VOLE.voleSample` with `[NeZero d]`): both corrupted VOLE Receiver (for **every `Δ : F`
     including `Δ = 0`**, `revGilboaBaseVole_corruptReceiverAdvantage_le`, taking uniform `w`) and
     corrupted VOLE Sender (for every `(Δ, γ)`, `revGilboaBaseVole_corruptSenderAdvantage_le`,
     taking uniform `v`) are bounded by the sum of `t` block averages of
     `ot.corruptSenderAdvantage` / `ot.corruptReceiverAdvantage` over `Game.piSlotDistinguisher`.

## Scope and relation to existing modules

* **Downstream consumers and tracking:** Provides the interactive Base-VOLE layer for follow-up
  punctured-PRF / Silent-VOLE and subfield-VOLE protocols tracked under #13167. Uniform strict-PPT
  asymptotic reduction certificates and `Negligible` headlines over growing security parameters
  live in `CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformBase.lean`,
  `UniformForward.lean`, and `UniformReverse.lean` (#5293, #13167).
* `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication/Basis.lean` and
  `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication.lean`
  formalize scalar Gilboa multiplication over `ZMod q` with binary basis `2^i` and
  `PerfectSemiHonestPrivate` in ideal `batchOTWorld`. This module reuses the arbitrary-basis
  ring-algebra core for arbitrary field bases (including characteristic-2 extension fields where
  `2^i = 0` for `i ≥ 1`), adds multi-coordinate PRG-reused Gilboa and Reverse-Gilboa producing
  `VOLECorrelation F t`, and works over schedule-free computational fallible `BaseOTScheme`.
* Complements the non-interactive PCG expansion in
  `CslibFrontier/Crypto/Protocols/VOLE/PCG/SubfieldVOLE.lean`. Original concrete-security
  formalization grounded in [Gilboa1999] and [BoyleCGIKS2019]; it does not state a numbered result
  of either paper.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.toDelta`: additive bit-basis reconstruction.
* `Cslib.Crypto.Protocols.VOLE.GilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.GilboaReceiverView`, `Cslib.Crypto.Protocols.VOLE.GilboaExecOut`,
  `Cslib.Crypto.Protocols.VOLE.gilboaCorrectionWords`,
  `Cslib.Crypto.Protocols.VOLE.gilboaComputeV`, `Cslib.Crypto.Protocols.VOLE.gilboaComputeW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVoleExec`,
  `Cslib.Crypto.Protocols.VOLE.gilboaSimCW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaSenderSim`, `Cslib.Crypto.Protocols.VOLE.gilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToOTRecvDist`, `Cslib.Crypto.Protocols.VOLE.gilboaHybOut`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToPRGDist`,
  `Cslib.Crypto.Protocols.VOLE.gilboaAllFalseDist`: forward Gilboa Base-VOLE execution,
  deterministic share/correction-word helpers, simulators, exposed reductions, and all-false
  distinguisher.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaExecOut`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaRecvBlock`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaSendBlock`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaComputeW`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaComputeV`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVoleExec`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaRecvBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaRecvBlockSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSendBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaSendBlockSim`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaToOTRecvDist`: Reverse-Gilboa execution, deterministic
  share helpers, named per-block hybrid records/programs, simulators, and exposed reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.gilboaComputeW_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaComputeW_gilboaSimCW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct`: algebraic share identities and correctness
  of forward Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_sender_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_sender_sim_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_recv_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_recv_otSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaHyb_ideal_eq_sim`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptSenderAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_allFalse_lower_bound`: exact randomized-OT game
  identities, concrete semi-honest view-and-output comparison bounds, and all-false choice-vector
  lower bound for forward Gilboa.
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct`: correctness of Reverse-Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptReceiverAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_corruptSenderAdvantage_le`: concrete semi-honest
  comparison bounds for Reverse-Gilboa Base-VOLE over arbitrary finite commutative rings.

## References

* [N. Gilboa, *Two Party RSA Key Generation*][Gilboa1999], CRYPTO 1999.
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. Bit-Basis Decomposition -/

section BitDecomposition

/-- Reconstruct a ring element from bits `δ : Fin d → Bool` and basis `pow2 : Fin d → F`. -/
@[expose] def toDelta {F : Type*} [AddCommMonoid F] {d : ℕ} (pow2 : Fin d → F)
    (δ : Fin d → Bool) : F :=
  ∑ i : Fin d, if δ i then pow2 i else 0

end BitDecomposition

/-! ## 2. Forward Gilboa Base-VOLE (VOLE Sender as OT-Sender, `d`-OT Reuse) -/

section GilboaDefinitions

/-- VOLE Sender (OT-Sender) view in `d`-OT-reused Gilboa Base-VOLE, holding `(u, v)`. -/
@[ext] structure GilboaSenderView (d t : ℕ) (F Seed TrS : Type) where
  /-- Sender input vector `u : Fin t → F`. -/
  u : Fin t → F
  /-- OT-Sender seed pairs `(k i false, k i true)`. -/
  otPairs : Fin d → Bool → Seed
  /-- Base-OT OT-Sender transcript. -/
  trOT : TrS
  /-- Sender VOLE mask share `v : Fin t → F` (the `v` vector of `VOLECorrelation`). -/
  v : Fin t → F
  deriving DecidableEq

/-- VOLE Receiver (OT-Receiver) view in `d`-OT-reused Gilboa Base-VOLE, holding `(Δ, w)`. -/
@[ext] structure GilboaReceiverView (d t : ℕ) (F Seed TrR : Type) where
  /-- Bits `δ : Fin d → Bool` encoding `Δ = toDelta pow2 δ`. -/
  deltaBits : Fin d → Bool
  /-- Chosen OT seeds `k i (δ i)`. -/
  otChosen : Fin d → Seed
  /-- Base-OT OT-Receiver transcript. -/
  trOT : TrR
  /-- Correction words `cw i j = G (k i false) j + G (k i true) j + pow2 i * u j`. -/
  cw : Fin d → Fin t → F
  /-- Receiver VOLE tag share `w : Fin t → F` (the `w` vector of `VOLECorrelation`). -/
  w : Fin t → F
  deriving DecidableEq

/-- Joint execution output of `d`-OT-reused Gilboa Base-VOLE, packaging the resulting
`VOLECorrelation F t` (`senderView = (u, v)`, `receiverView = (Δ, w)`) alongside both views. -/
@[ext] structure GilboaExecOut (d t : ℕ) (F Seed TrS TrR : Type) where
  /-- Produced VOLE correlation (`u`, `v`, `delta = Δ`, `w`). -/
  corr : VOLECorrelation F t
  /-- VOLE Sender view (holding `(u, v)`). -/
  senderView : GilboaSenderView d t F Seed TrS
  /-- VOLE Receiver view (holding `(Δ, w)`). -/
  receiverView : GilboaReceiverView d t F Seed TrR
  deriving DecidableEq

/-- Deterministic Gilboa correction words reused across all `t` coordinates. -/
@[expose] def gilboaCorrectionWords {F Seed : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (k : Fin d → Bool → Seed)
    (u : Fin t → F) : Fin d → Fin t → F :=
  fun i j => G (k i false) j + G (k i true) j + pow2 i * u j

/-- Deterministic Gilboa VOLE-Sender share `v j = ∑ i, G (k i false) j`. -/
@[expose] def gilboaComputeV {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (k : Fin d → Bool → Seed) : Fin t → F :=
  fun j => ∑ i : Fin d, G (k i false) j

/-- Deterministic Gilboa VOLE-Receiver share `w`. -/
@[expose] def gilboaComputeW {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (chosen : Fin d → Seed)
    (cw : Fin d → Fin t → F) : Fin t → F :=
  fun j => ∑ i : Fin d, (G (chosen i) j + if δ i then cw i j else 0)

/-- Full `d`-OT-reused Gilboa Base-VOLE execution given `(pow2, G, ot, δ, u)`. -/
@[expose] noncomputable def gilboaBaseVoleExec {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F) : ProbComp (GilboaExecOut d t F Seed TrS TrR) := do
  let k ← ProbComp.uniform (Fin d → Bool → Seed)
  let otRes ← ot.exec k δ
  let cw := gilboaCorrectionWords pow2 G k u
  let v := gilboaComputeV G k
  let w := gilboaComputeW G δ otRes.chosen cw
  return ⟨⟨u, v, toDelta pow2 δ, w⟩, ⟨u, k, otRes.senderTranscript, v⟩,
    ⟨δ, otRes.chosen, otRes.receiverTranscript, cw, w⟩⟩

/-- Explicit simulator for a corrupted VOLE Sender (OT-Sender): depends only on `u` and `simOTS`,
choosing the sender's share `v = gilboaComputeV G k`. -/
@[expose] noncomputable def gilboaSenderSim {F Seed TrS : Type} [AddCommMonoid F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (G : PRG.Generator Seed (Fin t → F))
    (simOTS : (Fin d → Bool → Seed) → ProbComp TrS) (u : Fin t → F) :
    ProbComp (GilboaSenderView d t F Seed TrS) := do
  let k ← ProbComp.uniform (Fin d → Bool → Seed)
  let trS ← simOTS k
  return ⟨u, k, trS, gilboaComputeV G k⟩

/-- Simulated correction words adjusting the first active coordinate `iStar` with `δ iStar = true`
so that over a characteristic-2 ring (`CharP F 2`), `gilboaComputeW` reproduces the target vector
`w` (returning `cwRand` unchanged when `δ` is all-false). -/
@[expose] def gilboaSimCW {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (kAct : Fin d → Seed) (w : Fin t → F)
    (cwRand : Fin d → Fin t → F) : Fin d → Fin t → F :=
  match (List.finRange d).find? δ with
  | some iStar =>
      fun i j => if i = iStar then w j + (∑ l : Fin d, G (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwRand l j else 0)
      else cwRand i j
  | none => cwRand

/-- When `δ` has an active bit, `gilboaComputeW` recovers the target share `w` from
`gilboaSimCW G δ kAct w cwRand` over any characteristic-2 commutative ring. -/
theorem gilboaComputeW_gilboaSimCW {F Seed : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (kAct : Fin d → Seed)
    (w : Fin t → F) (cwRand : Fin d → Fin t → F) (hδ : ∃ iStar : Fin d, δ iStar = true) :
    gilboaComputeW G δ kAct (gilboaSimCW G δ kAct w cwRand) = w := by
  have hSome : ((List.finRange d).find? δ).isSome :=
    List.find?_isSome.mpr (let ⟨i, hi⟩ := hδ; ⟨i, List.mem_finRange i, hi⟩)
  obtain ⟨iStar, hFind⟩ := Option.isSome_iff_exists.mp hSome
  have hStar : δ iStar = true := List.find?_some hFind
  funext j
  dsimp only [gilboaComputeW, gilboaSimCW]
  rw [hFind, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)]
  simp only [↓reduceIte, hStar]
  have hRest : (∑ l ∈ Finset.univ.erase iStar, (G (kAct l) j + if δ l then if l = iStar then
        w j + ∑ l₁, G (kAct l₁) j +
          ∑ l₁ ∈ Finset.univ.erase iStar, (if δ l₁ then cwRand l₁ j else 0)
        else cwRand l j else 0)) =
      (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwRand l j else 0) :=
    (Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]).trans
      Finset.sum_add_distrib
  rw [hRest, ← Finset.add_sum_erase Finset.univ (fun l => G (kAct l) j) (Finset.mem_univ iStar)]
  linear_combination CharTwo.add_self_eq_zero (G (kAct iStar) j) +
    CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
    CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, if δ l then cwRand l j else 0)

/-- Explicit simulator for a corrupted VOLE Receiver (OT-Receiver) taking only `(δ, w)`. -/
@[expose] noncomputable def gilboaReceiverSim {F Seed TrR : Type} [AddCommMonoid F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F))
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (w : Fin t → F) : ProbComp (GilboaReceiverView d t F Seed TrR) := do
  let kAct ← ProbComp.uniform (Fin d → Seed)
  let trR ← simOTR δ kAct
  let cwRand ← ProbComp.uniform (Fin d → Fin t → F)
  return ⟨δ, kAct, trR, gilboaSimCW G δ kAct w cwRand, w⟩

/-- Explicit OT-Sender distinguisher constructed from a Gilboa corrupted-Sender distinguisher `D`
at seed pairs `k`. -/
@[expose] def gilboaToOTSenderDist {F Seed TrS : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool)
    (k : Fin d → Bool → Seed) : TrS × (Fin d → Seed) → ProbComp Bool := fun p =>
  D (⟨u, k, p.1, gilboaComputeV G k⟩,
    ⟨u, gilboaComputeV G k, toDelta pow2 δ,
      gilboaComputeW G δ p.2 (gilboaCorrectionWords pow2 G k u)⟩)

/-- Explicit OT-Receiver distinguisher built from a Gilboa corrupted-Receiver distinguisher `D`
at seed pairs `k`. -/
@[expose] def gilboaToOTRecvDist {F Seed TrR : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (k : Fin d → Bool → Seed) : (Fin d → Seed) × TrR → ProbComp Bool := fun p =>
  let cw := gilboaCorrectionWords pow2 G k u
  let w := gilboaComputeW G δ p.1 cw
  D (⟨u, gilboaComputeV G k, toDelta pow2 δ, w⟩, ⟨δ, p.1, p.2, cw, w⟩)

/-- Hybrid joint output `(corr, receiverView)` constructed from chosen seeds `kAct`, simulated OT
transcript `trR`, and unchosen-branch vectors `oppVecs`. -/
@[expose] def gilboaHybOut {F Seed TrR : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct : Fin d → Seed) (trR : TrR) (oppVecs : Fin d → Fin t → F) :
    VOLECorrelation F t × GilboaReceiverView d t F Seed TrR :=
  let cw : Fin d → Fin t → F := fun i j => G (kAct i) j + oppVecs i j + pow2 i * u j
  let w := gilboaComputeW G δ kAct cw
  (⟨u, fun j => w j + u j * toDelta pow2 δ, toDelta pow2 δ, w⟩, ⟨δ, kAct, trR, cw, w⟩)

/-- Explicit `ProbComp`-level slot-`j` PRG distinguisher constructed from a Gilboa
corrupted-Receiver distinguisher `D` using `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def gilboaToPRGDist {F Seed TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (j : Fin d) (v : Fin t → F) : ProbComp Bool := do
  let kAct ← ProbComp.uniform (Fin d → Seed)
  let trR ← simOTR δ kAct
  Game.piSlotDistinguisher
    (fun _ : Fin d => G <$> ProbComp.uniform Seed)
    (fun _ : Fin d => ProbComp.uniform (Fin t → F))
    (fun opp => D (gilboaHybOut pow2 G δ u kAct trR opp)) j v

/-- Deterministic all-false choice-vector distinguisher testing whether
`corr.w = fun j => ∑ i, G (otChosen i) j`. -/
@[expose] def gilboaAllFalseDist {F Seed TrR : Type} [AddCommMonoid F] [DecidableEq F]
    {d t : ℕ} (G : PRG.Generator Seed (Fin t → F)) :
    VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool :=
  fun (corr, rView) => pure (decide (corr.w = fun j => ∑ i : Fin d, G (rView.otChosen i) j))

end GilboaDefinitions

section GilboaProofs

/-- Algebraic correctness identity for Forward Gilboa Base-VOLE over a characteristic-2 ring:
evaluating `gilboaComputeW` on the honestly chosen OT seeds and `gilboaCorrectionWords` yields
`u j * toDelta pow2 δ + gilboaComputeV G k j`. -/
theorem gilboaComputeW_eq {F Seed : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool)
    (k : Fin d → Bool → Seed) (u : Fin t → F) :
    gilboaComputeW G δ (fun i => k i (δ i)) (gilboaCorrectionWords pow2 G k u) =
      fun j => u j * toDelta pow2 δ + gilboaComputeV G k j := by
  funext j
  simp only [gilboaComputeW, gilboaComputeV, gilboaCorrectionWords, toDelta, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases δ i
  · simp [add_comm]
  · simp only [↓reduceIte]
    have h : G (k i true) j + (G (k i false) j + G (k i true) j + pow2 i * u j) =
        u j * pow2 i + G (k i false) j + (G (k i true) j + G (k i true) j) := by ring
    rw [h, CharTwo.add_self_eq_zero, add_zero]

/-- **Gilboa Base-VOLE Correctness (general `ot.failProb`):** the correlation invariant
`out.corr.Valid` (`∀ j, w j = u j * Δ + v j`) fails with probability at most `ot.failProb`. -/
theorem gilboaBaseVole_correct_prob {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F) :
    (ProbComp.eval (gilboaBaseVoleExec pow2 G ot δ u)).toOuterMeasure {out | ¬out.corr.Valid} ≤
      (ot.failProb : ℝ≥0∞) := by
  simp only [gilboaBaseVoleExec, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun k => ?_
  have hsub :
      (fun otRes : BaseOTResult d Seed TrS TrR =>
        (⟨⟨u, gilboaComputeV G k, toDelta pow2 δ,
            gilboaComputeW G δ otRes.chosen (gilboaCorrectionWords pow2 G k u)⟩,
          ⟨u, k, otRes.senderTranscript, gilboaComputeV G k⟩,
          ⟨δ, otRes.chosen, otRes.receiverTranscript, gilboaCorrectionWords pow2 G k u,
            gilboaComputeW G δ otRes.chosen (gilboaCorrectionWords pow2 G k u)⟩⟩ :
            GilboaExecOut d t F Seed TrS TrR)) ⁻¹' {out | ¬out.corr.Valid} ⊆
      {res | res.chosen ≠ fun i => k i (δ i)} := by
    intro otRes hmem heq
    apply hmem
    intro j
    dsimp only
    rw [heq, gilboaComputeW_eq]
  change ((ProbComp.eval (ot.exec k δ)).map _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact (MeasureTheory.measure_mono hsub).trans (ot.toOuterMeasure_chosen_ne_le k δ)

/-- **Gilboa Base-VOLE Support Correctness (`ot.failProb = 0`):** every supported execution
produces a valid `VOLECorrelation F t`. -/
theorem gilboaBaseVole_correct {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (h0 : ot.failProb = 0) (δ : Fin d → Bool) (u : Fin t → F)
    {out : GilboaExecOut d t F Seed TrS TrR}
    (hout : out ∈ (ProbComp.eval (gilboaBaseVoleExec pow2 G ot δ u)).support) :
    out.corr.Valid := by
  have hle := gilboaBaseVole_correct_prob pow2 G ot δ u
  rw [h0, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  by_contra hbad
  exact Set.disjoint_left.mp hle hout hbad

/-- Exact randomized-OT identity for the real Forward-Gilboa corrupted-Sender experiment. -/
theorem gilboaBaseVole_eval_sender_real_eq {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.senderView, out.corr)) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (ot.exec k δ >>= fun r =>
          gilboaToOTSenderDist pow2 G δ u D k (r.senderTranscript, r.chosen)) := by
  simp only [gilboaBaseVoleExec, gilboaToOTSenderDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact randomized-OT identity for the simulated Forward-Gilboa corrupted-Sender experiment. -/
theorem gilboaBaseVole_eval_sender_sim_eq {F Seed TrS : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (simOTS : (Fin d → Bool → Seed) → ProbComp TrS)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let viewS ← gilboaSenderSim G simOTS u
        D (viewS, voleSample u viewS.v (toDelta pow2 δ))) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (simOTS k >>= fun trS =>
          gilboaToOTSenderDist pow2 G δ u D k (trS, fun i => k i (δ i))) := by
  simp only [gilboaSenderSim, gilboaToOTSenderDist, voleSample, pmf_norm, ProbComp.eval_uniform,
    gilboaComputeW_eq]

/-- **Semi-Honest Corrupted VOLE-Sender Comparison Bound (Zero Reuse Loss):** compares the real
execution against `gilboaSenderSim`, which chooses the sender's share `v` as a sum of `d`
generator outputs and pairs it with `voleSample u viewS.v Δ`, bounded unconditionally by the
uniform average of `ot.corruptSenderAdvantage` on `gilboaToOTSenderDist`. (This is a sender-view
comparison game with PRG-summed `v`, not a realization of independent uniform-`v`
`voleIdealDist`.) -/
theorem gilboaBaseVole_corruptSenderAdvantage_le {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (simOTS : (Fin d → Bool → Seed) → ProbComp TrS) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.senderView, out.corr))
      (ProbComp.eval do
        let viewS ← gilboaSenderSim G simOTS u
        D (viewS, voleSample u viewS.v (toDelta pow2 δ))) ≤
      (∑ k : Fin d → Bool → Seed,
        ot.corruptSenderAdvantage simOTS k δ (gilboaToOTSenderDist pow2 G δ u D k)) /
        Fintype.card (Fin d → Bool → Seed) := by
  rw [gilboaBaseVole_eval_sender_real_eq, gilboaBaseVole_eval_sender_sim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

private def otPairEquiv {d : ℕ} (δ : Fin d → Bool) (Seed : Type) :
    (Fin d → Bool → Seed) ≃ (Fin d → Seed) × (Fin d → Seed) where
  toFun k := (fun i => k i (δ i), fun i => k i (!δ i))
  invFun p i bit := if bit = δ i then p.1 i else p.2 i
  left_inv k := funext fun i => funext fun bit => by cases h : δ i <;> cases bit <;> simp [h]
  right_inv p := Prod.ext (funext fun _ => by simp) (funext fun i => by cases δ i <;> simp)

private theorem gilboaHybOut_eq_real {F Seed TrR : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct kOpp : Fin d → Seed) (trR : TrR) :
    gilboaHybOut pow2 G δ u kAct trR (fun i => G (kOpp i)) =
      let k := (otPairEquiv δ Seed).symm (kAct, kOpp)
      let cw := gilboaCorrectionWords pow2 G k u
      let w := gilboaComputeW G δ kAct cw
      (⟨u, gilboaComputeV G k, toDelta pow2 δ, w⟩, ⟨δ, kAct, trR, cw, w⟩) := by
  dsimp only [gilboaHybOut]
  set k := (otPairEquiv δ Seed).symm (kAct, kOpp)
  have hact : (fun i => k i (δ i)) = kAct := congrArg Prod.fst ((otPairEquiv δ Seed).right_inv _)
  have hcw : (fun i j => G (kAct i) j + G (kOpp i) j + pow2 i * u j) =
      gilboaCorrectionWords pow2 G k u := funext fun i => funext fun j => by
    simp only [k, gilboaCorrectionWords, otPairEquiv, Equiv.coe_fn_symm_mk]
    cases δ i <;> simp; ring
  have hw := gilboaComputeW_eq pow2 G δ k u
  rw [hact] at hw
  rw [hcw, hw]
  congr 2
  exact funext fun j => by linear_combination CharTwo.add_self_eq_zero (u j * toDelta pow2 δ)

/-- Exact randomized-OT identity for the real Forward-Gilboa corrupted-Receiver experiment. -/
theorem gilboaBaseVole_eval_recv_real_eq {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    ProbComp.eval (do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView)) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (ot.exec k δ >>= fun r =>
          gilboaToOTRecvDist pow2 G δ u D k (r.chosen, r.receiverTranscript)) := by
  simp only [gilboaBaseVoleExec, gilboaToOTRecvDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact randomized-OT identity equating the OT-simulated Forward-Gilboa corrupted-Receiver
experiment with the starting `gilboaHybOut` PRG hybrid. -/
theorem gilboaBaseVole_eval_recv_otSim_eq {F Seed TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind (fun k =>
        ProbComp.eval (simOTR δ (fun i => k i (δ i)) >>= fun trR =>
          gilboaToOTRecvDist pow2 G δ u D k (fun i => k i (δ i), trR))) =
      ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => G <$> ProbComp.uniform Seed
        D (gilboaHybOut pow2 G δ u kAct trR opp)) := by
  symm
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pi_map,
    ProbComp.eval_pi_uniform, PMF.bind_map, Function.comp_def]
  rw [← PMF.uniformOfFintype_bind_bind_equiv (otPairEquiv δ Seed).symm]
  refine congrArg _ (funext fun kA => ?_)
  pmf_swap with kO
  have hactA : (fun i => (otPairEquiv δ Seed).symm (kA, kO) i (δ i)) = kA :=
    congrArg Prod.fst ((otPairEquiv δ Seed).right_inv (kA, kO))
  rw [hactA]
  exact congrArg _ (funext fun trR =>
    congrArg (fun x => ProbComp.eval (D x)) (gilboaHybOut_eq_real pow2 G δ u kA kO trR))

private theorem gilboa_ot_hop_le {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (ot : BaseOTScheme d Seed TrS TrR) (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => G <$> ProbComp.uniform Seed
        D (gilboaHybOut pow2 G δ u kAct trR opp)) ≤
      (∑ k : Fin d → Bool → Seed,
        ot.corruptReceiverAdvantage simOTR k δ (gilboaToOTRecvDist pow2 G δ u D k)) /
        Fintype.card (Fin d → Bool → Seed) := by
  rw [gilboaBaseVole_eval_recv_real_eq, ← gilboaBaseVole_eval_recv_otSim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- Algebraic bijection equating the final PRG hybrid (`opp` uniform in `Fin d → Fin t → F`)
with the ideal receiver simulator `gilboaReceiverSim` when `δ` has at least one active bit. -/
theorem gilboaHyb_ideal_eq_sim {F Seed TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (hδ : ∃ iStar : Fin d, δ iStar = true)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => ProbComp.uniform (Fin t → F)
        D (gilboaHybOut pow2 G δ u kAct trR opp)) =
      ProbComp.eval (do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← gilboaReceiverSim G simOTR δ w
        let Δ := toDelta pow2 δ
        D (⟨u, fun j => w j + u j * Δ, Δ, w⟩, viewR)) := by
  obtain ⟨iStar, hFind⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (let ⟨i, hi⟩ := hδ; ⟨i, List.mem_finRange i, hi⟩))
  simp only [gilboaReceiverSim, ProbComp.eval_pi_uniform, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with kAct; pmf_swap with trR
  have hrel (f : (Fin d → Fin t → F) → PMF Bool) :
      (PMF.uniformOfFintype (Fin d → Fin t → F)).bind f =
        (PMF.uniformOfFintype (Fin d → Fin t → F)).bind fun cw =>
          f ((fun i j => G (kAct i) j + pow2 i * u j) + cw) := by
    relabel_uniform ((fun i j => G (kAct i) j + pow2 i * u j) + ·) with cw
  rw [hrel]
  have hcwSimp (cw : Fin d → Fin t → F) : (fun i j => G (kAct i) j +
      ((fun i j => G (kAct i) j + pow2 i * u j) + cw) i j + pow2 i * u j) = cw :=
    funext fun i => funext fun j => by
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (G (kAct i) j) +
        CharTwo.add_self_eq_zero (pow2 i * u j)
  simp only [gilboaHybOut, hcwSimp]
  let eSplit := Equiv.piSplitAt iStar (fun _ : Fin d => Fin t → F)
  rw [← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  symm
  rw [PMF.bind_comm, ← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  symm
  refine congrArg _ (funext fun cwRest => ?_)
  let shift : Fin t → F := fun j => (∑ l : Fin d, G (kAct l) j) +
    ∑ l ∈ Finset.univ.erase iStar, (if δ l then eSplit.symm (0, cwRest) l j else 0)
  conv_rhs => rw [PMF.bind_comm]
  relabel_uniform ← (shift + ·) with w
  have heq (r0 : Fin t → F) :
      gilboaSimCW G δ kAct w (eSplit.symm (r0, cwRest)) = eSplit.symm (shift + w, cwRest) := by
    funext i j
    simp only [gilboaSimCW, hFind, eSplit]
    by_cases hi : i = iStar
    · subst hi
      have hRest : ∀ l ∈ Finset.univ.erase i,
          (if δ l then (Equiv.piSplitAt i (fun _ : Fin d => Fin t → F)).symm (r0, cwRest) l j
            else 0) = if δ l then eSplit.symm (0, cwRest) l j else 0 := fun l hl => by
        simp only [eSplit, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hl).1, ↓reduceDIte]
      simp only [↓reduceIte, shift]
      rw [Equiv.piSplitAt_symm_apply, Finset.sum_congr rfl hRest]
      simp only [↓reduceDIte, Pi.add_apply]; ring
    · simp only [hi, ↓reduceIte, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
  have hw' : gilboaComputeW G δ kAct (eSplit.symm (shift + w, cwRest)) = w := by
    rw [← heq 0, gilboaComputeW_gilboaSimCW G δ kAct _ _ hδ]
  simp only [heq, hw', PMF.bind_const]

/-- **Semi-Honest Corrupted VOLE-Receiver Concrete Reduction (`∃ i, δ i = true`):** compares the
real execution against an independent uniform `w ←$ (Fin t → F)` passed to `gilboaReceiverSim`
with `v j = w j + u j * Δ`, bounded for every distinguisher `D` by the uniform average of
`ot.corruptReceiverAdvantage` on `gilboaToOTRecvDist` plus the sum of `d` single-slot PRG
advantages on `gilboaToPRGDist`. -/
theorem gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true {F Seed TrS TrR : Type}
    [CommRing F] [CharP F 2] [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (hδ : ∃ iStar : Fin d, δ iStar = true) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← gilboaReceiverSim G simOTR δ w
        let Δ := toDelta pow2 δ
        D (⟨u, fun j => w j + u j * Δ, Δ, w⟩, viewR)) : ℝ) ≤
      (∑ k : Fin d → Bool → Seed,
        (ot.corruptReceiverAdvantage simOTR k δ (gilboaToOTRecvDist pow2 G δ u D k) : ℝ)) /
        Fintype.card (Fin d → Bool → Seed) +
      ∑ j : Fin d,
        G.advantage (fun v => ProbComp.eval (gilboaToPRGDist pow2 G δ u simOTR D j v)) := by
  let realF : Fin d → ProbComp (Fin t → F) := fun _ => G <$> ProbComp.uniform Seed
  let idealF : Fin d → ProbComp (Fin t → F) := fun _ => ProbComp.uniform (Fin t → F)
  let D' : (Fin d → Fin t → F) → ProbComp Bool := fun opp => do
    let kAct ← ProbComp.uniform (Fin d → Seed)
    let trR ← simOTR δ kAct
    D (gilboaHybOut pow2 G δ u kAct trR opp)
  have hSwap (f : Fin d → ProbComp (Fin t → F)) :
      ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi f
        D (gilboaHybOut pow2 G δ u kAct trR opp)) =
      ProbComp.eval (OracleComp.pi f >>= D') := by
    simp only [D', pmf_norm]; pmf_swap with opp; pmf_swap with kAct; rfl
  have hPrg (j : Fin d) (v : Fin t → F) :
      ProbComp.eval (Game.piSlotDistinguisher realF idealF D' j v) =
        ProbComp.eval (gilboaToPRGDist pow2 G δ u simOTR D j v) := by
    simp only [realF, idealF, D', gilboaToPRGDist, Game.piSlotDistinguisher, pmf_norm]
    pmf_swap with opp kAct; rfl
  have h0 := hSwap realF ▸ gilboa_ot_hop_le pow2 G δ u ot simOTR D
  rw [← gilboaHyb_ideal_eq_sim pow2 G δ u simOTR hδ D, hSwap idealF]
  game_trans (ProbComp.eval (OracleComp.pi realF >>= D'))
  · exact (NNReal.coe_le_coe.mpr h0).trans_eq (by push_cast; rfl)
  · exact NNReal.coe_le_coe.mpr (Game.advantage_pi_le_sum realF idealF D')
  · simp only [NNReal.coe_sum]
    refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [PRG.Generator.advantage_eq_game]
    simp only [PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
      PRG.Generator.outputDist,
      realF, idealF, pmf_norm, ProbComp.eval_uniform, hPrg]

private theorem gilboaAllFalseDist_sim_prob_le {F Seed TrR : Type} [AddCommMonoid F]
    [Fintype Seed] [Fintype F] [DecidableEq F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (u : Fin t → F)
    (simR : (Fin d → Bool) → (Fin t → F) → ProbComp (GilboaReceiverView d t F Seed TrR)) :
    Game.succProbability (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← simR (fun _ => false) w
        gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) ≤
      (Fintype.card Seed : ℝ≥0) ^ d / (Fintype.card F : ℝ≥0) ^ t := by
  let fZ : (Fin d → Seed) → (Fin t → F) := fun kAct j => ∑ i : Fin d, G (kAct i) j
  let img : Finset (Fin t → F) := Finset.univ.image fZ
  let g : (Fin t → F) → Game := fun w =>
    ProbComp.eval (simR (fun _ => false) w >>= fun viewR =>
      gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR))
  have hagree : ∀ w, w ∉ img → g w = PMF.pure false := fun w hw => by
    simp only [g, gilboaAllFalseDist, ProbComp.eval_bind, ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun rView _ => ?_).trans (PMF.bind_const _ _)
    have hne : w ≠ fZ rView.otChosen := fun h =>
      hw (Finset.mem_image.mpr ⟨rView.otChosen, Finset.mem_univ _, h.symm⟩)
    simp [fZ, hne]
  have hbound := Game.advantage_bind_uniformOfFintype_of_notMem_le img g (fun _ => PMF.pure false)
    hagree
  rw [PMF.bind_const, Game.advantage_pure_false] at hbound
  have hNN : (img.card : ℝ≥0) ≤ (Fintype.card Seed : ℝ≥0) ^ d := by
    exact_mod_cast (Finset.card_image_le.trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]))
  have hcard : (Fintype.card (Fin t → F) : ℝ≥0) = (Fintype.card F : ℝ≥0) ^ t := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hcard] at hbound
  have hEq : (ProbComp.eval do
      let w ← ProbComp.uniform (Fin t → F)
      let viewR ← simR (fun _ => false) w
      gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) = (PMF.uniformOfFintype (Fin t → F)).bind g := by
    simp only [g, pmf_norm, ProbComp.eval_uniform]
  rw [hEq]
  exact hbound.trans (div_le_div_of_nonneg_right hNN zero_le)

/-- **All-False Choice-Vector Lower Bound for Forward Gilboa Base-VOLE:** when `δ = fun _ => false`,
for every simulator `simR`, the explicit distinguisher `gilboaAllFalseDist` achieves advantage at
least `1 - |Seed| ^ d / |F| ^ t`. For length-increasing generators (`|Seed| ^ d ≪ |F| ^ t`), this
separates the all-false choice vector from
`gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`. -/
theorem gilboaBaseVole_allFalse_lower_bound {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] [DecidableEq F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (u : Fin t → F)
    (simR : (Fin d → Bool) → (Fin t → F) → ProbComp (GilboaReceiverView d t F Seed TrR)) :
    1 - ((Fintype.card Seed : ℝ≥0) ^ d / (Fintype.card F : ℝ≥0) ^ t) ≤
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow2 G ot (fun _ => false) u
          gilboaAllFalseDist G (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin t → F)
          let viewR ← simR (fun _ => false) w
          gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) := by
  have hReal : ProbComp.eval (do
        let out ← gilboaBaseVoleExec pow2 G ot (fun _ => false) u
        gilboaAllFalseDist G (out.corr, out.receiverView)) = PMF.pure true := by
    rw [ProbComp.eval_bind]
    have hconst : ∀ out ∈ (ProbComp.eval (gilboaBaseVoleExec pow2 G ot (fun _ => false) u)).support,
        ProbComp.eval (gilboaAllFalseDist G (out.corr, out.receiverView)) = PMF.pure true := by
      intro out hout
      supp_cases hout [gilboaBaseVoleExec] with ⟨k, otRes, _, rfl⟩
      simp only [gilboaAllFalseDist, ProbComp.eval_pure]
      congr 1; rw [decide_eq_true_iff]; funext j; simp [gilboaComputeW]
    rw [PMF.bind_congr_on_support _ _ _ hconst, PMF.bind_const]
  rw [hReal]
  exact Game.tsub_le_advantage_of_le (by simp [Game.succProbability])
    (gilboaAllFalseDist_sim_prob_le G u simR)

end GilboaProofs

/-! ## 3. Reverse-Gilboa Base-VOLE (VOLE Receiver as OT-Sender, Arbitrary Finite `CommRing F`) -/

section ReverseGilboaDefinitions

/-- VOLE Receiver (OT-Sender) view in Reverse-Gilboa Base-VOLE, holding `(Δ, w)`. -/
@[ext] structure RevGilboaReceiverView (d t : ℕ) (F TrS : Type) where
  /-- Receiver's global scalar MAC key `Δ`. -/
  delta : F
  /-- Uniform per-bit masks `r j i` satisfying `w j = ∑ i, r j i`. -/
  masks : Fin t → Fin d → F
  /-- Base-OT OT-Sender transcripts across all `t` blocks. -/
  trOT : Fin t → TrS
  /-- Receiver VOLE tag share `w : Fin t → F` (the `w` vector of `VOLECorrelation`). -/
  w : Fin t → F
  deriving DecidableEq

/-- VOLE Sender (OT-Receiver) view in Reverse-Gilboa Base-VOLE, holding `(u, v)`. -/
@[ext] structure RevGilboaSenderView (d t : ℕ) (F TrR : Type) where
  /-- Sender's bit-decomposed input vectors `γ : Fin t → Fin d → Bool` (`u j = toDelta pow2 (γ j)`).
  -/
  uBits : Fin t → Fin d → Bool
  /-- Chosen OT messages delivered to VOLE Sender (`Fin t → Fin d → F`). -/
  otChosen : Fin t → Fin d → F
  /-- Base-OT OT-Receiver transcripts across all `t` blocks. -/
  trOT : Fin t → TrR
  /-- Sender VOLE mask share `v : Fin t → F` (`v j = -(∑ i, otChosen j i)`). -/
  v : Fin t → F
  deriving DecidableEq

/-- Joint execution output of Reverse-Gilboa Base-VOLE, packaging the resulting
`VOLECorrelation F t` (`senderView = (u, v)`, `receiverView = (Δ, w)`) alongside both views. -/
@[ext] structure RevGilboaExecOut (d t : ℕ) (F TrS TrR : Type) where
  /-- Produced VOLE correlation (`u`, `v`, `delta = Δ`, `w`). -/
  corr : VOLECorrelation F t
  /-- VOLE Sender view (holding `(u, v)`). -/
  senderView : RevGilboaSenderView d t F TrR
  /-- VOLE Receiver view (holding `(Δ, w)`). -/
  receiverView : RevGilboaReceiverView d t F TrS
  deriving DecidableEq

/-- Per-block record for the Reverse-Gilboa corrupted-Receiver hybrid. -/
@[ext] structure RevGilboaRecvBlock (d : ℕ) (F TrS : Type) where
  /-- Per-bit OT-Sender mask vector `r k : Fin d → F`. -/
  masks : Fin d → F
  /-- Per-block OT-Sender transcript. -/
  trOT : TrS
  /-- Per-block sender VOLE mask share `v k`. -/
  shareV : F
  deriving DecidableEq

/-- Per-block record for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[ext] structure RevGilboaSendBlock (d : ℕ) (F TrR : Type) where
  /-- Per-bit OT-Receiver chosen vector `chosen k : Fin d → F`. -/
  chosen : Fin d → F
  /-- Per-block OT-Receiver transcript. -/
  trOT : TrR
  /-- Per-block receiver VOLE tag share `w k`. -/
  shareW : F
  deriving DecidableEq

/-- Deterministic VOLE-Receiver share `w j = ∑ i, r j i`. -/
@[expose] def revGilboaComputeW {F : Type} [AddCommMonoid F] {d t : ℕ}
    (r : Fin t → Fin d → F) : Fin t → F :=
  fun j => ∑ i : Fin d, r j i

/-- Deterministic VOLE-Sender share `v j = -(∑ i, chosen j i)`. -/
@[expose] def revGilboaComputeV {F : Type} [AddCommGroup F] {d t : ℕ}
    (chosen : Fin t → Fin d → F) : Fin t → F :=
  fun j => -(∑ i : Fin d, chosen j i)

/-- Full Reverse-Gilboa Base-VOLE execution over any finite commutative ring `F`, with the VOLE
Receiver acting as OT-Sender and feeding `MPC.otMul2BasisPairs pow2 delta (r j)` into each of the
`t` Base-OT blocks. -/
@[expose] noncomputable def revGilboaBaseVoleExec {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γ : Fin t → Fin d → Bool) : ProbComp (RevGilboaExecOut d t F TrS TrR) := do
  let r ← ProbComp.uniform (Fin t → Fin d → F)
  let otRes ← OracleComp.pi fun j => ot.exec (otMul2BasisPairs pow2 delta (r j)) (γ j)
  let w := revGilboaComputeW r
  let chosen : Fin t → Fin d → F := fun j => (otRes j).chosen
  let v := revGilboaComputeV chosen
  let u : Fin t → F := fun j => toDelta pow2 (γ j)
  return ⟨⟨u, v, delta, w⟩, ⟨γ, chosen, fun j => (otRes j).receiverTranscript, v⟩,
    ⟨delta, r, fun j => (otRes j).senderTranscript, w⟩⟩

/-- Explicit corrupted VOLE-Receiver (OT-Sender) simulator taking `(delta, w)` — works for every
`delta` including `delta = 0`, using `ProbComp.sampleAdditiveShares` and zero PRGs (exact sum
preservation in the security theorem uses `[NeZero d]`; at `d = 0`, `sampleAdditiveShares` returns
the empty tuple). -/
@[expose] noncomputable def revGilboaReceiverSim {F TrS : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (w : Fin t → F) :
    ProbComp (RevGilboaReceiverView d t F TrS) := do
  let r ← OracleComp.pi fun j => ProbComp.sampleAdditiveShares d (w j)
  let trOT ← OracleComp.pi fun j => simOTS (otMul2BasisPairs pow2 delta (r j))
  return ⟨delta, r, trOT, w⟩

/-- Explicit corrupted VOLE-Sender (OT-Receiver) simulator taking `(γ, v)` (independent of `Δ`),
sampling additive shares of `-v j` via `ProbComp.sampleAdditiveShares` so `revGilboaComputeV`
reproduces the externally supplied ideal share `v` (under `[NeZero d]`; at `d = 0`,
`sampleAdditiveShares` returns the empty tuple). -/
@[expose] noncomputable def revGilboaSenderSim {F TrR : Type} [AddCommGroup F]
    [Fintype F] {d t : ℕ}
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (γ : Fin t → Fin d → Bool)
    (v : Fin t → F) : ProbComp (RevGilboaSenderView d t F TrR) := do
  let chosen ← OracleComp.pi fun j => ProbComp.sampleAdditiveShares d (-v j)
  let trOT ← OracleComp.pi fun j => simOTR (γ j) (chosen j)
  return ⟨γ, chosen, trOT, v⟩

/-- Real single-block program for the Reverse-Gilboa corrupted-Receiver hybrid. -/
@[expose] noncomputable def revGilboaRecvBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp (RevGilboaRecvBlock d F TrS) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return ⟨rk, res.senderTranscript, -(∑ i : Fin d, res.chosen i)⟩

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Receiver hybrid, drawing
additive mask shares via `ProbComp.sampleAdditiveShares`. -/
@[expose] noncomputable def revGilboaRecvBlockSim {F TrS : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γk : Fin d → Bool) :
    ProbComp (RevGilboaRecvBlock d F TrS) := do
  let wk ← ProbComp.uniform F
  let rk ← ProbComp.sampleAdditiveShares d wk
  let trS ← simOTS (otMul2BasisPairs pow2 delta rk)
  return ⟨rk, trS, wk - toDelta pow2 γk * delta⟩

/-- Real single-block program for the Reverse-Gilboa corrupted-Sender hybrid. -/
@[expose] noncomputable def revGilboaSendBlockReal {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γk : Fin d → Bool) : ProbComp (RevGilboaSendBlock d F TrR) := do
  let rk ← ProbComp.uniform (Fin d → F)
  let res ← ot.exec (otMul2BasisPairs pow2 delta rk) γk
  return ⟨res.chosen, res.receiverTranscript, ∑ i : Fin d, rk i⟩

/-- Simulated single-block program for the Reverse-Gilboa corrupted-Sender hybrid, sampling
additive shares of `-vk` via `ProbComp.sampleAdditiveShares`. -/
@[expose] noncomputable def revGilboaSendBlockSim {F TrR : Type} [CommRing F]
    [Fintype F] {d : ℕ} (pow2 : Fin d → F)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F) (γk : Fin d → Bool) :
    ProbComp (RevGilboaSendBlock d F TrR) := do
  let vk ← ProbComp.uniform F
  let chosenk ← ProbComp.sampleAdditiveShares d (-vk)
  let trR ← simOTR γk chosenk
  return ⟨chosenk, trR, toDelta pow2 γk * delta + vk⟩

/-- Explicit block-`j` OT-Sender distinguisher constructed from a Reverse-Gilboa corrupted-Receiver
distinguisher `D` at mask vector `rj`, via `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def revGilboaToOTSenderDist {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (ot : BaseOTScheme d F TrS TrR) (simOTS : (Fin d → Bool → F) → ProbComp TrS)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool)
    (j : Fin t) (rj : Fin d → F) : TrS × (Fin d → F) → ProbComp Bool := fun p =>
  Game.piSlotDistinguisher
    (fun k => revGilboaRecvBlockReal pow2 ot delta (γ k))
    (fun k => revGilboaRecvBlockSim pow2 simOTS delta (γ k))
    (fun blocks =>
      let r : Fin t → Fin d → F := fun k => (blocks k).masks
      let w := revGilboaComputeW r
      D (⟨fun k => toDelta pow2 (γ k), fun k => (blocks k).shareV, delta, w⟩,
        ⟨delta, r, fun k => (blocks k).trOT, w⟩))
    j ⟨rj, p.1, -(∑ i : Fin d, p.2 i)⟩

/-- Explicit block-`j` OT-Receiver distinguisher constructed from a Reverse-Gilboa corrupted-Sender
distinguisher `D` at mask vector `rj`, via `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def revGilboaToOTRecvDist {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F)
    (ot : BaseOTScheme d F TrS TrR) (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool)
    (j : Fin t) (rj : Fin d → F) : (Fin d → F) × TrR → ProbComp Bool := fun p =>
  Game.piSlotDistinguisher
    (fun k => revGilboaSendBlockReal pow2 ot delta (γ k))
    (fun k => revGilboaSendBlockSim pow2 simOTR delta (γ k))
    (fun blocks =>
      let chosen : Fin t → Fin d → F := fun k => (blocks k).chosen
      D (⟨γ, chosen, fun k => (blocks k).trOT, revGilboaComputeV chosen⟩,
        ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta,
          fun k => (blocks k).shareW⟩))
    j ⟨p.1, p.2, ∑ i : Fin d, rj i⟩

end ReverseGilboaDefinitions

section ReverseGilboaProofs

/-- **Reverse-Gilboa Correctness (general `ot.failProb`):** over any finite commutative ring `F`,
`out.corr.Valid` fails with probability at most `t * ot.failProb`, via `MPC.otMul2Basis_correct`. -/
theorem revGilboaBaseVole_correct_prob {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR) (delta : F)
    (γ : Fin t → Fin d → Bool) :
    (ProbComp.eval (revGilboaBaseVoleExec pow2 ot delta γ)).toOuterMeasure {out | ¬out.corr.Valid} ≤
      ((t : ℝ≥0) * ot.failProb : ℝ≥0) := by
  simp only [revGilboaBaseVoleExec, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun r => ?_
  have hPi : CloseTo
      ((ProbComp.eval (OracleComp.pi fun j =>
          ot.exec (otMul2BasisPairs pow2 delta (r j)) (γ j))).map fun otRes j => (otRes j).chosen)
      (PMF.pure fun j i => otMul2BasisPairs pow2 delta (r j) i (γ j i))
      (((t : ℝ≥0) * ot.failProb : ℝ≥0) : ℝ≥0∞) := by
    rw [← ProbComp.eval_pi_map, ProbComp.eval_pi_eq_piFin]
    have hPure : (PMF.pure fun j i => otMul2BasisPairs pow2 delta (r j) i (γ j i)) =
        PMF.piFin fun j => PMF.pure fun i => otMul2BasisPairs pow2 delta (r j) i (γ j i) := by
      simpa only [ProbComp.eval_pure, ProbComp.eval_pi_pure] using
        ProbComp.eval_pi_eq_piFin (fun j => (pure (fun i =>
          otMul2BasisPairs pow2 delta (r j) i (γ j i)) : ProbComp (Fin d → F)))
    rw [hPure, ENNReal.coe_mul, ENNReal.coe_natCast]
    exact CloseTo.piFin fun j => by
      simpa only [ProbComp.eval_map] using ot.correct (otMul2BasisPairs pow2 delta (r j)) (γ j)
  have hBad := closeTo_pure_iff.mp hPi
  rw [PMF.toOuterMeasure_map_apply] at hBad
  have hsub :
      (fun otRes : Fin t → BaseOTResult d F TrS TrR =>
        (⟨⟨fun j => toDelta pow2 (γ j), revGilboaComputeV fun j => (otRes j).chosen, delta,
            revGilboaComputeW r⟩,
          ⟨γ, fun j => (otRes j).chosen, fun j => (otRes j).receiverTranscript,
            revGilboaComputeV fun j => (otRes j).chosen⟩,
          ⟨delta, r, fun j => (otRes j).senderTranscript, revGilboaComputeW r⟩⟩ :
            RevGilboaExecOut d t F TrS TrR)) ⁻¹' {out | ¬out.corr.Valid} ⊆
      (fun otRes : Fin t → BaseOTResult d F TrS TrR => fun j => (otRes j).chosen) ⁻¹'
        {fun j i => otMul2BasisPairs pow2 delta (r j) i (γ j i)}ᶜ := by
    intro otRes hmem heq
    apply hmem
    intro j
    dsimp only [revGilboaComputeW, revGilboaComputeV]
    have hj : (otRes j).chosen = fun i => otMul2BasisPairs pow2 delta (r j) i (γ j i) :=
      congrFun (Set.mem_singleton_iff.mp heq) j
    rw [hj]
    have hc := otMul2Basis_correct pow2 delta (γ j) (r j)
    rw [← toDelta, mul_comm] at hc
    linear_combination hc
  change ((ProbComp.eval _).map _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact (MeasureTheory.measure_mono hsub).trans hBad

/-- **Reverse-Gilboa Support Correctness (`ot.failProb = 0`):** every supported execution produces
a valid `VOLECorrelation F t`. -/
theorem revGilboaBaseVole_correct {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR) (h0 : ot.failProb = 0)
    (delta : F) (γ : Fin t → Fin d → Bool) {out : RevGilboaExecOut d t F TrS TrR}
    (hout : out ∈ (ProbComp.eval (revGilboaBaseVoleExec pow2 ot delta γ)).support) :
    out.corr.Valid := by
  have hle := revGilboaBaseVole_correct_prob pow2 ot delta γ
  rw [h0, mul_zero, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff]
    at hle
  by_contra hbad
  exact Set.disjoint_left.mp hle hout hbad

/-- Single-block hybrid factorization for real Reverse-Gilboa corrupted-Receiver execution. -/
theorem revGilboaRecv_eval_real_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) :
    ProbComp.eval (do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.corr, out.receiverView)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaRecvBlockReal pow2 ot delta (γ j)) >>=
        fun p =>
          let r : Fin t → Fin d → F := fun j => (p j).masks
          let w := revGilboaComputeW r
          D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).shareV, delta, w⟩,
            ⟨delta, r, fun j => (p j).trOT, w⟩)) := by
  simp only [revGilboaBaseVoleExec, revGilboaRecvBlockReal, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
  rfl

/-- Single-block hybrid factorization for ideal Reverse-Gilboa corrupted-Receiver execution. -/
theorem revGilboaRecv_eval_sim_eq {F TrS : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (simOTS : (Fin d → Bool → F) → ProbComp TrS)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) :
    ProbComp.eval (do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← revGilboaReceiverSim pow2 simOTS delta w
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (⟨u, fun j => w j - u j * delta, delta, w⟩, viewR)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaRecvBlockSim pow2 simOTS delta (γ j)) >>=
        fun p =>
          let r : Fin t → Fin d → F := fun j => (p j).masks
          let w := revGilboaComputeW r
          D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).shareV, delta, w⟩,
            ⟨delta, r, fun j => (p j).trOT, w⟩)) := by
  simp only [revGilboaReceiverSim, revGilboaRecvBlockSim, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
  refine congrArg _ (funext fun w => PMF.bind_congr_on_support _ _ _ fun r hr => ?_)
  have hw : revGilboaComputeW r = w := funext fun j =>
    ProbComp.sum_sampleAdditiveShares (w j) ((ProbComp.mem_support_pi_iff _ r).mp hr j)
  rw [hw]

/-- Single-block slot identity equating `revGilboaRecvBlockSim j` fed to `piSlotDistinguisher`
with uniform mask sampling fed to `revGilboaToOTSenderDist`. -/
theorem revGilboaRecv_slot_sim_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) (j : Fin t) :
    ProbComp.eval (revGilboaRecvBlockSim pow2 simOTS delta (γ j) >>=
        Game.piSlotDistinguisher (fun k => revGilboaRecvBlockReal pow2 ot delta (γ k))
          (fun k => revGilboaRecvBlockSim pow2 simOTS delta (γ k))
          (fun p =>
            let r : Fin t → Fin d → F := fun k => (p k).masks
            let w := revGilboaComputeW r
            D (⟨fun k => toDelta pow2 (γ k), fun k => (p k).shareV, delta, w⟩,
              ⟨delta, r, fun k => (p k).trOT, w⟩)) j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (simOTS (otMul2BasisPairs pow2 delta rj) >>= fun trS =>
          revGilboaToOTSenderDist pow2 ot simOTS delta γ D j rj
            (trS, fun i => otMul2BasisPairs pow2 delta rj i (γ j i))) := by
  let fReal := fun k => revGilboaRecvBlockReal pow2 ot delta (γ k)
  let fSim := fun k => revGilboaRecvBlockSim pow2 simOTS delta (γ k)
  let K : (Fin t → RevGilboaRecvBlock d F TrS) → ProbComp Bool := fun p =>
    let r : Fin t → Fin d → F := fun k => (p k).masks
    let w := revGilboaComputeW r
    D (⟨fun k => toDelta pow2 (γ k), fun k => (p k).shareV, delta, w⟩,
      ⟨delta, r, fun k => (p k).trOT, w⟩)
  let cont : (Fin d → F) × F → PMF Bool := fun p =>
    (ProbComp.eval (simOTS (otMul2BasisPairs pow2 delta p.1))).bind fun trS =>
      ProbComp.eval (Game.piSlotDistinguisher fReal fSim K j
        ⟨p.1, trS, p.2 - toDelta pow2 (γ j) * delta⟩)
  have hL' : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
      ((ProbComp.eval (ProbComp.uniform F)).bind fun wk =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares d wk)).map fun rk => (rk, wk)).bind
          cont := by
    simp [fSim, revGilboaRecvBlockSim, cont, pmf_norm]
  rw [hL', ← ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares d (G := F)]
  simp only [ProbComp.eval_uniform, pmf_norm, cont, revGilboaToOTSenderDist]
  refine congrArg _ (funext fun rj => ?_)
  have hc := otMul2Basis_correct pow2 delta (γ j) rj
  rw [← toDelta, mul_comm] at hc
  rw [show ∑ i : Fin d, rj i - toDelta pow2 (γ j) * delta =
    -(∑ i : Fin d, otMul2BasisPairs pow2 delta rj i (γ j i)) by linear_combination hc]

/-- **Semi-Honest Corrupted VOLE-Receiver Concrete Reduction for Reverse-Gilboa Base-VOLE:**
compares the real execution against the ideal experiment where `w ←$ (Fin t → F)` is sampled
uniformly and passed to `revGilboaReceiverSim` with `v j = w j - u j * Δ`, holding for **every
`Δ : F` including `Δ = 0`** over any finite commutative ring `F` (`[NeZero d]`), bounded for every
distinguisher `D` by the sum over `j : Fin t` of uniform averages of `ot.corruptSenderAdvantage` on
`revGilboaToOTSenderDist`. -/
theorem revGilboaBaseVole_corruptReceiverAdvantage_le {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTS : (Fin d → Bool → F) → ProbComp TrS) (delta : F) (γ : Fin t → Fin d → Bool)
    (D : VOLECorrelation F t × RevGilboaReceiverView d t F TrS → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← revGilboaReceiverSim pow2 simOTS delta w
        let u : Fin t → F := fun j => toDelta pow2 (γ j)
        D (⟨u, fun j => w j - u j * delta, delta, w⟩, viewR)) ≤
      ∑ j : Fin t,
        (∑ rj : Fin d → F,
          ot.corruptSenderAdvantage simOTS (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTSenderDist pow2 ot simOTS delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaRecvBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaRecvBlockSim pow2 simOTS delta (γ j)
  let K : (Fin t → RevGilboaRecvBlock d F TrS) → ProbComp Bool := fun p =>
    let r : Fin t → Fin d → F := fun j => (p j).masks
    let w := revGilboaComputeW r
    D (⟨fun j => toDelta pow2 (γ j), fun j => (p j).shareV, delta, w⟩,
      ⟨delta, r, fun j => (p j).trOT, w⟩)
  rw [revGilboaRecv_eval_real_eq, revGilboaRecv_eval_sim_eq]
  refine (Game.advantage_pi_le_sum fReal fSim K).trans (Finset.sum_le_sum fun j _ => ?_)
  have hRealEq : ProbComp.eval (fReal j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (ot.exec (otMul2BasisPairs pow2 delta rj) (γ j) >>= fun res =>
          revGilboaToOTSenderDist pow2 ot simOTS delta γ D j rj
            (res.senderTranscript, res.chosen)) := by
    simp only [fReal, revGilboaRecvBlockReal, revGilboaToOTSenderDist, pmf_norm,
      ProbComp.eval_uniform]
    rfl
  rw [hRealEq, revGilboaRecv_slot_sim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- Single-block hybrid factorization for real Reverse-Gilboa corrupted-Sender execution. -/
theorem revGilboaSend_eval_real_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.senderView, out.corr)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaSendBlockReal pow2 ot delta (γ j)) >>=
        fun p =>
          let chosen : Fin t → Fin d → F := fun j => (p j).chosen
          D (⟨γ, chosen, fun j => (p j).trOT, revGilboaComputeV chosen⟩,
            ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta,
              fun j => (p j).shareW⟩)) := by
  simp only [revGilboaBaseVoleExec, revGilboaSendBlockReal, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform,
    ProbComp.eval_pi_pure]
  rfl

/-- Single-block hybrid factorization for ideal Reverse-Gilboa corrupted-Sender execution. -/
theorem revGilboaSend_eval_sim_eq {F TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let v ← ProbComp.uniform (Fin t → F)
        let viewS ← revGilboaSenderSim simOTR γ v
        D (viewS, voleSample (fun j => toDelta pow2 (γ j)) v delta)) =
      ProbComp.eval (OracleComp.pi (fun j => revGilboaSendBlockSim pow2 simOTR delta (γ j)) >>=
        fun p =>
          let chosen : Fin t → Fin d → F := fun j => (p j).chosen
          D (⟨γ, chosen, fun j => (p j).trOT, revGilboaComputeV chosen⟩,
            ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta,
              fun j => (p j).shareW⟩)) := by
  simp only [revGilboaSenderSim, revGilboaSendBlockSim, voleSample, pmf_norm,
    ProbComp.eval_uniform, ProbComp.eval_pi_bind, ProbComp.eval_pi_uniform, ProbComp.eval_pi_pure]
  refine congrArg _ (funext fun v => PMF.bind_congr_on_support _ _ _ fun chosen hc => ?_)
  have hv : revGilboaComputeV chosen = v := funext fun j => by
    simpa only [revGilboaComputeV, neg_neg] using
      congrArg Neg.neg (ProbComp.sum_sampleAdditiveShares (-v j)
        ((ProbComp.mem_support_pi_iff _ chosen).mp hc j))
  rw [hv]

/-- Single-block slot identity equating `revGilboaSendBlockSim j` fed to `piSlotDistinguisher`
with uniform mask sampling fed to `revGilboaToOTRecvDist`. -/
theorem revGilboaSend_slot_sim_eq {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) (j : Fin t) :
    ProbComp.eval (revGilboaSendBlockSim pow2 simOTR delta (γ j) >>=
        Game.piSlotDistinguisher (fun k => revGilboaSendBlockReal pow2 ot delta (γ k))
          (fun k => revGilboaSendBlockSim pow2 simOTR delta (γ k))
          (fun p =>
            let chosen : Fin t → Fin d → F := fun k => (p k).chosen
            D (⟨γ, chosen, fun k => (p k).trOT, revGilboaComputeV chosen⟩,
              ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta,
                fun k => (p k).shareW⟩)) j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (simOTR (γ j) (fun i => otMul2BasisPairs pow2 delta rj i (γ j i)) >>=
          fun trR => revGilboaToOTRecvDist pow2 ot simOTR delta γ D j rj
            (fun i => otMul2BasisPairs pow2 delta rj i (γ j i), trR)) := by
  let fReal := fun k => revGilboaSendBlockReal pow2 ot delta (γ k)
  let fSim := fun k => revGilboaSendBlockSim pow2 simOTR delta (γ k)
  let K : (Fin t → RevGilboaSendBlock d F TrR) → ProbComp Bool := fun p =>
    let chosen : Fin t → Fin d → F := fun k => (p k).chosen
    D (⟨γ, chosen, fun k => (p k).trOT, revGilboaComputeV chosen⟩,
      ⟨fun k => toDelta pow2 (γ k), revGilboaComputeV chosen, delta, fun k => (p k).shareW⟩)
  let cont : (Fin d → F) × F → PMF Bool := fun p =>
    (ProbComp.eval (simOTR (γ j) p.1)).bind fun trR =>
      ProbComp.eval (Game.piSlotDistinguisher fReal fSim K j
        ⟨p.1, trR, toDelta pow2 (γ j) * delta - p.2⟩)
  have hL' : ProbComp.eval (fSim j >>= Game.piSlotDistinguisher fReal fSim K j) =
      ((ProbComp.eval (ProbComp.uniform F)).bind fun s =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares d s)).map fun ck => (ck, s)).bind
          cont := by
    simp only [fSim, revGilboaSendBlockSim, cont, pmf_norm, ProbComp.eval_uniform]
    relabel_uniform (Equiv.neg F) with vk
    simp only [Equiv.neg_apply, neg_neg, sub_eq_add_neg]
  rw [hL', ← ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares d (G := F)]
  simp only [ProbComp.eval_uniform, pmf_norm, cont, revGilboaToOTRecvDist]
  symm
  relabel_uniform (otMul2BasisMaskEquiv pow2 delta (γ j)) with rj
  have hsum : toDelta pow2 (γ j) * delta -
      ∑ i : Fin d, otMul2BasisMaskEquiv pow2 delta (γ j) rj i = ∑ i : Fin d, rj i := by
    have hm := otMul2Basis_share0_maskEquiv pow2 delta (γ j) rj
    rw [← toDelta, mul_comm] at hm; linear_combination -hm
  rw [hsum]; rfl

/-- **Semi-Honest Corrupted VOLE-Sender Concrete Reduction for Reverse-Gilboa Base-VOLE:**
compares the real execution against the ideal experiment where `v ←$ (Fin t → F)` is sampled
uniformly and passed to `revGilboaSenderSim` alongside `voleSample u v delta`, holding for every
`(Δ, γ)` over any finite commutative ring `F` (`[NeZero d]`), bounded for every distinguisher `D`
by the sum over `j : Fin t` of uniform averages of `ot.corruptReceiverAdvantage` on
`revGilboaToOTRecvDist`. -/
theorem revGilboaBaseVole_corruptSenderAdvantage_le {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} [NeZero d] (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (simOTR : (Fin d → Bool) → (Fin d → F) → ProbComp TrR) (delta : F)
    (γ : Fin t → Fin d → Bool)
    (D : RevGilboaSenderView d t F TrR × VOLECorrelation F t → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← revGilboaBaseVoleExec pow2 ot delta γ
        D (out.senderView, out.corr))
      (ProbComp.eval do
        let v ← ProbComp.uniform (Fin t → F)
        let viewS ← revGilboaSenderSim simOTR γ v
        D (viewS, voleSample (fun j => toDelta pow2 (γ j)) v delta)) ≤
      ∑ j : Fin t,
        (∑ rj : Fin d → F,
          ot.corruptReceiverAdvantage simOTR (otMul2BasisPairs pow2 delta rj) (γ j)
            (revGilboaToOTRecvDist pow2 ot simOTR delta γ D j rj)) /
          Fintype.card (Fin d → F) := by
  let fReal := fun j => revGilboaSendBlockReal pow2 ot delta (γ j)
  let fSim := fun j => revGilboaSendBlockSim pow2 simOTR delta (γ j)
  let K : (Fin t → RevGilboaSendBlock d F TrR) → ProbComp Bool := fun p =>
    let chosen : Fin t → Fin d → F := fun j => (p j).chosen
    D (⟨γ, chosen, fun j => (p j).trOT, revGilboaComputeV chosen⟩,
      ⟨fun j => toDelta pow2 (γ j), revGilboaComputeV chosen, delta, fun j => (p j).shareW⟩)
  rw [revGilboaSend_eval_real_eq, revGilboaSend_eval_sim_eq]
  refine (Game.advantage_pi_le_sum fReal fSim K).trans (Finset.sum_le_sum fun j _ => ?_)
  have hRealEq : ProbComp.eval (fReal j >>= Game.piSlotDistinguisher fReal fSim K j) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun rj =>
        ProbComp.eval (ot.exec (otMul2BasisPairs pow2 delta rj) (γ j) >>= fun res =>
          revGilboaToOTRecvDist pow2 ot simOTR delta γ D j rj
            (res.chosen, res.receiverTranscript)) := by
    simp only [fReal, fSim, K, revGilboaSendBlockReal, revGilboaToOTRecvDist, pmf_norm,
      ProbComp.eval_uniform]
  rw [hRealEq, revGilboaSend_slot_sim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

end ReverseGilboaProofs

/-! ## 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def witnessFailOT {d : ℕ} {R : Type} [AddMonoidWithOne R] :
    BaseOTScheme d R Unit Unit where
  exec m γ := do
    let b ← ProbComp.uniform (ZMod 4)
    return ⟨(), fun i => if b = 0 ∧ i.val = 0 then m i (γ i) + 1 else m i (γ i), ()⟩
  failProb := 1 / 4
  correct m γ := by
    rw [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    simp only [ProbComp.eval_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete Forward-Gilboa witness over `ZMod 2` exercising a genuinely failing `BaseOTScheme`
(`0 < badProb ≤ 1 / 4`), exact correctness, sender/receiver comparison bounds (including `d = 2`
with two active bits and `Δ = 1 ≠ 0`), and the all-false lower bound `≥ 1 / 2`. -/
private example :
    let pow1 : Fin 1 → ZMod 2 := fun _ => 1
    let GId : PRG.Generator (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⟨id⟩
    let GExp : PRG.Generator (ZMod 2) (Fin 2 → ZMod 2) := ⟨fun s _ => s⟩
    let otId : BaseOTScheme 1 (Fin 2 → ZMod 2) Unit Unit := idealBaseOTScheme 1 () ()
    let otId2 : BaseOTScheme 2 (Fin 2 → ZMod 2) Unit Unit := idealBaseOTScheme 2 () ()
    let ot2 : BaseOTScheme 1 (ZMod 2) Unit Unit := idealBaseOTScheme 1 () ()
    let otFail1 : BaseOTScheme 1 (ZMod 2) Unit Unit := witnessFailOT
    let pow2d : Fin 2 → ZMod 2 := ![1, 0]
    let badProb := (ProbComp.eval
      (gilboaBaseVoleExec pow1 GExp otFail1 (fun _ => true) 1)).toOuterMeasure
      {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
    toDelta pow2d (fun _ => true) = 1 ∧
    (∀ out ∈ (ProbComp.eval (gilboaBaseVoleExec pow1 GExp ot2 (fun _ => true) 1)).support,
        out.corr.Valid) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow1 GId otId (fun _ => true) 1
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim GId (fun _ => pure ()) 1
          D (viewS, voleSample 1 viewS.v (toDelta pow1 (fun _ => true)))) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow2d GId otId2 (fun _ => true) 1
          D (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 2)
          let viewR ← gilboaReceiverSim GId (fun _ _ => pure ()) (fun _ => true) w
          D (⟨1, fun j => w j + (1 : Fin 2 → ZMod 2) j * toDelta pow2d (fun _ => true),
            toDelta pow2d (fun _ => true), w⟩, viewR)) = 0) ∧
    (∀ simR : (Fin 1 → Bool) → (Fin 2 → ZMod 2) →
        ProbComp (GilboaReceiverView 1 2 (ZMod 2) (ZMod 2) Unit), (1 / 2 : ℝ≥0) ≤ Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow1 GExp ot2 (fun _ => false) 1
          gilboaAllFalseDist GExp (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 2)
          let viewR ← simR (fun _ => false) w
          gilboaAllFalseDist GExp (⟨1, w, 0, w⟩, viewR))) := by
  intro pow1 GId GExp otId otId2 ot2 otFail1 pow2d badProb
  have hGId : ∀ A, GId.advantage A = 0 := fun A => by
    rw [PRG.Generator.advantage_eq_game]
    simp [GId, PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
      PRG.Generator.outputDist, pmf_norm]
  have hotId2R : ∀ k γj D', otId2.corruptReceiverAdvantage (fun _ _ => pure ()) k γj D' = 0 :=
    fun _ _ _ => idealBaseOTScheme_corruptReceiverAdvantage_zero 2 () () _ _ _
  refine ⟨⟨?_, gilboaBaseVole_correct_prob pow1 GExp otFail1 (fun _ => true) 1⟩, by decide,
    fun out hout => gilboaBaseVole_correct pow1 GExp ot2 rfl _ 1 hout,
    fun D => ?_, fun D => ?_, fun simR => ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    refine ⟨⟨⟨1, 0, toDelta pow1 (fun _ => true), 0⟩,
        ⟨1, 0, (), 0⟩, ⟨fun _ => true, fun _ => 1, (), 1, 0⟩⟩, ?_, ?_⟩
    · simp only [gilboaBaseVoleExec, otFail1, witnessFailOT, pow1, GExp, pmf_norm,
        ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        PMF.mem_support_uniformOfFintype]
      refine ⟨fun _ _ => 0, trivial, 0, trivial, ?_⟩
      ext <;> decide +revert
    · intro hv; have h0 := hv 0; revert h0; decide
  · have h := gilboaBaseVole_corruptSenderAdvantage_le pow1 GId otId (fun _ => pure ())
      (fun _ => true) 1 D
    exact le_antisymm
      (by simpa [otId, idealBaseOTScheme_corruptSenderAdvantage_zero] using h) zero_le
  · have h := gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true pow2d GId otId2
      (fun _ _ => pure ()) (fun _ => true) ⟨0, rfl⟩ 1 D
    simp only [hotId2R, hGId, NNReal.coe_zero, Finset.sum_const_zero, zero_div, add_zero] at h
    exact le_antisymm (by exact_mod_cast h) zero_le
  · have h := gilboaBaseVole_allFalse_lower_bound pow1 GExp ot2 1 simR
    have hcard : (1 : ℝ≥0) - ((Fintype.card (ZMod 2) : ℝ≥0) ^ 1 /
        (Fintype.card (ZMod 2) : ℝ≥0) ^ 2) = 1 / 2 := by
      rw [ZMod.card]; apply NNReal.coe_injective; rw [NNReal.coe_sub (by norm_num)]
      push_cast; norm_num
    exact hcard ▸ h

/-- Concrete Reverse-Gilboa witness over `ZMod 5` exercising a genuinely failing `BaseOTScheme`
(`0 < badProb ≤ 1 / 2` via `revGilboaBaseVole_correct_prob`), exact support correctness,
`revGilboaBaseVole_corruptReceiverAdvantage_le` at `Δ = 0`, and
`revGilboaBaseVole_corruptSenderAdvantage_le` at `Δ = 3` against `VOLE.voleSample`. -/
private example :
    let ot5 : BaseOTScheme 2 (ZMod 5) Unit Unit := idealBaseOTScheme 2 () ()
    let otFail2 : BaseOTScheme 2 (ZMod 5) Unit Unit := witnessFailOT
    let pow5 : Fin 2 → ZMod 5 := ![1, 2]
    let γ5 : Fin 2 → Fin 2 → Bool := fun j i => decide (j.val = i.val)
    let badProb := (ProbComp.eval (revGilboaBaseVoleExec pow5 otFail2 3 γ5)).toOuterMeasure
      {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ out ∈ (ProbComp.eval (revGilboaBaseVoleExec pow5 ot5 0 γ5)).support, out.corr.Valid) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec pow5 ot5 0 γ5
          D (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 5)
          let viewR ← revGilboaReceiverSim pow5 (fun _ => pure ()) 0 w
          let u : Fin 2 → ZMod 5 := fun j => toDelta pow5 (γ5 j)
          D (⟨u, fun j => w j - u j * 0, 0, w⟩, viewR)) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec pow5 ot5 3 γ5
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let v ← ProbComp.uniform (Fin 2 → ZMod 5)
          let viewS ← revGilboaSenderSim (fun _ _ => pure ()) γ5 v
          D (viewS, voleSample (fun j => toDelta pow5 (γ5 j)) v 3)) = 0) := by
  intro ot5 otFail2 pow5 γ5 badProb
  refine ⟨⟨?_, (revGilboaBaseVole_correct_prob pow5 otFail2 3 γ5).trans_eq (by
      congr 1; simp only [otFail2, witnessFailOT]; norm_num)⟩,
    fun out hout => revGilboaBaseVole_correct pow5 ot5 rfl 0 γ5 hout,
    fun D => ?_, fun D => ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    let chosen0 : Fin 2 → Fin 2 → ZMod 5 := fun j i =>
      if i.val = 0 then otMul2BasisPairs pow5 3 0 i (γ5 j i) + 1
      else otMul2BasisPairs pow5 3 0 i (γ5 j i)
    refine ⟨⟨⟨fun j => toDelta pow5 (γ5 j), revGilboaComputeV chosen0, 3, 0⟩,
        ⟨γ5, chosen0, fun _ => (), revGilboaComputeV chosen0⟩, ⟨3, 0, fun _ => (), 0⟩⟩, ?_, ?_⟩
    · simp only [revGilboaBaseVoleExec, pmf_norm, ProbComp.eval_uniform,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
      refine ⟨0, trivial, fun j => ⟨(), chosen0 j, ()⟩, ?_, ?_⟩
      · rw [ProbComp.mem_support_pi_iff]
        intro j
        simp only [otFail2, witnessFailOT, pmf_norm, ProbComp.eval_uniform,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
        exact ⟨0, trivial, by simp [chosen0]⟩
      · ext <;> simp [revGilboaComputeW]
    · intro hv; have h0 := hv 0; revert h0; decide
  · have h := revGilboaBaseVole_corruptReceiverAdvantage_le pow5 ot5 (fun _ => pure ()) 0 γ5 D
    exact le_antisymm
      (by simpa [ot5, idealBaseOTScheme_corruptSenderAdvantage_zero] using h) zero_le
  · have h := revGilboaBaseVole_corruptSenderAdvantage_le pow5 ot5 (fun _ _ => pure ()) 3 γ5 D
    exact le_antisymm
      (by simpa [ot5, idealBaseOTScheme_corruptReceiverAdvantage_zero] using h) zero_le

end Witnesses

end Cslib.Crypto.Protocols.VOLE
