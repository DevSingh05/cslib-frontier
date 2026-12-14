/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTallyHost
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoredWalkRoute
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RelativePortSchedule
-- The entry run unfolds the private routed tally controller, the private walk evaluator
-- dispatch and lifted controller run, and the private product token of the terminal calls.
import all CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TerminalEvaluator
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTerminalEvaluator

/-!
# A walk tally entry on the scored walk evaluator

The score stack of the scored evaluator types its tally requests by source nodes. This file
installs a scored walk tally beside that host, without retyping the score stack: the ordinary
requests are the walk tally's routed requests (`WalkTallyCall`) next to the score stack's
requests (`withGuest`). The walk tally runs as the guest of `ScoreTerminalTour.RoutedTally`,
with the precision of the closest replay marker and the owner rebuilt from the host's replayed
row (`couple`). Its motion requests are ordinary score requests over walk states; on the walk
evaluator `withScoredWalkEvaluator` redirects each of them (`scoredWalkCall`) to the walk
contour. Its digit callback runs the port score reader `inversePortScoreProc` at the replayed
start port, whose requests are the score stack's row requests. Score rows select the scheduled
unit-score node. The other score requests are
answered by the local score interpreter.

## Main definitions

* `walkTallyOrdinary`: the score evaluator with the walk tally beside it.
* `walkTallyEvaluator`: the walk evaluator over it, with scored walk requests redirected.
* `walkTallyEntry`: the walk tally's entry request.

## Main results

* `walkTallyEvaluator_entry_kind`: the entry runs the walk tally controller.
* `walkTallyEvaluator_scored_call`: a motion request of the walk tally is a scored walk request
  of the redirect.
* `relativeWalkTallyEvaluator_entry_calls`: a run of the tally at the entry's replayed parameters
  is a run of the compact evaluator, given runs of its saved requests.
* `walkTallyEvaluator_score_calls`: score requests use the replayed place and digit callback.
* `walkTallyEvaluator_digit_parameters`: the reader reconstructs the scheduled entry.
* `walkTallyEvaluator_host_body`: ordinary host steps keep the projected host history.
* `walkTallyEvaluator_local_move_calls`: a local motion request of the walk tally is answered by
  the walk evaluator's leaf at the walk root of the entry.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ContributionStack

namespace ActiveTrail

section WalkTallyEntry

/-- The walk tally's routed requests: entry, replay marker, scored walk request or probe. -/
abbrev WalkTallyCall (K : ℕ) := ScoreTerminalTour.RoutedTally.Call (WalkState K) (WalkIndex K)

/-- Encode the walk tally's routed requests. -/
abbrev encWalkTallyCall (K : ℕ) :=
  ScoreTerminalTour.RoutedTally.encCall (encWalkState K) (encWalkIndex K)

/-- The walk tally's replies: a scored walk answer or a probe reply. -/
abbrev WalkTallyReply (K : ℕ) := ScoreTerminalTour.Answer (WalkState K) ⊕ (Bool ⊕ Dig)

/-- Encode the walk tally's replies. -/
abbrev encWalkTallyReply (K : ℕ) := ScoreTerminalTour.RoutedTally.encReply (encWalkState K)

variable {e : NumExpr RowOutputInput} {K : ℕ}

/-- The ordinary requests: the walk tally's requests next to those of the score stack. -/
abbrev WalkTallyRequest (e : NumExpr RowOutputInput) (K : ℕ) :=
  WalkTallyCall K ⊕ ScoreStack.StackRequest e K

/-- Encode the ordinary requests. -/
abbrev encWalkTallyRequest (e : NumExpr RowOutputInput) (K : ℕ) :=
  encSum (encWalkTallyCall K) (ScoreStack.encRequest e K)

/-- Encode the ordinary replies. -/
abbrev encWalkTallyStackReply (K : ℕ) := encSum (encWalkTallyReply K) (ScoreStack.encReply K)

/-- Tag a walk tally system's ordinary call, paired motion call, or walk control call. -/
abbrev encWalkTallyTopCall (e : NumExpr RowOutputInput) (K : ℕ) :=
  encWalkCall (encWalkTallyRequest e K) K

/-- Tag a walk tally system's ordinary reply, paired motion reply, or walk control reply. -/
abbrev encWalkTallyTopReply (K : ℕ) := encWalkReply (encWalkTallyStackReply K) K

/-- The scored walk request of an ordinary request: the walk tally's score requests. -/
@[expose] def walkTallyScored : WalkTallyRequest e K →
    Option (ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
  | .inl (.inr (.inl q)) => some q
  | _ => none

theorem walkTallyScored_space :
    ComputableInSpace (walkTallyScored (e := e) (K := K)) (encWalkTallyRequest e K)
      (encOption (encScoredWalkQuery K)) fun q => (encWalkTallyRequest e K q).length :=
  (sumElim (sumElim (budget_const (encIn := encOption encNat) none)
      (sumElim (budget_optionSome (budget_id (enc := encScoredWalkQuery K) (.refl _)))
        (budget_const none)))
    (budget_const none)).of_enc_eq fun q => by rcases q with (_ | (_ | _)) | _ <;> rfl

/-- A scored walk answer as an ordinary reply of the walk tally. -/
@[expose] def walkTallyEmbed (a : ScoreTerminalTour.Answer (WalkState K)) :
    WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K :=
  .inl (.inl a)

theorem walkTallyEmbed_space :
    ComputableInSpace (walkTallyEmbed (K := K)) (encScoredWalkAnswer K)
      (encWalkTallyStackReply K) fun a => (encScoredWalkAnswer K a).length :=
  budget_sumInl (budget_sumInl (budget_id (.refl _)))

/-- The walk tally's digit callback. -/
@[expose] def isWalkDigitCall : WalkTallyCall K → Bool
  | .inr (.inr .digit) => true
  | _ => false

theorem isWalkDigitCall_space :
    ComputableInSpace (isWalkDigitCall (K := K)) (encWalkTallyCall K) encBool
      fun q => (encWalkTallyCall K q).length := by
  have ht := of_finite (encIn := encFinite ScoreTerminalTour.ProbeRequest)
    (encB := encBool) fun (tag : ScoreTerminalTour.ProbeRequest) =>
      match tag with | .guard => false | .digit => true
  refine (sumElim (budget_const (encIn := encOption encNat) false)
    (sumElim (budget_const (encIn := encScoredWalkQuery K) false) ht)).of_enc_eq ?_
  rintro (u | q | tag)
  · rfl
  · rfl
  · cases tag <;> rfl

/-- The port score reader's reply carried by a score stack reply. -/
@[expose] def walkDigitAnswer :
    ScoreStack.BucketRank.ScoredReply K → Option (Bool ⊕ OrdinalStack.Reply K)
  | .inl (.inr (.inl b)) => some (.inl b)
  | .inr r => some (.inr r)
  | _ => none

theorem walkDigitAnswer_space :
    ComputableInSpace (walkDigitAnswer (K := K)) (ScoreStack.encReply K)
      (encOption (RowOutputStack.encInverseScoreAnswer K))
      fun r => (ScoreStack.encReply K r).length :=
  (sumElim (sumElim (budget_const (encIn := ScoreTerminalTour.encAnswer (encNode K)) none)
      (sumElim (budget_optionSome (budget_sumInl (budget_id (enc := encBool) (.refl _))))
        (budget_const (encIn := encFinite Dig) none)))
    (budget_optionSome (budget_sumInr (budget_id (.refl _))))).of_enc_eq
    fun r => by rcases r with (_ | (_ | _)) | _ <;> rfl

/-- The port score reader on the score stack: it reads the digit of a replayed start port
with row requests of the score stack, and returns a probe reply of the walk tally. -/
@[expose] def walkDigitProc (e : NumExpr RowOutputInput) (K limit : ℕ) :
    RawProc (encOption (RowOutputStack.encNumericEntry e)) (ScoreStack.encRequest e K)
      (ScoreStack.encReply K) (encWalkTallyReply K) :=
  let p := (RowOutputStack.inversePortScoreProc e K limit).raw
  let p := p.mapAnswers walkDigitAnswer Sum.inr walkDigitAnswer_space
    (budget_sumInr (budget_id (.refl _)))
  p.mapAsk (fun x => (Sum.inr x.2 : ScoreStack.StackRequest e K)) (budget_sumInr (snd _ _))

/-- The guarded port read preserves its run when the score stack supplies the guard
and numeric replies in their tagged positions. -/
theorem walkDigitProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (K limit : ℕ)
    (input : Option (RowOutputStack.NumericEntry e)) (s : ℕ × S)
    (reply : Unit ⊕ RowOutputStack.Request e K → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply K) × ℕ × S)
    (oracle : ScoreStack.StackRequest e K → ℕ × S →
      ScoreStack.BucketRank.ScoredReply K × ℕ × S)
    (tagged : ∀ q live, oracle (.inr q) live =
      (reply q live).map (Sum.elim (fun b => .inl (.inr (.inl b))) Sum.inr) id)
    (hguard : input.isSome → reply (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (read : RowOutputStack.NumericEntry e → Dig)
    (hread : ∀ entry, input = some entry → s.1 = 0 → entry.position.ordinal < limit →
      reply (.inr (.inr (.inl entry))) s = (.inr (.inr (.inr (.inr (read entry)))), s)) :
    let k := walkDigitProc e K limit
    let out := if s.1 = 0 then
      input.elim (.inl false) (fun p =>
        .inr (if p.position.ordinal < limit then read p else zeroDig))
      else .inl false
    k.RunsTo input oracle (k.start input, none) s (.inr out, s) := by
  intro k out
  have run := RowOutputStack.inversePortScoreProc_runsTo e K limit input s reply hguard read hread
  let src := (RowOutputStack.inversePortScoreProc e K limit).raw
  have mapped := RawProc.RunsTo.mapAnswers (p := src) (encR' := encWalkTallyReply K)
    (decode := walkDigitAnswer)
    (encode := Sum.inr) (hdecode := walkDigitAnswer_space)
    (hencode := budget_sumInr (budget_id (.refl _)))
    (oracle' := fun q => oracle (.inr q)) (c := (src.start input, none)) run
    (by
      intro q live
      rw [tagged]
      rcases reply q live with ⟨b | r, state⟩ <;> exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInr (snd _ _)) mapped

/-- Use the shared two-pass rank controller with the walk tally. The marker appears
only in the reconstructed history, and older walk precision markers are filtered. -/
abbrev walkTallyRankProtocol (e : NumExpr RowOutputInput) (K : ℕ) :
    ScoreStack.BucketRank.Protocol (encWalkTallyTopCall e K)
      (encWalkTallyTopReply K) :=
  (((ScoreStack.BucketRank.tourProtocol (encWalkState K) (encWalkIndex K)).liftLeft
    (ScoreStack.encRequest e K) (ScoreStack.encReply K)).liftLeft
      (encSum (encQuery K) (encFinite (Callback K)))
      (encSum encBool (encMotionPayload K))).liftLeft
        (encSum (encWalkRequest K) (encFinite (ContourCommand K))) (encWalkAnswer K)

/-- The walk protocol recognizes its own tally entry. -/
theorem walkTallyRankProtocol_isTally (e : NumExpr RowOutputInput) (K : ℕ) :
    (walkTallyRankProtocol e K).isTally (walkTallyRankProtocol e K).tally = true := by
  rfl

/-- The marker reconstructed from the first or previous rank pass. -/
abbrev walkPassMarker (e : NumExpr RowOutputInput) (K t : ℕ) :
    WalkCall (WalkTallyRequest e K) K :=
  .inl (.inl (.inl (.inl (some t))))

variable {α Par TPar C : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {encTPar : TPar ↪ List Bool} (ec : C ↪ List Bool) (e) {m : ℕ}
  (F : PairedTimeLayerFamily ea)
  (base : ProcSystem ea ep (ScoreStack.encRequest e K)
    (ScoreStack.encReply K) (encMotionState ec))
  (rowContext : Par → Context m)
  (hcontext : ComputableInSpace rowContext ep encContext fun x => (ep x).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K) (ScoreStack.encReply K) m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
  (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)
  (raw : RawProc encTPar (encScoredWalkQuery K) (encScoredWalkAnswer K) (encScoredWalkAnswer K))
  (init : α → TPar) (hinit : ComputableInSpace init ea encTPar fun a => (ea a).length.log2)
  (select : TPar × Option ℕ → TPar)
  (hselect : ComputableInSpace select (ScoreTerminalTour.RoutedTally.encPrecisionSelection encTPar)
    encTPar fun x => (ScoreTerminalTour.RoutedTally.encPrecisionSelection encTPar x).length)
  (place : TPar → ℕ)
  (hplace : ComputableInSpace place encTPar encNat fun x => (encTPar x).length)
  (hplaceBound : place ≼ fun x => (encTPar x).length)
  (scope : ScoreStack.TourScope encTPar m)
  (unitScore : Option e.ScheduledNode)

local notation "epG" =>
  ScoreTerminalTour.RoutedTally.encParams encTPar (encWalkState K) (encWalkIndex K)
local notation "epD" => encOption (RowOutputStack.encNumericEntry e)
local notation "epH" => encParameters ep m K

/-- Score transitions of the walk tally without walk motion or a digit read. -/
local notation "walkLocalReply" =>
  fun (params : TPar) q s => ScoreTerminalTour.localReply walkMark (place params) zeroDig q s

include hplace hplaceBound in
theorem walkLocalScoreReply_space :
    ComputableInSpace (fun x => ScoreTerminalTour.localReply walkMark (place x.1) zeroDig
        x.2.1 x.2.2)
      (ScoreTerminalTour.RoutedTally.encOtherInput encTPar (encWalkState K) (encWalkIndex K)
        (encPair encNat ec))
      (encPair (encScoredWalkAnswer K) (encMotionState ec))
      fun x => (ScoreTerminalTour.RoutedTally.encOtherInput encTPar (encWalkState K)
        (encWalkIndex K) (encPair encNat ec) x).length := by
  let ep' := encPair (encScoredWalkQuery K) (encMotionState ec)
  have regs := budget_id (enc := encPair encTPar ep') (.refl _)
  have hsize : (fun x => (encTPar x.1).length) ≼ fun x => (encPair encTPar ep' x).length :=
    .of_le fun x => by simp only [length_encPair]; omega
  have ht := budget_comp hplace regs.fst' hsize
  obtain ⟨A, fits⟩ := hplaceBound
  refine ScoreTerminalTour.localReply_inSpace (walkMark_inSpace K) ht (budget_const zeroDig)
    regs.snd'.fst' regs.snd'.snd' ⟨A, fun x => (fits x.1).trans ?_⟩
  apply Nat.mul_le_mul_left
  simp only [length_encPair]
  omega

/-- The walk tally as a routed system: its tally and probe controllers, the replay precision
and the local score leaves. The digit callback is intercepted by the combined stack, so its
leaf here is unused. -/
abbrev walkTallyGuest :=
  ScoreTerminalTour.RoutedTally.systemWithReplay (readAt := fun _ _ _ _ => zeroDig)
    (other := walkLocalReply) hplace (budget_const zeroDig)
    (walkLocalScoreReply_space ec place hplace hplaceBound) init hinit select hselect raw

/-- The walk tally's parameters with the owner rebuilt from the host's replayed row. -/
@[expose] def walkTallyCouple (x : (Par × (Query K × Option (Context m × Query K))) ×
    (TPar × ScoreTerminalTour.Request (WalkState K) (WalkIndex K))) :
    TPar × ScoreTerminalTour.Request (WalkState K) (WalkIndex K) :=
  (scope.update (x.2.1, rowContext x.1.1), x.2.2)

include hcontext in
theorem walkTallyCouple_space :
    ComputableInSpace (walkTallyCouple rowContext scope) (encPair epH epG) epG
      fun x => (encPair epH epG x).length := by
  have h := fst epH epG
  have g := snd epH epG
  have row := budget_comp_linear hcontext h.fst'
  exact budget_prod (budget_comp_linear scope.update_space (budget_prod g.fst' row)) g.snd'

/-- The port score reader's input: the replayed row, the walk tally's precision and the score
request of the immediate caller. Score rows select the scheduled unit-score node. -/
@[expose] def walkDigitInput (x : ((Par × (Query K × Option (Context m × Query K))) ×
    (TPar × ScoreTerminalTour.Request (WalkState K) (WalkIndex K))) × WalkTallyCall K) :
    Option (RowOutputStack.NumericEntry e) :=
  RowOutputStack.replayedPortScoreInput e (rowContext x.1.1.1) (place x.1.2.1)
    (ScoreTerminalTour.RoutedTally.scoreRequest x.2)
    (if ScoreStack.scoreOwner (rowContext x.1.1.1) then unitScore else none)

include hcontext hplace in
theorem walkDigitInput_space :
    ComputableInSpace (walkDigitInput e rowContext place unitScore) (encPair (encPair epH epG)
      (encWalkTallyCall K)) epD
      fun x => (encPair (encPair epH epG) (encWalkTallyCall K) x).length := by
  have h := fst (encPair epH epG) (encWalkTallyCall K)
  have row := budget_comp_linear hcontext h.fst'.fst'
  have t := budget_comp_linear hplace h.snd'.fst'
  have q := budget_comp_linear ScoreTerminalTour.RoutedTally.scoreRequest_inSpace
    (snd (encPair epH epG) (encWalkTallyCall K))
  let input := budget_prod row (budget_prod t q)
  refine (budget_ite (budget_comp_linear ScoreStack.scoreOwner_space row)
    (budget_comp_linear (RowOutputStack.replayedPortScoreInput_space e (node := unitScore)) input)
    (budget_comp_linear (RowOutputStack.replayedPortScoreInput_space e) input)).of_enc_eq ?_
  intro x
  unfold walkDigitInput
  split <;> rfl

local notation "scoreOrdinary" =>
  withScoredEvaluator ec e F base rowContext hcontext forward p rounds capacity N depth hN hdepth

/-- **The score evaluator with the walk tally beside it.** The walk tally's routed requests
run its tally and probe controllers on the walk-tally history; its digit callback runs the port
score reader with the score stack's row requests; all other requests run the score evaluator on
its own history. -/
abbrev walkTallyOrdinary :=
  withGuest scoreOrdinary (walkTallyGuest ec raw init hinit select hselect place hplace
      hplaceBound) (walkDigitProc e K (NormalizedMoments.compatibleCapacity capacity 1 0))
    isWalkDigitCall isWalkDigitCall_space (walkTallyCouple rowContext scope)
    (walkTallyCouple_space rowContext hcontext scope) (walkDigitInput e rowContext place unitScore)
    (walkDigitInput_space e rowContext hcontext place hplace unitScore)
    (.inr (.inl .nop)) (.inl none)

/-- The ordinal requests of the walk selectors, as row requests of the score stack. -/
@[expose] def walkTallyOrdinalCall (q : OrdinalStack.Request K) : WalkTallyRequest e K :=
  .inr (scoredOrdinalCall q)

theorem walkTallyOrdinalCall_space :
    ComputableInSpace (walkTallyOrdinalCall e (K := K)) (OrdinalStack.encRequest K)
      (encWalkTallyRequest e K) fun q => (OrdinalStack.encRequest K q).length :=
  budget_sumInr (budget_sumInr (budget_sumInr (budget_sumInl (budget_id (.refl _)))))

/-- The ordinal reply carried by an ordinary reply. -/
@[expose] def walkTallyOrdinalReply : WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K →
    Option (OrdinalStack.Reply K)
  | .inr (.inr r) => some r
  | _ => none

theorem walkTallyOrdinalReply_space :
    ComputableInSpace (walkTallyOrdinalReply (K := K)) (encWalkTallyStackReply K)
      (encOption (OrdinalStack.encReply K)) fun r => (encWalkTallyStackReply K r).length :=
  (sumElim (budget_const (encIn := encWalkTallyReply K) none)
    (sumElim (budget_const (encIn := ScoreStack.encTourReply K) none)
      (budget_optionSome (budget_id (.refl _))))).of_enc_eq
    fun r => by rcases r with _ | (_ | _) <;> rfl

local notation "ordinaryHere" =>
  walkTallyOrdinary e ec F base rowContext hcontext forward p rounds capacity N depth hN hdepth
    raw init hinit select hselect place hplace hplaceBound scope unitScore

local notation "epO" => encPair epH (encPair epG epD)

include hcontext in
theorem walkTallyReplayContext_space :
    ComputableInSpace
      (fun x : (Par × (Query K × Option (Context m × Query K))) × _ => rowContext x.1.1)
      epO encContext fun x => (epO x).length :=
  budget_comp_linear hcontext (fst epH (encPair epG epD)).fst'

theorem walkTallyMotionSite_space :
    ComputableInSpace (fun x : (Par × (Query K × Option (Context m × Query K))) × _ => x.1.2.2)
      epO (encOption (encMotionSite m K)) fun x => (epO x).length :=
  (fst epH (encPair epG epD)).snd'.snd'

/-- **The walk evaluator over the score evaluator with the walk tally.** The walk tally's
motion requests are redirected to the walk contour. -/
abbrev walkTallyEvaluator :=
  withScoredWalkEvaluator ordinaryHere (fun x => rowContext x.1.1)
    (walkTallyReplayContext_space e rowContext hcontext) (fun x => x.1.2.2)
    (walkTallyMotionSite_space e) (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth walkTallyScored walkTallyScored_space walkTallyEmbed
    walkTallyEmbed_space

/-- The walk tally's entry request on the walk evaluator. -/
@[expose] def walkTallyEntry : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inl none)))

/-- The shared rank controller starts a pass with the walk tally's entry. -/
theorem walkTallyRankProtocol_tally (e : NumExpr RowOutputInput) (K : ℕ) :
    (walkTallyRankProtocol e K).tally = walkTallyEntry e := by
  rfl

/-- The rank history retains a suspended tally entry. -/
theorem walkTallyRankProtocol_keep_entry :
    (walkTallyRankProtocol e K).keep (walkTallyEntry e) = true := by
  rfl

/-- A request of the walk tally on the walk evaluator. -/
@[expose] def walkTallyRequest (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) :
    WalkCall (WalkTallyRequest e K) K :=
  .inl (.inl (.inl (.inr (.inl q))))

/-- The rank history retains a suspended scored request. -/
theorem walkTallyRankProtocol_keep_score
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) :
    (walkTallyRankProtocol e K).keep (walkTallyRequest e q) = true := by
  rfl

/-- **A motion request of the walk tally is a scored walk request.** The redirect of the walk
evaluator decodes it to its walk request. -/
theorem walkTallyEvaluator_scored_call
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) :
    scoredWalkCall walkTallyScored (walkTallyRequest e q) = scoredWalkQuery q :=
  rfl

local notation "evaluatorHere" =>
  walkTallyEvaluator e ec F base rowContext hcontext forward p rounds capacity N depth hN hdepth
    classify θ b precision raw init hinit select hselect place hplace hplaceBound scope unitScore

local notation "walkExposure" =>
  routedRetainedPortExposureProc capacity K classify θ b precision
local notation "walkBase" =>
  withWalkEvaluator ordinaryHere (rowContext ∘ Prod.fst ∘ Prod.fst)
    (walkTallyReplayContext_space e rowContext hcontext) (Prod.snd ∘ Prod.snd ∘ Prod.fst)
    (walkTallyMotionSite_space e) (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure p rounds capacity N depth
    F hN hdepth
/-- The undispatched walk evaluator used by the scored tally. -/
abbrev walkTallyBase := walkBase

local notation "walkOrdinaryLift" =>
  walkOrdinaryFrame ordinaryHere (rowContext ∘ Prod.fst ∘ Prod.fst)
    (walkTallyReplayContext_space e rowContext hcontext) (Prod.snd ∘ Prod.snd ∘ Prod.fst)
    (walkTallyMotionSite_space e) (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure p rounds capacity N depth
    F hN hdepth
local notation "guestLift" =>
  guestHostFrame scoreOrdinary (walkTallyGuest ec raw init hinit select hselect place hplace
      hplaceBound) (walkDigitProc e K (NormalizedMoments.compatibleCapacity capacity 1 0))
    isWalkDigitCall isWalkDigitCall_space (walkTallyCouple rowContext scope)
    (walkTallyCouple_space rowContext hcontext scope) (walkDigitInput e rowContext place unitScore)
    (walkDigitInput_space e rowContext hcontext place hplace unitScore)
    (Sum.inr (Sum.inl Query.nop)) (Sum.inl none)
local notation "walkRedirect" =>
  ProcSystem.redirectForwarding walkBase
    (scoredWalkRedirect (ep := epO) (m := m) walkTallyScored walkTallyScored_space
      walkTallyEmbed walkTallyEmbed_space)

/-- Ordinary walk movement continues through the scored-motion redirect. -/
noncomputable def walkTallyEvaluator_walkForwarding : (walkBase).Forwarding (evaluatorHere) :=
  walkRedirect

/-- A direct walk request bypasses the scored-motion redirect. -/
theorem walkTallyEvaluator_walkForwarding_movement (r : WalkRequest K) :
    let lift := walkTallyEvaluator_walkForwarding e ec F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
      hplace hplaceBound scope unitScore
    lift.admits (.inr (.inl r)) ∧ lift.request (.inr (.inl r)) = .inr (.inl r) := by
  exact ⟨rfl, rfl⟩

local notation "walkRoot" =>
  walkEvaluatorRoot ordinaryHere
    (rowContext ∘ Prod.fst ∘ Prod.fst) (walkTallyReplayContext_space e rowContext hcontext)
    (Prod.snd ∘ Prod.snd ∘ Prod.fst) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure
    p rounds capacity N depth F hN hdepth

local notation "walkAdapter" =>
  scoredWalkFrame ordinaryHere
    (rowContext ∘ Prod.fst ∘ Prod.fst) (walkTallyReplayContext_space e rowContext hcontext)
    (Prod.snd ∘ Prod.snd ∘ Prod.fst) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure
    p rounds capacity N depth F hN hdepth walkTallyScored walkTallyScored_space
    walkTallyEmbed walkTallyEmbed_space

local notation "walkDigit" =>
  (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ScoreTerminalTour.ProbeRequest.digit)))) :
    WalkCall (WalkTallyRequest e K) K)

/-- Recover the numeric entry of a waiting port score read from the tally and probe.
The entry belongs to the replayed parameters of the digit call. -/
@[expose] def walkTallyNumericEntry (x : List (evaluatorHere).Frame × α) :
    Option (RowOutputStack.NumericEntry e) :=
  ((evaluatorHere).par ((walkDigit, x.1), x.2)).2.ordinary.2.2

/-- The numeric address is recovered in linear workspace from the caller history
and the read-only input. It can seed a relative schedule in scratch. -/
theorem walkTallyNumericEntry_space :
    let P := evaluatorHere
    let enc := encList P.encFrame
    ComputableInSpace
      (walkTallyNumericEntry e ec F base rowContext hcontext forward p rounds capacity N depth
        hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
        scope unitScore)
      (encPair enc ea) (encOption (RowOutputStack.encNumericEntry e))
      fun x => (enc x.1).length + (ea x.2).length.log2 := by
  intro P enc
  let _ := P.finite
  let eq := encWalkTallyTopCall e K
  let ewp := encWalkParameters (m := m) (K := K) epO
  let V (x : _ × α) := (enc x.1).length + (ea x.2).length.log2
  have cover : CoversContext enc ea V := .refl _
  have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have args := budget_prod (budget_const (encB := eq) walkDigit) (budget_registers cover)
  have params := budget_let (S := fun a => (ea a).length.log2) args P.par_space cover input
  have read := (encWalkParameters_ordinary_budget epO (snd eq ewp)).snd'.snd'
  exact (budget_comp_linear read params).of_enc_eq (fun _ => rfl)

/-- The scored port reader's numeric configuration. The active probe identifies
the entry, and the numeric requests carry its relative operands. -/
abbrev walkTallyNumericConfiguration (cap : α → ℕ) :=
  RowOutputStack.configureNumeric cap
    (walkTallyNumericEntry e ec F base rowContext hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
      scope unitScore)

local notation "walkNumericConfiguration" =>
  walkTallyNumericConfiguration e ec F base rowContext hcontext forward p rounds capacity N depth
    hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
    scope unitScore

/-- Configure the numeric scope in linear space from the waiting frames, relative
operands and logarithmic input budget. -/
theorem walkTallyNumericConfiguration_space (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2) :
    let ef := (evaluatorHere).encFrame
    ComputableInSpace (walkNumericConfiguration cap)
      (RowOutputStack.encNumericReplay ef ea e) (encOption (encRowOutputRegisters e))
      fun x => (encPair (encList ef) (encList (NumExpr.encRelativeScheduledRequest e))
        x.1).length + (ea x.2).length.log2 :=
  RowOutputStack.configureNumeric_space cap hcap _
    (walkTallyNumericEntry_space e ec F base rowContext hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
      scope unitScore)

/-- If the recorded probe admits a port and the requested place fits the cap, the
empty schedule starts at that exact node, port and absolute place. -/
theorem walkTallyNumericConfiguration_root (cap : α → ℕ) (waiting : List (evaluatorHere).Frame)
    (a : α) (entry : RowOutputStack.NumericEntry e)
    (found : walkTallyNumericEntry e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore (waiting, a) = some entry)
    (room : entry.position.place + e.height * NumExpr.gapBound e ≤ cap a) :
    walkNumericConfiguration cap ((waiting, []), a) =
      some ⟨⟨cap a, some (RowOutputStack.entryNode entry), entry.position.place, 0⟩,
        entry.position.ordinal⟩ := by
  simp only [walkTallyNumericConfiguration, RowOutputStack.configureNumeric, found,
    Option.map_some, RowOutputStack.replayNumeric_nil_of_room _ _ room]

/-- Project waiting requests through the walk and guest dispatchers to the host. -/
noncomputable def walkTallyHostWaiting (waiting : List (evaluatorHere).Frame) :
    List (scoreOrdinary).Frame :=
  let history := (walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
    (walkTallyEntry e) (waiting.map Prod.fst)).2
  (guestHostTrace scoreOrdinary (.inr (.inl .nop)) (.inl (.inl (.inl none)), history)).2

/-- Include an ordinary host frame with its saved local state in the walk evaluator. -/
noncomputable def walkTallyHostFrame (f : (scoreOrdinary).Frame) : (evaluatorHere).Frame :=
  (walkRedirect).frame (walkOrdinaryLift (guestLift f))

local notation "hostWaiting" => walkTallyHostWaiting e ec F base rowContext hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
  hplace hplaceBound scope unitScore
local notation "hostFrame" => walkTallyHostFrame e ec F base rowContext hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
  hplace hplaceBound scope unitScore

/-- An ordinary host request starts with the translated request and an empty local state. -/
theorem walkTallyHostFrame_fresh (q : ScoreStack.StackRequest e K) :
    hostFrame (.inl q, none) = (.inl (.inl (.inr q)), none) := by
  rfl

/-- A waiting tally, probe or reader request projects to the same host history. -/
theorem walkTallyHostWaiting_cons_guest (q : WalkTallyCall K)
    (saved : Option (Σ k, ((evaluatorHere).proc k).Z)) (waiting : List (evaluatorHere).Frame) :
    hostWaiting ((.inl (.inl (.inl q)), saved) :: waiting) = hostWaiting waiting := by
  rfl

/-- A host's ordinary request extends the replayed host history by one caller. -/
theorem walkTallyHostWaiting_cons (q : ScoreStack.StackRequest e K)
    (saved : Option (Σ k, ((scoreOrdinary).proc k).Z)) (waiting : List (evaluatorHere).Frame) :
    hostWaiting (hostFrame (.inl q, saved) :: waiting) = (.inl q, none) :: hostWaiting waiting :=
  by unfold walkTallyHostWaiting walkTallyHostFrame walkOrdinaryFrame; rfl

/-- The appended rank precision is seen by the tally and absent from the host replay. -/
theorem walkTallyHostWaiting_append_marker (waiting : List (evaluatorHere).Frame) (t : ℕ) :
    hostWaiting (waiting ++ [(walkPassMarker e K t, none)]) = hostWaiting waiting := by
  let marker : WalkTallyRequest e K := .inl (.inl (some t))
  let before := (walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
    (walkTallyEntry e) (waiting.map Prod.fst)).2
  have projected : (walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
      (walkTallyEntry e) ((waiting ++ [(walkPassMarker e K t, none)]).map Prod.fst)).2 =
      before ++ [(.inl marker, none)] := by
    rw [List.map_append]
    exact congrArg Prod.snd
      (walkProjection_append_ordinary ordinaryHere (walkTallyOrdinalCall e)
        (walkTallyEntry e) (waiting.map Prod.fst) marker)
  unfold walkTallyHostWaiting
  rw [projected]
  simp only [guestHostTrace, List.filterMap_append, List.filterMap_cons, guestHostPart,
    Option.map_none, List.filterMap_nil, List.append_nil, marker, before]

/-- The extra dispatch tags scale the host frame charge by a uniform factor. -/
theorem walkTallyHostFrame_charge :
    ∃ B, 0 < B ∧ ∀ f, ((evaluatorHere).encFrame (hostFrame f)).length + 1 ≤
      B * (((scoreOrdinary).encFrame f).length + 1) := by
  let T := walkBase
  let G := ordinaryHere
  let D := walkRedirect
  let _ := T.finite
  let _ := G.finite
  let A := 2 * Nat.card T.κ + 3
  let B := 2 * Nat.card G.κ + 3
  refine ⟨(D.factor + 1) * (A * B), by positivity, ?_⟩
  intro f
  have guestCharge : (G.encFrame (guestLift f)).length + 1 ≤
      B * (((scoreOrdinary).encFrame f).length + 1) :=
    guestHostFrame_charge scoreOrdinary
    (walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound)
    (walkDigitProc e K (NormalizedMoments.compatibleCapacity capacity 1 0))
    isWalkDigitCall isWalkDigitCall_space (walkTallyCouple rowContext scope)
    (walkTallyCouple_space rowContext hcontext scope) (walkDigitInput e rowContext place unitScore)
    (walkDigitInput_space e rowContext hcontext place hplace unitScore)
    (.inr (.inl .nop)) (.inl none) f
  have walkCharge : (T.encFrame (walkOrdinaryLift (guestLift f))).length + 1 ≤
      A * ((G.encFrame (guestLift f)).length + 1) :=
    walkOrdinaryFrame_charge G (fun x => rowContext x.1.1)
    (walkTallyReplayContext_space e rowContext hcontext) (fun x => x.1.2.2)
    (walkTallyMotionSite_space e) (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure p rounds capacity N depth
    F hN hdepth (guestLift f)
  have pay : ((evaluatorHere).encFrame (hostFrame f)).length + 1 ≤
      D.factor * ((T.encFrame (walkOrdinaryLift (guestLift f))).length + 1) :=
    D.charge (walkOrdinaryLift (guestLift f))
  calc
    _ ≤ D.factor * (A * (B * (((scoreOrdinary).encFrame f).length + 1))) :=
      pay.trans (Nat.mul_le_mul_left _ (walkCharge.trans (Nat.mul_le_mul_left _ guestCharge)))
    _ ≤ _ := by
      simp only [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_succ D.factor)

/-- An ordinary host step passes through the guest, walk and scored-motion dispatchers.
The step uses the host's projected waiting requests. -/
theorem walkTallyEvaluator_host_body (q : ScoreStack.StackRequest e K)
    (saved : Option (Σ k, ((scoreOrdinary).proc k).Z))
    (answer : Option (StackReply (ScoreStack.BucketRank.ScoredReply K) K))
    (waiting : List (evaluatorHere).Frame) (a : α) (live : ℕ × ℕ × C) :
    let lift := hostFrame
    let wrap : StackReply (ScoreStack.BucketRank.ScoredReply K) K → _ :=
      Sum.inl ∘ Sum.map Sum.inr id
    (evaluatorHere).body ((((lift (.inl q, saved), answer.map wrap), waiting), live), a) =
      ((scoreOrdinary).body (((((.inl q, saved), answer), hostWaiting waiting), live), a)).map
        (Sum.map (Prod.map lift lift) wrap) id := by
  intro lift wrap
  let D := walkRedirect
  let f := guestLift (.inl q, saved)
  let encoded : Option (StackReply (WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K) K) :=
    answer.map (Sum.map Sum.inr id)
  have replyEq : encoded.map Sum.inl = answer.map wrap := by cases answer <;> rfl
  have pass : D.admits (walkOrdinaryLift f).1 := rfl
  rw [← replyEq]
  change (evaluatorHere).body ((((D.frame (walkOrdinaryLift f), encoded.map Sum.inl),
    waiting), live), a) = _
  erw [D.step a waiting (walkOrdinaryLift f, encoded.map Sum.inl) live pass]
  let frames := (walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
    (walkTallyEntry e) (waiting.map Prod.fst)).2
  have project : walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
      (.inl f.1) ((D.waiting waiting).map Prod.fst) = (f.1, frames) := by
    change walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
      (.inl f.1) ((waiting.map fun z => ((z.1, none) : (walkBase).Frame)).map Prod.fst) = _
    rw [List.map_map]
    rfl
  have walkStep := walkEvaluator_ordinary_body ordinaryHere (fun x => rowContext x.1.1)
    (walkTallyReplayContext_space e rowContext hcontext) (fun x => x.1.2.2)
    (walkTallyMotionSite_space e) (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure p rounds capacity N depth
    F hN hdepth a f.1 rfl (D.waiting waiting) frames project f.2 encoded live
  have guestStep := withGuest_host_body scoreOrdinary
    (walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound)
    (walkDigitProc e K (NormalizedMoments.compatibleCapacity capacity 1 0))
    isWalkDigitCall isWalkDigitCall_space (walkTallyCouple rowContext scope)
    (walkTallyCouple_space rowContext hcontext scope) (walkDigitInput e rowContext place unitScore)
    (walkDigitInput_space e rowContext hcontext place hplace unitScore)
    (.inr (.inl .nop)) (.inl none) a frames ((.inl q, saved), answer) live
  erw [walkStep, guestStep]
  have replay : (guestHostTrace scoreOrdinary (.inr (.inl .nop))
      (.inl (.inl (.inl none)), frames)).2 = hostWaiting waiting := rfl
  rw [replay]
  rcases (scoreOrdinary).body (((((.inl q, saved), answer), hostWaiting waiting), live), a) with
    ⟨(_ | _), _⟩ <;> rfl

/-- An ordinary reply of the walk tally on the walk evaluator. -/
abbrev WalkTallyTopReply (K : ℕ) :=
  StackReply (WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K) K ⊕
    Option (ℕ ⊕ WalkState K)

/-- A scored walk answer of the walk tally, as a reply on the walk evaluator. -/
@[expose] def walkTallyLift (answer : ScoreTerminalTour.Answer (WalkState K)) :
    WalkTallyTopReply K :=
  .inl (.inl (.inl (.inl answer)))

/-- The walk tally's routed requests answered by `reply` at its score requests. -/
@[expose] def walkTallyGuestOracle {σ : Type}
    (reply : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → σ →
      ScoreTerminalTour.Answer (WalkState K) × σ) :
    WalkTallyCall K → σ → WalkTallyReply K × σ
  | .inr (.inl q), s => (.inl (reply q s).1, (reply q s).2)
  | _, s => (.inl none, s)

/-- The ordinary requests answered by `reply` at the walk tally's score requests. -/
@[expose] def walkTallyOrdinaryOracle {σ : Type}
    (reply : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → σ →
      ScoreTerminalTour.Answer (WalkState K) × σ) :
    Call (WalkTallyRequest e K) K → σ →
      StackReply (WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K) K × σ
  | .inl (.inl w), s => (walkTallyGuestOracle reply w s).map (Sum.inl ∘ Sum.inl) id
  | _, s => (.inr (.inl false), s)

/-- The walk evaluator's requests answered by `reply` at the walk tally's score requests. -/
@[expose] def walkTallyOracle {σ : Type}
    (reply : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → σ →
      ScoreTerminalTour.Answer (WalkState K) × σ) :
    WalkCall (WalkTallyRequest e K) K → σ → WalkTallyTopReply K × σ
  | .inl c, s => (walkTallyOrdinaryOracle (e := e) reply c s).map Sum.inl id
  | .inr _, s => (.inr none, s)

/-- The walk protocol decodes the native tally's saturated count reply. -/
theorem walkTallyRankProtocol_count (n : ℕ) :
    (walkTallyRankProtocol e K).count (walkTallyLift (some (.inl n))) = some n := by
  rfl

/-- The kinds of the walk tally and score probe on the walk evaluator. -/
def walkTallyKind (probe : Bool := false) : (evaluatorHere).κ :=
  .inl (walkLiftedKind ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
      (walkTallyOrdinalCall e)
    (walkTallyOrdinalCall_space e) walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth (by exact .inr (.inl probe)))

/-- **The walk tally entry runs the walk tally controller** of the walk evaluator. -/
theorem walkTallyEvaluator_entry_kind :
    (evaluatorHere).kind (walkTallyEntry e) = some (walkTallyKind e ec F base rowContext
      hcontext forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit
      select hselect place hplace hplaceBound scope unitScore) := by
  rfl

/-- The tally parameters of the walk tally entry above `waiting`: the guest parameters of its
routed history, with the owner rebuilt from the host's replayed row. -/
def walkTallyParams (waiting : List (evaluatorHere).Frame) (a : α) : TPar :=
  ((((evaluatorHere).par ((walkTallyEntry e, waiting), a)).2.ordinary).2.1).1

/-- The tally's owner is the host's idle row on the projected waiting requests. -/
theorem walkTallyParams_owner (waiting : List (evaluatorHere).Frame) (a : α)
    (owner : TPar → Context m)
    (scopeOwner : ∀ params root, owner (scope.update (params, root)) = root) :
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    owner params = rowContext (((scoreOrdinary).par
      ((.inr (.inl .nop), hostWaiting waiting), a)).1) := by
  intro params
  change owner (scope.update (_, _)) = _
  rw [scopeOwner]
  unfold walkTallyHostWaiting
  have erased : ((walkBase).eraseFrames waiting).map Prod.fst = waiting.map Prod.fst :=
    List.map_map
  let projected := walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
    (walkTallyEntry e)
  change rowContext (((scoreOrdinary).par (guestHostTrace scoreOrdinary (.inr (.inl .nop))
    (projected (((walkBase).eraseFrames waiting).map Prod.fst)), a)).1) = _
  rw [erased]
  rfl

/-- The walk contour and the tally read the same raw row at the tally entry. -/
theorem walkTallyParams_contour (waiting : List (evaluatorHere).Frame) (a : α)
    (owner : TPar → Context m)
    (scopeOwner : ∀ params root, owner (scope.update (params, root)) = root) :
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    owner params = ((evaluatorHere).par ((walkTallyEntry e, waiting), a)).2.contour.1 := by
  intro params
  change owner (scope.update (_, _)) = _
  rw [scopeOwner]
  rfl

/-- The immediate tally marker supplies the requested precision before the owner update. -/
theorem walkTallyParams_place_of_marker (waiting : List (evaluatorHere).Frame) (a : α) (t : ℕ)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params) :
    let marker : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inl (some t))))
    place (walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore ((marker, none) :: waiting) a) =
      place (select (init a, some t)) := by
  intro marker
  change place (scope.update (select (init a, some t), _)) = _
  exact scopePlace _ _

/-- An appended precision marker determines the tally place once the callers have
been filtered by the rank protocol. Selector replay inserts host requests only. -/
theorem walkTallyParams_place_of_appended_marker (waiting : List (evaluatorHere).Frame)
    (a : α) (t : ℕ)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params)
    (clean : ∀ f ∈ waiting, ∀ u, f.1 ≠ walkPassMarker e K u) :
    place (walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore (waiting ++ [(walkPassMarker e K t, none)]) a) =
        place (select (init a, some t)) := by
  let guest := walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound
  let ward := waiting.map Prod.fst
  let project := walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e) (walkTallyEntry e)
  let history := (guestTrace guest (.inl none) (project ward)).2
  let T := withWalkEvaluator ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth
  change place (scope.update (select (init a, ScoreTerminalTour.RoutedTally.replayPrecision
    (guestTrace guest (.inl none) (project ((T.eraseFrames
      (waiting ++ [(walkPassMarker e K t, none)])).map Prod.fst))).2), _)) = _
  rw [scopePlace]
  simp only [ProcSystem.eraseFrames, List.map_map]
  change place (select (init a, ScoreTerminalTour.RoutedTally.replayPrecision
    (guestTrace guest (.inl none) (project ((waiting ++ [(walkPassMarker e K t, none)]).map
      Prod.fst))).2)) = _
  rw [List.map_append]
  change place (select (init a, ScoreTerminalTour.RoutedTally.replayPrecision
    (guestTrace guest (.inl none) (project (ward ++ [walkPassMarker e K t]))).2)) = _
  have split := walkProjection_append_ordinary (m := m) ordinaryHere (walkTallyOrdinalCall e)
    (walkTallyEntry e) ward (.inl (.inl (some t)))
  change project (ward ++ [walkPassMarker e K t]) =
    (project ward).map id (· ++ [(.inl (.inl (.inl (some t))), none)]) at split
  rw [split]
  let marker : (ordinaryHere).Frame := (.inl (.inl (.inl (some t))), none)
  change place (select (init a, ScoreTerminalTour.RoutedTally.replayPrecision
    (((project ward).2 ++ [marker]).filterMap
      (fun f => (guestPart f.1).map (fun q => (q, (none : Option (Σ k, (guest.proc k).Z)))))))) = _
  rw [List.filterMap_append]
  change place (select (init a, ScoreTerminalTour.RoutedTally.replayPrecision
    (history ++ [(.inl (some t), none)]))) = _
  rw [ScoreTerminalTour.RoutedTally.replayPrecision_append_of_no_marker]
  · rfl
  · intro f member u hf
    obtain ⟨parent, hp, chosen⟩ := List.mem_filterMap.mp member
    have blocked := walkProjection_avoids (m := m) ordinaryHere (walkTallyOrdinalCall e)
      (.inl (.inl (some u))) (by intro r; exact Sum.inr_ne_inl) (walkTallyEntry e) ward
      (by
        intro req hr
        obtain ⟨parent, hp, rfl⟩ := List.mem_map.mp hr
        exact clean parent hp u)
    apply blocked parent hp
    have wanted := congrArg (Option.map Prod.fst) chosen
    simp only [Option.map_map, Option.map_some, hf] at wanted
    rcases parent with ⟨(g | r) | request, saved⟩
    · exact congrArg (Sum.inl ∘ Sum.inl) (Option.some.inj wanted)
    · cases wanted
    · cases wanted

/-- The suspended walk tally entry. -/
def walkTallyFrame (z : raw.Z) : (evaluatorHere).Frame :=
  (walkTallyEntry e, some ⟨walkTallyKind e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore, by exact z⟩)

/-- The installed tally adds only the fixed entry and controller tags to its raw local state.
The bound includes the delimiter of the suspended frame. -/
theorem walkTallyFrame_charge (z : raw.Z) :
    let P := evaluatorHere
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    (P.encFrame frame).length + 1 ≤ (raw.enc z).length + 2 * Nat.card P.κ + 12 := by
  intro P frame
  let _ := P.finite
  let kind := walkTallyKind e ec F base rowContext hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore
  have mark := (length_encFinite_lt (α := P.κ) kind).le
  have length := P.length_encFrame_some (walkTallyEntry e) kind
    (show (P.proc kind).Z from z)
  change (P.encFrame frame).length =
    2 * 4 + 2 * (encFinite P.κ kind).length + (raw.enc z).length + 3 at length
  omega

/-- The scored motion adds the tally frame and adapter frame before entering the walk
selector. Their combined charge, including the selector request, is linear in the
saved raw tally frame and score request. -/
theorem walkTallyEvaluator_motion_charge :
    let P := evaluatorHere
    ∃ C : ℕ, ∀ {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K}
      (z : raw.Z) (budget : ℕ), scoredWalkQuery q = some r →
      (raw.enc z).length + (encScoredWalkQuery K q).length + 1 ≤ budget →
      let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore z
      let adapter := walkAdapter (walkTallyRequest e q)
      (P.encFrame frame).length + 1 + ((P.encFrame adapter).length + 1) +
        2 * (encWalkTallyTopCall e K (.inr (.inl r))).length ≤
        C * (budget + 1) := by
  intro P
  obtain ⟨D, adapterCost⟩ := scoredWalkEvaluator_frame_charge ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth walkTallyScored walkTallyScored_space
    walkTallyEmbed walkTallyEmbed_space
  refine ⟨2 * Nat.card P.κ + 13 + 6 * D, ?_⟩
  intro q r z budget decoded fits frame adapter
  have move := adapterCost (q := walkTallyRequest e q) (by exact decoded)
  change (P.encFrame adapter).length + 1 +
    2 * (encWalkTallyTopCall e K (.inr (.inl r))).length ≤
      D * ((encScoredWalkQuery K q).length + 5 + 1) at move
  have size := walkTallyFrame_charge e ec F base rowContext hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore z
  change (P.encFrame frame).length + 1 ≤ (raw.enc z).length + 2 * Nat.card P.κ + 12 at size
  have hmove : D * ((encScoredWalkQuery K q).length + 5 + 1) ≤ 6 * D * (budget + 1) := by
    rw [Nat.mul_comm 6 D, Nat.mul_assoc]
    exact Nat.mul_le_mul_left D (by omega)
  have htally : (raw.enc z).length + 2 * Nat.card P.κ + 12 ≤
      (2 * Nat.card P.κ + 13) * (budget + 1) := by
    rw [show 2 * Nat.card P.κ + 13 = (2 * Nat.card P.κ + 12) + 1 by omega, Nat.add_mul,
      Nat.one_mul]
    have fixed : 2 * Nat.card P.κ + 12 ≤ (2 * Nat.card P.κ + 12) * (budget + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos budget)
    omega
  rw [Nat.add_mul]
  omega

/-- The tally's replayed owner determines the walk root above the entry and above
the motion adapter. Both replays include the selector scope pending at tally entry. -/
theorem walkTallyEvaluator_root (waiting : List (evaluatorHere).Frame) (z : raw.Z) (a : α)
    (owner : TPar → Context m)
    (scopeOwner : ∀ params root, owner (scope.update (params, root)) = root) :
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    replayRoot rounds depth (owner params) =
      walkRoot ((walkRedirect).waiting (frame :: waiting)) a ∧
    ∀ q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K),
      replayRoot rounds depth (owner params) =
        walkRoot ((walkRedirect).waiting (walkAdapter (walkTallyRequest e q) :: frame :: waiting))
          a := by
  intro frame params
  have root : replayRoot rounds depth (owner params) =
      walkRoot ((walkRedirect).waiting (frame :: waiting)) a := by
    change replayRoot rounds depth (owner (scope.update (_, _))) = _
    rw [scopeOwner]
    rfl
  refine ⟨root, fun q => root.trans ?_⟩
  symm
  exact scoredWalkEvaluator_root_neutral ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure
    p rounds capacity N depth F hN hdepth walkTallyScored walkTallyScored_space
    walkTallyEmbed walkTallyEmbed_space (.inl (.inr (.inl q))) (.inl (.inl none))
    (walkAdapter (walkTallyRequest e q)).2 frame.2 waiting a (fun _ => rfl)

/-- The selected product's clock drop pays for the tally, adapter and selector
frames on the target stack. The raw tally charge needs only an affine bound in the
encoded walk request. Both saved controllers use the same replayed root. -/
theorem walkTallyEvaluator_selected_motion_charge {RPar RReq : Type} {erp : RPar ↪ List Bool}
    {erq : RReq ↪ List Bool}
    {U : ProcSystem ea erp erq (encWalkTallyTopReply K) (encMotionState ec)}
    (lift : (evaluatorHere).Forwarding U) (cap fixed scale : ℕ)
    (owner : TPar → Context m)
    (scopeOwner : ∀ params root, owner (scope.update (params, root)) = root) :
    let T := walkBase
    let redirect := walkRedirect
    ∃ B : ℕ, ∀ {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)}
      {r : WalkRequest K} {forwardRoute : Bool} (waiting : List U.Frame)
      (z : raw.Z) (a : α) {f : Tour.Frame (WalkState K) (WalkIndex K)}
      {source : Query K} {tag : ProductVisit.Request K} {child : PairedChild m K},
      let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore z
      let adapter := walkAdapter (walkTallyRequest e q)
      let projected := (lift.comp redirect).waiting
        (lift.frame adapter :: lift.frame frame :: waiting)
      let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore (lift.waiting waiting) a
      let root := replayRoot rounds depth (owner params)
      let kind := walkSelectorKind ordinaryHere
        (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
        (fun x => x.1.2.2) (walkTallyMotionSite_space e)
        (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
        walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure
        p rounds capacity N depth F hN hdepth forwardRoute
      let entry : WalkCall (WalkTallyRequest e K) K := .inr (.inl r)
      let motion : WalkCall (WalkTallyRequest e K) K := .inl (.inr (.inl source))
      ∀ (u : (T.proc kind).Z),
      let selector : T.Frame := (entry, some ⟨kind, u⟩)
      scoredWalkQuery q = some r →
      (raw.enc z).length + (encScoredWalkQuery K q).length + 1 ≤
        fixed + scale * (encWalkRequest K r).length →
      ((forwardRoute = true ∧ ∃ k lag o, r = .step (.walk k lag o)) ∨
        (forwardRoute = false ∧ ∃ record older token o,
          r = .back (.node (.select (.entered record older))) (.walk token o))) →
      (walkControl p rounds N root capacity F.dIn).Saves
        (WalkLegal p rounds N root capacity F.dIn) cap f r →
      (T.proc kind).Saves (T.par ((entry, projected), a)) u motion →
      productRowInput p rounds N depth tag (some (root, source)) = some child →
      (U.encFrame (lift.frame frame)).length + 1 + ((U.encFrame (lift.frame adapter)).length + 1) +
        ((U.encFrame ((lift.comp redirect).frame selector)).length + 1 +
          (U.encFrame (lift.frame (motion, none))).length) +
        B * child.row.clock ≤ B * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro T redirect
  let P := evaluatorHere
  obtain ⟨A, D, selected⟩ := scoredWalkEvaluator_selector_motion_charge ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure
    p rounds capacity N depth F hN hdepth walkTallyScored walkTallyScored_space
    walkTallyEmbed walkTallyEmbed_space cap
  obtain ⟨C, outer⟩ := walkTallyEvaluator_motion_charge e ec F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect
    place hplace hplaceBound scope unitScore
  let factor := C * (fixed + 1 + scale * A) + A
  let multiplier := lift.factor * (factor + 1)
  refine ⟨multiplier * D, ?_⟩
  intro q r forwardRoute waiting z a f source tag child frame adapter projected params
    root kind entry motion u selector decoded rawCost route saved step lower
  have project : projected = redirect.waiting (adapter :: frame :: lift.waiting waiting) := by
    change T.eraseFrames (lift.waiting (lift.frame adapter :: lift.frame frame :: waiting)) = _
    rw [lift.push, lift.push]
    rfl
  have sourceRoot : root = walkRoot (redirect.waiting (adapter :: frame :: lift.waiting waiting))
      a := (walkTallyEvaluator_root e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore (lift.waiting waiting) z a owner scopeOwner).2 q
  obtain ⟨released, positive, selectedCost, drop⟩ :=
    selected (q := walkTallyRequest e q) (waiting := frame :: lift.waiting waiting) route
      (sourceRoot ▸ saved) (project ▸ step) (sourceRoot ▸ lower)
  change released + D * child.row.clock ≤
    D * ((walkRoot (redirect.waiting (adapter :: frame :: lift.waiting waiting)) a).query.getD
      ⟨0, 0, 0⟩).budget at drop
  rw [← sourceRoot] at drop
  change (P.encFrame (redirect.frame selector)).length + 1 + (P.encFrame (motion, none)).length +
    2 * (encWalkRequest K r).length ≤ A * released at selectedCost
  change released + D * child.row.clock ≤ D * (root.query.getD ⟨0, 0, 0⟩).budget at drop
  let bits := (encWalkRequest K r).length
  have outerCost := outer z (fixed + scale * bits) decoded rawCost
  change (P.encFrame frame).length + 1 + ((P.encFrame adapter).length + 1) +
    2 * (encWalkTallyTopCall e K entry).length ≤
      C * (fixed + scale * bits + 1) at outerCost
  have bitsFit : bits ≤ A * released := by
    change _ + 2 * bits ≤ _ at selectedCost
    omega
  have linear : fixed + scale * bits + 1 ≤ (fixed + 1 + scale * A) * released := by
    have overhead := Nat.le_mul_of_pos_right (fixed + 1) positive
    have scaled := Nat.mul_le_mul_left scale bitsFit
    rw [← Nat.mul_assoc] at scaled
    rw [Nat.add_mul]
    omega
  have tallyPaid := outerCost.trans (Nat.mul_le_mul_left C linear)
  rw [← Nat.mul_assoc] at tallyPaid
  have head : (P.encFrame frame).length + 1 + ((P.encFrame adapter).length + 1) +
        ((P.encFrame (redirect.frame selector)).length + 1 + (P.encFrame (motion, none)).length) ≤
      factor * released := by
    dsimp only [factor]
    rw [Nat.add_mul]
    omega
  have frames := Nat.add_le_add (Nat.add_le_add (lift.charge frame) (lift.charge adapter))
    (Nat.add_le_add (lift.charge (redirect.frame selector)) (lift.charge (motion, none)))
  simp only [← Nat.mul_add] at frames
  have total : (U.encFrame (lift.frame frame)).length + 1 +
      ((U.encFrame (lift.frame adapter)).length + 1) +
      ((U.encFrame ((lift.comp redirect).frame selector)).length + 1 +
        (U.encFrame (lift.frame (motion, none))).length) ≤ multiplier * released := by
    have budget : (P.encFrame frame).length + 1 + ((P.encFrame adapter).length + 1) +
        ((P.encFrame (redirect.frame selector)).length + 1 +
          ((P.encFrame (motion, none)).length + 1)) ≤ (factor + 1) * released := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have billed : (U.encFrame (lift.frame frame)).length + 1 +
        ((U.encFrame (lift.frame adapter)).length + 1) +
        ((U.encFrame ((lift.comp redirect).frame selector)).length + 1 +
          ((U.encFrame (lift.frame (motion, none))).length + 1)) ≤ multiplier * released :=
      frames.trans ((Nat.mul_le_mul_left _ budget).trans_eq (Nat.mul_assoc ..).symm)
    omega
  have paid := Nat.mul_le_mul_left multiplier drop
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at paid
  omega

/-- A selector's ordinary child sees the replayed owner of its ready state's trail.
The saved selector is on the target stack above the adapter and tally. -/
theorem walkTallyEvaluator_selector_host_owner {RPar RReq : Type} {erp : RPar ↪ List Bool}
    {erq : RReq ↪ List Bool}
    {U : ProcSystem ea erp erq (encWalkTallyTopReply K) (encMotionState ec)}
    (lift : (evaluatorHere).Forwarding U) (waiting : List U.Frame) (a : α)
    (z : raw.Z) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (adapter selector : (evaluatorHere).Frame) {r : WalkRequest K} {ready : State K}
    (adapted : adapter.1 = walkTallyRequest e q)
    (requested : selector.1 = .inr (.inl r)) (selected : walkSelectionState r = some ready) :
    let P := scoreOrdinary
    let hostRow (frames : List P.Frame) (a : α) :=
      rowContext (P.par ((.inr (.inl .nop), frames), a)).1
    let inject (request : ForwardTerminal.Request K) : P.Frame :=
      (.inl (scoredOrdinalCall (.inr (.inr (.inl (.inl request))))), none)
    let tally := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let root := hostRow (hostWaiting (lift.waiting waiting)) a
    let seen := hostWaiting (lift.waiting
      (lift.frame selector :: lift.frame adapter :: lift.frame tally :: waiting))
    ∀ {owner}, Context.ScopeReplay p rounds N hostRow inject →
      TerminalFrame.replay p rounds N root (ready.records.map SourceRecord.terminal) = some owner →
      hostRow seen a = owner := by
  intro P hostRow inject tally root seen owner replay admitted
  let rest := ((walkTallyRequest e q, none) : (evaluatorHere).Frame) ::
    (walkTallyEntry e, none) :: lift.waiting waiting
  let scope := TerminalFrame.scopeRequests K m (ready.records.map SourceRecord.terminal)
  have trail : lift.waiting
      (lift.frame selector :: lift.frame adapter :: lift.frame tally :: waiting) =
      (.inr (.inl r), none) :: rest := by
    rw [lift.push, lift.push, lift.push, requested, adapted]
    rfl
  have scopeTrace : (walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
      (walkTallyEntry e) ((.inr (.inl r)) :: rest.map Prod.fst)).2 =
      scope.map (fun req => ((.inl (walkTallyOrdinalCall e (.inr (.inr (.inl (.inl req))))),
        none) : (ordinaryHere).Frame)) ++
        (walkProjection (m := m) ordinaryHere (walkTallyOrdinalCall e)
          (walkTallyEntry e) (rest.map Prod.fst)).2 := by
    have project := congrArg Prod.snd
      (walkProjection_selection (m := m) ordinaryHere (walkTallyOrdinalCall e) r ready
        (.inl (.inl none)) (rest.map Prod.fst) selected)
    exact project
  have frames : seen = scope.map inject ++ hostWaiting (lift.waiting waiting) := by
    change hostWaiting (lift.waiting _) = _
    rw [trail]
    have expanded : hostWaiting ((.inr (.inl r), none) :: rest) =
        scope.map inject ++ hostWaiting rest := by
      unfold walkTallyHostWaiting
      simp only [List.map_cons, scopeTrace, guestHostTrace, List.filterMap_append,
        List.filterMap_map]
      change List.filterMap (some ∘ inject) scope ++ _ = _
      rw [List.filterMap_eq_map]
    rw [expanded]
    change scope.map inject ++ hostWaiting ((.inl (.inl (.inl (.inr (.inl q)))), none) ::
      ((.inl (.inl (.inl (.inl none))), none) :: lift.waiting waiting)) = _
    rfl
  rw [frames, replay.prepend a scope]
  exact TerminalFrame.scopeRequests_replay K p rounds N root admitted

/-- Space and reply certificates for the immediate children of an installed walk tally. -/
structure WalkTallyChildCalls {PPar PReq B : Type} {epp : PPar ↪ List Bool}
    {epr : PReq ↪ List Bool} {epb : B ↪ List Bool}
    (P : ProcSystem ea epp epr epb (encMotionState ec))
    (entry : P.Frame)
    (request : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → P.Frame)
    (params : TPar) (frame : raw.Z → P.Frame)
    (reply : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → ℕ × ℕ × C →
      ScoreTerminalTour.Answer (WalkState K) × (ℕ × ℕ × C))
    (waiting : List P.Frame) (a : α) (W fuel : ℕ)
    (Inv : ℕ × ℕ × C → Prop) (embed : WalkTallyTopReply K → B) (AnswerOk : B → Prop) : Prop where
  /-- The tally's entry request fits. -/
  entryRoom : (P.encFrame entry).length ≤ W
  /-- Every suspended tally frame fits. -/
  frameRoom : ∀ z q, raw.Saves params z q → (P.encFrame (frame z)).length ≤ W
  /-- The live registers fit throughout the tally. -/
  stateRoom : ∀ live, Inv live → (encMotionState ec live).length ≤ W
  /-- Each saved query restores the live invariant and has a certified child call. -/
  calls : ∀ z q live, raw.Saves params z q → Inv live → Inv (reply q live).2 ∧
    ∃ remaining, (P.encFrame (frame z)).length + 1 + remaining ≤ fuel ∧
      Calls P.body P.encFrame (encMotionState ec) a W (frame z :: waiting)
        ((request q, none), live) remaining
        (embed (walkTallyLift (reply q live).1), (reply q live).2) AnswerOk

/-- The installed tally's controller runs the raw tally at the replayed parameters. -/
theorem walkTallyEvaluator_entry_runsTo (waiting : List (evaluatorHere).Frame) (a : α)
    (reply : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → ℕ × ℕ × C →
      ScoreTerminalTour.Answer (WalkState K) × (ℕ × ℕ × C))
    (s : ℕ × ℕ × C) (out : ScoreTerminalTour.Answer (WalkState K) × (ℕ × ℕ × C)) :
    let P := evaluatorHere
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    let full := P.par ((walkTallyEntry e, waiting), a)
    let proc := P.proc (walkTallyKind e ec F base rowContext hcontext forward p rounds capacity
      N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore)
    raw.RunsTo params reply (raw.start params, none) s out →
    proc.RunsTo full (walkTallyOracle (e := e) reply) (proc.start full, none) s
      (walkTallyLift out.1, out.2) := by
  intro P params full proc run
  let ordinaryParams := full.2.ordinary
  have guestRun : ((walkTallyGuest ec raw init hinit select hselect place hplace
      hplaceBound).proc false).RunsTo ordinaryParams.2.1 (walkTallyGuestOracle reply)
      (((walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound).proc
        false).start ordinaryParams.2.1, none) s (.inl out.1, out.2) :=
    RawProc.RunsTo.mapAsk (budget_sumInr (budget_sumInl (snd _ _)))
      (RawProc.RunsTo.mapAnswers (run.comap (fst _ _)) fun _ _ => ⟨rfl, rfl⟩)
  have ordinaryRun := withGuest_guest_runsTo
    (withScoredEvaluator ec e F base rowContext hcontext forward p rounds capacity N depth hN
      hdepth)
    (walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound)
    (walkDigitProc e K (NormalizedMoments.compatibleCapacity capacity 1 0))
    isWalkDigitCall isWalkDigitCall_space
    (walkTallyCouple rowContext scope) (walkTallyCouple_space rowContext hcontext scope)
    (walkDigitInput e rowContext place unitScore)
    (walkDigitInput_space e rowContext hcontext place hplace unitScore)
    (.inr (.inl .nop)) (.inl none) false ordinaryParams (walkTallyGuestOracle reply)
    (walkTallyOrdinaryOracle (e := e) reply) s (.inl out.1, out.2) guestRun
    (fun _ _ => rfl)
  have walkRun := walkEvaluator_lifted_runsTo
    ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
      (walkTallyOrdinalCall e)
    (walkTallyOrdinalCall_space e) walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth _ full.2 (walkTallyOrdinaryOracle (e := e) reply)
    (walkTallyOracle (e := e) reply) s _ ordinaryRun (fun _ _ => rfl)
  exact RawProc.RunsTo.comap (snd _ _) walkRun

/-- A suspended installed tally retains the raw state and issues its tagged score request. -/
theorem walkTallyEvaluator_entry_saved (waiting : List (evaluatorHere).Frame) (a : α) :
    let P := evaluatorHere
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    let full := P.par ((walkTallyEntry e, waiting), a)
    let kind := walkTallyKind e ec F base rowContext hcontext forward p rounds capacity N depth hN
      hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
      scope unitScore
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
      scope unitScore
    ∀ {z : (P.proc kind).Z} {request}, (P.proc kind).Saves full z request →
      ∃ localState : raw.Z, ∃ q, raw.Saves params localState q ∧ request = walkTallyRequest e q ∧
        ((walkTallyEntry e, some ⟨kind, z⟩) : P.Frame) = frame localState := by
  intro P params full kind frame z request saved
  obtain ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := saved
  exact ⟨z, q, hq, rfl, rfl⟩

/-- Run the walk tally through an ordinary forwarding layer, with its score
children certified on the target stack. This lets a layer handle a digit
probe while retaining the tally's controller and replay. -/
theorem walkTallyEvaluator_forwarded_entry_calls {TargetPar TargetReq : Type}
    {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr
      (encWalkTallyTopReply K) (encMotionState ec)}
    (lift : (evaluatorHere).Forwarding target) (waiting : List target.Frame) (a : α)
    (reply : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → ℕ × ℕ × C →
      ScoreTerminalTour.Answer (WalkState K) × (ℕ × ℕ × C))
    (s : ℕ × ℕ × C) (out : ScoreTerminalTour.Answer (WalkState K) × (ℕ × ℕ × C))
    (W n : ℕ) (Inv : ℕ × ℕ × C → Prop) (AnswerOk : WalkTallyTopReply K → Prop) :
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore (lift.waiting waiting) a
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore
    let entry := lift.frame (walkTallyEntry e, none)
    lift.admits (walkTallyEntry e) →
    raw.RunsTo params reply (raw.start params, none) s out →
    WalkTallyChildCalls (ec := ec) (raw := raw) target entry
      (fun q => lift.frame (walkTallyRequest e q, none)) params (lift.frame ∘ frame)
      reply waiting a W n Inv id AnswerOk →
    Inv s → AnswerOk (walkTallyLift out.1) →
    Calls target.body target.encFrame (encMotionState ec) a W waiting
      ((entry, none), s) n (walkTallyLift out.1, out.2) AnswerOk := by
  intro params frame entry admitted run children active accepted
  have topRun := walkTallyEvaluator_entry_runsTo e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore (lift.waiting waiting) a reply s out run
  have kind := walkTallyEvaluator_entry_kind e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore
  refine lift.calls_raw a waiting admitted kind topRun children.entryRoom children.stateRoom
    ?_ active accepted
  intro z q' live saved ready
  obtain ⟨localState, q, hq, rfl, frameEq⟩ := walkTallyEvaluator_entry_saved e ec F base rowContext
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit
    select hselect place hplace hplaceBound scope unitScore (lift.waiting waiting) a saved
  rw [frameEq]
  exact ⟨children.frameRoom localState q hq, children.calls localState q live hq ready⟩

/-- The non-motion score requests that need no probe use the guest's local score leaf
at the tally's replayed place. Pushing the entry frame leaves the precision marker intact. -/
theorem walkTallyEvaluator_local_score_leaf {M R : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (waiting : List (evaluatorHere).Frame)
    (z : raw.Z) (a : α) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (live : ℕ × ℕ × C) (noProbe : ScoreTerminalTour.usesProbe q = false)
    (noMotion : scoredWalkQuery q = none)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params) :
    let P := evaluatorHere
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    let out := ScoreTerminalTour.reply motion (place params) read move q live
    P.kind (walkTallyRequest e q) = none ∧
      P.leaf (((walkTallyRequest e q, frame :: waiting), live), a) =
        (walkTallyLift out.1, out.2) := by
  intro P frame params out
  have leafKind : P.kind (walkTallyRequest e q) = none := by
    change (if (scoredWalkQuery q).isSome then some (Sum.inr () : P.κ) else _) = none
    rw [noMotion]
    change (((if ScoreTerminalTour.usesProbe q then some true else none).map
      (fun k => Sum.inr (Sum.inl k))).map Sum.inl).map Sum.inl = none
    rw [noProbe]
    rfl
  have localEq : walkLocalReply params q live = out := by
    change ScoreTerminalTour.localReply walkMark (place params) zeroDig q live =
      ScoreTerminalTour.reply motion (place params) read move q live
    rw [← marks]
    apply ScoreTerminalTour.localReply_eq
    · rw [marks]
      cases route : ScoreTerminalTour.route walkMark q <;>
        simp_all only [scoredWalkQuery, Option.some_ne_none]
    · intro origin offset found
      rw [ScoreTerminalTour.digitOffset_usesProbe found] at noProbe
      cases noProbe
  have answer : P.leaf (((walkTallyRequest e q, frame :: waiting), live), a) =
      (walkTallyLift out.1, out.2) := by
    rw [← localEq]
    let ordinary := ordinaryHere
    let guest := walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound
    let T := withWalkEvaluator ordinary
      (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
      (fun x => x.1.2.2) (walkTallyMotionSite_space e)
      (walkTallyOrdinalCall e)
      (walkTallyOrdinalCall_space e) walkTallyOrdinalReply walkTallyOrdinalReply_space
      (routedRetainedPortExposureProc capacity K classify θ b precision)
      p rounds capacity N depth F hN hdepth
    let history := (guestTrace guest (.inl none) (walkLiftedProjection (m := m) ordinary
      (walkTallyOrdinalCall e) (walkTallyEntry e, T.eraseFrames waiting))).2
    let extended := (guestTrace guest (.inl none) (walkLiftedProjection (m := m) ordinary
      (walkTallyOrdinalCall e) (walkTallyRequest e q, T.eraseFrames (frame :: waiting)))).2
    let before := ScoreTerminalTour.RoutedTally.replayPrecision history
    let after := ScoreTerminalTour.RoutedTally.replayPrecision extended
    have unchanged : after = before := by
      change ScoreTerminalTour.RoutedTally.replayPrecision ((.inl none, none) :: history) = _
      exact ScoreTerminalTour.RoutedTally.replayPrecision_cons_tally _ _
    have precisionEq : place params = place (select (init a, before)) := by
      change place (scope.update (select (init a, before), _)) = _
      exact scopePlace _ _
    change (walkLocalReply (select (init a, after)) q live).map walkTallyLift id =
      (walkTallyLift (walkLocalReply params q live).1, (walkLocalReply params q live).2)
    rw [unchanged]
    change (ScoreTerminalTour.localReply walkMark (place (select (init a, before))) zeroDig q
      live).map walkTallyLift id = _
    rw [← precisionEq]
    rfl
  exact ⟨leafKind, answer⟩

/-- The guard of a pending score probe uses the same precision as its tally. Forward
clipping can return a score node and change the word. Otherwise the guard restores
the registers and reports whether a digit is due. -/
theorem walkTallyEvaluator_probe_guard_leaf (waiting : List (evaluatorHere).Frame)
    (z : raw.Z) (a : α) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (live : ℕ × ℕ × C)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params) :
    let P := evaluatorHere
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .guard))))
    ∀ saved : Option (Σ k, (P.proc k).Z),
      P.kind guard = none ∧
      P.leaf (((guard, (walkTallyRequest e q, saved) :: frame :: waiting), live), a) =
        (ScoreTerminalTour.RoutedTally.scoreProbeCallback place (fun _ _ _ _ => zeroDig)
          walkLocalReply params q .guard live).map
          (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id := by
  intro P frame params guard saved
  refine ⟨rfl, ?_⟩
  let guest := walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound
  let T := withWalkEvaluator ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth
  let history := (guestTrace guest (.inl none) (walkLiftedProjection (m := m) ordinaryHere
    (walkTallyOrdinalCall e) (walkTallyEntry e, T.eraseFrames waiting))).2
  let p₀ := select (init a, ScoreTerminalTour.RoutedTally.replayPrecision history)
  have hp : place params = place p₀ := scopePlace _ _
  let cb (p : TPar) := ScoreTerminalTour.RoutedTally.scoreProbeCallback place
    (fun _ _ _ _ => zeroDig) walkLocalReply p q .guard live
  change (cb (select (init a, ScoreTerminalTour.RoutedTally.replayPrecision
    ((.inr (.inl q), none) :: (.inl none, none) :: history)))).map
      (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id = _
  rw [ScoreTerminalTour.RoutedTally.replayPrecision_cons_query,
    ScoreTerminalTour.RoutedTally.replayPrecision_cons_tally]
  change (cb p₀).map (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id =
    (cb params).map (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id
  simp only [cb, ScoreTerminalTour.RoutedTally.scoreProbeCallback,
    ScoreTerminalTour.RoutedTally.probeOffset, ScoreTerminalTour.RoutedTally.callback, hp]
  rfl

/-- The guarded score read tests the live word through the host's read-only guard. -/
theorem walkTallyEvaluator_live_guard (waiting : List (evaluatorHere).Frame)
    (a : α) (s : ℕ × ℕ × C)
    (kind : base.kind (.inr (.inl ())) = none)
    (reply : ∀ callers, base.leaf ((((.inr (.inl ()), callers), s), a)) =
      (.inl (.inr (.inl (decide (s.1 = 0)))), s)) :
    let P := evaluatorHere
    let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inr (.inr (.inl ()))))
    P.kind guard = none ∧
      P.leaf (((guard, waiting), s), a) =
        (.inl (.inl (.inr (.inl (.inr (.inl (decide (s.1 = 0))))))), s) := by
  intro P guard
  constructor
  · change ((((base.kind (.inr (.inl ()))).map _).map _).map Sum.inl).map Sum.inl =
        (none : Option P.κ)
    rw [kind]
    rfl
  · change (base.leaf ((((.inr (.inl ()), _), s), a))).map
      (fun r => (.inl (.inl (.inr r)) : WalkTallyTopReply K)) id = _
    rw [reply]
    rfl

/-- The walk probe's digit entry checks the live word and reads one numeric entry when
admitted. The guard uses the host’s live-word leaf and the only recursive certificate
is for the host’s numeric request. The entry and its one-bit waiting frame
fit in a fixed additional budget. -/
theorem walkTallyEvaluator_digit_calls (waiting : List (evaluatorHere).Frame)
    (a : α) (s : ℕ × ℕ × C) (W numericFuel : ℕ) (read : RowOutputStack.NumericEntry e → Dig)
    (AnswerOk : WalkTallyTopReply K → Prop) :
    let P := evaluatorHere
    let ask : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .digit))))
    let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inr (.inr (.inl ()))))
    let tag : P.κ := .inl (walkLiftedKind ordinaryHere
      (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
      (fun x => x.1.2.2) (walkTallyMotionSite_space e)
      (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
      walkTallyOrdinalReply walkTallyOrdinalReply_space
      (routedRetainedPortExposureProc capacity K classify θ b precision)
      p rounds capacity N depth F hN hdepth (by exact .inr (.inr ())))
    let params := P.par ((ask, waiting), a)
    let input := params.2.ordinary.2.2
    let limit := NormalizedMoments.compatibleCapacity capacity 1 0
    let numeric (entry : RowOutputStack.NumericEntry e) : WalkCall (WalkTallyRequest e K) K :=
      .inl (.inl (.inr (.inr (.inr (.inr (.inl entry))))))
    let out := if s.1 = 0 then
      input.elim (.inl false) (fun entry =>
        .inr (if entry.position.ordinal < limit then read entry else zeroDig))
      else .inl false
    let charge := 2 * (encWalkTallyTopCall e K ask).length +
      2 * Nat.card P.κ + 5
    max charge (P.encFrame (guard, none)).length ≤ W →
    base.kind (.inr (.inl ())) = none →
    (∀ callers, base.leaf ((((.inr (.inl ()), callers), s), a)) =
      (.inl (.inr (.inl (decide (s.1 = 0)))), s)) →
    (encMotionState ec s).length ≤ W →
    AnswerOk (.inl (.inl (.inr (.inl (.inr (.inl (decide (s.1 = 0)))))))) →
    AnswerOk (.inl (.inl (.inl (.inr out)))) →
    (∀ z entry, input = some entry → entry.position.ordinal < limit →
      (P.proc tag).Saves params z (numeric entry) →
      Calls P.body P.encFrame (encMotionState ec) a W
        ((ask, some ⟨tag, z⟩) :: waiting) (((numeric entry, none), none), s) numericFuel
        (.inl (.inl (.inr (.inr (.inr (.inr (.inr (read entry))))))), s) AnswerOk) →
    Calls P.body P.encFrame (encMotionState ec) a W waiting (((ask, none), none), s)
      (charge + numericFuel)
      (.inl (.inl (.inl (.inr out))), s) AnswerOk := by
  intro P ask guard tag params input limit numeric out charge room guardKind guardReply
    stateRoom guardOk outOk numericCalls
  let _ := P.finite
  have guardRoom := (Nat.le_max_right ..).trans room
  have chargeRoom := (Nat.le_max_left ..).trans room
  let bits := (encWalkTallyTopCall e K ask).length
  have entryRoom : (P.encFrame (ask, none)).length ≤ W := by
    refine le_trans ?_ chargeRoom
    have length : (P.encFrame (ask, none)).length = 2 * bits + 1 := by
      simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil, Nat.add_zero]
      rfl
    rw [length]
    change 2 * bits + 1 ≤ 2 * bits + 2 * Nat.card P.κ + 5
    omega
  have frameCost (z : (P.proc tag).Z) (h : ((P.proc tag).enc z).length ≤ 1) :
      (P.encFrame (ask, some ⟨tag, z⟩)).length + 1 ≤ charge := by
    have kind := (length_encFinite_lt (α := P.κ) tag).le
    rw [P.length_encFrame_some]
    change 2 * bits + 2 * (encFinite P.κ tag).length + ((P.proc tag).enc z).length + 3 + 1 ≤
      2 * bits + 2 * Nat.card P.κ + 5
    omega
  have savedSize {z : (P.proc tag).Z} {r : WalkCall (WalkTallyRequest e K) K}
      (saved : (P.proc tag).Saves params z r) : ((P.proc tag).enc z).length ≤ 1 := by
    obtain ⟨_, ⟨_, ⟨source, hsource, rfl⟩, rfl⟩, rfl⟩ := saved
    obtain ⟨_, _, _, size⟩ := RowOutputStack.inversePortScoreProc_saves e K limit hsource
    exact size
  have frameRoom (z : (P.proc tag).Z) (r) (saved : (P.proc tag).Saves params z r) :
      (P.encFrame (ask, some ⟨tag, z⟩)).length ≤ W :=
    (Nat.le_add_right ..).trans ((frameCost z (savedSize saved)).trans chargeRoom)
  let reply (q : Unit ⊕ RowOutputStack.Request e K) (live : ℕ × ℕ × C) :
      (Bool ⊕ OrdinalStack.Reply K) × (ℕ × ℕ × C) :=
    match q with
    | .inl () => (.inl (decide (live.1 = 0)), live)
    | .inr (.inr (.inl entry)) => (.inr (.inr (.inr (.inr (read entry)))), live)
    | _ => (.inl false, live)
  let hostOracle (q : ScoreStack.StackRequest e K) (live : ℕ × ℕ × C) :
      ScoreStack.BucketRank.ScoredReply K × (ℕ × ℕ × C) :=
    match q with
    | .inr req => (reply req live).map (Sum.elim (fun b => .inl (.inr (.inl b))) Sum.inr) id
    | .inl _ => (.inl (.inl none), live)
  let ordinaryOracle (q : Call (WalkTallyRequest e K) K) (live : ℕ × ℕ × C) :
      StackReply (WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K) K ×
        (ℕ × ℕ × C) :=
    match q with
    | .inl (.inr req) => (hostOracle req live).map (fun r => .inl (.inr r)) id
    | _ => (.inl (.inl (.inl none)), live)
  let oracle (q : WalkCall (WalkTallyRequest e K) K) (live : ℕ × ℕ × C) :
      WalkTallyTopReply K × (ℕ × ℕ × C) :=
    match q with
    | .inl req => (ordinaryOracle req live).map Sum.inl id
    | .inr _ => (.inr none, live)
  have rawRun := walkDigitProc_runsTo e K limit input s reply hostOracle (fun _ _ => rfl)
    (fun _ => rfl) read (fun _ _ _ _ => rfl)
  let guest := walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound
  have ordinaryRun := withGuest_digit_runsTo (host := scoreOrdinary) (guest := guest)
    (walkDigitProc e K limit) isWalkDigitCall isWalkDigitCall_space
    (walkTallyCouple rowContext scope) (walkTallyCouple_space rowContext hcontext scope)
    (walkDigitInput e rowContext place unitScore)
    (walkDigitInput_space e rowContext hcontext place hplace unitScore)
    (.inr (.inl .nop)) (.inl none) params.2.ordinary hostOracle ordinaryOracle s (.inr out, s)
    rawRun (fun _ _ => rfl)
  have walkRun := walkEvaluator_lifted_runsTo ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth _ params.2 ordinaryOracle oracle s _ ordinaryRun
    (fun _ _ => rfl)
  have topRun : (P.proc tag).RunsTo params oracle ((P.proc tag).start params, none) s
      (.inl (.inl (.inl (.inr out))), s) := walkRun.comap (snd _ _)
  have topGuardReply (z : (P.proc tag).Z) :
      P.leaf (((guard, (ask, some ⟨tag, z⟩) :: waiting), s), a) = oracle guard s :=
    (walkTallyEvaluator_live_guard e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
      scope unitScore ((ask, some ⟨tag, z⟩) :: waiting) a s guardKind guardReply).2
  apply P.calls_raw (Inv := (· = s)) (oracle := oracle) (AnswerOk := AnswerOk)
    (show P.kind ask = some tag from rfl) rfl topRun entryRoom frameRoom
    (fun _ hs => hs.symm ▸ stateRoom) ?_ rfl outOk
  intro z r live saved hlive
  subst live
  have pay := frameCost z (savedSize saved)
  obtain
    ⟨_, ⟨_, ⟨source, hsource, rfl⟩, rfl⟩, rfl⟩ := saved
  obtain ⟨entry, inputEq, guardCase | ⟨inRange, rfl⟩, _⟩ :=
    RowOutputStack.inversePortScoreProc_saves e K limit hsource
  · subst source
    refine ⟨rfl, 0, by omega, ?_⟩
    have topGuardKind :=
      (walkTallyEvaluator_live_guard e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore waiting a s guardKind guardReply).1
    have h := P.calls_leaf (q := guard) (a := a) (l := (ask, some ⟨tag, z⟩) :: waiting)
      (n := 0) topGuardKind guardRoom stateRoom AnswerOk (by rw [topGuardReply]; exact guardOk)
    rw [topGuardReply] at h
    exact h
  · exact ⟨rfl, numericFuel, Nat.add_le_add_right pay _,
      numericCalls z entry inputEq inRange ⟨_, ⟨_, ⟨_, hsource, rfl⟩, rfl⟩, rfl⟩⟩

/-- The scored request and one phase bit saved by the walk score probe. -/
def walkTallyProbeFrame (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (phase : Bool) : (evaluatorHere).Frame :=
  (walkTallyRequest e q, some ⟨walkTallyKind e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore true, by exact phase⟩)

open ScoreTerminalTour in
/-- Above a suspended probe with an active row and a live digit offset at a start port,
the numeric reader selects that port and the offset's absolute place. Score rows use
the configured unit-score node. -/
theorem walkTallyEvaluator_digit_parameters (waiting : List (evaluatorHere).Frame)
    (z : raw.Z) (a : α) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params)
    (port : Fin K) (word offset : ℕ) {visit : KeptVisitInput} :
    let P := evaluatorHere
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let tally := P.par ((walkTallyEntry e, waiting), a)
    let owner := rowContext tally.2.ordinary.1.1
    let t := place tally.2.ordinary.2.1.1
    let node := if ScoreStack.scoreOwner owner then unitScore else none
    owner.query = some visit →
    digitOffset t q word = some (.node (.select (.start port)), offset) →
    ∀ phase : Bool,
      let probe := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore q phase
      walkTallyNumericEntry e ec F base rowContext hcontext forward p rounds capacity N depth
        hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
        scope unitScore (probe :: frame :: waiting, a) =
        some ⟨node, ⟨port.val, t + 4 - offset⟩⟩ := by
  intro P frame tally owner t node active found phase probe
  let guest := walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound
  let T := withWalkEvaluator ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth
  let history := (guestTrace guest (.inl none) (walkLiftedProjection (m := m) ordinaryHere
    (walkTallyOrdinalCall e) (walkTallyEntry e, T.eraseFrames waiting))).2
  let before := ScoreTerminalTour.RoutedTally.replayPrecision history
  let after := ScoreTerminalTour.RoutedTally.replayPrecision
    ((.inr (.inl q), none) :: (.inl none, none) :: history)
  have placeEq : t = place (select (init a, before)) := scopePlace _ _
  have replay : place (scope.update (select (init a, after), owner)) = t := by
    rw [placeEq, scopePlace]
    simp only [after, before, RoutedTally.replayPrecision_cons_query,
      RoutedTally.replayPrecision_cons_tally]
  change RowOutputStack.replayedPortScoreInput e owner
    (place (scope.update (select (init a, after), owner))) q node = _
  rw [replay]
  exact RowOutputStack.replayedPortScoreInput_of_offset e node active found

/-- The waiting tally and probe preserve the host history for the port reader. -/
theorem walkTallyHostWaiting_probe (waiting : List (evaluatorHere).Frame)
    (z : raw.Z) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (phase : Bool) :
    let tally := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let probe := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore q phase
    hostWaiting (probe :: tally :: waiting) = hostWaiting waiting := by
  rfl

/-- The probe frame stores its incoming score request, a controller tag and one phase bit.
The workspace charge includes the stack delimiter. -/
theorem walkTallyProbeFrame_charge (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (phase : Bool) :
    let P := evaluatorHere
    let frame := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore q phase
    (P.encFrame frame).length + 1 ≤
      2 * (encScoredWalkQuery K q).length + 2 * Nat.card P.κ + 15 := by
  intro P frame
  let _ := P.finite
  let kind := walkTallyKind e ec F base rowContext hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore true
  have mark := (length_encFinite_lt (α := P.κ) kind).le
  have length := P.length_encFrame_some (walkTallyRequest e q) kind
    (show (P.proc kind).Z from phase)
  change (P.encFrame frame).length =
    2 * ((encScoredWalkQuery K q).length + 5) + 2 * (encFinite P.κ kind).length + 1 + 3 at length
  omega

open ScoreTerminalTour in
private def walkProbeGuestOracle {σ : Type} (callback : ProbeRequest → σ → WalkTallyReply K × σ) :
    WalkTallyCall K → σ → WalkTallyReply K × σ
  | .inr (.inr tag), live => callback tag live
  | _, live => (.inl none, live)

open ScoreTerminalTour in
private def walkProbeOrdinaryOracle {σ : Type}
    (callback : ProbeRequest → σ → WalkTallyReply K × σ) :
    Call (WalkTallyRequest e K) K → σ →
      StackReply (WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K) K × σ
  | .inl (.inl q), live => (walkProbeGuestOracle callback q live).map (Sum.inl ∘ Sum.inl) id
  | _, live => (.inr (.inl false), live)

open ScoreTerminalTour in
private def walkProbeOracle {σ : Type} (callback : ProbeRequest → σ → WalkTallyReply K × σ) :
    WalkCall (WalkTallyRequest e K) K → σ → WalkTallyTopReply K × σ
  | .inl q, live => (walkProbeOrdinaryOracle (e := e) callback q live).map Sum.inl id
  | .inr _, live => (.inr none, live)

open ScoreTerminalTour in
private theorem walkTallyEvaluator_probe_raw {M R : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (waiting : List (evaluatorHere).Frame) (z : raw.Z) (a : α)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
    (used : usesProbe q) :
    let P := evaluatorHere
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let ask := walkTallyRequest e q
    let tag := walkTallyKind e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore true
    let proc := P.proc tag
    let args := P.par ((ask, frame :: waiting), a)
    let callback := RoutedTally.scoreProbeCallback place (fun _ => read) walkLocalReply params q
    let out := ScoreTerminalTour.reply motion (place params) read move q s
    P.kind ask = some tag ∧
      proc.RunsTo args (walkProbeOracle (e := e) callback) (proc.start args, none) s
        (walkTallyLift out.1, out.2) := by
  intro P params frame ask tag proc args callback out
  have noMotion : scoredWalkQuery q = none := by
    rcases Bool.or_eq_true_iff.mp used with h | h
    · obtain ⟨_, _, _, rfl⟩ := isForwardRead_iff.mp h
      rfl
    · obtain ⟨_, _, _, _, rfl⟩ := isInverseRead_iff.mp h
      rfl
  constructor
  · change (if (scoredWalkQuery q).isSome then some (Sum.inr () : P.κ) else _) = _
    rw [noMotion]
    change (((if usesProbe q then some true else none).map
      (fun k => Sum.inr (Sum.inl k))).map Sum.inl).map Sum.inl = _
    rw [show usesProbe q = true from used]
    rfl
  let paramsG := args.2.ordinary.2.1
  let guest := walkTallyGuest ec raw init hinit select hselect place hplace hplaceBound
  have clip (_ : isForwardRead q) (missing : digitOffset (place params) q s.1 = none) :
      walkLocalReply params q s = out := by
    change localReply walkMark (place params) zeroDig q s = _
    rw [← marks]
    apply localReply_eq
    · rw [marks]
      cases route : route walkMark q <;> simp_all only [scoredWalkQuery, Option.some_ne_none]
    · intro _ _ found
      rw [missing] at found
      cases found
  have semantic := RoutedTally.probeController_runsTo
    (ek := encWalkState K) (ei := encWalkIndex K) (ep := encTPar)
    motion move place (fun _ => read) walkLocalReply params paramsG.1 q s used clip
  have guestRun : (guest.proc true).RunsTo paramsG (walkProbeGuestOracle callback)
      ((guest.proc true).start paramsG, none) s (out.map Sum.inl id) := by
    have replay : paramsG = (paramsG.1, q) := rfl
    rw [replay]
    have procEq : guest.proc true =
        RoutedTally.probeController (encP := encTPar) (encK := encWalkState K)
          (encI := encWalkIndex K) := by rfl
    rw [procEq]
    exact (RawProc.RunsTo.congr (Inv := fun _ => True) semantic (by
      intro _ r _ _ _
      rcases r with _ | _ | _ <;> exact ⟨rfl, trivial⟩) trivial).1
  have ordinaryRun := withGuest_guest_runsTo scoreOrdinary guest
    (walkDigitProc e K (NormalizedMoments.compatibleCapacity capacity 1 0))
    isWalkDigitCall isWalkDigitCall_space
    (walkTallyCouple rowContext scope) (walkTallyCouple_space rowContext hcontext scope)
    (walkDigitInput e rowContext place unitScore)
    (walkDigitInput_space e rowContext hcontext place hplace unitScore)
    (.inr (.inl .nop)) (.inl none) true args.2.ordinary (walkProbeGuestOracle callback)
    (walkProbeOrdinaryOracle (e := e) callback) s (out.map Sum.inl id) guestRun (fun _ _ => rfl)
  have walkRun := walkEvaluator_lifted_runsTo ordinaryHere
    (fun x => rowContext x.1.1) (walkTallyReplayContext_space e rowContext hcontext)
    (fun x => x.1.2.2) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth _ args.2 (walkProbeOrdinaryOracle (e := e) callback)
    (walkProbeOracle (e := e) callback) s _ ordinaryRun (fun _ _ => rfl)
  exact RawProc.RunsTo.comap (snd _ _) walkRun

open ScoreTerminalTour in
/-- The walk probe's raw execution asks its guard first and asks for a digit only
when the request has a live digit offset. The state and child predicates can be
instantiated with the frame and reply conventions of the executing stack. -/
theorem walkTallyEvaluator_probe_control {M R : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (waiting : List (evaluatorHere).Frame) (z : raw.Z) (a : α)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
    (used : usesProbe q) (LiveOk : ℕ × ℕ × C → Prop)
    (ChildOk : (evaluatorHere).Frame → WalkCall (WalkTallyRequest e K) K →
      (ℕ × ℕ × C) → (WalkTallyTopReply K × ℕ × ℕ × C) → Prop) :
    let P := evaluatorHere
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore waiting a
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let ask := walkTallyRequest e q
    let tag := walkTallyKind e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore true
    let proc := P.proc tag
    let args := P.par ((ask, frame :: waiting), a)
    let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .guard))))
    let digit : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .digit))))
    let guardOut := (RoutedTally.scoreProbeCallback place
      (fun _ _ _ _ => zeroDig) walkLocalReply params q .guard s).map
        (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id
    let saved := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore q
    let out := ScoreTerminalTour.reply motion (place params) read move q s
    LiveOk s → LiveOk out.2 →
    ChildOk (saved false) guard s guardOut →
    (∀ origin offset, digitOffset (place params) q s.1 = some (origin, offset) →
      ChildOk (saved true) digit s
        (.inl (.inl (.inl (.inr (.inr (read origin s.2 (place params + 4 - offset)))))), s)) →
    ∃ (oracle : WalkCall (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
          WalkTallyTopReply K × ℕ × ℕ × C)
      (Ready : (proc.Z × Option (WalkTallyTopReply K)) → (ℕ × ℕ × C) → Prop),
      P.kind ask = some tag ∧
      proc.RunsTo args oracle (proc.start args, none) s (walkTallyLift out.1, out.2) ∧
      Ready (proc.start args, none) s ∧
      (∀ c live, Ready c live → LiveOk live) ∧
      ∀ c phase child live, proc.view (args, c) = .inl (phase, child) → Ready c live →
        Ready (phase, some (oracle child live).1) (oracle child live).2 ∧
        ChildOk (ask, some ⟨tag, phase⟩) child live
          (oracle child live) := by
  intro P params frame ask tag proc args guard digit guardOut saved out
    stateRoom outRoom guardCall digits
  obtain ⟨selected, rawRun⟩ := walkTallyEvaluator_probe_raw e ec F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
    hselect place hplace hplaceBound scope unitScore motion marks read move waiting z a q s used
  let callback := RoutedTally.scoreProbeCallback place (fun _ => read) walkLocalReply params q
  let oracle := walkProbeOracle (e := e) callback
  have offsetEq := RoutedTally.probeOffset_eq_digitOffset place params q s.1 used
  have guardReply (chosen : (digitOffset (place params) q s.1).isSome = true) :
      oracle guard s = (.inl (.inl (.inl (.inr (.inl true)))), s) := by
    cases off : digitOffset (place params) q s.1 with
    | none => simp [off] at chosen
    | some data =>
      change (callback .guard s).map (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id = _
      simp only [callback, RoutedTally.scoreProbeCallback, RoutedTally.callback, offsetEq, off,
        Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
      rfl
  have sameGuard : (RoutedTally.scoreProbeCallback place (fun _ _ _ _ => zeroDig)
      walkLocalReply params q .guard s) = callback .guard s := by
    unfold callback
    simp only [RoutedTally.scoreProbeCallback, RoutedTally.callback]
  have guardCall : ChildOk (saved false) guard s (oracle guard s) := by
    change ChildOk (saved false) guard s ((callback .guard s).map
      (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id)
    rw [← sameGuard]
    exact guardCall
  have guardState : LiveOk (oracle guard s).2 := by
    change LiveOk (callback .guard s).2
    cases off : digitOffset (place params) q s.1 with
    | some addr => exact (congrArg Prod.snd
        (guardReply (by simp [off]))).symm ▸ stateRoom
    | none =>
      by_cases forward : isForwardRead q
      · have clipped : walkLocalReply params q s = out := by
          change localReply walkMark (place params) zeroDig q s = _
          rw [← marks]
          apply localReply_eq
          · rw [marks]
            have noMotion : scoredWalkQuery q = none := by
              obtain ⟨_, _, _, rfl⟩ := isForwardRead_iff.mp forward
              rfl
            cases route : route walkMark q <;>
              simp_all only [scoredWalkQuery, Option.some_ne_none]
          · intro _ _ chosen
            rw [off] at chosen
            cases chosen
        simp only [callback, RoutedTally.scoreProbeCallback, offsetEq, off, forward,
          Option.isNone_none, Bool.and_true, ↓reduceIte, clipped]
        exact outRoom
      · simpa only [callback, RoutedTally.scoreProbeCallback, offsetEq, off,
          show isForwardRead q = false from Bool.eq_false_iff.mpr forward, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] using stateRoom
  let Control := (P.proc tag).Z × Option (WalkTallyTopReply K)
  let initial : Control := (false, none)
  let afterGuard : Control := (false, some (oracle guard s).1)
  let afterDigit : Control := (true, some (oracle digit s).1)
  let Ready (c : Control) (live : ℕ × ℕ × C) :=
    (c = initial ∧ live = s) ∨ (c = afterGuard ∧ live = (oracle guard s).2) ∨
      (c = afterDigit ∧ live = s)
  refine ⟨oracle, Ready, selected, rawRun, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro c live ready
    rcases ready with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact stateRoom
    · exact guardState
    · exact stateRoom
  · intro c phase child live view ready
    rcases ready with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> subst c <;> subst live
    · have step : (P.proc tag).view (args, initial) = .inl (false, guard) := rfl
      rw [step] at view
      have phaseEq := congrArg Prod.fst (Sum.inl.inj view)
      have childEq := congrArg Prod.snd (Sum.inl.inj view)
      change false = phase at phaseEq
      change guard = child at childEq
      subst phase
      subst child
      exact ⟨.inr (.inl ⟨rfl, rfl⟩), guardCall⟩
    · cases off : digitOffset (place params) q s.1 with
      | none =>
        have stopped : ∃ result, (P.proc tag).view (args, afterGuard) = .inr result := by
          by_cases forward : isForwardRead q
          · have ans : (oracle guard s).1 =
                .inl (.inl (.inl (.inl (walkLocalReply params q s).1))) := by
              change ((.inl (.inl (.inl (callback .guard s).1))) : WalkTallyTopReply K) = _
              simp only [callback, RoutedTally.scoreProbeCallback, offsetEq, off,
                forward, Option.isNone_none, Bool.and_true, ↓reduceIte]
              rfl
            simp only [afterGuard, ans]
            exact ⟨_, rfl⟩
          · have ans : (oracle guard s).1 = .inl (.inl (.inl (.inr (.inl false)))) := by
              change ((.inl (.inl (.inl (callback .guard s).1))) : WalkTallyTopReply K) = _
              simp only [callback, RoutedTally.scoreProbeCallback, RoutedTally.callback,
                offsetEq, off, show isForwardRead q = false from Bool.eq_false_iff.mpr forward,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
            simp only [afterGuard, ans]
            exact ⟨_, rfl⟩
        obtain ⟨result, stopped⟩ := stopped
        rw [stopped] at view
        cases view
      | some address =>
        obtain ⟨origin, i⟩ := address
        have accepted := guardReply (by simp [off])
        have step : (P.proc tag).view (args, afterGuard) = .inl (true, digit) := by
          simp only [afterGuard, accepted]
          rfl
        rw [step] at view
        have phaseEq := congrArg Prod.fst (Sum.inl.inj view)
        have childEq := congrArg Prod.snd (Sum.inl.inj view)
        change true = phase at phaseEq
        change digit = child at childEq
        subst phase
        subst child
        have readEq : oracle digit s =
            (.inl (.inl (.inl (.inr (.inr (read origin s.2 (place params + 4 - i)))))), s) := by
          change (callback .digit s).map
            (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id = _
          simp only [callback, RoutedTally.scoreProbeCallback, RoutedTally.callback,
            offsetEq, off, Option.elim_some]
          rfl
        rw [accepted]
        exact ⟨.inr (.inr ⟨rfl, rfl⟩), readEq.symm ▸ (digits origin i off)⟩
    · have stopped : ∃ result, (P.proc tag).view (args, afterDigit) = .inr result := by
        let r := RoutedTally.callback place (fun _ => read) params q .digit s
        change ∃ result, (P.proc tag).view (args,
          (true, some (.inl (.inl (.inl (.inr r)))))) = .inr result
        cases r <;> exact ⟨_, rfl⟩
      obtain ⟨result, stopped⟩ := stopped
      rw [stopped] at view
      cases view

open ScoreTerminalTour in
/-- A forwarded score probe runs its native guard on the target stack. Only
an accepted guard asks the target to supply a digit. -/
private theorem walkTallyEvaluator_forwarded_probe_calls {M R TargetPar TargetReq : Type}
    {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr
      (encWalkTallyTopReply K) (encMotionState ec)}
    (lift : (evaluatorHere).Forwarding target) (waiting : List target.Frame) (a : α)
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (z : raw.Z) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (s : ℕ × ℕ × C) (W fuel : ℕ) (used : usesProbe q)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params)
    (AnswerOk : WalkTallyTopReply K → Prop) :
    let history := lift.waiting waiting
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore history a
    let ask := walkTallyRequest e q
    let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .guard))))
    let digit : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .digit))))
    let saved := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore q
    let bodyWaiting := lift.frame frame :: waiting
    let out := ScoreTerminalTour.reply motion (place params) read move q s
    lift.admits ask → lift.admits guard →
    (target.encFrame (lift.frame (ask, none))).length ≤ W →
    (target.encFrame (lift.frame (guard, none))).length ≤ W →
    (∀ b, (target.encFrame (lift.frame (saved b))).length ≤ W) →
    (encMotionState ec s).length ≤ W → (encMotionState ec out.2).length ≤ W →
    (target.encFrame (lift.frame (saved false))).length + 1 ≤ fuel →
    AnswerOk (walkTallyLift out.1) →
    AnswerOk (.inl (.inl (.inl ((RoutedTally.scoreProbeCallback place
      (fun _ _ _ _ => zeroDig) walkLocalReply params q .guard s).1)))) →
    (∀ origin offset, digitOffset (place params) q s.1 = some (origin, offset) →
      ∃ remaining, (target.encFrame (lift.frame (saved true))).length + 1 + remaining ≤ fuel ∧
        Calls target.body target.encFrame (encMotionState ec) a W
          (lift.frame (saved true) :: bodyWaiting) ((lift.frame (digit, none), none), s)
          remaining (.inl (.inl (.inl (.inr (.inr (read origin s.2
            (place params + 4 - offset)))))), s) AnswerOk) →
    Calls target.body target.encFrame (encMotionState ec) a W bodyWaiting
      ((lift.frame (ask, none), none), s) fuel (walkTallyLift out.1, out.2) AnswerOk := by
  intro history frame params ask guard digit saved bodyWaiting out admitted guardAdmitted
    entryRoom guardRoom savedRoom stateRoom outRoom guardCost outputOk guardOk digits
  let P := evaluatorHere
  let ChildOk (f : P.Frame) (child : WalkCall (WalkTallyRequest e K) K)
      (live : ℕ × ℕ × C) (reply : WalkTallyTopReply K × ℕ × ℕ × C) :=
    ∃ remaining, (target.encFrame (lift.frame f)).length + 1 + remaining ≤ fuel ∧
      Calls target.body target.encFrame (encMotionState ec) a W
        (lift.frame f :: bodyWaiting) ((lift.frame (child, none), none), live)
        remaining reply AnswerOk
  obtain ⟨guardKind, guardValue⟩ := walkTallyEvaluator_probe_guard_leaf e ec F base rowContext
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit
    select hselect place hplace hplaceBound scope unitScore history z a q s scopePlace
    (saved false).2
  have guardStep := lift.step a (lift.frame (saved false) :: bodyWaiting)
    ((guard, none), none) s guardAdmitted
  rw [P.body_leaf_of_kind guardKind] at guardStep
  have guardLeaf :
      P.leaf (((guard, lift.waiting (lift.frame (saved false) :: bodyWaiting)), s), a) =
        (RoutedTally.scoreProbeCallback place
          (fun _ _ _ _ => zeroDig) walkLocalReply params q .guard s).map
            (fun r => (.inl (.inl (.inl r)) : WalkTallyTopReply K)) id := by
    change P.leaf (((guard, lift.waiting (lift.frame (saved false) ::
      lift.frame frame :: waiting)), s), a) = _
    rw [lift.push, lift.push]
    exact guardValue
  rw [guardLeaf] at guardStep
  have ran := walkTallyEvaluator_probe_control e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore motion marks read move history z a q s used
    (fun s => (encMotionState ec s).length ≤ W) ChildOk stateRoom outRoom
    ⟨0, Nat.add_le_add_right guardCost 0, .ret guardStep guardRoom stateRoom guardOk⟩ digits
  obtain ⟨oracle, Ready, selected, rawRun, ready, fits, advance⟩ := ran
  let tag := walkTallyKind e ec F base rowContext hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
    scope unitScore true
  let args := P.par ((ask, lift.waiting bodyWaiting), a)
  have projected : args = P.par ((ask, frame :: history), a) := by
    change P.par ((ask, lift.waiting (lift.frame frame :: waiting)), a) = _
    rw [lift.push]
    rfl
  change (P.proc tag).RunsTo (P.par ((ask, frame :: history), a)) _ _ s _ at rawRun
  rw [← projected] at rawRun
  refine lift.calls_raw_of_control a bodyWaiting (Inv := Ready) admitted selected rawRun entryRoom
    (fun phase _ _ => savedRoom phase) fits ?_ ?_ outputOk
  · intro c phase child live view _ active
    apply advance c phase child live _ active
    rw [← projected]
    exact view
  · change Ready ((P.proc tag).start args, none) s
    rw [projected]
    exact ready

open ScoreTerminalTour in
/-- A non-motion score request without a probe is a leaf on the forwarded stack.
It is evaluated at the suspended tally's replayed precision. -/
theorem walkTallyEvaluator_local_score_calls {M R TargetPar TargetReq : Type}
    {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr (encWalkTallyTopReply K) (encMotionState ec)}
    (lift : (evaluatorHere).Forwarding target) (waiting : List target.Frame)
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (z : raw.Z) (a : α) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (live : ℕ × ℕ × C) (W : ℕ) (noProbe : usesProbe q = false) (noMotion : scoredWalkQuery q = none)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params)
    (AnswerOk : WalkTallyTopReply K → Prop) :
    let history := lift.waiting waiting
    let ask := walkTallyRequest e q
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore history a
    let out := reply motion (place params) read move q live
    let above := lift.frame frame :: waiting
    lift.admits ask → (target.encFrame (lift.frame (ask, none))).length ≤ W →
    (encMotionState ec live).length ≤ W → AnswerOk (walkTallyLift out.1) →
    Calls target.body target.encFrame (encMotionState ec) a W above
      ((lift.frame (ask, none), none), live) 0 (walkTallyLift out.1, out.2) AnswerOk := by
  intro history ask frame params out above admitted entryRoom liveRoom outputOk
  obtain ⟨leafKind, answer⟩ := walkTallyEvaluator_local_score_leaf e ec F base rowContext
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision raw init
    hinit select hselect place hplace hplaceBound scope unitScore motion marks read move history
    z a q live noProbe noMotion scopePlace
  have readout : (evaluatorHere).leaf (((ask, lift.waiting above), live), a) =
      (walkTallyLift out.1, out.2) := by
    change (evaluatorHere).leaf (((ask, lift.waiting (lift.frame frame :: waiting)), live), a) = _
    rw [lift.push]
    exact answer
  have step := lift.step a above ((ask, none), none) live admitted
  rw [(evaluatorHere).body_leaf_of_kind leafKind, readout] at step
  exact .ret step entryRoom liveRoom outputOk

open ScoreTerminalTour in
/-- Answer a non-motion score request on a forwarded walk stack. The probe
uses its own guard and asks for a digit only at a live read offset. -/
theorem walkTallyEvaluator_score_calls {M R TargetPar TargetReq : Type}
    {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr
      (encWalkTallyTopReply K) (encMotionState ec)}
    (lift : (evaluatorHere).Forwarding target) (waiting : List target.Frame)
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (z : raw.Z) (a : α)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (live : ℕ × ℕ × C) (W fuel : ℕ) (noMotion : scoredWalkQuery q = none)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params)
    (AnswerOk : WalkTallyTopReply K → Prop) :
    let P := evaluatorHere
    let history := lift.waiting waiting
    let ask := walkTallyRequest e q
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore history a
    let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .guard))))
    let digit : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .digit))))
    let saved := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore q
    let out := reply motion (place params) read move q live
    let bodyWaiting := lift.frame frame :: waiting
    let rawCredit := 2 * (encScoredWalkQuery K q).length + 2 * Nat.card P.κ + 15
    let credit := lift.factor * rawCredit
    lift.admits ask → max credit (target.encFrame (lift.frame (guard, none))).length ≤ W →
    (encMotionState ec live).length ≤ W → (encMotionState ec out.2).length ≤ W →
    AnswerOk (walkTallyLift out.1) →
    (usesProbe q → lift.admits guard ∧ credit ≤ fuel ∧
      AnswerOk (.inl (.inl (.inl ((RoutedTally.scoreProbeCallback place
        (fun _ _ _ _ => zeroDig) walkLocalReply params q .guard live).1))))) →
    (∀ origin offset, digitOffset (place params) q live.1 = some (origin, offset) →
      Calls target.body target.encFrame (encMotionState ec) a W
        (lift.frame (saved true) :: bodyWaiting) ((lift.frame (digit, none), none), live)
        (fuel - credit)
        (.inl (.inl (.inl (.inr (.inr (read origin live.2 (place params + 4 - offset)))))),
          live) AnswerOk) →
    Calls target.body target.encFrame (encMotionState ec) a W bodyWaiting
      ((lift.frame (ask, none), none), live) fuel (walkTallyLift out.1, out.2) AnswerOk := by
  intro P history ask frame params guard digit saved out bodyWaiting rawCredit credit admitted
    room liveRoom outRoom outputOk guardFacts digits
  let _ := P.finite
  have fit (phase : Bool) : (target.encFrame (lift.frame (saved phase))).length + 1 ≤ credit :=
    (lift.charge (saved phase)).trans (Nat.mul_le_mul_left lift.factor
      (walkTallyProbeFrame_charge e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore q phase))
  have rawEntry : (P.encFrame (ask, none)).length + 1 ≤ rawCredit := by
    simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil]
    change 2 * ((encScoredWalkQuery K q).length + 5) + 1 + 0 + 1 ≤
      2 * (encScoredWalkQuery K q).length + 2 * Nat.card P.κ + 15
    omega
  have entryRoom : (target.encFrame (lift.frame (ask, none))).length ≤ W :=
    (Nat.le_succ _).trans ((lift.charge (ask, none)).trans
      ((Nat.mul_le_mul_left lift.factor rawEntry).trans ((Nat.le_max_left ..).trans room)))
  cases probe : usesProbe q with
  | false =>
    exact (walkTallyEvaluator_local_score_calls e ec F base rowContext hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore lift waiting motion marks read move z a q live W probe noMotion
      scopePlace AnswerOk admitted entryRoom liveRoom outputOk).weaken_budget (Nat.zero_le _)
  | true =>
    obtain ⟨guardAdmitted, fuelRoom, guardOk⟩ := guardFacts probe
    exact walkTallyEvaluator_forwarded_probe_calls e ec F base rowContext hcontext forward p
      rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect
      place hplace hplaceBound scope unitScore lift waiting a motion marks read move z q live W
      fuel probe scopePlace AnswerOk admitted guardAdmitted entryRoom
      ((Nat.le_max_right ..).trans room)
      (fun phase => (Nat.le_succ _).trans ((fit phase).trans ((Nat.le_max_left ..).trans room)))
      liveRoom outRoom ((fit false).trans fuelRoom) outputOk guardOk
      (fun origin offset found => ⟨fuel - credit,
        (Nat.add_le_add_right (fit true) _).trans (by omega), digits origin offset found⟩)

/-- **A local move of the walk tally.** A motion request of the walk tally whose walk request
needs no selection is answered above the suspended entry by the walk evaluator's leaf at the
walk root of the entry: the redirect's adapter returns the scored reply of the walk-graph
transition, and the word and catalytic state are unchanged. The walk tally's history does not
change the host's replayed row, so the root is that of the entry's caller history. -/
theorem walkTallyEvaluator_local_move_calls {RPar RReq : Type} {erp : RPar ↪ List Bool}
    {erq : RReq ↪ List Bool}
    {U : ProcSystem ea erp erq (encWalkTallyTopReply K) (encMotionState ec)}
    (lift : (evaluatorHere).Forwarding U) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K)
    (owner : TPar → Context m)
    (scopeOwner : ∀ params root, owner (scope.update (params, root)) = root) (z : raw.Z)
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K}
    (decoded : scoredWalkQuery q = some r) (isLocal : walkNeedsSelection r = false)
    (waiting : List U.Frame) (a : α) (word x : ℕ) (memory : C) (W : ℕ)
    (AnswerOk : WalkTallyTopReply K → Prop) :
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore (lift.waiting waiting) a
    let reply := walkGraphReply p rounds N (replayRoot rounds depth (owner params))
      capacity keep exposed motion F a r x
    let adapter := walkAdapter (walkTallyRequest e q)
    lift.admits (walkTallyRequest e q) → lift.admits (.inr (.inl r)) →
    (U.encFrame (lift.frame (walkTallyRequest e q, none))).length ≤ W →
    (U.encFrame (lift.frame adapter)).length ≤ W →
    (U.encFrame (lift.frame (.inr (.inl r), none))).length ≤ W →
    (encMotionState ec (word, x, memory)).length ≤ W →
    (encMotionState ec (word, reply.2, memory)).length ≤ W →
    AnswerOk (.inr reply.1) → AnswerOk (walkTallyLift (scoredWalkAnswer reply.1)) →
    Calls U.body U.encFrame (encMotionState ec) a W (lift.frame frame :: waiting)
      ((lift.frame (walkTallyRequest e q, none), none), (word, x, memory))
      ((U.encFrame (lift.frame adapter)).length + 1)
      (walkTallyLift (scoredWalkAnswer reply.1), (word, reply.2, memory)) AnswerOk := by
  intro frame params reply adapter
  have root := (walkTallyEvaluator_root e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
    hplace hplaceBound scope unitScore (lift.waiting waiting) z a owner scopeOwner).1
  have run := scoredWalkEvaluator_local_calls ordinaryHere
    (rowContext ∘ Prod.fst ∘ Prod.fst) (walkTallyReplayContext_space e rowContext hcontext)
    (Prod.snd ∘ Prod.snd ∘ Prod.fst) (walkTallyMotionSite_space e)
    (walkTallyOrdinalCall e)
    (walkTallyOrdinalCall_space e) walkTallyOrdinalReply walkTallyOrdinalReply_space
    (routedRetainedPortExposureProc capacity K classify θ b precision)
    p rounds capacity N depth F hN hdepth walkTallyScored walkTallyScored_space walkTallyEmbed
    walkTallyEmbed_space lift keep exposed motion (q := .inl (.inr (.inl q)))
    (caller := .inl (.inl none))
    decoded isLocal frame.2 waiting a word x memory W (fun _ => rfl) AnswerOk
  change lift.admits (walkTallyRequest e q) → lift.admits (.inr (.inl r)) → _ at run
  change replayRoot rounds depth (owner params) =
    walkRoot ((walkBase).eraseFrames
      ((.inl (.inl (.inl (.inl none))), frame.2) :: lift.waiting waiting)) a at root
  rw [← root] at run
  exact run

section RelativePortRead

local notation "etq" => encWalkTallyTopCall e K
local notation "etb" => encWalkTallyTopReply K

private def walkPortHostReply : WalkTallyTopReply K → Option (ScoreStack.BucketRank.ScoredReply K)
  | .inl (.inl (.inr r)) => some r
  | _ => none

private theorem walkPortHostReply_space :
    ComputableInSpace (walkPortHostReply (K := K)) etb (encOption (ScoreStack.encReply K))
      fun r => (etb r).length := by
  let out := encOption (ScoreStack.encReply K)
  have reply := sumElim (budget_const (encIn := encWalkTallyReply K) (encB := out) none)
    (budget_optionSome (budget_id (enc := ScoreStack.encReply K) (.refl _)))
  have host := sumElim reply
    (budget_const (encIn := encSum encBool (encMotionPayload K)) none)
  refine (sumElim host (budget_const (encIn := encWalkAnswer K) none)).of_enc_eq ?_
  rintro (((_ | _) | _) | _) <;> rfl

private def walkPortScoreAnswer (r : WalkTallyTopReply K) :
    Option (Bool ⊕ OrdinalStack.Reply K) :=
  (walkPortHostReply r).bind walkDigitAnswer

private theorem walkPortScoreAnswer_space :
    ComputableInSpace (walkPortScoreAnswer (K := K)) etb
      (encOption (RowOutputStack.encInverseScoreAnswer K)) fun r => (etb r).length :=
  (budget_comp_linear (optionElim (encE := encOption (RowOutputStack.encInverseScoreAnswer K))
    none walkDigitAnswer_space) walkPortHostReply_space).of_enc_eq
      (by intro r; unfold walkPortScoreAnswer; cases walkPortHostReply r <;> rfl)

private def walkPortNumericAnswer (r : WalkTallyTopReply K) : Option Dig :=
  (walkPortHostReply r).bind fun
    | .inr (.inr (.inr (.inr d))) => some d
    | _ => none

private theorem walkPortNumericAnswer_space :
    ComputableInSpace (walkPortNumericAnswer (K := K)) etb (encOption encDig)
      fun r => (etb r).length := by
  let out := encOption encDig
  have read : ComputableInSpace (fun r : ScoreStack.BucketRank.ScoredReply K => match r with
      | .inr (.inr (.inr (.inr d))) => some d
      | _ => none) (ScoreStack.encReply K) out fun x => (ScoreStack.encReply K x).length :=
    (sumElim (budget_const (encB := out) none)
      (sumElim (budget_const none) (sumElim (budget_const none)
        (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))))).of_enc_eq
      (by rintro (_ | (_ | (_ | _ | _))) <;> rfl)
  have decode := budget_comp_linear (optionElim (encE := out) none read) walkPortHostReply_space
  exact decode.of_enc_eq (by intro r; unfold walkPortNumericAnswer; cases walkPortHostReply r <;>
    rfl)

/-- The compact port schedule reads through the scored walk's native live-word and row
requests. The numeric result uses the same reply tag as a scheduled row digit. -/
def walkPortScheduleProtocol : RowOutputStack.PortScheduleProtocol etq etb K where
  read := walkDigit
  idle := walkTallyEntry e
  guard := .inl (.inl (.inr (.inr (.inl ()))))
  leaf i x := .inl (.inl (walkTallyOrdinalCall e
    (.inr (.inr (rowOutputLeafRoute x.1 i x.2)))))
  leafSpace i := by
    let route := budget_rowOutputLeafRoute (K := K) i (fst encNat encNat) (snd encNat encNat)
    exact budget_sumInl (budget_sumInl (budget_sumInr (budget_sumInr (budget_sumInr
      (budget_sumInl (budget_sumInr (budget_sumInr route)))))))
  decodeRead := walkPortScoreAnswer
  decodeReadSpace := walkPortScoreAnswer_space
  encodeRead r := .inl (.inl (.inl (.inr r)))
  encodeReadSpace := budget_sumInl (budget_sumInl (budget_sumInl
    (budget_sumInr (budget_id (.refl _)))))
  encodeDigit d := .inl (.inl (.inr (.inr (.inr (.inr (.inr d))))))
  encodeDigitSpace := budget_sumInl (budget_sumInl (budget_sumInr (budget_sumInr
    (budget_sumInr (budget_sumInr (budget_sumInr (budget_id (.refl _))))))))
  decodeDigit := walkPortNumericAnswer
  decodeDigitSpace := walkPortNumericAnswer_space
  decodeDigit_encode _ := rfl
  decodeRead_encodeDigit _ := rfl

/-- The port schedule handles the digit phase of the walk probe. -/
theorem walkPortScheduleProtocol_read :
    (walkPortScheduleProtocol e (K := K)).read =
      .inl (.inl (.inl (.inr (.inr .digit)))) := by
  rfl

/-- The compact port schedule checks the host word through its live-word leaf. -/
theorem walkPortScheduleProtocol_guard :
    (walkPortScheduleProtocol e (K := K)).guard =
      .inl (.inl (.inr (.inr (.inl ())))) := by
  rfl

/-- Read the live-word guard's Boolean reply through the scheduled score protocol. -/
theorem walkPortScheduleProtocol_decode_word_guard (clear : Bool) :
    (walkPortScheduleProtocol e (K := K)).decodeRead
      (.inl (.inl (.inr (.inl (.inr (.inl clear)))))) = some (.inl clear) := by
  rfl

/-- The guarded score read stays in the rank history while its operands run. -/
theorem walkPortScheduleProtocol_keep_read :
    (walkTallyRankProtocol e K).keep (walkPortScheduleProtocol e).read = true := by
  rfl

/-- A scheduled input digit is a row read through the ordinary walk requests. -/
theorem walkPortScheduleProtocol_leaf (i : RowOutputInput) (ordinal place : ℕ) :
    (walkPortScheduleProtocol e (K := K)).leaf i (ordinal, place) =
      .inl (.inl (walkTallyOrdinalCall e (.inr (.inr (rowOutputLeafRoute ordinal i place))))) := by
  rfl

/-- The scored walk evaluator with its guard and row leaves feeding the compact
port schedule. Numeric roots and operands use the relative schedule's requests. -/
@[expose] def relativeWalkTallyEvaluator (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2) :=
  RowOutputStack.PortSchedule.system (evaluatorHere) (walkPortScheduleProtocol e (K := K)) e
    (NormalizedMoments.compatibleCapacity capacity 1 0) cap hcap
    (walkTallyNumericEntry e ec F base rowContext hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
      scope unitScore)
    (walkTallyNumericEntry_space e ec F base rowContext hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision raw init hinit select hselect place hplace hplaceBound
      scope unitScore)

variable (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)

local notation "portLimit" => NormalizedMoments.compatibleCapacity capacity 1 0
local notation "portWire" => walkPortScheduleProtocol e (K := K)
local notation "portOwner" => walkTallyNumericEntry e ec F base rowContext hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
  hplace hplaceBound scope unitScore
local notation "portOwnerSpace" => walkTallyNumericEntry_space e ec F base rowContext hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect
  place hplace hplaceBound scope unitScore
local notation "relativeHere" => RowOutputStack.PortSchedule.system (evaluatorHere) portWire e
  portLimit numericCap numericCapSpace portOwner portOwnerSpace

local notation "relativeInstalled" => relativeWalkTallyEvaluator e ec F base rowContext hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect
  place hplace hplaceBound scope unitScore numericCap numericCapSpace

/-- The scored walk evaluator's ordinary calls continue through the relative
schedule. The distinguished port read is handled by the schedule itself. -/
noncomputable def relativeWalkTallyEvaluator_forwarding :
    (evaluatorHere).Forwarding relativeHere :=
  RowOutputStack.PortSchedule.forwarding (evaluatorHere) portWire e
    portLimit numericCap numericCapSpace portOwner portOwnerSpace

local notation "relativeLift" => relativeWalkTallyEvaluator_forwarding e ec F base rowContext
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit
  select hselect place hplace hplaceBound scope unitScore numericCap numericCapSpace

/-- Project the relative evaluator’s ordinary waiting requests to its walk host. -/
theorem relativeWalkTallyEvaluator_forwarding_waiting (waiting : List (relativeInstalled).Frame) :
    (relativeLift).waiting waiting =
      NumExpr.ScopedSchedule.hostWaiting (evaluatorHere) (portWire).idle waiting :=
  RowOutputStack.PortSchedule.forwarding_waiting (evaluatorHere) portWire e
    portLimit numericCap numericCapSpace portOwner portOwnerSpace waiting

/-- The guarded port read is the only walk request handled by the port scheduler. -/
theorem relativeWalkTallyEvaluator_admits_ordinary (q : WalkCall (WalkTallyRequest e K) K)
    (ordinary : q ≠ (portWire).read) : (relativeLift).admits q :=
  (RowOutputStack.PortSchedule.forwarding_admits (evaluatorHere) portWire e portLimit numericCap
    numericCapSpace portOwner portOwnerSpace q).2 ordinary

/-- Score requests are forwarded. The relative scheduler handles the separate
port-read request. -/
theorem relativeWalkTallyEvaluator_admits_score
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) :
    (relativeLift).admits (walkTallyRequest e q) :=
  relativeWalkTallyEvaluator_admits_ordinary e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore numericCap numericCapSpace (walkTallyRequest e q)
    (by simp [walkTallyRequest, walkPortScheduleProtocol])

/-- A walk movement is an ordinary request of the port schedule. -/
theorem relativeWalkTallyEvaluator_admits_movement (r : WalkRequest K) :
    (relativeLift).admits (.inr (.inl r)) :=
  relativeWalkTallyEvaluator_admits_ordinary e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore numericCap numericCapSpace (.inr (.inl r))
    (by simp [walkPortScheduleProtocol])

/-- A forwarded request starts with its ordinary tag and no saved local state. -/
theorem relativeWalkTallyEvaluator_fresh (q : WalkCall (WalkTallyRequest e K) K) :
    (relativeLift).frame (q, none) = (.inl q, none) :=
  RowOutputStack.PortSchedule.forwarding_fresh (evaluatorHere) portWire e portLimit numericCap
    numericCapSpace portOwner portOwnerSpace q

open RowOutputStack in
/-- The installed relative evaluator runs the original walk tally with certificates
for the score children on its compact stack. -/
theorem relativeWalkTallyEvaluator_entry_calls (waiting : List (relativeInstalled).Frame) (a : α)
    (reply : ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → ℕ × ℕ × C →
      ScoreTerminalTour.Answer (WalkState K) × (ℕ × ℕ × C))
    (s : ℕ × ℕ × C) (out : ScoreTerminalTour.Answer (WalkState K) × (ℕ × ℕ × C))
    (W n : ℕ) (Inv : ℕ × ℕ × C → Prop) (AnswerOk : WalkTallyTopReply K → Prop) :
    let T := relativeInstalled
    let lift := relativeLift
    let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore (lift.waiting waiting) a
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore
    let entry : T.Frame := (.inl (walkTallyEntry e), none)
    raw.RunsTo params reply (raw.start params, none) s out →
    WalkTallyChildCalls (ec := ec) (raw := raw) T entry
      (fun q => (.inl (walkTallyRequest e q), none)) params (lift.frame ∘ frame)
      reply waiting a W n Inv id AnswerOk →
    Inv s → AnswerOk (walkTallyLift out.1) →
    Calls T.body T.encFrame (encMotionState ec) a W waiting
      ((entry, none), s) n (walkTallyLift out.1, out.2) AnswerOk := by
  intro T lift params frame entry run children active accepted
  have allowed : lift.admits (walkTallyEntry e) := by
    apply (PortSchedule.forwarding_admits (evaluatorHere) portWire e portLimit numericCap
      numericCapSpace portOwner portOwnerSpace (walkTallyEntry e)).2
    intro eq
    cases eq
  have fresh (q : WalkCall (WalkTallyRequest e K) K) :
      lift.frame (q, none) = (.inl q, none) :=
    PortSchedule.forwarding_fresh (evaluatorHere) portWire e portLimit numericCap numericCapSpace
      portOwner portOwnerSpace q
  have drive := walkTallyEvaluator_forwarded_entry_calls e ec F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
    hplace hplaceBound scope unitScore lift waiting a reply s out W n Inv AnswerOk allowed run
  simp only [fresh] at drive
  exact drive children active accepted

/-- For the walk tally entry the relative evaluator reconstructs the original
walk parameters from its ordinary history. -/
theorem relativeWalkTallyEvaluator_tally_parameters (a : α)
    (waiting : List (relativeInstalled).Frame) :
    ((relativeInstalled).par ((.inl (walkTallyEntry e), waiting), a)).1 =
      (evaluatorHere).par ((walkTallyEntry e, NumExpr.ScopedSchedule.hostWaiting
        (evaluatorHere) (portWire).idle waiting), a) := by
  apply congrArg Prod.fst
    (RowOutputStack.PortSchedule.host_parameters (evaluatorHere) portWire e
      portLimit numericCap numericCapSpace portOwner portOwnerSpace a (walkTallyEntry e)
      waiting ?_)
  simp [walkTallyEntry, walkPortScheduleProtocol]

/-- Neither the ordinary replay nor the numeric scope reads saved local data
from its waiting frames. -/
theorem relativeWalkTallyEvaluator_erases_waiting :
    let T := relativeInstalled
    ∀ a q (waiting : List T.Frame),
      T.par ((q, waiting.map fun f => (f.1, none)), a) = T.par ((q, waiting), a) ∧
        ∀ s, T.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
          T.leaf (((q, waiting), s), a) :=
  RowOutputStack.PortSchedule.erases_waiting (evaluatorHere) portWire e
    portLimit numericCap numericCapSpace portOwner portOwnerSpace

/-- A precision marker is used only in replay and never invokes the port scheduler. -/
theorem relativeWalkTallyEvaluator_marker_kind (t : ℕ) :
    (relativeInstalled).kind (.inl (walkPassMarker e K t)) = none := by
  exact RowOutputStack.PortSchedule.host_kind_none (evaluatorHere) portWire e
    portLimit numericCap numericCapSpace portOwner portOwnerSpace (walkPassMarker e K t)
    (by simp [walkPassMarker, walkPortScheduleProtocol]) rfl

open RowOutputStack in
/-- The compact evaluator answers a local walk move beneath a suspended tally.
The charge covers the fresh requests and both saved frames. -/
theorem relativeWalkTallyEvaluator_local_move_calls
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K) (owner : TPar → Context m)
    (scopeOwner : ∀ params root, owner (scope.update (params, root)) = root) :
    let T := relativeHere
    let lift := relativeLift
    ∃ B : ℕ, ∀ (waiting : List T.Frame) (z : raw.Z) (a : α)
      {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K},
      scoredWalkQuery q = some r → walkNeedsSelection r = false →
      ∀ (word x : ℕ) (memory : C) (W fuel : ℕ) (AnswerOk : WalkTallyTopReply K → Prop),
      let source := lift.waiting waiting
      let params := walkTallyParams e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore source a
      let reply := walkGraphReply p rounds N (replayRoot rounds depth (owner params))
        capacity keep exposed motion F a r x
      let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore z
      let charge := B * ((raw.enc z).length + (encScoredWalkQuery K q).length + 2)
      charge ≤ W → charge ≤ fuel →
      (encMotionState ec (word, x, memory)).length ≤ W →
      (encMotionState ec (word, reply.2, memory)).length ≤ W →
      AnswerOk (.inr reply.1) → AnswerOk (walkTallyLift (scoredWalkAnswer reply.1)) →
      ∃ remaining, (T.encFrame (lift.frame frame)).length + 1 + remaining ≤ fuel ∧
        Calls T.body T.encFrame (encMotionState ec) a W (lift.frame frame :: waiting)
          (((.inl (walkTallyRequest e q), none), none), (word, x, memory)) remaining
          (walkTallyLift (scoredWalkAnswer reply.1), (word, reply.2, memory)) AnswerOk := by
  intro T lift
  let P := evaluatorHere
  obtain ⟨A, bounds⟩ := walkTallyEvaluator_motion_charge e ec F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect
    place hplace hplaceBound scope unitScore
  refine ⟨lift.factor * (A + 3), ?_⟩
  intro waiting z a q r decoded isLocal word x memory W fuel AnswerOk source params reply frame
    charge width enough live out walkOk scoredOk
  let budget := (raw.enc z).length + (encScoredWalkQuery K q).length + 1
  let ask := walkTallyRequest e q
  let target : WalkCall (WalkTallyRequest e K) K := .inr (.inl r)
  let adapter := walkAdapter ask
  have room := bounds z budget decoded le_rfl
  change (P.encFrame frame).length + 1 + ((P.encFrame adapter).length + 1) +
    2 * (etq target).length ≤ A * (budget + 1) at room
  have freshSize (req : WalkCall (WalkTallyRequest e K) K) :
      (P.encFrame (req, none)).length = 2 * (etq req).length + 1 := by
    change (encPair etq (encOption P.encZ) (req, none)).length = _
    rw [length_encPair, encOption_none]
    rfl
  have adapterSize := length_scoredWalkFrame ordinaryHere (rowContext ∘ Prod.fst ∘ Prod.fst)
    (walkTallyReplayContext_space e rowContext hcontext) (Prod.snd ∘ Prod.snd ∘ Prod.fst)
    (walkTallyMotionSite_space e) (walkTallyOrdinalCall e) (walkTallyOrdinalCall_space e)
    walkTallyOrdinalReply walkTallyOrdinalReply_space walkExposure p rounds capacity N depth F
    hN hdepth walkTallyScored walkTallyScored_space walkTallyEmbed walkTallyEmbed_space ask
  have askFit : (P.encFrame (ask, none)).length + 1 ≤ A * (budget + 1) := by
    rw [freshSize]
    change (P.encFrame adapter).length = 2 * (etq ask).length + _ + 3 at adapterSize
    omega
  have targetFit : (P.encFrame (target, none)).length + 1 ≤ (A + 3) * (budget + 1) := by
    rw [freshSize, Nat.add_mul]
    have overhead := Nat.le_mul_of_pos_right 3 (Nat.succ_pos budget)
    omega
  have paid : lift.factor * (A * (budget + 1)) ≤ charge := by
    change lift.factor * (A * (budget + 1)) ≤ (lift.factor * (A + 3)) * (budget + 1)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have asks : (T.encFrame (lift.frame (ask, none))).length ≤ W :=
    (Nat.le_succ _).trans ((lift.charge _).trans ((Nat.mul_le_mul_left _ askFit).trans
      (paid.trans width)))
  have child : (T.encFrame (lift.frame (target, none))).length ≤ W := by
    exact (Nat.le_succ _).trans ((lift.charge _).trans ((Nat.mul_le_mul_left _ targetFit).trans
      (by rw [← Nat.mul_assoc]; exact width)))
  have saved : (T.encFrame (lift.frame frame)).length + 1 +
      ((T.encFrame (lift.frame adapter)).length + 1) ≤ charge := by
    refine (Nat.add_le_add (lift.charge _) (lift.charge _)).trans ?_
    rw [← Nat.mul_add]
    exact (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans room)).trans paid
  have adapterRoom : (T.encFrame (lift.frame adapter)).length ≤ W := by omega
  have admitted (req : WalkCall (WalkTallyRequest e K) K) (different : req ≠ (portWire).read) :
      lift.admits req :=
    (PortSchedule.forwarding_admits P portWire e portLimit numericCap numericCapSpace
      portOwner portOwnerSpace req).2 different
  have askAllowed := admitted ask (by simp [ask, walkTallyRequest, walkPortScheduleProtocol])
  have targetAllowed := admitted target (by simp [target, walkPortScheduleProtocol])
  have run := walkTallyEvaluator_local_move_calls e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
    hplaceBound scope unitScore lift keep exposed motion owner scopeOwner z decoded isLocal
    waiting a word x memory W AnswerOk askAllowed targetAllowed asks adapterRoom child live out
    walkOk scoredOk
  refine ⟨(T.encFrame (lift.frame adapter)).length + 1, saved.trans enough, ?_⟩
  have fresh := PortSchedule.forwarding_fresh P portWire e portLimit numericCap numericCapSpace
    portOwner portOwnerSpace ask
  change lift.frame (ask, none) = (.inl ask, none) at fresh
  rw [← fresh]
  exact run

open ScoreTerminalTour in
/-- A live probe on the relative stack supplies the same selected port, score
node, and digit place as its underlying walk tally. Numeric frames are erased
before computing the original address. -/
theorem relativeWalkTallyEvaluator_digit_parameters (waiting : List (relativeHere).Frame)
    (z : raw.Z) (a : α) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params)
    (port : Fin K) (word offset : ℕ) {visit : KeptVisitInput} :
    let P := evaluatorHere
    let lift := relativeLift
    let history := lift.waiting waiting
    let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
      hplaceBound scope unitScore z
    let tally := P.par ((walkTallyEntry e, history), a)
    let owner := rowContext tally.2.ordinary.1.1
    let t := place tally.2.ordinary.2.1.1
    let node := if ScoreStack.scoreOwner owner then unitScore else none
    owner.query = some visit →
    digitOffset t q word = some (.node (.select (.start port)), offset) →
    ∀ phase : Bool,
      let probe := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore q phase
      portOwner (NumExpr.ScopedSchedule.hostWaiting P (portWire).idle
        (lift.frame probe :: lift.frame frame :: waiting), a) =
        some ⟨node, ⟨port.val, t + 4 - offset⟩⟩ := by
  intro P lift history frame tally owner t node active found phase probe
  have original := walkTallyEvaluator_digit_parameters e ec F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
    hplace hplaceBound scope unitScore history z a q scopePlace port word offset active found phase
  have projection := RowOutputStack.PortSchedule.forwarding_waiting P portWire e portLimit
    numericCap numericCapSpace portOwner portOwnerSpace
    (lift.frame probe :: lift.frame frame :: waiting)
  change lift.waiting (lift.frame probe :: lift.frame frame :: waiting) = _ at projection
  rw [← projection, lift.push, lift.push]
  exact original

open RowOutputStack in
/-- The scored walk's compact reader executes the live-word guard and the
relative arithmetic at its replayed port. Lower row reads run above the same
projected host history as the original numeric start. -/
theorem relativeWalkTallyEvaluator_digit_calls :
    let T := relativeHere
    let history (waiting : List T.Frame) :=
      NumExpr.ScopedSchedule.hostWaiting (evaluatorHere) (portWire).idle waiting
    ∃ coefficient : ℕ, ∀ (waiting : List T.Frame) (a : α) (s : ℕ × ℕ × C)
      (original : NumericEntry e) (read : RowOutputInput → ℕ → Dig)
      (W reserve : ℕ) (AnswerOk : WalkTallyTopReply K → Prop),
      let ctx := (replayNumeric (numericCap a) original []).numeric
      let request : WalkCall (WalkTallyRequest e K) K ⊕
          (e.ScheduledNode ⊕ Option e.RelativeOperandCall) := .inl (portWire).read
      let enc := encPortScheduleRequest etq e
      let charge := 2 * (enc request).length + 2 * Nat.card T.κ + 5
      let start := Sum.inr (Sum.inl (entryNode original))
      let budget := PortSchedule.arithmeticFuel (eq := etq) e start ctx coefficient + reserve
      let result : Bool ⊕ Dig := if s.1 = 0 then
        .inr (if original.position.ordinal < portLimit then ctx.dig read else zeroDig)
        else .inl false
      let Stable (fs : List T.Frame) := history fs = ((portWire).read, none) :: history waiting
      portOwner (history waiting, a) = some original →
      original.position.place + e.height * NumExpr.gapBound e ≤ numericCap a →
      base.kind (.inr (.inl ())) = none →
      (∀ callers, base.leaf ((((.inr (.inl ()), callers), s), a)) =
        (.inl (.inr (.inl (decide (s.1 = 0)))), s)) →
      charge ≤ W → budget ≤ W →
      (T.encFrame (.inl (portWire).guard, none)).length ≤ W →
      (encMotionState ec s).length ≤ W →
      AnswerOk (.inl (.inl (.inr (.inl (.inr (.inl (decide (s.1 = 0)))))))) →
      AnswerOk ((portWire).encodeRead result) → (∀ d, AnswerOk ((portWire).encodeDigit d)) →
      PortSchedule.LeafCalls (evaluatorHere) portWire e portLimit numericCap numericCapSpace
        portOwner portOwnerSpace a s original.position.ordinal read W reserve coefficient
        AnswerOk Stable →
      Calls T.body T.encFrame (encMotionState ec) a W waiting (((request, none), none), s)
        (charge + budget) ((portWire).encodeRead result, s) AnswerOk := by
  intro T history
  obtain ⟨coefficient, captures⟩ := PortSchedule.configured_calls (evaluatorHere) portWire e
    portLimit numericCap numericCapSpace portOwner portOwnerSpace
  refine ⟨coefficient, ?_⟩
  intro waiting a s original read W reserve AnswerOk ctx request enc charge start budget result
    Stable found room guardKind guardReply chargeRoom budgetRoom guardRoom stateRoom
    guardOk outputOk digitOk leaves
  let reply : WalkTallyTopReply K :=
    .inl (.inl (.inr (.inl (.inr (.inl (decide (s.1 = 0)))))))
  have codec : (portWire).decodeRead reply = some (.inl (decide (s.1 = 0))) := rfl
  have resultEq : (if decide (s.1 = 0) then
      Sum.inr (if original.position.ordinal < portLimit then ctx.dig read else zeroDig)
      else Sum.inl false) = result := by
    simp only [decide_eq_true_eq, result]
  have call := captures a waiting s original read (decide (s.1 = 0)) reply W reserve AnswerOk Stable
    found room chargeRoom budgetRoom stateRoom codec
    (by rw [resultEq]; exact outputOk) digitOk ?_ (fun _ _ => rfl) (fun _ _ _ _ h => h) leaves
  · rw [resultEq] at call
    exact call
  · intro z _
    let P := evaluatorHere
    let readTag := PortSchedule.readKind P portWire e portLimit numericCap numericCapSpace
      portOwner portOwnerSpace
    let above : List T.Frame := (request, some ⟨readTag, z⟩) :: waiting
    obtain ⟨selected, leaf⟩ := walkTallyEvaluator_live_guard e ec F base rowContext hcontext
      forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
      hselect place hplace hplaceBound scope unitScore (history above) a s guardKind guardReply
    exact PortSchedule.host_leaf_calls P portWire e portLimit numericCap numericCapSpace
      portOwner portOwnerSpace a above (portWire).guard s (reply, s) W AnswerOk
      (by intro eq; cases eq) selected leaf guardRoom stateRoom guardOk

open ScoreTerminalTour RowOutputStack in
/-- Non-motion score requests on the relative walk evaluator. A live port probe
uses the configured relative reader. The remaining call certificates are for
the lower host reads at the selected arithmetic leaves. -/
theorem relativeWalkTallyEvaluator_score_calls {M R ι : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (streams : ℕ × C → RetentionInputDigits ι) (positions : ℕ × C → ℕ → Option ι)
    (scopePlace : ∀ params root, place (scope.update (params, root)) = place params) :
    let P := evaluatorHere
    let T := relativeHere
    let lift := relativeLift
    let enc := encPortScheduleRequest etq e
    ∃ coefficient : ℕ, ∀ (waiting : List T.Frame) (z : raw.Z) (a : α)
      (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
      (W fuel : ℕ) (AnswerOk : WalkTallyTopReply K → Prop) (visit : KeptVisitInput),
      let history := lift.waiting waiting
      let tally := P.par ((walkTallyEntry e, history), a)
      let params := tally.2.ordinary.2.1.1
      let owner := rowContext tally.2.ordinary.1.1
      let frame := walkTallyFrame e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore z
      let saved := walkTallyProbeFrame e ec F base rowContext hcontext forward p rounds capacity N
        depth hN hdepth classify θ b precision raw init hinit select hselect place hplace
        hplaceBound scope unitScore q true
      let ask := walkTallyRequest e q
      let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .guard))))
      let digitWaiting := lift.frame saved :: lift.frame frame :: waiting
      let out := ScoreTerminalTour.reply motion (place params) read move q s
      let credit := lift.factor * (2 * (encScoredWalkQuery K q).length + 2 * Nat.card P.κ + 15)
      let wordGuard : WalkTallyTopReply K := .inl (.inl (.inr (.inl (.inr (.inl true)))))
      let readCharge := 2 * (enc (.inl (portWire).read)).length + 2 * Nat.card T.κ + 5
      let portHistory (fs : List T.Frame) :=
        NumExpr.ScopedSchedule.hostWaiting P (portWire).idle fs
      let Stable (fs : List T.Frame) := portHistory fs = ((portWire).read, none) ::
        portHistory digitWaiting
      owner.query = some visit → scoredWalkQuery q = none →
      base.kind (.inr (.inl ())) = none →
      (∀ callers, base.leaf ((((.inr (.inl ()), callers), s), a)) =
        (.inl (.inr (.inl (decide (s.1 = 0)))), s)) →
      max credit (T.encFrame (lift.frame (guard, none))).length ≤ W →
      (T.encFrame (.inl (portWire).guard, none)).length ≤ W →
      (encMotionState ec s).length ≤ W → (encMotionState ec out.2).length ≤ W →
      AnswerOk wordGuard → AnswerOk (walkTallyLift out.1) →
      (∀ d, AnswerOk ((portWire).encodeDigit d) ∧ AnswerOk ((portWire).encodeRead (.inr d))) →
      (usesProbe q → credit ≤ fuel ∧
        AnswerOk (.inl (.inl (.inl ((RoutedTally.scoreProbeCallback place
          (fun _ _ _ _ => zeroDig) walkLocalReply params q .guard s).1))))) →
      (∀ origin offset, digitOffset (place params) q s.1 = some (origin, offset) →
        ∃ (port : Fin K) (reserve : ℕ),
          origin = .node (.select (.start port)) ∧
          let node := if ScoreStack.scoreOwner owner then unitScore else none
          let entry : NumericEntry e := ⟨node, ⟨port.val, place params + 4 - offset⟩⟩
          let ctx := (replayNumeric (numericCap a) entry []).numeric
          let pos := positions s.2
          let stream := streams s.2
          let input := stream.rowOutputOperand pos capacity portLimit (pos port.val)
          let budget := PortSchedule.arithmeticFuel (eq := etq) e
            (.inr (.inl (entryNode entry))) ctx coefficient + reserve
          entry.position.place + e.height * NumExpr.gapBound e ≤ numericCap a ∧
          readCharge ≤ W ∧ budget ≤ W ∧
          readCharge + budget ≤ fuel - credit ∧
          portEntryDigit e capacity port.val entry.position.place stream pos node =
            read origin s.2 entry.position.place ∧
          PortSchedule.LeafCalls P portWire e portLimit numericCap numericCapSpace portOwner
            portOwnerSpace a s port.val input W reserve coefficient AnswerOk Stable) →
      Calls T.body T.encFrame (encMotionState ec) a W (lift.frame frame :: waiting)
        ((lift.frame (ask, none), none), s) fuel (walkTallyLift out.1, out.2) AnswerOk := by
  intro P T lift enc
  obtain ⟨coefficient, digitCalls⟩ := relativeWalkTallyEvaluator_digit_calls e ec F base rowContext
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit
    select hselect place hplace hplaceBound scope unitScore numericCap numericCapSpace
  refine ⟨coefficient, ?_⟩
  intro waiting z a q s W fuel AnswerOk visit history tally params owner frame saved ask guard
    digitWaiting out credit wordGuard readCharge portHistory Stable active noMotion guardKind
    guardReply room portGuardRoom stateRoom outRoom wordOk outputOk digOk probeOk children
  have admitted (r : WalkCall (WalkTallyRequest e K) K) (ne : r ≠ (portWire).read) :
      lift.admits r :=
    (PortSchedule.forwarding_admits P portWire e portLimit numericCap numericCapSpace
      portOwner portOwnerSpace r).2 ne
  have score := walkTallyEvaluator_score_calls e ec F base rowContext hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision raw init hinit select hselect place
    hplace hplaceBound scope unitScore lift waiting motion marks read move z a q s W fuel noMotion
    scopePlace AnswerOk
  apply score (admitted ask (by simp [ask, walkTallyRequest, walkPortScheduleProtocol]))
    room stateRoom outRoom outputOk
    (fun pr => ⟨admitted guard (by simp [guard, walkPortScheduleProtocol]), probeOk pr⟩)
  intro origin offset found
  obtain ⟨port, reserve, rfl, capRoom, frameRoom, numericRoom, pay, value, leaves⟩ :=
    children origin offset found
  let node := if ScoreStack.scoreOwner owner then unitScore else none
  let entry : NumericEntry e := ⟨node, ⟨port.val, place params + 4 - offset⟩⟩
  let input := (streams s.2).rowOutputOperand (positions s.2) capacity portLimit
    (positions s.2 port.val)
  have selected := relativeWalkTallyEvaluator_digit_parameters e ec F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
    hselect place hplace hplaceBound scope unitScore numericCap numericCapSpace waiting z a q
    scopePlace port s.1 offset active found true
  have clear := digitOffset_zero found
  have guardOk : AnswerOk (.inl (.inl (.inr (.inl (.inr (.inl (decide (s.1 = 0)))))))) := by
    simpa only [clear, decide_true] using wordOk
  have resultOk : AnswerOk ((portWire).encodeRead (if s.1 = 0 then
      .inr (if port.val < portLimit then (replayNumeric (numericCap a) entry []).numeric.dig input
        else zeroDig) else .inl false)) := by
    rw [ite_eq_left clear]
    exact (digOk _).2
  have ran := digitCalls digitWaiting a s entry input W reserve AnswerOk selected capRoom
    guardKind guardReply frameRoom numericRoom portGuardRoom stateRoom guardOk resultOk
    (fun d => (digOk d).1) leaves
  have fresh := PortSchedule.forwarding_fresh P portWire e portLimit numericCap numericCapSpace
    portOwner portOwnerSpace (portWire).read
  change lift.frame ((portWire).read, none) = (.inl (portWire).read, none) at fresh
  let expected := read (.node (.select (.start port))) s.2 (place params + 4 - offset)
  have digit : (if entry.position.ordinal < portLimit then
      (replayNumeric (numericCap a) entry []).numeric.dig input else zeroDig) = expected := by
    have recovered := replayNumeric_nil_dig (streams s.2) (positions s.2) (numericCap a)
      capacity portLimit entry capRoom
    change (replayNumeric (numericCap a) entry []).numeric.dig input = _ at recovered
    rw [recovered]
    exact value
  change Calls T.body T.encFrame (encMotionState ec) a W digitWaiting
    ((lift.frame ((portWire).read, none), none), s) (fuel - credit)
    ((portWire).encodeRead (.inr expected), s) AnswerOk
  rw [fresh]
  have result := ran.weaken_budget pay
  rw [ite_eq_left clear, digit] at result
  exact result

end RelativePortRead

end WalkTallyEntry

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
