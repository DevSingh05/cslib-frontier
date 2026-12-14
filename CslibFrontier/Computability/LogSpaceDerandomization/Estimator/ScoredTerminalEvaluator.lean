/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTerminalEvaluator
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTally
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTallyEntry
-- The ordinal dispatch proof unfolds the native schedule and the reader tag.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RelativePortSchedule
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTallyEntry
-- The scored evaluator reuses the private product contour helpers and waiting-step lemma.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TerminalEvaluator
-- The scored evaluator unfolds the private walk routes and their charges.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTerminalEvaluator
-- The scored contour reuses the private walk contour encodings and selector bodies.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour
-- The scored routes reuse the private stack frames and selectors of the source stack.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoreStack
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoredTallyStack
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixSum
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorWalkSpace
import all CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard

/-!
# The scored terminal evaluator

The restoring tally saturates one past the column capacity. Existing row call certificates lift
into the combined evaluator with the same replies and shared state. The saved row request
contributes to scoped replay, and each frame pays a fixed overhead for the additional tags.
Source guards are accepted without a call, so guarded motion follows the source graph; exposure
is checked by the walk at its start port, whose arithmetic requests run on the shared evaluator.
The neutral ordinal request keeps all shared registers in place.
The terminal bucket rank uses the shared two-pass controller. A suspended pass
adds its selected precision to the terminal tally history. The native tally reads the row
from the ordinary calls and uses a unary input-dependent bound on its working precision.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma)
open ContributionStack
open ScoreStack (TourScope)

/-- An empty terminal trail replays to its root, as at a root port. -/
theorem terminalReplay_nil {m : ℕ} (p : EstimatorParams) (rounds N : ℕ) (root : Context m) :
    TerminalFrame.replay p rounds N root [] = some root := by
  simp only [TerminalFrame.replay, List.foldr_nil]

variable {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool} {m K : ℕ}
  (base : ProcSystem ea ep eq eb es) (idle : Q)
  (rowContext : Par → Context m)
  (hcontext : ComputableInSpace rowContext ep encContext fun p => (ep p).length)
  (rowCall : OrdinalStack.Request K → Q)
  (hcall : ComputableInSpace rowCall (OrdinalStack.encRequest K) eq
    fun q => (OrdinalStack.encRequest K q).length)
  (rowReply : B → Option (OrdinalStack.Reply K))
  (hreply : ComputableInSpace rowReply eb (encOption (OrdinalStack.encReply K))
    fun b => (eb b).length)
  (motion : MotionBackend eq eb ea es m K) (childGuard : ChildGuardProc eq eb m K)
  (walk capacity N : ℕ) (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

local notation "er" => encCall eq K
local notation "ei" => encStackReply eb K
local notation "param" => encParameters ep m K

namespace ActiveTrail

local notation "ScoredTerminalReply" K:arg =>
  (StackReply
    ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K) K ⊕
    Option (ℕ ⊕ WalkState K))

section ScoredTerminalEvaluator

variable {α Par C : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  (ec : C ↪ List Bool) (e : NumExpr RowOutputInput) {m K : ℕ}
  (F : PairedTimeLayerFamily ea)
  (base : ProcSystem ea ep (ScoreStack.encRequest e K)
    (ScoreStack.encReply K) (encMotionState ec))
  (rowContext : Par → Context m)
  (hcontext : ComputableInSpace rowContext ep encContext fun x => (ep x).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K)
    (ScoreStack.encReply K) m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
      (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

local notation "scoreOrdinary" =>
  withScoredEvaluator ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth
local notation "scoreRequest" => ScoreStack.StackRequest e K
local notation "scoreCall" => scoredOrdinalCall (e := e) (K := K)
local notation "scoreTerminalCall" => WalkCall scoreRequest K
local notation "scoreExpose" => routedRetainedPortExposureProc capacity K classify θ b precision

/-- Add terminal contours to the scored evaluator. Both use the same ordinal
calls and reconstruct their row context from the waiting request stack. -/
def withScoredTerminalEvaluator :
    ProcSystem ea (encWalkParameters (m := m) (K := K) (encParameters ep m K))
      (encWalkCall (ScoreStack.encRequest e K) K)
      (encWalkReply (ScoreStack.encReply K) K) (encMotionState ec) :=
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  withWalkEvaluator scoreOrdinary (rowContext ∘ Prod.fst) owner
    (fun (_, _, site) => site) (snd ep extra).snd'
    scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth

/-- Replacing the leaves of the score and row evaluator replaces only the leaves of the scored
terminal evaluator. -/
theorem withScoredTerminalEvaluator_leafVariant
    {base₁ base₀ : ProcSystem ea ep (ScoreStack.encRequest e K)
      (ScoreStack.encReply K) (encMotionState ec)}
    (hbase : base₁.LeafVariant base₀) :
    (withScoredTerminalEvaluator ec e F base₁ rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision).LeafVariant
    (withScoredTerminalEvaluator ec e F base₀ rowContext hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision) := by
  unfold withScoredTerminalEvaluator
  apply withWalkEvaluator_leafVariant
  exact withScoredEvaluator_leafVariant ec e F hbase rowContext hcontext forward p rounds capacity N
    depth hN hdepth

local notation "scoreTerminal" =>
  withScoredTerminalEvaluator ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision

local notation "scoreTerminalReply" => ScoredTerminalReply K

/-- Lift the scored bucket protocol through the motion and terminal tags. -/
abbrev scoredTerminalRankProtocol (e : NumExpr RowOutputInput) (K : ℕ) :
    ScoreStack.BucketRank.Protocol (encWalkCall (ScoreStack.encRequest e K) K)
      (encWalkReply (ScoreStack.encReply K) K) :=
  ((ScoreStack.BucketRank.scoredProtocol e K).liftLeft
    (encSum (encQuery K) (encFinite (Callback K)))
    (encSum encBool (encMotionPayload K))).liftLeft
      (encSum (encWalkRequest K) (encFinite (ContourCommand K))) (encWalkAnswer K)

/-- Use the same two-pass bucket controller above the scored terminal evaluator.
The rounded bucket word remains in the shared register. -/
noncomputable abbrev withScoredTerminalRank (k : ℕ) (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2) :=
  ScoreStack.BucketRank.routedSystem (scoredTerminalRankProtocol e K) scoreTerminal
    k cap hcap

open ScoreStack.BucketRank in
/-- Each rank pass calls the guarded terminal tally on the same live word and cursor.
Only the pass's precision marker is appended to the ordinary request history. -/
theorem scoredTerminal_rank_pass_calls (k : ℕ) (rank : RankEntry scoreTerminalCall)
    (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (previous : Bool) (a : α)
    (waiting : List (withScoredTerminalRank ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap).Frame) :
    let terminal := scoreTerminal
    let protocol := scoredTerminalRankProtocol e K
    let ranked := withScoredTerminalRank ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    ∀ (savedRank : Option (Σ kind, (ranked.proc kind).Z))
      (s : ℕ × ℕ × C) (out : scoreTerminalReply × ℕ × ℕ × C) (W W' n fuel : ℕ),
      let root : ranked.Frame := (.inr (.inl rank), savedRank)
      let pass := routedPassFrame protocol terminal k cap hcap previous
      let history := routedPassHistory protocol terminal k cap hcap rank previous a waiting
      let factor := 2 * Nat.card ranked.κ + 5
      (∀ u, terminal.kind (.inl (.inl (.inl (.inl (some u))))) = none) →
      factor * (W + 1) ≤ W' →
      (ranked.encFrame pass).length ≤ W' →
      (ranked.encFrame pass).length + 1 + factor * n ≤ fuel →
      (encMotionState ec s).length ≤ W' →
      (encMotionState ec out.2).length ≤ W' →
      ∀ {BaseOk : scoreTerminalReply → Prop}
        {AnswerOk : RoutedReply scoreTerminalReply k → Prop},
      (∀ reply, BaseOk reply → AnswerOk (.inr (.inr reply))) →
      Calls terminal.withRequestTrace.body terminal.encFrame (encMotionState ec) a W
        history (((protocol.tally, none), none), s) n out BaseOk →
      Calls ranked.body ranked.encFrame (encMotionState ec) a W' (root :: waiting)
        (((pass.1, none), none), s) fuel (out.map (Sum.inr ∘ Sum.inr) id) AnswerOk := by
  intro terminal protocol ranked savedRank s out W W' n fuel root pass history factor
    markers hsize hframe hcharge hlive hrest BaseOk AnswerOk liftAnswer run
  rw [terminal.withRequestTrace_body] at run
  refine routed_tally_pass_calls protocol terminal k cap hcap rfl a previous (root :: waiting)
    ?_ ?_ ?_ ?_ hsize hframe hcharge hlive hrest liftAnswer run
  · intro q hq
    rcases q with ((((_ | u) | _) | _) | _) | _ | _
    · rfl
    · exact (hq (markers u)).elim
    all_goals rfl
  · intro q frames
    exact congrArg
      (fun projection => walkEvaluatorParametersAt scoreOrdinary (rowContext ∘ Prod.fst)
        (fun (_, _, site) => site) p rounds N depth projection q a)
      (walkLiftedProjection_erase (m := m) scoreOrdinary scoreCall q frames)
  · intro q frames live
    exact congrArg
      (fun projection => walkEvaluatorLeafAt scoreOrdinary (rowContext ∘ Prod.fst)
        p rounds N depth F projection q live a)
      (walkLiftedProjection_erase (m := m) scoreOrdinary scoreCall q frames)
  · rw [routedHistory_pass]
    let erase (f : terminal.Frame) : terminal.Frame := (f.1, none)
    let marker : terminal.Frame := (protocol.marker (min rank.place (cap a), previous), none)
    let callers : List ranked.Frame := (.inr (.inl rank), none) :: waiting
    let projected := routedWaiting protocol terminal k cap hcap callers
    change projected ++ [marker] = List.map erase (projected ++ [marker])
    symm
    calc
      _ = projected.map erase ++ [marker].map erase := List.map_append
      _ = _ := congrArg₂ List.append
        (routedWaiting_erase protocol terminal k cap hcap callers)
        (show [marker].map erase = [marker] from rfl)

open ScoreStack.BucketRank in
/-- A rank digit uses both restoring terminal tallies, starting and ending with a clear word.
Each tally receives its own precision marker. The controller retains the first residue
while the second scan reuses the word register. The reply bound pays for two routing tags
on terminal replies and a constant for the rank digit and word commands. -/
theorem scoredTerminal_rank_calls_of_counts (k : ℕ) (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (replyBudget : α → ℕ) :
    let terminal := scoreTerminal
    let protocol := scoredTerminalRankProtocol e K
    let ranked := withScoredTerminalRank ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    let request := encRoutedRequest (encWalkCall (ScoreStack.encRequest e K) K)
    let encReply := encWalkReply (ScoreStack.encReply K) K
    ∃ R D : ℕ, ∀ (rank : RankEntry scoreTerminalCall) (a : α) (waiting : List ranked.Frame)
      (bucket : ℕ → ℕ → Fin (k + 1)) (count : Bool → ℕ → Fin (k + 1))
      (s : ℕ × C) (W W' n fuel : ℕ),
      let u := min rank.place (cap a)
      let entry : RoutedRequest scoreTerminalCall := .inr (.inl rank)
      let factor := 2 * Nat.card ranked.κ + 5
      let pass (previous : Bool) := routedPassFrame protocol terminal k cap hcap previous
      let passCharge := max (ranked.encFrame (pass false)).length
        (ranked.encFrame (pass true)).length
      let history (previous : Bool) :=
        routedPassHistory protocol terminal k cap hcap rank previous a waiting
      (∀ j, terminal.kind (.inl (.inl (.inl (.inl (some j))))) = none) →
      (∀ previous q, let v := if previous then u - 1 else u
        0 < q → q ≤ 2 ^ v → count previous q = bucket v q) →
      factor * (W + 1) ≤ W' →
      passCharge ≤ W' →
      2 * (request entry).length + R + 1 ≤ W' →
      2 * (request entry).length + R + (passCharge + 1 + factor * n) ≤ fuel →
      (encMotionState ec (2 ^ u, s)).length ≤ W' →
      (∀ previous q, q ≤ 2 ^ u →
        Calls terminal.withRequestTrace.body terminal.encFrame (encMotionState ec)
          a W (history previous) (((protocol.tally, none), none), q, s) n
          (.inl (.inl (.inl (.inl (some (.inl (count previous q).val))))), q, s)
          (fun v => (encReply v).length ≤ replyBudget a)) →
      Calls ranked.body ranked.encFrame (encMotionState ec) a W' waiting
        (((entry, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => (bucket v q).val) k u), 0, s)
        (fun v => (encRoutedReply encReply k v).length ≤ replyBudget a + D) := by
  intro terminal protocol ranked request encReply
  let encodeCount (n : ℕ) : scoreTerminalReply := .inl (.inl (.inl (.inl (some (.inl n)))))
  have parErase (a : α) (q : scoreTerminalCall) (frames : List terminal.Frame) :
      terminal.par ((q, frames.map fun f => (f.1, none)), a) = terminal.par ((q, frames), a) :=
    congrArg
      (fun projection => walkEvaluatorParametersAt scoreOrdinary (rowContext ∘ Prod.fst)
        (fun (_, _, site) => site) p rounds N depth projection q a)
      (walkLiftedProjection_erase (m := m) scoreOrdinary scoreCall q frames)
  have leafErase (a : α) (q : scoreTerminalCall) (frames : List terminal.Frame) (live : ℕ × ℕ × C) :
      terminal.leaf (((q, frames.map fun f => (f.1, none)), live), a) =
        terminal.leaf (((q, frames), live), a) :=
    congrArg
      (fun projection => walkEvaluatorLeafAt scoreOrdinary (rowContext ∘ Prod.fst)
        p rounds N depth F projection q live a)
      (walkLiftedProjection_erase (m := m) scoreOrdinary scoreCall q frames)
  obtain ⟨R, D, drive⟩ := routed_rank_calls_of_base_counts protocol terminal k cap hcap
    encodeCount (fun _ => rfl) rfl replyBudget parErase leafErase
  refine ⟨R, D, ?_⟩
  intro rank a waiting bucket count s W W' n fuel u entry factor pass passCharge history
    markers hcounts hscale hpass hentry hcost hmax counts
  have keep : ∀ q, terminal.kind q ≠ none → protocol.keep q := by
    intro q hq
    rcases q with ((((_ | u) | _) | _) | _) | _ | _
    · rfl
    · exact (hq (markers u)).elim
    all_goals rfl
  refine drive rank a waiting bucket count s W W' n fuel keep hcounts hscale hpass hentry
    hcost hmax ?_
  intro previous q hq
  have child := counts previous q hq
  rwa [terminal.withRequestTrace_body] at child

/-- The scored evaluator's guarded source query controller. -/
def scoredGuardKind : (scoreOrdinary).κ := by exact Sum.inr Kind.guarded

/-- The scored evaluator's paired move controller. -/
def scoredPairedKind : (scoreOrdinary).κ := by exact Sum.inr Kind.motion

local notation "scoreGuard" =>
  scoredGuardKind ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth
local notation "scorePaired" =>
  scoredPairedKind ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth
local notation "scoreCallEnc" => encCall (ScoreStack.encRequest e K) K

private theorem scoredOrdinary_phase_charges :
    let ordinary := scoreOrdinary
    ∃ G D : ℕ,
      (∀ {q : Query K} {waiting : List ordinary.Frame} {a : α}
        {z : (ordinary.proc scoreGuard).Z} {next : Call scoreRequest K},
        (ordinary.proc scoreGuard).Saves (ordinary.par ((.inr (.inl q), waiting), a)) z next →
        ∃ request : GuardedMotion.Request, next = .inr (.inr (routeCallback q request)) ∧
          ((ordinary.encFrame (.inr (.inl q), some ⟨scoreGuard, z⟩)).length + 1 +
            2 * (scoreCallEnc next).length ≤ 2 * (scoreCallEnc (.inr (.inl q))).length + G) ∧
          (request = .guard → (guardedSource q).isSome = true)) ∧
      (∀ {params : Par × Query K × Option (Context m × Query K)}
        {z : (ordinary.proc scorePaired).Z} (rollback : Bool) {next : Call scoreRequest K},
        (ordinary.proc scorePaired).Saves params z next →
        ∃ tag : ProductVisit.Request K, next = productCall tag ∧
          (ordinary.encFrame (.inr (.inr (if rollback then .undo else .move)),
            some ⟨scorePaired, z⟩)).length + 1 + 2 * (scoreCallEnc next).length ≤ D) := by
  intro ordinary
  let rowIdle := scoreCall (.inr (.inl none))
  let callSpace := scoredOrdinalCall_space e K
  let reply := scoredOrdinalReply (K := K)
  let replySpace := scoredOrdinalReply_space K
  let traversal := backwardOnStack (eq := ScoreStack.encRequest e K)
    (eb := ScoreStack.encReply K) p m K rounds N F.dIn depth hN hdepth
  let backward := backwardPortProc scoreCall callSpace reply replySpace p.walk capacity N traversal
  let motion := scoredBackend ec (productDirectionProc forward backward) F p rounds N depth
    hN hdepth
  let childGuard := (nativeChildGuard (m := m) (K := K) scoreCall callSpace reply replySpace
    p rounds capacity N depth hN hdepth).raw
  obtain ⟨G, guard⟩ := guarded_charge base rowIdle rowContext hcontext scoreCall callSpace
    motion childGuard
  obtain ⟨H, phase⟩ := nativePairedMotion_charge (eq := ScoreStack.encRequest e K)
    (eb := ScoreStack.encReply K) (m := m) p rounds N depth hN hdepth
  obtain ⟨D, paired⟩ := paired_stack_charge base rowIdle rowContext hcontext scoreCall callSpace
    motion childGuard H phase
  refine ⟨G, D, ?_, ?_⟩
  · intro q waiting a z next h
    have native : ∃ request, (GuardedMotion.rawProc K).Saves q z request ∧
        next = .inr (.inr (routeCallback q request)) := h
    obtain ⟨request, save, route⟩ := native
    exact ⟨request, route, (guard h).choose_spec.2, fun isGuard =>
      GuardedMotion.guard_saves (isGuard ▸ save)⟩
  · intro params z rollback next h
    exact paired rollback h

/-- Embed an ordinary controller kind in the scored terminal evaluator. -/
def scoredTerminalOrdinaryKind (k : (scoreOrdinary).κ) : (scoreTerminal).κ := by
  exact Sum.inl k

/-- Select a terminal-specific controller in the scored terminal evaluator. -/
def scoredTerminalControlKind (k : TerminalCallbackKind K) : (scoreTerminal).κ := by
  exact Sum.inr k

local notation "scoreLift" =>
  scoredTerminalOrdinaryKind ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
local notation "scoreControl" =>
  scoredTerminalControlKind ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
local notation "scoreTerminalEnc" => encWalkCall (ScoreStack.encRequest e K) K

/-- The scored terminal root is the normalized ordinary row underneath the
terminal controllers. -/
def scoredTerminalRoot (waiting : List (scoreTerminal).Frame) (a : α) : Context m :=
  replayRoot rounds depth
    (rowContext ((scoreOrdinary).par ((walkProjection (m := m) scoreOrdinary scoreCall
      (.inr (.inl .idle)) (waiting.map Prod.fst)), a)).1)

local notation "scoreRoot" =>
  scoredTerminalRoot ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision

/-- A suspended selector scopes its ordinal calls. Its motion queries already
carry the trail and use the same normalized root as the enclosing contour. -/
theorem scoredTerminalRoot_under_selector (request : WalkRequest K)
    (selector : (scoreTerminal).Frame) (waiting : List (scoreTerminal).Frame) (a : α)
    (tag : selector.1 = .inr (.inl request)) :
    scoreRoot (selector :: waiting) a = scoreRoot waiting a := by
  unfold scoredTerminalRoot
  rw [List.map_cons, tag]
  rfl

/-- On the scored stack, replaying a child request has the same parameters as
entering it with its caller's saved frame. -/
theorem scoredTerminal_replay_cons (a : α) (q : scoreTerminalCall)
    (caller : (scoreTerminal).Frame) (waiting : List (scoreTerminal).Frame) :
    let P := scoreTerminal
    P.withRequestTrace.par ((q, caller :: waiting), a) =
      P.replayRequest a (P.withRequestTrace.par ((caller.1, waiting), a)) q := by
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  exact walkEvaluator_replay_cons scoreOrdinary (rowContext ∘ Prod.fst)
    (budget_comp_linear (g := rowContext) hcontext (fst ep extra))
    (fun (_, _, site) => site) (snd ep extra).snd'
    scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K)
    scoreExpose p rounds capacity N depth F hN hdepth a q caller waiting

/-- A suspended guarded query names the exact source request selected by the
native controller. Its frame and tagged child cost linear space in the query. -/
theorem scoredTerminal_guarded_charge :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ G : ℕ, ∀ (q : Query K) (waiting : List sysHere.Frame) (a : α)
      {z : (sysHere.proc (scoreLift scoreGuard)).Z} {next : scoreTerminalCall},
      let entry : scoreTerminalCall := .inl (.inr (.inl q))
      (sysHere.proc (scoreLift scoreGuard)).Saves (sysHere.par ((entry, waiting), a)) z next →
      ∃ request : GuardedMotion.Request, next = .inl (.inr (.inr (routeCallback q request))) ∧
        ((sysHere.encFrame (entry, some ⟨scoreLift scoreGuard, z⟩)).length + 1 +
          2 * (scoreTerminalEnc next).length ≤ 2 * (scoreTerminalEnc entry).length + G) ∧
        (request = .guard → (guardedSource q).isSome = true) := by
  intro P sysHere
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  let frame := walkEvaluator_lifted_frame_charge scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
  let saves := walkEvaluator_lifted_saves scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
  obtain ⟨G, _, guard, _⟩ := scoredOrdinary_phase_charges ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth
  refine ⟨G + 2 * Nat.card P.κ + 2, ?_⟩
  intro q waiting a z next entry hs
  have native : (P.proc (scoreLift scoreGuard)).Saves (P.par ((entry, waiting), a)) z next := hs
  obtain ⟨child, savedRequest, tagEq⟩ := (saves scoreGuard _ z next).mp native
  let frames := (walkProjection (m := m) scoreOrdinary scoreCall
    entry (waiting.map Prod.fst)).2
  obtain ⟨request, rfl, size, sourceRoute⟩ := guard (waiting := frames) savedRequest
  refine ⟨request, tagEq, ?_, sourceRoute⟩
  rw [tagEq]
  let tag : Call scoreRequest K := .inr (.inr (routeCallback q request))
  have overhead := frame scoreGuard (.inr (.inl q)) z
  have childLen : (scoreTerminalEnc (.inl tag)).length = (scoreCallEnc tag).length + 1 := rfl
  have entryLen : (scoreTerminalEnc entry).length =
      (scoreCallEnc (.inr (.inl q))).length + 1 := rfl
  change (sysHere.encFrame (entry, some ⟨scoreLift scoreGuard, z⟩)).length ≤
    ((scoreOrdinary).encFrame (.inr (.inl q), some ⟨scoreGuard, z⟩)).length +
      2 * Nat.card P.κ + 2 at overhead
  change (sysHere.encFrame (entry, some ⟨scoreLift scoreGuard, z⟩)).length + 1 +
    2 * (scoreTerminalEnc (.inl tag)).length ≤ 2 * (scoreTerminalEnc entry).length + _
  change ((scoreOrdinary).encFrame (.inr (.inl q), some ⟨scoreGuard, z⟩)).length + 1 +
    2 * (scoreCallEnc tag).length ≤ 2 * (scoreCallEnc (.inr (.inl q))).length + G at size
  omega

/-- A guarded source run lifts to the scored request-trace evaluator when
each native callback receives the reply of its original source request. -/
theorem scoredTerminal_guarded_runsTo (q : Query K) (waiting : List (scoreTerminal).Frame)
    (a : α) (model : GuardedMotion.Request → (ℕ × ℕ × C) → (Bool ⊕ Answer K) × ℕ × ℕ × C)
    (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
    (live : ℕ × ℕ × C) (out : Answer K × ℕ × ℕ × C)
    (reply : ∀ r s, oracle (.inl (.inr (.inr (routeCallback q r)))) s =
      (guardedOracle (Q := scoreRequest) model (.inr (.inr (routeCallback q r))) s).map
        Sum.inl id) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (.inr (.inl q))
    let params := sysHere.par ((entry, waiting), a)
    let proc := sysHere.proc (scoreLift scoreGuard)
    (GuardedMotion.rawProc K).RunsTo q model ((GuardedMotion.rawProc K).start q, none) live out →
    proc.RunsTo params oracle (proc.start params, none) live
      (out.map (Sum.inl ∘ motionReply) id) := by
  intro P sysHere entry params proc run
  let rowIdle := scoreCall (.inr (.inl none))
  let callSpace := scoredOrdinalCall_space e K
  let ordinalReply := scoredOrdinalReply (K := K)
  let replySpace := scoredOrdinalReply_space K
  let traversal := backwardOnStack (eq := ScoreStack.encRequest e K)
    (eb := ScoreStack.encReply K) p m K rounds N F.dIn depth hN hdepth
  let backward := backwardPortProc scoreCall callSpace ordinalReply replySpace p.walk capacity N
      traversal
  let motion := scoredBackend ec (productDirectionProc forward backward) F p rounds N depth
    hN hdepth
  let childGuard := (nativeChildGuard (m := m) (K := K) scoreCall callSpace ordinalReply replySpace
    p rounds capacity N depth hN hdepth).raw
  let frames := (walkProjection (m := m) scoreOrdinary scoreCall
    entry (waiting.map Prod.fst)).2
  have ordinaryRun := guarded_runsTo base rowIdle rowContext hcontext scoreCall callSpace
    motion childGuard
    q frames a model live out run
  let lowerReply := guardedOracle (Q := scoreRequest)
    (B := (ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K) model
  let simulated : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C :=
    fun request s => request.elim (fun t => (lowerReply t s).map Sum.inl id)
      (fun _ => (.inr none, s))
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  have lifted := walkEvaluator_lifted_runsTo scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall callSpace ordinalReply replySpace
    scoreExpose p rounds capacity N depth F hN hdepth scoreGuard params.1 lowerReply simulated live
    (out.map motionReply id) ordinaryRun (fun _ _ => rfl)
  have traced : proc.RunsTo params simulated (proc.start params, none) live
      (out.map (Sum.inl ∘ motionReply) id) := P.withRequestTrace_runsTo lifted
  obtain ⟨_, charge⟩ := scoredTerminal_guarded_charge ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision
  refine (traced.congr (Inv := fun _ => True) (fun z next s hs _ => ?_) trivial).1
  obtain ⟨r, rfl, _⟩ := charge q waiting a hs
  exact ⟨(reply r s).symm, trivial⟩

/-- A legal guarded query returns the source graph's transition on the scored stack: its guard
accepts every source, since exposure is tested at the walk's root port. Its callbacks see the
live cursor and retain the other registers. -/
theorem scoredTerminal_guarded_graph_runsTo (q : Query K) (waiting : List (scoreTerminal).Frame)
    (a : α) (M : PairedRowMotion m K)
    (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
    (word cursor : ℕ) (memory : C) :
    let root := scoreRoot waiting a
    let graph := SourceTour.graph p rounds N root M.left M.back F a
    let result := transitionReply graph q cursor
    let model : GuardedMotion.Request → (ℕ × ℕ × C) → (Bool ⊕ Answer K) × ℕ × ℕ × C :=
      fun r (w, x, mem) => (GuardedMotion.oracle graph (fun _ => true) q r x).map id (w, ·, mem)
    let sysHere := (scoreTerminal).withRequestTrace
    let entry : scoreTerminalCall := .inl (.inr (.inl q))
    let params := sysHere.par ((entry, waiting), a)
    let proc := sysHere.proc (scoreLift scoreGuard)
    q.Normalized →
    (∀ k i, q = .pre k (.motion i) → SourceTour.Legal p rounds N F.dIn root k ∧
      Candidate.motion i ∈ graph.cands k) →
    (∀ r s, oracle (.inl (.inr (.inr (routeCallback q r)))) s =
      (guardedOracle (Q := scoreRequest) model (.inr (.inr (routeCallback q r))) s).map
        Sum.inl id) →
    proc.RunsTo params oracle (proc.start params, none) (word, cursor, memory)
      (result.map (Sum.inl ∘ motionReply) (word, ·, memory)) := by
  intro root graph result model sysHere entry params proc normalized legal answers
  have scalar := GuardedMotion.runsTo_guardSteps p rounds N root M F a (fun _ => true)
    (fun _ _ _ => rfl) q cursor normalized legal
  rw [Tour.guardSteps_true] at scalar
  have lifted := scalar.mapState (mapped := model) (fun x => (word, x, memory)) (fun _ _ => rfl)
  exact scoredTerminal_guarded_runsTo ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
    q waiting a model oracle (word, cursor, memory) (result.map id (word, ·, memory)) answers lifted

/-- Paired motion asks only finite product callbacks. On the request-trace
evaluator, the saved frame, delimiter and tagged child request have a uniform charge. -/
theorem scoredTerminal_paired_charge :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ B : ℕ, ∀ (rollback : Bool) (waiting : List sysHere.Frame) (a : α)
      {z : (sysHere.proc (scoreLift scorePaired)).Z} {next : scoreTerminalCall},
      let entry : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
      (sysHere.proc (scoreLift scorePaired)).Saves (sysHere.par ((entry, waiting), a)) z next →
      ∃ tag : ProductVisit.Request K, next = .inl (productCall tag) ∧
        (sysHere.encFrame (entry, some ⟨scoreLift scorePaired, z⟩)).length + 1 +
          2 * (scoreTerminalEnc next).length ≤ B := by
  intro P sysHere
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  let frame := walkEvaluator_lifted_frame_charge scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
  let saves := walkEvaluator_lifted_saves scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
  obtain ⟨_, D, _, paired⟩ := scoredOrdinary_phase_charges ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth
  refine ⟨D + 2 * Nat.card P.κ + 4, ?_⟩
  intro rollback waiting a z next entry hs
  have native : (P.proc (scoreLift scorePaired)).Saves (P.par ((entry, waiting), a)) z next := hs
  obtain ⟨request, savedRequest, tagEq⟩ := (saves scorePaired _ z next).mp native
  obtain ⟨tag, rfl, size⟩ := paired rollback savedRequest
  refine ⟨tag, tagEq, ?_⟩
  rw [tagEq]
  have overhead := frame scorePaired (.inr (.inr (if rollback then .undo else .move))) z
  have requestLen : (scoreTerminalEnc (.inl (productCall tag))).length =
      (scoreCallEnc (productCall tag)).length + 1 := rfl
  change (sysHere.encFrame (entry, some ⟨scoreLift scorePaired, z⟩)).length ≤
    ((scoreOrdinary).encFrame (.inr (.inr (if rollback then .undo else .move)),
      some ⟨scorePaired, z⟩)).length + 2 * Nat.card P.κ + 2 at overhead
  omega

/-- A native paired run lifts to the scored request-trace evaluator. Its
oracle need only agree on the product callbacks, where the guard restores
the row address from the waiting stack. -/
theorem scoredTerminal_paired_runsTo
    (rollback : Bool) (waiting : List (scoreTerminal).Frame) (a : α)
    (reply : ProductVisit.Request K → (ℕ × ℕ × C) → ProductVisit.Answer K Bool × ℕ × ℕ × C)
    (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
    (live : ℕ × ℕ × C) (out : Answer K × ℕ × ℕ × C)
    (hanswer : ∀ tag s, oracle (.inl (productCall tag)) s =
      (reply tag s).map (Sum.inl ∘ productReply) id) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
    let params := sysHere.par ((entry, waiting), a)
    let proc := sysHere.proc (scoreLift scorePaired)
    let core := SourceTour.PairedStack.motionProc p m K rounds N depth hN hdepth
    let site := params.1.motionSite
    core.raw.RunsTo site reply (core.start site, none) live out →
    proc.RunsTo params oracle (proc.start params, none) live
      (out.map (Sum.inl ∘ motionReply) id) := by
  intro P sysHere entry params proc core site run
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  let eb' := ScoreStack.encReply K
  let lowerReply := productOracle (Q := scoreRequest)
    (B := (ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K) reply
  let model : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C :=
    fun request s => request.elim (fun q => (lowerReply q s).map Sum.inl id)
      (fun _ => (.inr none, s))
  have native := nativePairedMotion_runsTo (eq := ScoreStack.encRequest e K)
    (eb := eb') p rounds N depth hN hdepth site live out reply run
  let program := nativePairedMotion (eq := ScoreStack.encRequest e K)
    (eb := eb') (m := m) (K := K) p rounds N depth hN hdepth
  let prepared := program.comap getSite (snd ep extra).snd'
  have stepRun := native.comap (x' := params.1.ordinary) (snd ep extra).snd'
  have ordinaryRun : ((scoreOrdinary).proc scorePaired).RunsTo params.1.ordinary lowerReply
      (((scoreOrdinary).proc scorePaired).start params.1.ordinary, none) live
      (out.map motionReply id) :=
    RawProc.RunsTo.mapAnswers (p := prepared) (oracle' := lowerReply)
      (decode := some) (encode := motionReply) (hencode := motionReply_space eb' K)
      (hdecode := budget_optionSome (budget_id (.refl _)))
      (c := (prepared.start params.1.ordinary, none)) stepRun (fun _ _ => ⟨rfl, rfl⟩)
  have lifted := walkEvaluator_lifted_runsTo scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
    scorePaired params.1 lowerReply model live (out.map motionReply id) ordinaryRun
    (fun _ _ => rfl)
  have traced : proc.RunsTo params model (proc.start params, none) live
      (out.map (Sum.inl ∘ motionReply) id) := P.withRequestTrace_runsTo lifted
  obtain ⟨_, charge⟩ := scoredTerminal_paired_charge ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  refine (traced.congr (Inv := fun _ => True) (fun z next s hs _ => ?_) trivial).1
  obtain ⟨tag, rfl, _⟩ := charge rollback waiting a hs
  exact ⟨(hanswer tag s).symm, trivial⟩

/-- A scored paired phase realizes the source graph edge at its replayed site.
The product oracle changes only the cursor in the common shared state. -/
theorem scoredTerminal_paired_graph_runsTo
    (rollback direction : Bool) (waiting : List (scoreTerminal).Frame) (a : α)
    (M : PairedRowMotion m K) (root : Context m) (origin : ExactOrigin)
    (ports : List (Option (Fin K))) (incoming : Fin K) (word cursor : ℕ) (memory : C)
    (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
    (henv : root.ValidEnvironment) (hgroup : root.ValidGroup)
    (hkind : ∀ r ∈ root.row, r.task.kind.depth rounds ≤ depth) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
    let params := sysHere.par ((entry, waiting), a)
    let proc := sysHere.proc (scoreLift scorePaired)
    let q : Query K := if direction then .step (.source origin (some incoming :: ports))
      else .pre (atSource origin ports) (.entry (some incoming))
    let reply := pairedReply p rounds N M (pairedRequest p rounds N root q)
    let graph := SourceTour.oracle p rounds N root M.left M.back F a q cursor
    params.1.motionSite = some (root, q) →
    (∀ tag w x mem, oracle (.inl (productCall tag)) (w, x, mem) =
      (reply tag x).map (Sum.inl ∘ productReply) (w, ·, mem)) →
    proc.RunsTo params oracle (proc.start params, none) (word, cursor, memory)
      (graph.map (Sum.inl ∘ motionReply) (word, ·, memory)) := by
  intro P sysHere entry params proc q reply graph site answer
  let shared (s : ℕ × ℕ × C) (tag : ProductVisit.Request K) :=
    (reply tag s.2.1).map id (s.1, ·, s.2.2)
  have scalar := PairedStack.motionProc_runsTo p rounds N depth F a M root origin ports incoming
    direction cursor hN hdepth henv hgroup hkind
  have lifted := RawProc.RunsTo.mapState (mapped := fun tag s => shared s tag)
    (fun x => (word, x, memory)) scalar (fun _ _ => rfl)
  have exactReply (tag : ProductVisit.Request K) (s : ℕ × ℕ × C) :
      oracle (.inl (productCall tag)) s = (shared s tag).map (Sum.inl ∘ productReply) id := by
    obtain ⟨w, x, mem⟩ := s
    exact answer tag w x mem
  apply scoredTerminal_paired_runsTo ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
    rollback waiting a (fun tag s => shared s tag) oracle (word, cursor, memory)
    (graph.map id (word, ·, memory)) exactReply
  let core := PairedStack.motionProc p m K rounds N depth hN hdepth
  change core.raw.RunsTo params.1.motionSite _ (core.start params.1.motionSite, none) _ _
  rw [site]
  exact lifted

/-- The scored evaluator's child ordinal and exposure controllers. -/
def scoredOrdinalGuardKind (outer : Bool) : (scoreOrdinary).κ :=
  .inr (if outer then Kind.exposure else Kind.childGuard)

local notation "scoreOrdinalGuard" =>
  scoredOrdinalGuardKind ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth
local notation "scoreBaseReply" =>
  ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K)
local notation "scoreOrdinalTag" => (fun r => (Sum.inl (Sum.inl (scoreCall r)) :
  scoreTerminalCall))

private def scoredOrdinalBaseModel
    (model : OrdinalStack.Request K → (ℕ × ℕ × C) →
      OrdinalStack.Reply K × ℕ × ℕ × C) :
    scoreRequest → (ℕ × ℕ × C) → scoreBaseReply × ℕ × ℕ × C
  | .inr (.inr (.inl r)), s => (model r s).map Sum.inr id
  | _, s => (.inl (.inr (.inl false)), s)

/-- Interpret scored ordinal requests with their ordinal replies and shared
registers. Other request tags need not be answered by an ordinal callback. -/
def scoredTerminalOrdinalOracle
    (model : OrdinalStack.Request K → (ℕ × ℕ × C) →
      OrdinalStack.Reply K × ℕ × ℕ × C) :
    scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C
  | .inl r, s =>
    (exposureOracle (scoredOrdinalBaseModel (e := e) (K := K) model) r s).map Sum.inl id
  | .inr _, s => (.inr none, s)

/-- Charge the current frame before certifying a child at its remaining budget. -/
private theorem scoredTerminal_calls_at_remaining_budget (entry : scoreTerminalCall)
    (waiting : List (scoreTerminal).Frame) (a : α) (k : (scoreTerminal).κ)
    (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
    (live : ℕ × ℕ × C) (out : scoreTerminalReply × ℕ × ℕ × C)
    (budget W : ℕ)
    (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop) :
    let sysHere := (scoreTerminal).withRequestTrace
    let params := sysHere.par ((entry, waiting), a)
    let proc := sysHere.proc k
    let frame z : sysHere.Frame := (entry, some ⟨k, z⟩)
    let remainder z := budget - ((sysHere.encFrame (frame z)).length + 1)
    sysHere.kind entry = some k →
    proc.RunsTo params oracle (proc.start params, none) live out →
    (sysHere.encFrame (entry, none)).length ≤ W → budget ≤ W →
    (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live → AnswerOk out.1 →
    (∀ z next, proc.Saves params z next →
      (sysHere.encFrame (frame z)).length + 1 + 2 * (scoreTerminalEnc next).length ≤ budget) →
    (∀ z next s, proc.Saves params z next →
      (sysHere.encFrame (next, none)).length ≤ W →
      remainder z ≤ W → Inv s →
      Inv (oracle next s).2 ∧
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (frame z :: waiting) (((next, none), none), s)
          (remainder z) (oracle next s) AnswerOk) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), live) budget out AnswerOk := by
  intro sysHere params proc frame remainder kind run entryBound budgetBound stateBound inv ok
    charge children
  apply sysHere.calls_raw (Inv := Inv) (oracle := oracle) kind rfl run entryBound
    ?_ stateBound ?_ inv ok
  · intro z next hs
    have paid := charge z next hs
    change (sysHere.encFrame (frame z)).length ≤ W
    omega
  · intro z next s hs hinv
    have paid := charge z next hs
    have headLength : (sysHere.encFrame (next, none)).length =
        2 * (scoreTerminalEnc next).length + 1 := by
      change (encPair scoreTerminalEnc (encOption sysHere.encZ) (next, none)).length = _
      rw [length_encPair]
      change 2 * (scoreTerminalEnc next).length + 1 + ((encOption sysHere.encZ) none).length = _
      rw [encOption_none]
      rfl
    have residualFit : remainder z ≤ W := (Nat.sub_le ..).trans budgetBound
    obtain ⟨after, call⟩ := children z next s hs (by omega) residualFit hinv
    refine ⟨after, remainder z, ?_, call⟩
    change (sysHere.encFrame (frame z)).length + 1 + remainder z ≤ budget
    exact Nat.add_sub_of_le (by omega) |>.le

private theorem scoredTerminal_calls_of_budget (entry : scoreTerminalCall)
    (waiting : List (scoreTerminal).Frame) (a : α) (k : (scoreTerminal).κ)
    (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
    (live : ℕ × ℕ × C) (out : scoreTerminalReply × ℕ × ℕ × C)
    (budget W : ℕ) (need : scoreTerminalCall → ℕ)
    (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop) :
    let sysHere := (scoreTerminal).withRequestTrace
    let params := sysHere.par ((entry, waiting), a)
    let proc := sysHere.proc k
    sysHere.kind entry = some k →
    proc.RunsTo params oracle (proc.start params, none) live out →
    (sysHere.encFrame (entry, none)).length ≤ W → budget ≤ W →
    (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live → AnswerOk out.1 →
    (∀ z next, proc.Saves params z next →
      (sysHere.encFrame (entry, some ⟨k, z⟩)).length + 1 +
        2 * (scoreTerminalEnc next).length + need next ≤ budget) →
    (∀ z next s, proc.Saves params z next →
      (sysHere.encFrame (next, none)).length ≤ W →
      2 * (scoreTerminalEnc next).length + need next ≤ W → Inv s →
      Inv (oracle next s).2 ∧
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          ((entry, some ⟨k, z⟩) :: waiting) (((next, none), none), s)
          (2 * (scoreTerminalEnc next).length + need next) (oracle next s) AnswerOk) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), live) budget out AnswerOk := by
  intro sysHere params proc kind run entryBound budgetBound stateBound inv ok charge children
  refine scoredTerminal_calls_at_remaining_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision entry waiting a k oracle live out
    budget W Inv AnswerOk kind run entryBound budgetBound stateBound inv ok ?_ ?_
  · intro z callRequest hs
    have paid := charge z callRequest hs
    change (sysHere.encFrame (entry, some ⟨k, z⟩)).length + 1 +
      2 * (scoreTerminalEnc callRequest).length ≤ budget
    omega
  · intro z callRequest s hs headBound remainderBound good
    have paid := charge z callRequest hs
    obtain ⟨after, called⟩ := children z callRequest s hs headBound (by omega) good
    refine ⟨after, called.weaken_budget ?_⟩
    apply Nat.le_sub_of_add_le
    exact (le_of_eq (by ring)).trans paid

/-- The scored exposure callback accepts at once: its lifted controller answers `true`
without a call and keeps the registers. -/
theorem scoredTerminal_exposure_calls (waiting : List (scoreTerminal).Frame) (a : α)
    (s : ℕ × ℕ × C) (budget W : ℕ) (AnswerOk : scoreTerminalReply → Prop) :
    let sysHere := (scoreTerminal).withRequestTrace
    let entry : scoreTerminalCall := .inl (.inr (.inr .exposure))
    (sysHere.encFrame (entry, none)).length ≤ W → budget ≤ W →
    ((encMotionState ec) s).length ≤ W → AnswerOk (.inl (.inr (.inl true))) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), s) budget (.inl (.inr (.inl true)), s) AnswerOk := by
  intro sysHere entry entryBound budgetBound stateBound ok
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  let hcall := scoredOrdinalCall_space e K
  let hreply := scoredOrdinalReply_space K
  let rowIdle := scoreCall (.inr (.inl none))
  let traversal := backwardOnStack (eq := ScoreStack.encRequest e K)
    (eb := ScoreStack.encReply K) p m K rounds N F.dIn depth hN hdepth
  let backward := backwardPortProc scoreCall hcall scoredOrdinalReply hreply p.walk capacity N
      traversal
  let motion := scoredBackend ec (productDirectionProc forward backward) F p rounds N depth
    hN hdepth
  let childGuard := (nativeChildGuard (m := m) (K := K) scoreCall hcall scoredOrdinalReply hreply
    p rounds capacity N depth hN hdepth).raw
  let k := scoreOrdinalGuard true
  let params := sysHere.par ((entry, waiting), a)
  let lower : Call scoreRequest K → (ℕ × ℕ × C) → StackReply scoreBaseReply K × ℕ × ℕ × C :=
    fun _ live => (motionReply none, live)
  let oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C :=
    fun q live => q.elim (fun t => (lower t live).map Sum.inl id) (fun _ => (.inr none, live))
  let frames := (walkProjection (m := m) scoreOrdinary scoreCall
    entry (waiting.map Prod.fst)).2
  have native := exposure_runsTo base rowIdle rowContext hcontext scoreCall hcall motion
    childGuard frames a lower s
  have lifted := walkEvaluator_lifted_runsTo scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall hcall scoredOrdinalReply hreply scoreExpose
    p rounds capacity N depth F hN hdepth k params.1 lower oracle s (.inr (.inl true), s)
    native (fun _ _ => rfl)
  have run := (scoreTerminal).withRequestTrace_runsTo (k := scoreLift k) (params := params)
    lifted
  have never (z : (sysHere.proc (scoreLift k)).Z) (next : scoreTerminalCall) :
      ¬ (sysHere.proc (scoreLift k)).Saves params z next := by
    intro hs
    obtain ⟨child, proof, _⟩ := (walkEvaluator_lifted_saves scoreOrdinary
      (rowContext ∘ Prod.fst) owner getSite (snd ep extra).snd' scoreCall hcall
      scoredOrdinalReply hreply scoreExpose p rounds capacity N depth F hN hdepth
      k params.1 z next).mp hs
    exact exposure_not_saves base rowIdle rowContext hcontext scoreCall hcall motion childGuard
      proof
  refine scoredTerminal_calls_of_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision entry waiting a (scoreLift k)
    oracle s _ budget W (fun _ => 0) (· = s) AnswerOk rfl run entryBound budgetBound
    (fun _ same => same ▸ stateBound) rfl ok ?_ ?_
  · intro z next hs
    exact absurd hs (never z next)
  · intro z next live hs
    exact absurd hs (never z next)

/-- Execute a guarded source query from certified callbacks on the scored
stack. Each child inherits the live registers and is charged to the same budget. -/
theorem scoredTerminal_guarded_calls :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ G : ℕ, ∀ (q : Query K) (waiting : List sysHere.Frame) (a : α)
      (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
      (live : ℕ × ℕ × C) (out : scoreTerminalReply × ℕ × ℕ × C)
      (fuel W : ℕ) (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inl (.inr (.inl q))
      let params := sysHere.par ((entry, waiting), a)
      let proc := sysHere.proc (scoreLift scoreGuard)
      let allowance := 2 * (scoreTerminalEnc entry).length + G
      proc.RunsTo params oracle (proc.start params, none) live out →
      (sysHere.encFrame (entry, none)).length ≤ W → allowance + fuel ≤ W →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live → AnswerOk out.1 →
      (∀ z r s,
        let next : scoreTerminalCall := .inl (.inr (.inr (routeCallback q r)))
        proc.Saves params z next → (r = .guard → (guardedSource q).isSome = true) →
        (sysHere.encFrame (next, none)).length ≤ W →
        2 * (scoreTerminalEnc next).length + fuel ≤ W → Inv s →
        Inv (oracle next s).2 ∧
          Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
            ((entry, some ⟨scoreLift scoreGuard, z⟩) :: waiting) (((next, none), none), s)
            (2 * (scoreTerminalEnc next).length + fuel) (oracle next s) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
        (((entry, none), none), live) (allowance + fuel) out AnswerOk := by
  intro P sysHere
  obtain ⟨G, charge⟩ := scoredTerminal_guarded_charge ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨G, ?_⟩
  intro q waiting a oracle live out fuel W Inv AnswerOk entry params proc allowance
    run entryBound budgetBound stateBound inv ok children
  refine scoredTerminal_calls_of_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision entry waiting a
        (scoreLift scoreGuard)
    oracle live out (allowance + fuel) W (fun _ => fuel) Inv AnswerOk rfl
    run entryBound budgetBound stateBound inv ok ?_ ?_
  · intro z next hs
    have paid : (sysHere.encFrame (entry, some ⟨scoreLift scoreGuard, z⟩)).length + 1 +
        2 * (scoreTerminalEnc next).length ≤ allowance := (charge q waiting a hs).choose_spec.2.1
    simpa only using Nat.add_le_add_right paid fuel
  · intro z next s hs frameBound childBound hinv
    obtain ⟨request, rfl, _, sourced⟩ := charge q waiting a hs
    exact children z request s hs sourced frameBound childBound hinv

/-- Execute paired motion with certified product callbacks on the same stack.
The local frame charge is independent of the remaining row clock. -/
theorem scoredTerminal_paired_calls :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ B : ℕ, ∀ (rollback : Bool) (waiting : List sysHere.Frame) (a : α)
      (oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C)
      (live : ℕ × ℕ × C) (out : scoreTerminalReply × ℕ × ℕ × C)
      (fuel W : ℕ) (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
      let params := sysHere.par ((entry, waiting), a)
      let proc := sysHere.proc (scoreLift scorePaired)
      proc.RunsTo params oracle (proc.start params, none) live out →
      (sysHere.encFrame (entry, none)).length ≤ W → B + fuel ≤ W →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live →
      AnswerOk out.1 →
      (∀ z tag s, (sysHere.proc (scoreLift scorePaired)).Saves params z
          (.inl (productCall tag)) →
        (sysHere.encFrame (.inl (productCall tag), none)).length ≤ W →
        2 * (scoreTerminalEnc (.inl (productCall tag))).length + fuel ≤ W → Inv s →
        Inv (oracle (.inl (productCall tag)) s).2 ∧
          Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
            ((entry, some ⟨scoreLift scorePaired, z⟩) :: waiting)
            (((.inl (productCall tag), none), none), s)
            (2 * (scoreTerminalEnc (.inl (productCall tag))).length + fuel)
            (oracle (.inl (productCall tag)) s) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
        (((entry, none), none), live) (B + fuel) out AnswerOk := by
  intro P sysHere
  obtain ⟨B, charge⟩ := scoredTerminal_paired_charge ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨B, ?_⟩
  intro rollback waiting a oracle live out fuel W Inv AnswerOk entry params proc
    run entryBound budgetBound stateBound inv ok children
  have kind : sysHere.kind entry = some (scoreLift scorePaired) := by
    cases rollback <;> rfl
  refine scoredTerminal_calls_of_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision entry waiting a
        (scoreLift scorePaired)
    oracle live out (B + fuel) W (fun _ => fuel) Inv AnswerOk kind
    run entryBound budgetBound stateBound inv ok ?_ ?_
  · intro z next hs
    have paid : (sysHere.encFrame (entry, some ⟨scoreLift scorePaired, z⟩)).length + 1 +
        2 * (scoreTerminalEnc next).length ≤ B := (charge rollback waiting a hs).choose_spec.2
    simpa only using Nat.add_le_add_right paid fuel
  · intro z next s hs frameBound childBound hinv
    obtain ⟨tag, rfl, _⟩ := charge rollback waiting a hs
    exact children z tag s hs frameBound childBound hinv

/-- Local movement and rollback are direct leaves on the scored stack.
They realize the source transition and preserve the word and catalytic registers. -/
theorem scoredTerminal_local_graph_calls (q : Query K) (r : GuardedMotion.Request)
    (rollback : Bool) (waiting : List (scoreTerminal).Frame) (a : α)
    (fg : (scoreTerminal).Frame) (M : PairedRowMotion m K)
    (word cursor : ℕ) (memory : C) (W fuel : ℕ) (AnswerOk : scoreTerminalReply → Prop) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let root := scoreRoot waiting a
    let movement : GuardedMotion.Request := if rollback then .undo else .move
    let tag : Callback K := if rollback then .localUndo else .localMove
    let entry : scoreTerminalCall := .inl (.inr (.inr tag))
    let request := motionQuery q movement
    let live := (word, cursor, memory)
    let result := request.elim (none, cursor) fun query =>
      SourceTour.oracle p rounds N root M.left M.back F a query cursor
    let out := result.map (Sum.inl ∘ motionReply) (word, ·, memory)
    fg.1 = .inl (.inr (.inl q)) →
    (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
    routeCallback q r = tag →
    (sysHere.encFrame (entry, none)).length ≤ W →
    ((encMotionState ec) live).length ≤ W → AnswerOk out.1 →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W (fg :: waiting)
      (((entry, none), none), live) fuel out AnswerOk := by
  intro P sysHere root movement tag entry request live result out guardTag fixed route
    entryBound stateBound ok
  have moveTag : r = movement := by
    rw [← routeCallback_request q r, route]
    cases rollback <;> rfl
  have localAddress : request.bind pairedAddress = none := by
    cases paired : request.bind pairedAddress with
    | none => rfl
    | some addr =>
      exfalso
      have present : (request.bind pairedAddress).isSome = true := by simp [paired]
      rw [moveTag] at route
      have changed : routeCallback q movement = if rollback then .undo else .move := by
        change chooseCallback (movement, (request.bind pairedAddress).isSome) = _
        rw [present]
        cases rollback <;> rfl
      rw [changed] at route
      change (if rollback then Callback.undo else .move) =
        (if rollback then .localUndo else .localMove) at route
      cases rollback <;> simp at route
  have callbackSite : (P.par ((entry, fg :: waiting), a)).motionSite =
      request.map (root, ·) := by
    let raw := (P.par ((.inr (.inl .idle), waiting), a)).contour.1
    change ((scoreOrdinary).par ((walkProjection (m := m) scoreOrdinary scoreCall
      entry ((fg :: waiting).map Prod.fst)), a)).2.2 = _
    rw [List.map_cons, guardTag, ← fixed]
    change _ = request.map (raw, ·)
    cases rollback <;> rfl
  have env := replayRoot_valid rounds depth
    (P.par ((.inr (.inl .idle), waiting), a)).contour.1
  have localStep : sysHere.leaf (((entry, fg :: waiting), live), a) =
      (nativeLocalStep F p rounds N depth
        (((P.par ((entry, fg :: waiting), a)).motionSite, live), a)).map
          (Sum.inl ∘ motionReply) id := by cases rollback <;> rfl
  have leaf : sysHere.leaf (((entry, fg :: waiting), live), a) = out := by
    rw [localStep, callbackSite]
    change (nativeLocalStep F p rounds N depth ((request.map (root, ·), live), a)).map
        (Sum.inl ∘ motionReply) id =
      (request.elim (none, cursor) fun query =>
        SourceTour.oracle p rounds N root M.left M.back F a query cursor).map
          (Sum.inl ∘ motionReply) (word, ·, memory)
    cases hq : request with
    | none => rfl
    | some query =>
      have unpaired : pairedAddress query = none := by
        simpa only [hq, Option.bind_some] using localAddress
      have move := checkedLocalMotion_eq F a p rounds N depth root M.left M.back query cursor
        env.1 env.2.1 env.2.2 unpaired
      change ((checkedLocalMotion F a p rounds N depth root query cursor).map
        (Sum.inl ∘ motionReply) (word, ·, memory)) = _
      rw [move, Option.elim_some]
  have kind : sysHere.kind entry = none := by cases rollback <;> rfl
  rw [← leaf] at ok ⊢
  exact ProcSystem.calls_leaf kind entryBound stateBound AnswerOk ok

/-- A selector's no-op uses the ordinary local motion leaf and preserves all
shared registers, with a fixed allowance for the saved guard phase. -/
private theorem scoredTerminal_nop_calls :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ G : ℕ, ∀ (waiting : List sysHere.Frame) (a : α)
      (live : ℕ × ℕ × C) (budget W : ℕ) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inl (.inr (.inl .nop))
      2 * (scoreTerminalEnc entry).length + G ≤ budget → budget ≤ W →
      (sysHere.encFrame (entry, none)).length ≤ W →
      ((encMotionState ec) live).length ≤ W → AnswerOk (.inl (motionReply none)) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
        (((entry, none), none), live) budget (.inl (motionReply none), live) AnswerOk := by
  intro P sysHere
  obtain ⟨G, charge⟩ := scoredTerminal_guarded_charge ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨G, ?_⟩
  intro waiting a live budget W AnswerOk entry paid world entryBound stateBound accepted
  let model (r : GuardedMotion.Request) (s : ℕ × ℕ × C) :
      (Bool ⊕ Answer K) × ℕ × ℕ × C :=
    match r with
    | .guard => (.inl false, s)
    | .move | .undo => (.inr none, s)
  let oracle (q : scoreTerminalCall) (s : ℕ × ℕ × C) : scoreTerminalReply × ℕ × ℕ × C :=
    q.elim (fun t => (guardedOracle (Q := scoreRequest) model t s).map Sum.inl id)
      (fun _ => (.inr none, s))
  have run := scoredTerminal_guarded_runsTo ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision .nop waiting a model oracle live
    (none, live) (fun _ _ => rfl) (GuardedMotion.runsTo_nop model live rfl)
  refine scoredTerminal_calls_at_remaining_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision entry waiting a
        (scoreLift scoreGuard)
    oracle live _ budget W (· = live) AnswerOk rfl run entryBound world
    (fun s equal => equal.symm ▸ stateBound) rfl accepted ?_ ?_
  · intro z nextReq hSave
    exact (charge .nop waiting a hSave).choose_spec.2.1.trans paid
  · intro z nextReq s hSave childBound _ same
    subst s
    obtain ⟨request, rfl, _, routeSaved⟩ := charge .nop waiting a hSave
    have noGuard : request ≠ .guard := fun isGuard => by
      simpa [guardedSource] using routeSaved isGuard
    let fg : sysHere.Frame := (entry, some ⟨scoreLift scoreGuard, z⟩)
    let remain := budget - ((sysHere.encFrame fg).length + 1)
    obtain ⟨w, x, mem⟩ := live
    let tag := routeCallback (Query.nop : Query K) request
    have answer : oracle (.inl (.inr (.inr tag))) (w, x, mem) =
        (.inl (motionReply none), w, x, mem) := by
      change ((guardedOracle (Q := scoreRequest) model (.inr (.inr tag))
        (w, x, mem)).map Sum.inl id) = _
      rw [guardedOracle, routeCallback_request]
      cases request with
      | guard => exact (noGuard rfl).elim
      | move | undo => rfl
    let rollback := match request with
      | .undo => true
      | _ => false
    have route : tag = if rollback then .localUndo else .localMove := by
      cases request with
      | guard => exact (noGuard rfl).elim
      | move => simp [tag, routeCallback, chooseCallback, motionQuery,
          pairedAddress_nop, rollback]
      | undo => rfl
    rw [answer]
    refine ⟨rfl, ?_⟩
    change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W (fg :: waiting)
      (((.inl (.inr (.inr tag)), none), none), w, x, mem) remain
      (.inl (motionReply none), w, x, mem) AnswerOk
    rw [route]
    let requestTag : scoreTerminalCall := .inl (.inr (.inr
      (if rollback then .localUndo else .localMove)))
    let raw := (P.par ((.inr (.inl .idle), waiting), a)).contour.1
    have site : (P.par ((requestTag, fg :: waiting), a)).motionSite =
        if rollback then none else some (raw, .nop) := by
      dsimp only [requestTag]
      cases rollback <;> rfl
    have asLocal : sysHere.leaf (((requestTag, fg :: waiting), (w, x, mem)), a) =
        (nativeLocalStep F p rounds N depth
          (((P.par ((requestTag, fg :: waiting), a)).motionSite, w, x, mem), a)).map
            (Sum.inl ∘ motionReply) id := by
      dsimp only [requestTag]
      cases rollback <;> rfl
    have value : sysHere.leaf (((requestTag, fg :: waiting), (w, x, mem)), a) =
        (.inl (motionReply none), w, x, mem) := by
      rw [asLocal, site]
      cases rollback
      · change ((checkedLocalMotion F a p rounds N depth raw (Query.nop : Query K) x).map
          (Sum.inl ∘ motionReply) (w, ·, mem)) = _
        rw [SourceTour.checkedLocalMotion_nop]
        rfl
      · rfl
    have kind : sysHere.kind requestTag = none := by
      dsimp only [requestTag]
      cases rollback <;> rfl
    have fits : (sysHere.encFrame (requestTag, none)).length ≤ W := by
      dsimp only [requestTag]
      rwa [← route]
    rw [← value]
    exact ProcSystem.calls_leaf kind fits stateBound AnswerOk (by rw [value]; exact accepted)

/-- The scored terminal evaluator answers the non-moving product tags at
a leaf, using the motion site reconstructed from the waiting requests. -/
theorem scoredTerminal_product_local_calls (tag : ProductVisit.Request K)
    (waiting : List (scoreTerminal).Frame) (a : α) (word cursor : ℕ) (memory : C)
    (W fuel : ℕ) (AnswerOk : scoreTerminalReply → Prop)
    (hleft : tag ≠ .left) (hundo : ∀ i, tag ≠ .undo i) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (productCall tag)
    let site := (P.par ((entry, waiting), a)).motionSite
    let live := (word, cursor, memory)
    let result := (PairedStack.motionLocalReply p rounds N depth site tag cursor).map
      (Sum.inl ∘ productReply) (word, ·, memory)
    (sysHere.encFrame (entry, none)).length ≤ W →
    ((encMotionState ec) live).length ≤ W → AnswerOk result.1 →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), live) fuel result AnswerOk := by
  intro P sysHere entry site live result hentry hstate hok
  have kind : sysHere.kind entry = none := by
    cases tag with
    | source | midpoint | right => rfl
    | left => exact (hleft rfl).elim
    | undo i => exact (hundo i rfl).elim
  exact ProcSystem.calls_leaf kind hentry hstate AnswerOk hok

/-- At a valid replay site, the local callbacks realize the paired source
graph's oracle while retaining the shared word and catalytic registers. -/
theorem scoredTerminal_product_local_calls_at_site (tag : ProductVisit.Request K)
    (waiting : List (scoreTerminal).Frame) (a : α) (word cursor : ℕ) (memory : C)
    (W fuel : ℕ) (AnswerOk : scoreTerminalReply → Prop)
    (hleft : tag ≠ .left) (hundo : ∀ i, tag ≠ .undo i)
    (M : PairedRowMotion m K) (root : Context m) (q : Query K)
    (henv : root.ValidEnvironment) (hgroup : root.ValidGroup)
    (hkind : ∀ r ∈ root.row, r.task.kind.depth rounds ≤ depth) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (productCall tag)
    let live := (word, cursor, memory)
    let result := (pairedReply p rounds N M (pairedRequest p rounds N root q) tag cursor).map
      (Sum.inl ∘ productReply) (word, ·, memory)
    (P.par ((entry, waiting), a)).motionSite = some (root, q) →
    (sysHere.encFrame (entry, none)).length ≤ W →
    ((encMotionState ec) live).length ≤ W → AnswerOk result.1 →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), live) fuel result AnswerOk := by
  intro P sysHere entry live result site hentry hstate hok
  have exactReply := PairedStack.motionLocalReply_eq_pairedReply p rounds N depth M root q tag
    cursor henv hgroup hkind hleft hundo
  have call := scoredTerminal_product_local_calls ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
    tag waiting a word cursor memory W fuel AnswerOk hleft hundo
  change ((scoreTerminal).par ((entry, waiting), a)).motionSite = some (root, q) at site
  dsimp only at call
  rw [site, exactReply] at call
  exact call hentry hstate hok

/-- The scored product controller has a single local state. The waiting
request carries its direction and its optional return port. -/
def scoredTerminalProductFrame (undo : Option (Fin K)) : (scoreTerminal).Frame :=
  (.inl (productCall (undo.elim .left .undo)), some ⟨scoreControl (.product undo), ()⟩)

local notation "scoreProductFrame" =>
  scoredTerminalProductFrame ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision

/-- A checked product move suspends with its original tag and enters the child
contour with the same shared registers. -/
theorem scoredTerminal_product_body_call (undo : Option (Fin K))
    (history : List (scoreTerminal).Frame) (a : α) (live : ℕ × ℕ × C) (child : PairedChild m K) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let frame := scoreProductFrame undo
    let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
    let site := (P.par ((entry, history), a)).motionSite
    let childReq : scoreTerminalCall := .inr (.inr (childContourCommand child))
    productRowInput p rounds N depth (undo.elim .left .undo) site = some child →
    sysHere.body (((((entry, none), none), history), live), a) =
      (.inl (frame, (childReq, none)), live) := by
  intro P sysHere frame entry site childReq checked
  have kind : P.kind entry = some (scoreControl (.product undo)) := by
    cases undo <;> rfl
  refine (congrFun P.withRequestTrace_body _).trans ?_
  refine (P.body_proc_of_kind kind none none history live a).trans ?_
  have next : (P.proc (scoreControl (.product undo))).again
      (P.par ((entry, history), a)) none none = .inl ((), childReq) := by
    change (if (productContourAt p rounds N depth undo site).isSome then
      (.inl ((), .inr (.inr ((productContourAt p rounds N depth undo site).getD .tally))) :
        (Unit × scoreTerminalCall) ⊕ scoreTerminalReply)
      else .inr (.inl (productReply (.inr (.inl false))))) = .inl ((), childReq)
    simp [productContourAt, checked, childReq]
  simp only [Option.bind_none, next]
  rfl

/-- After the child contour returns, the suspended product controller
translates its reply and leaves the shared registers as the child returned them. -/
theorem scoredTerminal_product_body_resume (undo : Option (Fin K))
    (history : List (scoreTerminal).Frame) (a : α) (live : ℕ × ℕ × C)
    (reply : scoreTerminalReply) (child : PairedChild m K) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let frame := scoreProductFrame undo
    let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
    let site := (P.par ((entry, history), a)).motionSite
    productRowInput p rounds N depth (undo.elim .left .undo) site = some child →
    sysHere.body ((((frame, some reply), history), live), a) =
      (.inr (walkProductReply undo reply), live) := by
  intro P sysHere frame entry site checked
  have kind : P.kind entry = some (scoreControl (.product undo)) := by
    cases undo <;> rfl
  refine (congrFun P.withRequestTrace_body _).trans ?_
  refine (P.body_proc_of_kind kind (some ⟨scoreControl (.product undo), ()⟩)
    (some reply) history live a).trans ?_
  have resumed : (P.proc (scoreControl (.product undo))).again
      (P.par ((entry, history), a)) (some ()) (some reply) =
        .inr (walkProductReply undo reply) := by
    change (if (productContourAt p rounds N depth undo site).isSome then
      (.inr (walkProductReply undo reply) : (Unit × scoreTerminalCall) ⊕ scoreTerminalReply)
      else .inr (.inl (productReply (.inr (.inl false))))) = .inr (walkProductReply undo reply)
    simp [productContourAt, checked]
  have decoded := untag_mk (Z := fun k => (P.proc k).Z) (scoreControl (.product undo)) ()
  rw [Option.bind_some, decoded, resumed]
  rfl

/-- A checked child supplies the unique saved product state and its request
to the call budget proof. -/
theorem scoredTerminal_product_saves (undo : Option (Fin K))
    (history : List (scoreTerminal).Frame) (a : α) (child : PairedChild m K) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
    let parent := sysHere.par ((entry, history), a)
    let childReq : scoreTerminalCall := .inr (.inr (childContourCommand child))
    productRowInput p rounds N depth (undo.elim .left .undo) parent.1.motionSite = some child →
    ∃ z : (sysHere.proc (scoreControl (.product undo))).Z,
      scoreProductFrame undo = (entry, some ⟨scoreControl (.product undo), z⟩) ∧
        (sysHere.proc (scoreControl (.product undo))).Saves parent z childReq := by
  intro P sysHere entry parent childReq checked
  refine ⟨(), rfl, ?_⟩
  let site := parent.1.motionSite
  change (if (productContourAt p rounds N depth undo site).isSome then
    childReq = .inr (.inr ((productContourAt p rounds N depth undo site).getD .tally))
    else False)
  simp [productContourAt, site, checked, childReq]

/-- A checked child execution realizes the product callback on the native
trace evaluator. The suspended frame and delimiter are charged only while
the child runs, and the callback resumes with its translated reply. -/
theorem scoredTerminal_product_calls_of_child (undo : Option (Fin K))
    (history : List (scoreTerminal).Frame) (a : α) (live : ℕ × ℕ × C) (child : PairedChild m K)
    (returned : scoreTerminalReply × ℕ × ℕ × C) (W n childSpace : ℕ)
    (AnswerOk : scoreTerminalReply → Prop) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let frame := scoreProductFrame undo
    let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
    let site := (P.par ((entry, history), a)).motionSite
    let childReq : scoreTerminalCall := .inr (.inr (childContourCommand child))
    productRowInput p rounds N depth (undo.elim .left .undo) site = some child →
    (sysHere.encFrame (entry, none)).length ≤ W →
    ((encMotionState ec) live).length ≤ W → ((encMotionState ec) returned.2).length ≤ W →
    n ≤ W → (sysHere.encFrame frame).length + 1 + childSpace ≤ n →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (frame :: history) (((childReq, none), none), live) childSpace returned AnswerOk →
    AnswerOk (walkProductReply undo returned.1) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      history (((entry, none), none), live) n (returned.map (walkProductReply undo) id)
      AnswerOk := by
  intro P sysHere frame entry site childReq checked startSize liveSize returnSize hW pay run ok
  have enter := scoredTerminal_product_body_call ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision undo history a live child checked
  have resume := scoredTerminal_product_body_resume ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision undo history a
    returned.2 returned.1 child checked
  have saveSize : (sysHere.encFrame frame).length ≤ W := by omega
  exact .call enter startSize liveSize run (.ret resume saveSize returnSize ok) pay le_rfl

/-- An absent or zero-clock child returns a failed motion immediately. -/
theorem scoredTerminal_product_calls_of_none (undo : Option (Fin K))
    (history : List (scoreTerminal).Frame) (a : α) (live : ℕ × ℕ × C) (W n : ℕ)
    (AnswerOk : scoreTerminalReply → Prop) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
    let site := (P.par ((entry, history), a)).motionSite
    let reply : scoreTerminalReply := .inl (productReply (.inr (.inl false)))
    productRowInput p rounds N depth (undo.elim .left .undo) site = none →
    (sysHere.encFrame (entry, none)).length ≤ W → ((encMotionState ec) live).length ≤ W →
    AnswerOk reply →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      history (((entry, none), none), live) n (reply, live) AnswerOk := by
  intro P sysHere entry site reply rejected startSize liveSize ok
  refine .ret ?_ startSize liveSize ok
  have kind : P.kind entry = some (scoreControl (.product undo)) := by
    cases undo <;> rfl
  refine (congrFun P.withRequestTrace_body _).trans ?_
  refine (P.body_proc_of_kind kind none none history live a).trans ?_
  have next : (P.proc (scoreControl (.product undo))).again
      (P.par ((entry, history), a)) none none = .inr reply := by
    change (if (productContourAt p rounds N depth undo site).isSome then
      (.inl ((), .inr (.inr ((productContourAt p rounds N depth undo site).getD .tally))) :
        (Unit × scoreTerminalCall) ⊕ scoreTerminalReply)
      else .inr reply) = .inr reply
    simp [productContourAt, rejected]
  rw [Option.bind_none, next]
  rfl

/-- A moving callback enters the checked child contour on the scored stack.
Rejected requests return before a child can be called. -/
theorem scoredTerminal_product_dispatch (returned : Option (Fin K))
    (waiting : List (scoreTerminal).Frame) (a : α) (live : ℕ × ℕ × C) :
    let P := scoreTerminal
    let entry : scoreTerminalCall := .inl (productCall (returned.elim .left .undo))
    let site := (P.par ((entry, waiting), a)).motionSite
    let view := (P.withRequestTrace.body (((((entry, none), none), waiting), live), a)).1
    view.map (fun (_, req) => req.1) id =
      (productRowInput p rounds N depth (returned.elim .left .undo) site).elim
        (.inr (.inl (productReply (.inr (.inl false)))))
        (fun child => .inl (.inr (.inr (childContourCommand child)))) := by
  intro P entry site view
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  have dispatch := walkEvaluator_product_dispatch scoreOrdinary (rowContext ∘ Prod.fst)
    (budget_comp_linear (g := rowContext) hcontext (fst ep extra))
    (fun (_, _, motion) => motion) (snd ep extra).snd'
    scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
    (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth returned waiting
      a live
  dsimp only [view]
  rw [P.withRequestTrace_body]
  exact dispatch

/-- The scored evaluator reuses the ordinary row under the two waiting motion
frames. The guarded query and the phase give the product's replayed address,
including rollback. -/
theorem scoredEvaluator_product_motion_site
    (q : Query K) (rollback : Bool) (tag : ProductVisit.Request K)
    (waiting : List (WalkCall (ScoreStack.StackRequest e K) K)) (a : α) :
    let ordinary := scoreOrdinary
    let rowCall := scoreCall
    let outer := walkProjection (m := m) ordinary rowCall (.inr (.inl .idle)) waiting
    let phase : Callback K := if rollback then .undo else .move
    let projected := walkProjection (m := m) ordinary rowCall (.inl (productCall tag))
      (.inl (.inr (.inr phase)) :: .inl (.inr (.inl q)) :: waiting)
    let root := rowContext (ordinary.par (outer, a)).1
    let (_, _, site) := ordinary.par (projected, a)
    site = (motionQuery q (if rollback then .undo else .move)).map (root, ·) := by
  intro ordinary rowCall outer phase projected root
  cases rollback <;> rfl

/-- A paired phase and every product callback replay the same row and
source query from the guarded request, including the rollback direction. -/
theorem scoredTerminal_paired_sites (q : Query K) (rollback : Bool)
    (waiting : List (scoreTerminal).Frame) (a : α) (fg : (scoreTerminal).Frame)
    (guardTag : fg.1 = .inl (.inr (.inl q))) :
    let P := scoreTerminal
    let phase : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
    let rawRoot := rowContext ((scoreOrdinary).par ((walkProjection (m := m)
      scoreOrdinary scoreCall (.inr (.inl .idle)) (waiting.map Prod.fst)), a)).1
    let site := (motionQuery q (if rollback then .undo else .move)).map (rawRoot, ·)
    (P.par ((phase, fg :: waiting), a)).motionSite = site ∧
      ∀ tag (fm : P.Frame), fm.1 = phase →
        (P.par ((.inl (productCall tag), fm :: fg :: waiting), a)).motionSite = site := by
  intro P phase rawRoot site
  constructor
  · change ((scoreOrdinary).par ((walkProjection (m := m) scoreOrdinary scoreCall
      phase ((fg :: waiting).map Prod.fst)), a)).2.2 = site
    rw [List.map_cons, guardTag]
    cases rollback <;> rfl
  · intro tag fm phaseTag
    change ((scoreOrdinary).par ((walkProjection (m := m) scoreOrdinary scoreCall
      (.inl (productCall tag)) ((fm :: fg :: waiting).map Prod.fst)), a)).2.2 = site
    simp only [List.map_cons, guardTag, phaseTag]
    exact scoredEvaluator_product_motion_site ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth q rollback tag
          (waiting.map Prod.fst) a

/-- For an idle replay, the preceding contour resets any pending selector
scope. An ordinary prefix above that contour is replayed in order. -/
private theorem scoredProjection_scope (scope : List (ForwardTerminal.Request K))
    (cmd : ContourCommand K) (waiting : List scoreTerminalCall) :
    let older := (walkProjection (m := m) scoreOrdinary scoreCall
      (.inr (.inl .idle)) waiting).2
    let calls : List scoreTerminalCall :=
      scope.map fun r => .inl (.inl (scoreCall (.inr (.inr (.inl (.inl r))))))
    let requests := scope.map fun r => scoreCall (.inr (.inr (.inl (.inl r))))
    let frames : List (scoreOrdinary).Frame := requests.map fun r => (.inl r, none)
    walkProjection (m := m) scoreOrdinary scoreCall (.inr (.inl .idle))
        (calls ++ .inr (.inr cmd) :: waiting) = (.inr (.inl .nop), frames ++ older) := by
  intro older calls requests frames
  unfold walkProjection
  have prepend :
      (calls ++ .inr (.inr cmd) :: waiting).foldr
        (walkReplayStep m scoreOrdinary scoreCall) ([], []) = ([], frames ++ older) := by
    dsimp only [calls, frames, requests]
    simp only [List.map_map, Function.comp_def]
    induction scope with
    | nil => rfl
    | cons r scope ih =>
      simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, walkReplayStep,
        List.nil_append]
  rw [prepend]

/-- The scored evaluator replays a product traversal as the ordinary row
requests for its selected scope. The contour marker separates the expanded
scope from any pending selector below it. -/
theorem scoredEvaluator_product_scope (q : Query K) (rollback : Bool)
    (returned : Option (Fin K)) (cmd : ContourCommand K)
    (waiting : List scoreTerminalCall) (a : α) :
    let ordinary := scoreOrdinary
    let phase : Callback K := if rollback then .undo else .move
    let product : scoreTerminalCall := .inl (productCall (returned.elim .left .undo))
    let routed := product :: .inl (.inr (.inr phase)) :: .inl (.inr (.inl q)) :: waiting
    let request := motionQuery q (if rollback then .undo else .move)
    let scope := request.elim [] (productScopeRequests K m)
    let calls : List scoreTerminalCall :=
      scope.map fun r => .inl (.inl (scoreCall (.inr (.inr (.inl (.inl r))))))
    let projected := walkProjection (m := m) ordinary scoreCall (.inr (.inl .idle)) routed
    let expanded := walkProjection (m := m) ordinary scoreCall (.inr (.inl .idle))
      (calls ++ .inr (.inr cmd) :: waiting)
    ((ordinary.par (projected, a))).1 = ((ordinary.par (expanded, a))).1 := by
  intro ordinary phase product routed request scope calls projected expanded
  have expandedEq := scoredProjection_scope ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth scope cmd waiting
  change expanded = _ at expandedEq
  rw [expandedEq]
  let older := (walkProjection (m := m) ordinary scoreCall
    (.inr (.inl .idle)) waiting).2
  have projectedEq : projected = (.inr (.inl .nop),
      (productCall (returned.elim .left .undo), none) :: (.inr (.inr phase), none) ::
        (.inr (.inl q), none) :: older) := by cases rollback <;> cases returned <;> rfl
  rw [projectedEq]
  exact product_scope_parameters _ _ rowContext hcontext scoreCall
    (scoredOrdinalCall_space e K) _ _ q rollback returned older a

/-- The scored terminal wrapper sends an ordinary scope above its contour
to the idle base row. The sequence of projected requests therefore composes
exactly the same row steps as the base evaluator. -/
theorem scoredTerminal_scopeReplay
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none)))
    (scope : List (ForwardTerminal.Request K)) (cmd : ContourCommand K)
    (waiting : List scoreTerminalCall) (a : α) :
    let readRow (calls : List scoreTerminalCall) :=
      rowContext ((scoreOrdinary).par ((walkProjection (m := m) scoreOrdinary scoreCall
        (.inr (.inl .idle)) calls), a)).1
    let calls : List scoreTerminalCall :=
      scope.map fun r => .inl (.inl (scoreCall (.inr (.inr (.inl (.inl r))))))
    readRow (calls ++ .inr (.inr cmd) :: waiting) =
      scope.foldr (fun r root => root.step p rounds N r) (readRow waiting) := by
  intro readRow calls
  let older := (walkProjection (m := m) scoreOrdinary scoreCall
    (.inr (.inl .idle)) waiting).2
  have law : Context.ScopeReplay p rounds N
      (fun fs a => rowContext ((scoreOrdinary).par ((.inr (.inl .nop), fs), a)).1)
      (fun r => (.inl (scoreCall (.inr (.inr (.inl (.inl r))))), none)) :=
    system_scopeReplay _ _ rowContext hcontext scoreCall (scoredOrdinalCall_space e K)
      _ _ N p rounds replay
  have ordered := law.prepend a scope older
  have projection := scoredProjection_scope ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth scope cmd waiting
  change walkProjection (m := m) scoreOrdinary scoreCall (.inr (.inl .idle))
    (calls ++ .inr (.inr cmd) :: waiting) = _ at projection
  change rowContext ((scoreOrdinary).par ((walkProjection (m := m) scoreOrdinary scoreCall
    (.inr (.inl .idle)) (calls ++ .inr (.inr cmd) :: waiting)), a)).1 = _
  rw [projection, List.map_map]
  change rowContext ((scoreOrdinary).par ((.inr (.inl .nop),
    (scope.map fun r => (.inl (scoreCall (.inr (.inr (.inl (.inl r))))), none)) ++ older), a)).1 =
      scope.foldr (fun r root => root.step p rounds N r)
        (rowContext ((scoreOrdinary).par ((.inr (.inl .nop), older), a)).1)
  exact ordered

/-- A checked scored product call supplies the native contour with its child
context. The ordinary row evaluator must interpret each scope request as the
corresponding row step. The positive child check also certifies that the
enclosing root agrees with its normalized replay, as used in the clock bound. -/
theorem scoredTerminal_product_child_replay
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none)))
    (q : Query K) (rollback : Bool)
    (returned : Option (Fin K))
    (waiting : List (scoreTerminal).Frame) (a : α) (child : PairedChild m K)
    (fg fm fp : (scoreTerminal).Frame)
    (guardTag : fg.1 = .inl (.inr (.inl q)))
    (phaseTag : fm.1 = .inl (.inr (.inr (if rollback then .undo else .move))))
    (productTag : fp.1 = .inl (productCall (returned.elim .left .undo))) :
    let P := scoreTerminal
    let history := fm :: fg :: waiting
    let productPar := P.par ((fp.1, history), a)
    let request := motionQuery q (if rollback then .undo else .move)
    let earlier := waiting.map Prod.fst
    let ordinaryRow (calls : List scoreTerminalCall) :=
      rowContext ((scoreOrdinary).par ((walkProjection (m := m) scoreOrdinary scoreCall
        (.inr (.inl .idle)) calls), a)).1
    let rawRoot := ordinaryRow earlier
    productRowInput p rounds N depth (returned.elim .left .undo)
      productPar.motionSite = some child →
    productPar.motionSite = request.map (replayRoot rounds depth rawRoot, ·) ∧
      (P.par ((.inr (.inr (childContourCommand child)), fp :: history), a)).contour =
        (child.context, childContourCommand child) := by
  intro P history productPar request earlier ordinaryRow rawRoot checked
  let boundary : ContourCommand K := .tally
  let scope := request.elim [] (productScopeRequests K m)
  let scopeCalls : List scoreTerminalCall :=
    scope.map fun r => .inl (.inl (scoreCall (.inr (.inr (.inl (.inl r))))))
  have observed : productPar.motionSite = request.map (rawRoot, ·) := by
    change (P.par ((fp.1, history), a)).motionSite = _
    rw [productTag]
    exact (scoredTerminal_paired_sites ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision q rollback waiting a fg guardTag).2
      (returned.elim .left .undo) fm phaseTag
  change productRowInput p rounds N depth (returned.elim .left .undo)
    productPar.motionSite = some child at checked
  rw [observed] at checked
  cases hq : request with
  | none => simp [productRowInput, hq] at checked
  | some childQuery =>
    rw [hq, Option.map_some] at checked
    have hc := (Option.filter_eq_some_iff.mp (by simpa only [productRowInput,
      Option.isSome_some, ↓reduceIte] using checked)).1
    have root := pairedSite_child_root_fixed p rounds N depth rawRoot childQuery hc
    refine ⟨observed.trans (by rw [root, hq]), ?_⟩
    have input := pairedSite_child_scope K p rounds N depth rawRoot childQuery hc
    have expanded := congrArg rowContext (scoredEvaluator_product_scope ec e F base
      rowContext hcontext forward p rounds capacity N depth hN hdepth
      q rollback returned boundary earlier a)
    have target : ordinaryRow (scopeCalls ++ .inr (.inr boundary) :: earlier) = child.context := by
      have folded := scoredTerminal_scopeReplay ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth replay scope boundary earlier a
      exact folded.trans (by simpa only [scope, hq, Option.elim_some] using input)
    change (ordinaryRow ((fp :: history).map Prod.fst), childContourCommand child) = _
    simp only [history, List.map_cons, guardTag, phaseTag, productTag]
    have same := expanded.trans target
    exact congrArg (·, childContourCommand child) same

/-- A moving product callback pays for its own suspended frame and the child
request from the checked row-clock decrease. Only its immediate motion frames
determine this recursive edge. -/
theorem scoredTerminal_product_call_charge
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let traceSystem := P.withRequestTrace
    ∃ C : ℕ, ∀ {q : Query K} {rollback : Bool} {undo : Option (Fin K)}
      {waiting : List traceSystem.Frame} {a : α} {fg fm : traceSystem.Frame}
      {z : (traceSystem.proc (scoreControl (.product undo))).Z} {childReq : scoreTerminalCall},
      let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
      let frame : traceSystem.Frame := (entry, some ⟨scoreControl (.product undo), z⟩)
      let history := fm :: fg :: waiting
      let parent := traceSystem.par ((entry, history), a)
      let childPar := P.replayRequest a parent childReq
      let root := scoreRoot waiting a
      fg.1 = .inl (.inr (.inl q)) →
      fm.1 = .inl (.inr (.inr (if rollback then .undo else .move))) →
      (traceSystem.proc (scoreControl (.product undo))).Saves parent z childReq →
      ∃ child, productRowInput p rounds N depth (undo.elim .left .undo)
          parent.1.motionSite = some child ∧
        childReq = .inr (.inr (childContourCommand child)) ∧
        childPar.1.contour = (child.context, childContourCommand child) ∧
        0 < child.row.clock ∧ child.row.clock < (root.query.getD ⟨0, 0, 0⟩).budget ∧
        (traceSystem.encFrame frame).length + 1 +
            (2 * (scoreTerminalEnc childReq).length + C * child.row.clock) ≤
          2 * (scoreTerminalEnc entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P traceSystem
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) :=
    let (_, _, site) := regs
    site
  obtain ⟨C, pay⟩ := walkEvaluator_product_charge scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
  refine ⟨C, ?_⟩
  intro q rollback undo waiting a fg fm z childReq entry frame history parent childPar root
    guardTag phaseTag hs
  obtain ⟨child, checked, routed, charge⟩ := pay (undo := undo) hs
  have scope := scoredTerminal_product_child_replay ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
    q rollback undo waiting a child fg fm frame guardTag phaseTag rfl checked
  have lookup : productRowInput p rounds N depth (undo.elim .left .undo)
      ((motionQuery q (if rollback then .undo else .move)).map (root, ·)) = some child := by
    have site : parent.1.motionSite =
        (motionQuery q (if rollback then .undo else .move)).map (root, ·) := scope.1
    rw [← site]
    exact checked
  obtain ⟨_, _, _, _, positive, drop⟩ := productRowInput_guarded_row p rounds N depth
    root q undo rollback (replayRoot_valid rounds depth _).2.1 lookup
  have replayed := scoredTerminal_replay_cons ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision a childReq frame history
  have contour : childPar.1.contour = (child.context, childContourCommand child) := by
    change traceSystem.par ((childReq, frame :: history), a) = childPar at replayed
    rw [← replayed, routed]
    exact scope.2
  have slack := Nat.mul_le_mul_left C (Nat.succ_le_iff.mpr drop)
  rw [Nat.mul_succ] at slack
  change (traceSystem.encFrame frame).length + 1 + 2 * (scoreTerminalEnc childReq).length ≤ C
    at charge
  exact ⟨child, checked, routed, contour, positive, drop, by omega⟩

/-- The scored product callback and its resumption fit the enclosing row
budget when the checked smaller contour has a certified execution. -/
theorem scoredTerminal_product_calls_checked
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ D : ℕ, ∀ (coeff : ℕ), D ≤ coeff → ∀ {q : Query K} {rollback : Bool} (undo : Option (Fin K))
      (waiting : List sysHere.Frame) (a : α) (fg fm : sysHere.Frame)
      (child : PairedChild m K) (live : ℕ × ℕ × C) (returned : scoreTerminalReply × ℕ × ℕ × C)
      (W : ℕ) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
      let frame := scoreProductFrame undo
      let history := fm :: fg :: waiting
      let parent := sysHere.par ((entry, history), a)
      let cmd := childContourCommand child
      let childReq : scoreTerminalCall := .inr (.inr cmd)
      let clock := ((scoreRoot waiting a).query.getD ⟨0, 0, 0⟩).budget
      let budget := 2 * (scoreTerminalEnc entry).length + coeff * clock
      let childBudget := 2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock
      fg.1 = .inl (.inr (.inl q)) →
      fm.1 = .inl (.inr (.inr (if rollback then .undo else .move))) →
      productRowInput p rounds N depth (undo.elim .left .undo) parent.1.motionSite = some child →
      (sysHere.encFrame (entry, none)).length ≤ W →
      ((encMotionState ec) live).length ≤ W → ((encMotionState ec) returned.2).length ≤ W →
      budget ≤ W → AnswerOk (walkProductReply undo returned.1) →
      ((P.replayRequest a parent childReq).1.contour = (child.context, cmd) →
        0 < child.row.clock → child.row.clock < clock →
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (frame :: history) (((childReq, none), none), live) childBudget returned AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        history (((entry, none), none), live) budget (returned.map (walkProductReply undo) id)
        AnswerOk := by
  intro P sysHere
  obtain ⟨D, pay⟩ := scoredTerminal_product_call_charge ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
  refine ⟨D, ?_⟩
  intro coeff coefficient q rollback undo waiting a fg fm child live returned W AnswerOk
    entry frame history parent cmd childReq clock budget childBudget guardTag phaseTag
    checked entrySize liveSize returnSize hW ok childCalls
  obtain ⟨z, frameEq, saveProof⟩ := scoredTerminal_product_saves ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision undo history a child checked
  obtain ⟨chosen, selected, _, params, pos, drop, size⟩ :=
    pay (q := q) (rollback := rollback) (undo := undo) (waiting := waiting)
      (a := a) (fg := fg) (fm := fm) guardTag phaseTag saveProof
  have same : chosen = child := Option.some.inj (selected.symm.trans checked)
  subst chosen
  have actualFrame : frame = (entry, some ⟨scoreControl (.product undo), z⟩) := frameEq
  have paid : (sysHere.encFrame frame).length + 1 +
      (2 * (scoreTerminalEnc childReq).length + D * child.row.clock) ≤
        2 * (scoreTerminalEnc entry).length + D * clock :=
    (congrArg (fun f : sysHere.Frame => (sysHere.encFrame f).length + 1 +
      (2 * (scoreTerminalEnc childReq).length + D * child.row.clock)) actualFrame).trans_le size
  have hsize : (sysHere.encFrame frame).length + 1 + childBudget ≤ budget := by
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le coefficient
    have slack : extra * child.row.clock ≤ extra * clock := Nat.mul_le_mul_left extra drop.le
    change (sysHere.encFrame frame).length + 1 +
      (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock) ≤
        2 * (scoreTerminalEnc entry).length + coeff * clock
    rw [eq, Nat.add_mul, Nat.add_mul]
    omega
  exact scoredTerminal_product_calls_of_child ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision undo history a live child returned W
        budget
    childBudget AnswerOk checked entrySize liveSize returnSize hW hsize
    (childCalls params pos drop) ok

private theorem scoredTerminal_product_graph_reply (M : PairedRowMotion m K)
    (hzero : ∀ row dir port cursor, row.clock = 0 → M.move row dir port cursor = none)
    (undo : Option (Fin K)) (owner : Context m) (request : Query K) (word cursor : ℕ) (memory : C)
    (env : owner.ValidEnvironment) (group : owner.ValidGroup)
    (kind : owner.KindBound rounds depth) :
    let tag := undo.elim .left ProductVisit.Request.undo
    let lookup := productRowInput p rounds N depth tag (some (owner, request))
    let result := (pairedReply p rounds N M (pairedRequest p rounds N owner request)
      tag cursor).map (Sum.inl ∘ productReply) (word, ·, memory)
    result = lookup.elim ((.inl (productReply (.inr (.inl false))) : scoreTerminalReply),
      word, cursor, memory) fun child =>
      let move := M.move child.row child.forward child.port cursor
      let out := walkMotionAnswer child.forward cursor move
      (walkProductReply undo (.inr out.1), word, out.2, memory) := by
  intro tag lookup result
  have move := pairedReply_moving p rounds N depth M owner request undo cursor
    env group kind hzero
  change (pairedReply p rounds N M (pairedRequest p rounds N owner request)
    tag cursor).map (Sum.inl ∘ productReply) (word, ·, memory) = _
  rw [move]
  let moved := lookup.bind fun child => M.move child.row child.forward child.port cursor
  change Prod.map (Sum.inl ∘ productReply) (word, ·, memory)
    (if undo.isSome then (.inr (.inl false), (moved.map Prod.snd).getD cursor)
    else moved.elim (.inr (.inl false), cursor) fun (port, x) => (.inl port, x)) = _
  dsimp only [moved]
  cases lookup with
  | none => cases undo <;> rfl
  | some child =>
    exact (walkProductReply_walkMotionAnswer undo child.forward cursor
      (M.move child.row child.forward child.port cursor) (word, ·, memory)).symm

/-- Realize a moving product reply of the source graph. A checked child
uses the smaller contour's certificate; a rejected child restores the cursor
without entering that contour. -/
theorem scoredTerminal_product_graph_calls
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ D : ℕ, ∀ (coeff : ℕ), D ≤ coeff → ∀ (M : PairedRowMotion m K),
      (∀ row dir port cursor, row.clock = 0 → M.move row dir port cursor = none) →
      ∀ {q : Query K} {rollback : Bool} (undo : Option (Fin K))
      (waiting : List sysHere.Frame) (a : α) (fg fm : sysHere.Frame)
      (owner : Context m) (request : Query K) (word cursor : ℕ) (memory : C)
      (W : ℕ) (AnswerOk : scoreTerminalReply → Prop),
      let tag := undo.elim .left ProductVisit.Request.undo
      let entry : scoreTerminalCall := .inl (productCall tag)
      let frame := scoreProductFrame undo
      let history := fm :: fg :: waiting
      let parent := sysHere.par ((entry, history), a)
      let live := (word, cursor, memory)
      let clock := ((scoreRoot waiting a).query.getD ⟨0, 0, 0⟩).budget
      let budget := 2 * (scoreTerminalEnc entry).length + coeff * clock
      let lookup := productRowInput p rounds N depth tag parent.1.motionSite
      let result := (pairedReply p rounds N M (pairedRequest p rounds N owner request)
        tag cursor).map (Sum.inl ∘ productReply) (word, ·, memory)
      fg.1 = .inl (.inr (.inl q)) →
      fm.1 = .inl (.inr (.inr (if rollback then .undo else .move))) →
      parent.1.motionSite = some (owner, request) →
      owner.ValidEnvironment → owner.ValidGroup → owner.KindBound rounds depth →
      (sysHere.encFrame (entry, none)).length ≤ W →
      ((encMotionState ec) live).length ≤ W → ((encMotionState ec) result.2).length ≤ W →
      budget ≤ W → AnswerOk result.1 →
      (∀ child, lookup = some child →
        let cmd := childContourCommand child
        let childReq : scoreTerminalCall := .inr (.inr cmd)
        let childBudget := 2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock
        let out := walkMotionAnswer child.forward cursor (M.move child.row child.forward
          child.port cursor)
        (P.replayRequest a parent childReq).1.contour = (child.context, cmd) →
        0 < child.row.clock → child.row.clock < clock →
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (frame :: history) (((childReq, none), none), live) childBudget
          (.inr out.1, word, out.2, memory) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        history (((entry, none), none), live) budget result AnswerOk := by
  intro P sysHere
  obtain ⟨D, runChild⟩ := scoredTerminal_product_calls_checked ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
  refine ⟨D, ?_⟩
  intro coeff coefficient M hzero q rollback undo waiting a fg fm owner request word cursor
    memory W AnswerOk tag entry frame history parent live clock budget lookup result
    guardTag phaseTag site env group kind entrySize liveSize resultSize fits ok children
  have value := scoredTerminal_product_graph_reply
    p rounds N depth M hzero undo owner request word cursor memory env group kind
  have rebase : productRowInput p rounds N depth tag (some (owner, request)) = lookup :=
    congrArg (productRowInput p rounds N depth tag) site.symm
  change result = _ at value
  rw [rebase] at value
  cases checked : lookup with
  | none =>
    have rejected : result = (.inl (productReply (.inr (.inl false))), live) := by
      rw [checked, Option.elim_none] at value
      exact value
    rw [rejected] at ok ⊢
    exact scoredTerminal_product_calls_of_none ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision undo history a live W budget
          AnswerOk
      checked entrySize liveSize ok
  | some child =>
    let moved := M.move child.row child.forward child.port cursor
    let out := walkMotionAnswer child.forward cursor moved
    let returned : scoreTerminalReply × ℕ × ℕ × C := (.inr out.1, word, out.2, memory)
    have translated : returned.map (walkProductReply undo) id = result := by
      rw [checked, Option.elim_some] at value
      exact value.symm
    rw [← translated] at resultSize ok ⊢
    exact runChild coeff coefficient undo waiting a fg fm child live returned W AnswerOk
      guardTag phaseTag checked entrySize liveSize resultSize fits ok (children child checked)

private theorem scoredTerminal_paired_source_run
    (M : PairedRowMotion m K) (q : Query K) (r : GuardedMotion.Request) (rollback : Bool)
    (waiting : List (scoreTerminal).Frame) (a : α) (fg : (scoreTerminal).Frame)
    (word cursor : ℕ) (memory : C)
    (model : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let root := scoreRoot waiting a
    let request := (motionQuery q (if rollback then .undo else .move)).getD .nop
    let entry : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
    let params := sysHere.par ((entry, fg :: waiting), a)
    let proc := sysHere.proc (scoreLift scorePaired)
    let result := SourceTour.oracle p rounds N root M.left M.back F a request cursor
    fg.1 = .inl (.inr (.inl q)) →
    (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
    routeCallback q r = (if rollback then .undo else .move) →
    q.Normalized →
    (∀ tag w x mem, model (.inl (productCall tag)) (w, x, mem) =
      (pairedReply p rounds N M (pairedRequest p rounds N root request) tag x).map
        (Sum.inl ∘ productReply) (w, ·, mem)) →
    motionQuery q (if rollback then .undo else .move) = some request ∧
      proc.RunsTo params model (proc.start params, none) (word, cursor, memory)
        (result.map (Sum.inl ∘ motionReply) (word, ·, memory)) := by
  intro P sysHere root request entry params proc result guardTag fixed route legal hmodel
  obtain ⟨origin, ports, incoming, direction, shape⟩ :=
    routeCallback_paired_query q r rollback route legal
  let canonical : Query K := if direction then .step (.source origin (some incoming :: ports))
    else .pre (atSource origin ports) (.entry (some incoming))
  have requestEq : request = canonical :=
    congrArg (fun query : Option (Query K) => query.getD .nop) shape
  have address : motionQuery q (if rollback then .undo else .move) = some request :=
    shape.trans (congrArg some requestEq.symm)
  refine ⟨address, ?_⟩
  obtain ⟨env, group, kind⟩ := replayRoot_valid rounds depth
    (P.par ((.inr (.inl .idle), waiting), a)).contour.1
  change root.ValidEnvironment at env
  change root.ValidGroup at group
  change root.KindBound rounds depth at kind
  have sites := scoredTerminal_paired_sites ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision q rollback waiting a fg guardTag
  have addressed : (motionQuery q (if rollback then .undo else .move)).map
      ((P.par ((.inr (.inl .idle), waiting), a)).contour.1, ·) = some (root, canonical) := by
    rw [fixed, address, requestEq]
    rfl
  have run := scoredTerminal_paired_graph_runsTo ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision rollback direction (fg :: waiting) a
    M root origin ports incoming word cursor memory model env group kind (sites.1.trans addressed)
    (fun tag w x mem => by simpa only [requestEq] using hmodel tag w x mem)
  change proc.RunsTo params model (proc.start params, none) (word, cursor, memory)
    ((SourceTour.oracle p rounds N root M.left M.back F a request cursor).map
      (Sum.inl ∘ motionReply) (word, ·, memory))
  rw [requestEq]
  exact run

/-- Execute a paired source edge and all of its product callbacks on one
scored stack. The phase pays a fixed overhead, and moving callbacks use the
strictly smaller contour budget. -/
theorem scoredTerminal_paired_graph_calls
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ B D : ℕ, ∀ (coeff : ℕ), D ≤ coeff → ∀ (M : PairedRowMotion m K),
      (∀ row dir port cursor, row.clock = 0 → M.move row dir port cursor = none) →
      ∀ (q : Query K) (r : GuardedMotion.Request) (rollback : Bool)
      (waiting : List sysHere.Frame) (a : α) (fg : sysHere.Frame)
      (word cursor : ℕ) (memory : C) (W : ℕ)
      (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let root := scoreRoot waiting a
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let request := (motionQuery q (if rollback then .undo else .move)).getD .nop
      let entry : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
      let graph := SourceTour.oracle p rounds N root M.left M.back F a request cursor
      let reply := pairedReply p rounds N M (pairedRequest p rounds N root request)
      let live := (word, cursor, memory)
      fg.1 = .inl (.inr (.inl q)) →
      (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
      routeCallback q r = (if rollback then .undo else .move) →
      q.Normalized →
      (sysHere.encFrame (entry, none)).length ≤ W → B + coeff * clock ≤ W →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live →
      AnswerOk (.inl (motionReply graph.1)) →
      (∀ tag w x mem, Inv (w, x, mem) →
        Inv (w, (reply tag x).2, mem) ∧ AnswerOk (.inl (productReply (reply tag x).1))) →
      (∀ (undo : Option (Fin K)) (fm : sysHere.Frame) w x mem (child : PairedChild m K),
        let tag := undo.elim .left ProductVisit.Request.undo
        let childReq : scoreTerminalCall := .inr (.inr (childContourCommand child))
        let history := fm :: fg :: waiting
        let parent := sysHere.par ((.inl (productCall tag), history), a)
        let out := walkMotionAnswer child.forward x (M.move child.row child.forward
          child.port x)
        fm.1 = entry → Inv (w, x, mem) →
        productRowInput p rounds N depth tag (some (root, request)) = some child →
        (P.replayRequest a parent childReq).1.contour = (child.context, childContourCommand child) →
        0 < child.row.clock → child.row.clock < clock →
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (scoreProductFrame undo :: history) (((childReq, none), none), (w, x, mem))
          (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock)
          (.inr out.1, w, out.2, mem) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W (fg :: waiting)
        (((entry, none), none), live) (B + coeff * clock)
        (graph.map (Sum.inl ∘ motionReply) (word, ·, memory)) AnswerOk := by
  intro P sysHere
  obtain ⟨B, phaseCalls⟩ := scoredTerminal_paired_calls ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  obtain ⟨D, productCalls⟩ := scoredTerminal_product_graph_calls ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
  refine ⟨B, D, ?_⟩
  intro coeff coefficient M hzero q r rollback waiting a fg word cursor memory W Inv AnswerOk
    root clock request entry graph reply live guardTag fixed route legal entryBound budgetBound
    stateBound ready ok productFits contours
  obtain ⟨env, group, kind⟩ := replayRoot_valid rounds depth
    (P.par ((.inr (.inl .idle), waiting), a)).contour.1
  change root.ValidEnvironment at env
  change root.ValidGroup at group
  change root.KindBound rounds depth at kind
  have sites := scoredTerminal_paired_sites ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision q rollback waiting a fg guardTag
  let model (call : scoreTerminalCall) (s : ℕ × ℕ × C) :
      scoreTerminalReply × ℕ × ℕ × C :=
    match call with
    | .inl (.inr (.inr (.product tag))) =>
      (reply tag s.2.1).map (Sum.inl ∘ productReply) (s.1, ·, s.2.2)
    | _ => (.inr none, s)
  obtain ⟨address, phaseRun⟩ := scoredTerminal_paired_source_run ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision M q r rollback waiting a fg
        word
    cursor memory model guardTag fixed route legal (fun _ _ _ _ => rfl)
  have addressed : (motionQuery q (if rollback then .undo else .move)).map
      ((P.par ((.inr (.inl .idle), waiting), a)).contour.1, ·) = some (root, request) := by
    rw [fixed, address]
    rfl
  refine phaseCalls rollback (fg :: waiting) a model live _ (coeff * clock) W Inv AnswerOk
    phaseRun entryBound budgetBound stateBound ready ok ?_
  intro z tag s _ frameBound fuelBound inv
  obtain ⟨w, x, mem⟩ := s
  let fm : sysHere.Frame := (entry, some ⟨scoreLift scorePaired, z⟩)
  have callbackSite := (sites.2 tag fm rfl).trans addressed
  obtain ⟨nextInv, replyOk⟩ := productFits tag w x mem inv
  refine ⟨nextInv, ?_⟩
  have direct (t : ProductVisit.Request K) (eq : tag = t)
      (left : t ≠ .left) (undo : ∀ i, t ≠ .undo i) :=
    scoredTerminal_product_local_calls_at_site ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision
      t (fm :: fg :: waiting) a w x mem W
      (2 * (scoreTerminalEnc (.inl (productCall t))).length + coeff * clock)
      AnswerOk left undo M root request env group kind
      (by simpa only [eq] using callbackSite) (by simpa only [eq] using frameBound)
      (stateBound _ inv) (by
        change AnswerOk (.inl (productReply (reply t x).1))
        rwa [← eq])
  have moving (undo : Option (Fin K)) (eq : tag = undo.elim .left ProductVisit.Request.undo) :=
    productCalls coeff coefficient M hzero (q := q) (rollback := rollback) undo waiting a fg fm
      root request w x mem W AnswerOk guardTag rfl (by
        change (P.par ((.inl (productCall (undo.elim .left .undo)), fm :: fg :: waiting),
          a)).motionSite = _
        rwa [← eq])
      env group kind (by simpa only [eq] using frameBound) (stateBound _ inv)
      (stateBound _ (by
        change Inv (w, (reply (undo.elim .left .undo) x).2, mem)
        rwa [← eq]))
      (by simpa only [eq] using fuelBound) (by
        change AnswerOk (.inl (productReply (reply (undo.elim .left .undo) x).1))
        rwa [← eq])
      (fun child checked => contours undo fm w x mem child rfl inv (by
        rw [← callbackSite, eq]
        exact checked))
  cases tag with
  | source => exact direct .source rfl (fun h => by cases h) (fun _ h => by cases h)
  | midpoint => exact direct .midpoint rfl (fun h => by cases h) (fun _ h => by cases h)
  | right => exact direct .right rfl (fun h => by cases h) (fun _ h => by cases h)
  | left => exact moving none rfl
  | undo i => exact moving (some i) rfl

private theorem scoredTerminal_guarded_callback_calls (q : Query K) (r : GuardedMotion.Request)
    (waiting : List (scoreTerminal).Frame) (a : α) (fg : (scoreTerminal).Frame)
    (M : PairedRowMotion m K) (w x : ℕ) (mem : C) (W remaining : ℕ)
    (AnswerOk : scoreTerminalReply → Prop) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let root := scoreRoot waiting a
    let graph := SourceTour.graph p rounds N root M.left M.back F a
    let model : GuardedMotion.Request → (ℕ × ℕ × C) → (Bool ⊕ Answer K) × ℕ × ℕ × C :=
      fun r (w, x, mem) => (GuardedMotion.oracle graph (fun _ => true) q r x).map id (w, ·, mem)
    let next : scoreTerminalCall := .inl (.inr (.inr (routeCallback q r)))
    let tagged := (guardedOracle (Q := scoreRequest) model (.inr (.inr (routeCallback q r)))
      (w, x, mem)).map (Sum.inl : StackReply scoreBaseReply K → scoreTerminalReply) id
    fg.1 = .inl (.inr (.inl q)) →
    (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
    q.Normalized → (r = .guard → (guardedSource q).isSome = true) →
    (sysHere.encFrame (next, none)).length ≤ W →
    ((encMotionState ec) (w, x, mem)).length ≤ W → AnswerOk tagged.1 →
    (∀ rollback : Bool,
      let phase : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
      let request := (motionQuery q (if rollback then .undo else .move)).getD .nop
      let out := (SourceTour.oracle p rounds N root M.left M.back F a request x).map
        (Sum.inl ∘ motionReply) (w, ·, mem)
      routeCallback q r = (if rollback then .undo else .move) →
      motionQuery q r = some request →
      (sysHere.encFrame (phase, none)).length ≤ W → AnswerOk out.1 →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (fg :: waiting) (((phase, none), none), (w, x, mem)) remaining out AnswerOk) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (fg :: waiting) (((next, none), none), (w, x, mem)) remaining tagged AnswerOk := by
  intro P sysHere root graph model next tagged guardTag fixed legal sourced frameBound
    liveBound answerOk paired
  have asMotion (movement : r ≠ .guard) :
      tagged =
        ((motionQuery q r).elim (none, x) fun request =>
          SourceTour.oracle p rounds N root M.left M.back F a request x).map
            (Sum.inl ∘ motionReply) (w, ·, mem) := by
    change ((guardedOracle (Q := scoreRequest) model (.inr (.inr (routeCallback q r)))
      (w, x, mem)).map Sum.inl id) = _
    rw [guardedOracle, routeCallback_request]
    dsimp only [model]
    rw [GuardedMotion.oracle_motion _ _ _ _ _ movement]
    simp only [SourceTour.oracle_eq_transitionReply]
    let move := (motionQuery q r).elim (none, x) (fun request => transitionReply graph request x)
    change (((move.map Sum.inr id).map id (w, ·, mem)).map
      (encodeGuardReply (B := scoreBaseReply)) id).map Sum.inl id =
        move.map (Sum.inl ∘ motionReply) (w, ·, mem)
    cases move
    rfl
  have pair (rollback : Bool)
      (route : routeCallback q r = if rollback then .undo else .move) :
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (fg :: waiting) (((next, none), none), (w, x, mem)) remaining tagged AnswerOk := by
    let motion : GuardedMotion.Request := if rollback then .undo else .move
    have requestEq : r = motion := by
      rw [← routeCallback_request q r, route]
      cases rollback <;> rfl
    have moving : r ≠ .guard := by
      rw [requestEq]
      change (if rollback then GuardedMotion.Request.undo else .move) ≠ .guard
      cases rollback <;> simp
    obtain ⟨origin, trail, port, direction, shape⟩ :=
      routeCallback_paired_query q r rollback route legal
    let request := (motionQuery q motion).getD .nop
    have picked : motionQuery q r = some request := by
      rw [requestEq]
      change motionQuery q (if rollback then .undo else .move) =
        some ((motionQuery q (if rollback then .undo else .move)).getD .nop)
      simp only [shape, Option.getD_some]
    have out : tagged =
        (SourceTour.oracle p rounds N root M.left M.back F a request x).map
          (Sum.inl ∘ motionReply) (w, ·, mem) := by
      rw [asMotion moving, picked, Option.elim_some]
    rw [out] at answerOk ⊢
    change (sysHere.encFrame (.inl (.inr (.inr (routeCallback q r))), none)).length ≤ W
      at frameBound
    change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (fg :: waiting) (((.inl (.inr (.inr (routeCallback q r))), none), none), (w, x, mem))
      remaining _ AnswerOk
    rw [route] at frameBound ⊢
    exact paired rollback route picked frameBound answerOk
  have localMove (rollback : Bool)
      (route : routeCallback q r = if rollback then .localUndo else .localMove) :
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (fg :: waiting) (((next, none), none), (w, x, mem)) remaining tagged AnswerOk := by
    let motion : GuardedMotion.Request := if rollback then .undo else .move
    have requestEq : r = motion := by
      rw [← routeCallback_request q r, route]
      cases rollback <;> rfl
    have moving : r ≠ .guard := by
      rw [requestEq]
      change (if rollback then GuardedMotion.Request.undo else .move) ≠ .guard
      cases rollback <;> simp
    have out : tagged =
        ((motionQuery q motion).elim (none, x) fun request =>
          SourceTour.oracle p rounds N root M.left M.back F a request x).map
            (Sum.inl ∘ motionReply) (w, ·, mem) := by
      rw [← requestEq]
      exact asMotion moving
    rw [out] at answerOk ⊢
    change (sysHere.encFrame (.inl (.inr (.inr (routeCallback q r))), none)).length ≤ W
      at frameBound
    change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (fg :: waiting) (((.inl (.inr (.inr (routeCallback q r))), none), none), (w, x, mem))
      remaining _ AnswerOk
    rw [route] at frameBound ⊢
    exact scoredTerminal_local_graph_calls ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision q r rollback waiting a fg M w x
          mem W
      remaining AnswerOk guardTag fixed route frameBound liveBound answerOk
  have guard (route : routeCallback q r = .exposure) :
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (fg :: waiting) (((next, none), none), (w, x, mem)) remaining tagged AnswerOk := by
    have requestEq : r = .guard := by
      rw [← routeCallback_request q r, route]
      rfl
    subst r
    have out : tagged = (.inl (.inr (.inl true)), w, x, mem) := by
      change ((guardedOracle (Q := scoreRequest) model (.inr (.inr (routeCallback q .guard)))
        (w, x, mem)).map Sum.inl id) = _
      rw [guardedOracle, routeCallback_request]
      have present := sourced rfl
      cases source : guardedSource q with
      | none => simp [source] at present
      | some k =>
        simp only [model, GuardedMotion.oracle_guard, source]
        rfl
    rw [out] at answerOk ⊢
    change (sysHere.encFrame (.inl (.inr (.inr (routeCallback q .guard))), none)).length ≤ W
      at frameBound
    change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (fg :: waiting) (((.inl (.inr (.inr (routeCallback q .guard))), none), none), (w, x, mem))
      remaining _ AnswerOk
    rw [route] at frameBound ⊢
    exact (scoredTerminal_exposure_calls ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision (fg :: waiting) a (w, x, mem)
      0 W AnswerOk frameBound (Nat.zero_le _) liveBound answerOk).weaken_budget (Nat.zero_le _)
  cases route : routeCallback q r with
  | exposure => exact guard route
  | move => exact pair false route
  | undo => exact pair true route
  | localMove => exact localMove false route
  | localUndo => exact localMove true route
  | guard | product _ =>
    cases r <;> simp only [routeCallback, chooseCallback] at route <;>
      first | cases route | (split at route <;> cases route)

/-- The subcalls needed by a guarded source transition. Finite replies preserve
the invariant and recursive contours have smaller row clocks. The guard accepts every
source, without a call. -/
@[expose] def ScoredGuardedChildren (M : PairedRowMotion m K) (root : Context m)
    (q : Query K) (a : α) (W coeff : ℕ)
    (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop) : Prop :=
  let sysHere := (scoreTerminal).withRequestTrace
  let graph := SourceTour.graph p rounds N root M.left M.back F a
  let model (r : GuardedMotion.Request) (s : ℕ × ℕ × C) :=
    let (w, x, mem) := s
    (GuardedMotion.oracle graph (fun _ => true) q r x).map id (w, ·, mem)
  let clock := (root.query.getD ⟨0, 0, 0⟩).budget
  let tagged r (s : ℕ × ℕ × C) :=
    (guardedOracle (Q := scoreRequest) model (.inr (.inr (routeCallback q r))) s).map
      (Sum.inl : StackReply scoreBaseReply K → scoreTerminalReply) id
  (∀ r s, Inv s → Inv (tagged r s).2 ∧ AnswerOk (tagged r s).1) ∧
  (∀ (r : GuardedMotion.Request) request tag w x mem, motionQuery q r = some request →
    Inv (w, x, mem) →
    let product := pairedReply p rounds N M (pairedRequest p rounds N root request) tag x
    Inv (w, product.2, mem) ∧ AnswerOk (.inl (productReply product.1))) ∧
  (∀ (child : PairedChild m K) (trail : List sysHere.Frame) w x mem,
    let cmd := childContourCommand child
    let childReq : scoreTerminalCall := .inr (.inr cmd)
    let out := walkMotionAnswer child.forward x (M.move child.row child.forward
      child.port x)
    Inv (w, x, mem) → 0 < child.row.clock → child.row.clock < clock →
    ((scoreTerminal).par ((childReq, trail), a)).contour = (child.context, cmd) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      trail (((childReq, none), none), (w, x, mem))
      (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock)
      (.inr out.1, w, out.2, mem) AnswerOk)

/-- Execute a guarded source query on the scored stack using its accepting guard and the
strictly smaller contours requested by paired movement. The fixed callback charge is
available independently of the row clock. -/
theorem scoredTerminal_guarded_graph_calls
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ G B D : ℕ, ∀ (coeff fixedCost : ℕ), D ≤ coeff → ∀ (M : PairedRowMotion m K),
      (∀ row dir port cursor, row.clock = 0 → M.move row dir port cursor = none) →
      ∀ (q : Query K) (waiting : List sysHere.Frame) (a : α)
        (word cursor : ℕ) (memory : C) (W : ℕ)
        (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let root := scoreRoot waiting a
      let graph := SourceTour.graph p rounds N root M.left M.back F a
      let result := transitionReply graph q cursor
      let entry : scoreTerminalCall := .inl (.inr (.inl q))
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let fuel := B + coeff * clock + fixedCost
      let allowance := 2 * (scoreTerminalEnc entry).length + G + fuel
      let live := (word, cursor, memory)
      q.Normalized →
      (∀ k i, q = .pre k (.motion i) → SourceTour.Legal p rounds N F.dIn root k ∧
        Candidate.motion i ∈ graph.cands k) →
      (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
      (sysHere.encFrame (entry, none)).length ≤ W → allowance ≤ W →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live →
      AnswerOk (.inl (motionReply result.1)) →
      ScoredGuardedChildren ec e F base rowContext hcontext forward p rounds capacity N depth hN
        hdepth classify θ b precision M root q a W coeff Inv AnswerOk →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        waiting (((entry, none), none), live) allowance
        (result.map (Sum.inl ∘ motionReply) (word, ·, memory)) AnswerOk := by
  intro P sysHere
  obtain ⟨G, guardCalls⟩ := scoredTerminal_guarded_calls ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  obtain ⟨B, D, pairCalls⟩ := scoredTerminal_paired_graph_calls ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
  refine ⟨G, B, D, ?_⟩
  intro coeff fixedCost degree M hzero q waiting a word cursor memory W Inv AnswerOk
    root graph result entry clock fuel allowance live normalized legal fixed
    entryBound budgetBound stateBound inv ok children
  obtain ⟨replyFits, productFits, contours⟩ := children
  let model (r : GuardedMotion.Request) (s : ℕ × ℕ × C) :=
    let (w, x, mem) := s
    (GuardedMotion.oracle graph (fun _ => true) q r x).map id (w, ·, mem)
  let oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C :=
    fun request s => request.elim (fun t =>
      (guardedOracle (Q := scoreRequest) model t s).map Sum.inl id) (fun _ => (.inr none, s))
  have run := scoredTerminal_guarded_graph_runsTo ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision q waiting a M
    oracle word cursor memory normalized legal (fun _ _ => rfl)
  refine guardCalls q waiting a oracle live _ fuel W Inv AnswerOk
    run entryBound budgetBound stateBound inv ok ?_
  intro z r s next _ sourced frameBound childBound hs
  obtain ⟨w, x, mem⟩ := s
  let fg : sysHere.Frame := (entry, some ⟨scoreLift scoreGuard, z⟩)
  obtain ⟨after, answerOk⟩ := replyFits r (w, x, mem) hs
  refine ⟨after, ?_⟩
  refine scoredTerminal_guarded_callback_calls ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision q r waiting a fg M w x mem
    W (2 * (scoreTerminalEnc next).length + fuel) AnswerOk rfl fixed normalized sourced
    frameBound (stateBound _ hs) answerOk ?_
  · intro rollback phase request out route picked phaseBound accepted
    have room : B + coeff * clock ≤ W := by
      have baseFuel : B + coeff * clock ≤ fuel := Nat.le_add_right _ _
      exact baseFuel.trans ((Nat.le_add_left _ _).trans budgetBound)
    refine (pairCalls coeff degree M hzero q r rollback waiting a fg w x mem W Inv AnswerOk
      rfl fixed route normalized phaseBound room stateBound hs accepted ?_ ?_).weaken_budget
      ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    · intro tag w' x' mem' good
      exact productFits r request tag w' x' mem' picked good
    · intro undo fm w' x' mem' child tag childReq history parent output
        _ good _ replay positive earlier
      apply contours child (scoreProductFrame undo :: history) w' x' mem' good positive earlier
      have step := scoredTerminal_replay_cons ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision a childReq
        (scoreProductFrame undo) history
      exact (congrArg WalkParameters.contour (congrArg Prod.fst step)).trans replay

/-- The scored product controller dispatches to the checked child contour
and translates its reply. A failed child check returns without a subcall. -/
theorem scoredTerminal_product_runsTo (undo : Option (Fin K))
    (history : List (scoreTerminal).Frame) (a : α) (live : ℕ × ℕ × C)
    (oracle : scoreTerminalCall → (ℕ × ℕ × C) →
      (StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C) :
    let P := scoreTerminal
    let traceSystem := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
    let proc := traceSystem.proc (scoreControl (.product undo))
    let parent := traceSystem.par ((entry, history), a)
    let output := (productRowInput p rounds N depth (undo.elim .left .undo)
        parent.1.motionSite).elim
      (.inl (productReply (.inr (.inl false))), live) fun child =>
        (oracle (.inr (.inr (childContourCommand child))) live).map (walkProductReply undo) id
    proc.RunsTo parent oracle (proc.start parent, none) live output := by
  intro P traceSystem entry proc parent output
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  have raw := walkEvaluator_product_runsTo scoreOrdinary (rowContext ∘ Prod.fst)
    (budget_comp_linear (g := rowContext) hcontext (fst ep extra))
    (fun (_, _, site) => site) (snd ep extra).snd'
    scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K)
    scoreExpose p rounds capacity N depth F hN hdepth undo history a oracle live
  exact P.withRequestTrace_runsTo raw

/-- Run a contour on the scored evaluator. Local edges are executed at a
leaf, and a selector receives the remaining budget after the actual contour
frame and stack delimiter are charged. -/
theorem scoredTerminal_contour_graph_calls :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ A : ℕ, ∀ (cmd : ContourCommand K) (waiting : List sysHere.Frame) (a : α)
      (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
      (moves : PairedRowMotion m K) (word cursor : ℕ) (memory : C)
      (out : Option (ℕ ⊕ WalkState K) × ℕ) (budget W reserve : ℕ)
      (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inr (.inr cmd)
      let kind := scoreControl .contour
      let params := sysHere.par ((entry, waiting), a)
      let raw := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
      let root := scoreRoot waiting a
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let reply := walkGraphReply p rounds N root capacity keep exposed moves F a
      let frame z : sysHere.Frame := (entry, some ⟨kind, z⟩)
      let answered q (s : ℕ × ℕ × C) :=
        let (w, x, mem) := s
        (reply q x).map (Sum.inr : Option (ℕ ⊕ WalkState K) → scoreTerminalReply) (w, ·, mem)
      raw.RunsTo params.1.contour reply (raw.start params.1.contour, none) cursor out →
      (sysHere.encFrame (entry, none)).length ≤ W → budget ≤ W →
      2 * (scoreTerminalEnc entry).length + A * (clock + 1) + reserve ≤ budget →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv (word, cursor, memory) →
      AnswerOk (.inr out.1) →
      (∀ q s, Inv s → Inv (answered q s).2 ∧ AnswerOk (answered q s).1) →
      (∀ z q s,
        let ask : scoreTerminalCall := .inr (.inl q)
        let remaining := budget - ((sysHere.encFrame (frame z)).length + 1)
        (sysHere.proc kind).Saves params z ask → walkNeedsSelection q = true → Inv s →
        (sysHere.encFrame (ask, none)).length ≤ W → remaining ≤ W →
        2 * (scoreTerminalEnc ask).length + reserve ≤ remaining →
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (frame z :: waiting) (((ask, none), none), s) remaining (answered q s) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
        (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) AnswerOk := by
  intro P sysHere
  let _ := P.finite
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  obtain ⟨E, charge⟩ := walkEvaluator_contour_charge scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
  let fixed := 2 * Nat.card P.κ + 66 + 8 * (encNat (K + 2)).length
  refine ⟨E + fixed, ?_⟩
  intro cmd waiting a keep exposed moves word cursor memory out budget W reserve Inv AnswerOk
    entry kind params raw root clock reply frame answered traversal initial room allowance size
    good accepted preserved selected
  let oracle (q : scoreTerminalCall) (s : ℕ × ℕ × C) : scoreTerminalReply × ℕ × ℕ × C :=
    match q with
    | .inr (.inl q) => answered q s
    | _ => (.inr none, s)
  have native := walkEvaluator_contour_runsTo scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
    cmd waiting a reply oracle (fun _ _ _ _ => rfl) word cursor memory out traversal
  have run : (sysHere.proc kind).RunsTo params oracle
      ((sysHere.proc kind).start params, none) (word, cursor, memory)
      (.inr out.1, word, out.2, memory) :=
    P.withRequestTrace_runsTo (k := kind) (params := params) native
  have pay {z : (sysHere.proc kind).Z} {ask : scoreTerminalCall}
      (hSave : (sysHere.proc kind).Saves params z ask) :
      ∃ q : WalkRequest K, ask = .inr (.inl q) ∧
        (sysHere.encFrame (frame z)).length + 1 + 2 * (scoreTerminalEnc ask).length + reserve ≤
          budget := by
    have shape : ∃ q,
        (walkControl p rounds N root capacity F.dIn).Saves
          (WalkLegal p rounds N root capacity F.dIn)
          cmd.cap z q ∧ ask = .inr (.inl q) := hSave
    obtain ⟨q, _, rfl⟩ := shape
    have bound := charge (cmd := cmd) (waiting := waiting) (a := a) (q := q) hSave
    change (sysHere.encFrame (frame z)).length + 1 +
        2 * (scoreTerminalEnc (Sum.inr (Sum.inl q))).length ≤
      2 * (scoreTerminalEnc entry).length + 2 * Nat.card P.κ + 66 +
        8 * (encNat (cmd.cap + 1)).length + E * (TerminalFrame.stackClock p rounds N root [] + 1)
      at bound
    rw [TerminalFrame.stackClock_nil] at bound
    have cap : (encNat (cmd.cap + 1)).length ≤ (encNat (K + 2)).length := by
      apply Turing.MultiTapeTM.length_encNat_mono
      cases cmd <;> simp [ContourCommand.cap]
    have scale : fixed ≤ fixed * (clock + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos clock)
    have head : 2 * Nat.card P.κ + 66 + 8 * (encNat (cmd.cap + 1)).length ≤
        fixed * (clock + 1) := by
      refine le_trans ?_ scale
      dsimp only [fixed]
      omega
    change _ ≤ _ + E * (clock + 1) at bound
    change 2 * (scoreTerminalEnc entry).length + (E + fixed) * (clock + 1) + reserve ≤ budget
      at allowance
    rw [Nat.add_mul] at allowance
    exact ⟨q, rfl, by omega⟩
  refine scoredTerminal_calls_at_remaining_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision entry waiting a kind oracle _ _
    budget W Inv AnswerOk rfl run initial room size good accepted ?_ ?_
  · intro z ask hSave
    obtain ⟨_, _, enough⟩ := pay hSave
    exact (Nat.le_add_right _ _).trans enough
  · intro z ask s hSave askBound remainderBound live
    obtain ⟨q, rfl, enough⟩ := pay hSave
    obtain ⟨restore, admissible⟩ := preserved q s live
    refine ⟨restore, ?_⟩
    cases choose : walkNeedsSelection q with
    | true =>
      apply selected z q s hSave choose live askBound remainderBound
      apply Nat.le_sub_of_add_le
      change 2 * (scoreTerminalEnc (Sum.inr (Sum.inl q))).length + reserve +
        ((sysHere.encFrame (frame z)).length + 1) ≤ budget
      omega
    | false =>
      obtain ⟨w, x, mem⟩ := s
      obtain ⟨isLeaf, result⟩ := walkEvaluator_local scoreOrdinary (rowContext ∘ Prod.fst)
        owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
        scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
          hdepth
        keep exposed moves q (frame z :: waiting) a w x mem choose
      have answer : sysHere.leaf (((.inr (.inl q), frame z :: waiting), (w, x, mem)), a) =
          answered q (w, x, mem) := result
      change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (frame z :: waiting) ((((.inr (.inl q)), none), none), w, x, mem) _
        (answered q (w, x, mem)) AnswerOk
      rw [← answer]
      have leafOk : AnswerOk
          (sysHere.leaf (((.inr (.inl q), frame z :: waiting), (w, x, mem)), a)).1 := by
        rw [answer]
        exact admissible
      have dispatch : sysHere.kind (.inr (.inl q)) = none := isLeaf
      exact ProcSystem.calls_leaf dispatch askBound (size _ live) AnswerOk leafOk

/-- The scored evaluator pays for both suspended frames and the selector's
next motion request from the contour clock. Nontrivial motion belongs to a
forward selector or an entered inverse. Exact-leaf reversal issues a no-op. -/
theorem scoredTerminal_contour_selector_charge :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List sysHere.Frame} {a : α}
      {req : WalkRequest K} {direction : Bool} {q : Query K}
      {f : (sysHere.proc (scoreControl .contour)).Z}
      {z : (sysHere.proc (scoreControl (.selector direction))).Z},
      let entry : scoreTerminalCall := .inr (.inr cmd)
      let ask : scoreTerminalCall := .inr (.inl req)
      let motion : scoreTerminalCall := .inl (.inr (.inl q))
      let fc : sysHere.Frame := (entry, some ⟨scoreControl .contour, f⟩)
      let fs : sysHere.Frame := (ask, some ⟨scoreControl (.selector direction), z⟩)
      let root := scoreRoot waiting a
      sysHere.kind ask = some (scoreControl (.selector direction)) →
      (sysHere.proc (scoreControl .contour)).Saves
        (sysHere.par ((entry, waiting), a)) f ask →
      (sysHere.proc (scoreControl (.selector direction))).Saves
        (sysHere.par ((ask, fc :: waiting), a)) z motion →
      ((sysHere.encFrame fc).length + (sysHere.encFrame fs).length + 2 +
        2 * (scoreTerminalEnc motion).length ≤
          2 * (scoreTerminalEnc entry).length + C * ((root.query.getD ⟨0, 0, 0⟩).budget + 1)) ∧
      (q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i))) ∧
      (q ≠ .nop → (direction = true ∧ ∃ k lag o, req = .step (.walk k lag o)) ∨
        (direction = false ∧ ∃ record older token o,
          req = .back (.node (.select (.entered record older))) (.walk token o))) := by
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) :=
    let (_, _, site) := regs
    site
  obtain ⟨C, pay⟩ := walkEvaluator_selection_motion_charge scoreOrdinary
    (rowContext ∘ Prod.fst) owner getSite (snd ep extra).snd' scoreCall
    (scoredOrdinalCall_space e K) scoredOrdinalReply
    (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth
  refine ⟨C, ?_⟩
  intro cmd waiting a req direction q f z entry ask motion fc fs root selected hc hs
  exact pay (q := q) selected hc hs

/-- On the scored request-trace evaluator, a recursively called product
contour starts in the checked child row. A single uniform coefficient pays
for the five live frames and the tagged child request from the clock drop. -/
theorem scoredTerminal_contour_product_charge
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let traceSystem := P.withRequestTrace
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List traceSystem.Frame} {a : α}
      {request : WalkRequest K} {forward rollback : Bool} {q : Query K}
      {undo : Option (Fin K)} {childReq : scoreTerminalCall}
      {f : (traceSystem.proc (scoreControl .contour)).Z}
      {z : (traceSystem.proc (scoreControl (.selector forward))).Z}
      {zg : (traceSystem.proc (scoreLift scoreGuard)).Z}
      {zm : (traceSystem.proc (scoreLift scorePaired)).Z}
      {zp : (traceSystem.proc (scoreControl (.product undo))).Z},
      let entry : scoreTerminalCall := .inr (.inr cmd)
      let ask : scoreTerminalCall := .inr (.inl request)
      let motion : scoreTerminalCall := .inl (.inr (.inl q))
      let phase : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
      let product : scoreTerminalCall := .inl (productCall (undo.elim .left .undo))
      let fc : traceSystem.Frame := (entry, some ⟨scoreControl .contour, f⟩)
      let fs : traceSystem.Frame := (ask, some ⟨scoreControl (.selector forward), z⟩)
      let fg : traceSystem.Frame := (motion, some ⟨scoreLift scoreGuard, zg⟩)
      let fm : traceSystem.Frame := (phase, some ⟨scoreLift scorePaired, zm⟩)
      let fp : traceSystem.Frame := (product, some ⟨scoreControl (.product undo), zp⟩)
      let history := fm :: fg :: fs :: fc :: waiting
      let parent := traceSystem.par ((product, history), a)
      let childPar := P.replayRequest a parent childReq
      let root := scoreRoot waiting a
      ((forward = true ∧ ∃ k lag o, request = .step (.walk k lag o)) ∨
        (forward = false ∧ ∃ r older token o,
          request = .back (.node (.select (.entered r older))) (.walk token o))) →
      (traceSystem.proc (scoreControl .contour)).Saves
        (traceSystem.par ((entry, waiting), a)) f ask →
      (traceSystem.proc (scoreControl (.selector forward))).Saves
        (traceSystem.par ((ask, fc :: waiting), a)) z motion →
      (traceSystem.proc (scoreLift scoreGuard)).Saves
        (traceSystem.par ((motion, fs :: fc :: waiting), a)) zg phase →
      (traceSystem.proc (scoreLift scorePaired)).Saves
        (traceSystem.par ((phase, fg :: fs :: fc :: waiting), a)) zm product →
      (traceSystem.proc (scoreControl (.product undo))).Saves parent zp childReq →
      ∃ child, productRowInput p rounds N depth (undo.elim .left .undo)
          parent.1.motionSite = some child ∧
        childReq = .inr (.inr (childContourCommand child)) ∧
        childPar.1.contour = (child.context, childContourCommand child) ∧
        0 < child.row.clock ∧ child.row.clock < (root.query.getD ⟨0, 0, 0⟩).budget ∧
        (traceSystem.encFrame fc).length + (traceSystem.encFrame fs).length +
            (traceSystem.encFrame fg).length + (traceSystem.encFrame fm).length +
            (traceSystem.encFrame fp).length + 5 +
            2 * (scoreTerminalEnc childReq).length + C * child.row.clock ≤
          2 * (scoreTerminalEnc entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P traceSystem
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) :=
    let (_, _, site) := regs
    site
  obtain ⟨G, D, guard, paired⟩ := scoredOrdinary_phase_charges ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth
  have pairedCharge {params : Par × Query K × Option (Context m × Query K)}
      {z : ((scoreOrdinary).proc scorePaired).Z} (rollback : Bool)
      {tag : ProductVisit.Request K}
      (h : ((scoreOrdinary).proc scorePaired).Saves params z (productCall tag)) :=
    (paired rollback h).choose_spec.2
  have guardCharge {q : Query K} {waiting : List (scoreOrdinary).Frame} {a : α}
      {z : ((scoreOrdinary).proc scoreGuard).Z} {tag : Callback K}
      (h : ((scoreOrdinary).proc scoreGuard).Saves
        ((scoreOrdinary).par ((.inr (.inl q), waiting), a)) z (.inr (.inr tag))) :=
    (guard h).choose_spec.2.1
  obtain ⟨C, pay⟩ := walkEvaluator_contour_product_charge scoreOrdinary (rowContext ∘ Prod.fst)
    owner getSite (snd ep extra).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K)
    scoreExpose p rounds capacity N depth F hN hdepth scoreGuard scorePaired G D guardCharge
      pairedCharge
  refine ⟨C, ?_⟩
  intro cmd waiting a req direction rollback q undo childReq f z zg zm zp entry ask motion phase
    product fc fs fg fm fp history parent childPar root route hc hs hg hm hp
  have scope (child : PairedChild m K)
      (checked : productRowInput p rounds N depth (undo.elim .left .undo)
        parent.1.motionSite = some child) :=
    scoredTerminal_product_child_replay ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
      q rollback undo (fs :: fc :: waiting) a child fg fm fp rfl rfl rfl checked
  have site (child : PairedChild m K)
      (checked : productRowInput p rounds N depth (undo.elim .left .undo)
        parent.1.motionSite = some child) :
      parent.1.motionSite = (motionQuery q (if rollback then .undo else .move)).map (root, ·) :=
    (scope child checked).1
  obtain ⟨child, checked, routed, charge⟩ :=
    pay (q := q) (rollback := rollback) (undo := undo) route site hc hs hg hm hp
  have lookup : productRowInput p rounds N depth (undo.elim .left .undo)
      ((motionQuery q (if rollback then .undo else .move)).map (root, ·)) = some child := by
    rw [← site child checked]
    exact checked
  obtain ⟨_, _, _, _, positive, drop⟩ := productRowInput_guarded_row p rounds N depth
    root q undo rollback (replayRoot_valid rounds depth _).2.1 lookup
  have replayed := scoredTerminal_replay_cons ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision a childReq fp history
  have contour : childPar.1.contour = (child.context, childContourCommand child) := by
    change traceSystem.par ((childReq, fp :: history), a) = childPar at replayed
    rw [← replayed, routed]
    exact (scope child checked).2
  exact ⟨child, checked, routed, contour, positive, drop, charge⟩

/-- A product callback under a contour can spend the budget left after its
four waiting frames. An admitted child uses the smaller contour's certificate,
which may use that the child's row is the lower row of a paired replay from the
root, and pays its product frame from the same clock decrease. -/
theorem scoredTerminal_contour_product_calls
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ D : ℕ, ∀ (coeff : ℕ), D ≤ coeff → ∀ (M : PairedRowMotion m K),
      (∀ row dir port cursor, row.clock = 0 → M.move row dir port cursor = none) →
      ∀ {cmd : ContourCommand K} {waiting : List sysHere.Frame} {a : α}
        {req : WalkRequest K} {direction rollback : Bool} {q : Query K}
        {undo : Option (Fin K)}
        {f : (sysHere.proc (scoreControl .contour)).Z}
        {z : (sysHere.proc (scoreControl (.selector direction))).Z}
        {zg : (sysHere.proc (scoreLift scoreGuard)).Z}
        {zm : (sysHere.proc (scoreLift scorePaired)).Z}
        (request : Query K) (word cursor : ℕ) (memory : C) (budget W : ℕ)
        (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inr (.inr cmd)
      let ask : scoreTerminalCall := .inr (.inl req)
      let motion : scoreTerminalCall := .inl (.inr (.inl q))
      let phase : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
      let tag := undo.elim .left ProductVisit.Request.undo
      let product : scoreTerminalCall := .inl (productCall tag)
      let fc : sysHere.Frame := (entry, some ⟨scoreControl .contour, f⟩)
      let fs : sysHere.Frame := (ask, some ⟨scoreControl (.selector direction), z⟩)
      let fg : sysHere.Frame := (motion, some ⟨scoreLift scoreGuard, zg⟩)
      let fm : sysHere.Frame := (phase, some ⟨scoreLift scorePaired, zm⟩)
      let fp := scoreProductFrame undo
      let history := fm :: fg :: fs :: fc :: waiting
      let parent := sysHere.par ((product, history), a)
      let root := scoreRoot waiting a
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let spent := (sysHere.encFrame fc).length + (sysHere.encFrame fs).length +
        (sysHere.encFrame fg).length + (sysHere.encFrame fm).length + 4
      let live := (word, cursor, memory)
      let result := (pairedReply p rounds N M (pairedRequest p rounds N root request)
        tag cursor).map (Sum.inl ∘ productReply) (word, ·, memory)
      ((direction = true ∧ ∃ k lag o, req = .step (.walk k lag o)) ∨
        (direction = false ∧ ∃ r older token o,
          req = .back (.node (.select (.entered r older))) (.walk token o))) →
      (sysHere.proc (scoreControl .contour)).Saves
        (sysHere.par ((entry, waiting), a)) f ask →
      (sysHere.proc (scoreControl (.selector direction))).Saves
        (sysHere.par ((ask, fc :: waiting), a)) z motion →
      (sysHere.proc (scoreLift scoreGuard)).Saves
        (sysHere.par ((motion, fs :: fc :: waiting), a)) zg phase →
      (sysHere.proc (scoreLift scorePaired)).Saves
        (sysHere.par ((phase, fg :: fs :: fc :: waiting), a)) zm product →
      motionQuery q (if rollback then .undo else .move) = some request →
      (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
      2 * (scoreTerminalEnc entry).length + coeff * clock ≤ budget → budget ≤ W →
      (sysHere.encFrame (product, none)).length ≤ W →
      ((encMotionState ec) live).length ≤ W → ((encMotionState ec) result.2).length ≤ W →
      AnswerOk result.1 →
      (∀ child, productRowInput p rounds N depth tag parent.1.motionSite = some child →
        let cmd := childContourCommand child
        let childReq : scoreTerminalCall := .inr (.inr cmd)
        let out := walkMotionAnswer child.forward cursor
          (M.move child.row child.forward child.port cursor)
        (P.par ((childReq, fp :: history), a)).contour = (child.context, cmd) →
        replayRoot rounds depth child.context = child.context →
        (child.context.modulus = root.modulus ∧ child.context.roof = root.roof) →
        (∃ o d u, replayPaired p rounds N root o d = some u ∧ u.row = child.row) →
        (sysHere.encFrame (childReq, none)).length ≤ W →
        2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock ≤ W →
        0 < child.row.clock → child.row.clock < clock →
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (fp :: history) (((childReq, none), none), live)
          (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock)
          (.inr out.1, word, out.2, memory) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        history (((product, none), none), live) (budget - spent) result AnswerOk := by
  intro P sysHere
  obtain ⟨D, pay⟩ := scoredTerminal_contour_product_charge ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
  refine ⟨D, ?_⟩
  intro coeff degree M hzero cmd waiting a req direction rollback q undo f z zg zm
    request word cursor memory budget W AnswerOk entry ask motion phase tag product
    fc fs fg fm fp history parent root clock spent live result route hc hs hg hm
    moveRequest fixed room budgetBound entrySize liveSize resultSize ok children
  have rawEq : (P.par ((.inr (.inl .idle), fs :: fc :: waiting), a)).contour.1 = root :=
    fixed
  have site := (scoredTerminal_paired_sites ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision q rollback
    (fs :: fc :: waiting) a fg rfl).2 tag fm rfl
  change parent.1.motionSite = (motionQuery q (if rollback then .undo else .move)).map
    ((P.par ((.inr (.inl .idle), fs :: fc :: waiting), a)).contour.1, ·) at site
  rw [moveRequest, Option.map_some, rawEq] at site
  obtain ⟨env, group, kind⟩ := replayRoot_valid rounds depth
    (P.par ((.inr (.inl .idle), waiting), a)).contour.1
  let lookup := productRowInput p rounds N depth tag parent.1.motionSite
  have value := scoredTerminal_product_graph_reply
    p rounds N depth M hzero undo root request word cursor memory env group kind
  change result = _ at value
  have read : productRowInput p rounds N depth tag (some (root, request)) = lookup :=
    congrArg (productRowInput p rounds N depth tag) site.symm
  rw [read] at value
  cases checked : lookup with
  | none =>
    have rejected : result = (.inl (productReply (.inr (.inl false))), live) := by
      rw [checked, Option.elim_none] at value
      exact value
    rw [rejected] at ok ⊢
    exact scoredTerminal_product_calls_of_none ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision undo history a live W _ AnswerOk
      checked entrySize liveSize ok
  | some child =>
    let cmd := childContourCommand child
    let childReq : scoreTerminalCall := .inr (.inr cmd)
    let out := walkMotionAnswer child.forward cursor (M.move child.row child.forward
      child.port cursor)
    let returned : scoreTerminalReply × ℕ × ℕ × C := (.inr out.1, word, out.2, memory)
    have translated : returned.map (walkProductReply undo) id = result := by
      rw [checked, Option.elim_some] at value
      exact value.symm
    rw [← translated] at resultSize ok ⊢
    obtain ⟨zp, productFrame, hp⟩ := scoredTerminal_product_saves ec e F base rowContext
      hcontext forward p rounds capacity N depth hN hdepth classify θ b precision undo history a
          child
      checked
    obtain ⟨found, chosen, _, childContext, positive, smaller, paid⟩ :=
      pay (waiting := waiting) (q := q) (rollback := rollback) (undo := undo) route hc hs hg hm hp
    have same := Option.some.inj (chosen.symm.trans checked)
    subst found
    have context : (P.par ((childReq, fp :: history), a)).contour = (child.context, cmd) := by
      have replayed := scoredTerminal_replay_cons ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision a childReq fp history
      change (sysHere.par ((childReq, fp :: history), a)).1.contour = _
      rw [replayed]
      simpa only [productFrame] using! childContext
    have paidD : spent + (sysHere.encFrame fp).length + 1 +
        (2 * (scoreTerminalEnc childReq).length + D * child.row.clock) ≤
          2 * (scoreTerminalEnc entry).length + D * clock := by
      change fp = (product, some ⟨scoreControl (.product undo), zp⟩) at productFrame
      rw [productFrame]
      change (sysHere.encFrame fc).length + (sysHere.encFrame fs).length +
          (sysHere.encFrame fg).length + (sysHere.encFrame fm).length + 4 +
          (sysHere.encFrame (product, some ⟨scoreControl (.product undo), zp⟩)).length + 1 +
          (2 * (scoreTerminalEnc childReq).length + D * child.row.clock) ≤ _
      change (sysHere.encFrame fc).length + (sysHere.encFrame fs).length +
          (sysHere.encFrame fg).length + (sysHere.encFrame fm).length +
          (sysHere.encFrame (product, some ⟨scoreControl (.product undo), zp⟩)).length + 5 +
          2 * (scoreTerminalEnc childReq).length + D * child.row.clock ≤
            2 * (scoreTerminalEnc entry).length + D * clock at paid
      omega
    have paidCoeff : spent + (sysHere.encFrame fp).length + 1 +
        (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock) ≤
          2 * (scoreTerminalEnc entry).length + coeff * clock := by
      obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le degree
      have earlier : child.row.clock ≤ clock := smaller.le
      have credit := Nat.mul_le_mul_left extra earlier
      rw [eq, Nat.add_mul, Nat.add_mul]
      omega
    have remaining : (sysHere.encFrame fp).length + 1 +
        (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock) ≤ budget - spent := by
      apply Nat.le_sub_of_add_le
      exact (le_of_eq (by ring)).trans (paidCoeff.trans room)
    have selected : productRowInput p rounds N depth tag (some (root, request)) = some child :=
      read.trans checked
    have paired := (Option.filter_eq_some_iff.mp
      (by simpa only [productRowInput, Option.isSome_some, ↓reduceIte] using selected)).1
    obtain ⟨env, group, kind⟩ := pairedSite_child_valid p rounds N depth hN hdepth paired
    have childFixed := replayRoot_of_valid rounds depth env group kind
    have constants := pairedSite_child_constants p rounds N depth root request paired
    have childSize : (sysHere.encFrame (childReq, none)).length ≤ W := by
      change (encPair scoreTerminalEnc (encOption sysHere.encZ) (childReq, none)).length ≤ W
      rw [length_encPair, encOption_none, List.length_nil]
      change 2 * (scoreTerminalEnc childReq).length + 1 + 0 ≤ W
      omega
    have childBudget : 2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock ≤ W := by
      omega
    exact scoredTerminal_product_calls_of_child ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision undo history a live child returned
          W
      (budget - spent) _ AnswerOk checked entrySize liveSize resultSize
      ((Nat.sub_le ..).trans budgetBound) remaining
      (children child checked context childFixed constants
        (pairedSite_child_replayPaired p rounds N depth root request paired) childSize childBudget
        positive smaller)
      ok

/-- Execute the paired phase under a suspended contour and selector. Local
callbacks use the remaining budget directly. Moving product callbacks charge
their saved frame and smaller contour to the original contour budget. -/
theorem scoredTerminal_contour_paired_graph_calls
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ D B : ℕ, ∀ (coeff : ℕ), D ≤ coeff → ∀ (M : PairedRowMotion m K),
      (∀ row dir port cursor, row.clock = 0 → M.move row dir port cursor = none) →
      ∀ {cmd : ContourCommand K} {waiting : List sysHere.Frame} {a : α}
        {req : WalkRequest K} {direction rollback : Bool} {q : Query K}
        {f : (sysHere.proc (scoreControl .contour)).Z}
        {z : (sysHere.proc (scoreControl (.selector direction))).Z}
        {zg : (sysHere.proc (scoreLift scoreGuard)).Z}
        (r : GuardedMotion.Request) (word cursor : ℕ) (memory : C) (budget W : ℕ)
        (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inr (.inr cmd)
      let ask : scoreTerminalCall := .inr (.inl req)
      let motion : scoreTerminalCall := .inl (.inr (.inl q))
      let phase : scoreTerminalCall := .inl (.inr (.inr (if rollback then .undo else .move)))
      let fc : sysHere.Frame := (entry, some ⟨scoreControl .contour, f⟩)
      let fs : sysHere.Frame := (ask, some ⟨scoreControl (.selector direction), z⟩)
      let fg : sysHere.Frame := (motion, some ⟨scoreLift scoreGuard, zg⟩)
      let history := fg :: fs :: fc :: waiting
      let root := scoreRoot waiting a
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let spent := (sysHere.encFrame fc).length + (sysHere.encFrame fs).length +
        (sysHere.encFrame fg).length + 3
      let request := (motionQuery q (if rollback then .undo else .move)).getD .nop
      let result := SourceTour.oracle p rounds N root M.left M.back F a request cursor
      let reply := pairedReply p rounds N M (pairedRequest p rounds N root request)
      let live := (word, cursor, memory)
      ((direction = true ∧ ∃ k lag o, req = .step (.walk k lag o)) ∨
        (direction = false ∧ ∃ record older token o,
          req = .back (.node (.select (.entered record older))) (.walk token o))) →
      (sysHere.proc (scoreControl .contour)).Saves
        (sysHere.par ((entry, waiting), a)) f ask →
      (sysHere.proc (scoreControl (.selector direction))).Saves
        (sysHere.par ((ask, fc :: waiting), a)) z motion →
      (sysHere.proc (scoreLift scoreGuard)).Saves
        (sysHere.par ((motion, fs :: fc :: waiting), a)) zg phase →
      routeCallback q r = (if rollback then .undo else .move) →
      q.Normalized →
      (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
      2 * (scoreTerminalEnc entry).length + coeff * clock ≤ budget →
      spent + B ≤ budget → budget ≤ W →
      (sysHere.encFrame (phase, none)).length ≤ W →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live →
      AnswerOk (.inl (motionReply result.1)) →
      (∀ tag w x mem, Inv (w, x, mem) →
        Inv (w, (reply tag x).2, mem) ∧ AnswerOk (.inl (productReply (reply tag x).1))) →
      (∀ (child : PairedChild m K) (trail : List sysHere.Frame) w x mem,
        let cmd := childContourCommand child
        let childReq : scoreTerminalCall := .inr (.inr cmd)
        let out := walkMotionAnswer child.forward x
          (M.move child.row child.forward child.port x)
        Inv (w, x, mem) →
        (P.par ((childReq, trail), a)).contour = (child.context, cmd) →
        replayRoot rounds depth child.context = child.context →
        (child.context.modulus = root.modulus ∧ child.context.roof = root.roof) →
        (∃ o d u, replayPaired p rounds N root o d = some u ∧ u.row = child.row) →
        trail.drop 5 = waiting →
        (sysHere.encFrame (childReq, none)).length ≤ W →
        2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock ≤ W →
        0 < child.row.clock → child.row.clock < clock →
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          trail (((childReq, none), none), (w, x, mem))
          (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock)
          (.inr out.1, w, out.2, mem) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        history (((phase, none), none), live) (budget - spent)
        (result.map (Sum.inl ∘ motionReply) (word, ·, memory)) AnswerOk := by
  intro P sysHere
  obtain ⟨D, runProduct⟩ := scoredTerminal_contour_product_calls ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
  obtain ⟨B, charge⟩ := scoredTerminal_paired_charge ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨D, B, ?_⟩
  intro coeff degree M hzero cmd waiting a req direction rollback q f z zg r word cursor memory
    budget W Inv AnswerOk entry ask motion phase fc fs fg history root clock spent request result
    reply live route hc hs hg branch legal fixed room phaseRoom budgetBound entrySize stateBound
    inv ok productFits children
  have rawEq : (P.par ((.inr (.inl .idle), fs :: fc :: waiting), a)).contour.1 = root :=
    fixed
  have normal : scoreRoot (fs :: fc :: waiting) a = root := rfl
  have fixedInner : (P.par ((.inr (.inl .idle), fs :: fc :: waiting), a)).contour.1 =
      scoreRoot (fs :: fc :: waiting) a := rawEq.trans normal.symm
  let model (call : scoreTerminalCall) (s : ℕ × ℕ × C) :
      scoreTerminalReply × ℕ × ℕ × C :=
    match call with
    | .inl (.inr (.inr (.product tag))) =>
      (reply tag s.2.1).map (Sum.inl ∘ productReply) (s.1, ·, s.2.2)
    | _ => (.inr none, s)
  obtain ⟨address, run⟩ := scoredTerminal_paired_source_run ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision M q r rollback
    (fs :: fc :: waiting) a fg word cursor memory model rfl fixedInner branch legal (by
      intros
      rfl)
  have sites := (scoredTerminal_paired_sites ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision q rollback
    (fs :: fc :: waiting) a fg rfl).2
  have phaseKind : sysHere.kind phase = some (scoreLift scorePaired) := by
    cases rollback <;> rfl
  have available : B ≤ budget - spent :=
    Nat.le_sub_of_add_le ((Nat.add_comm _ _).le.trans phaseRoom)
  refine scoredTerminal_calls_at_remaining_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision phase history a
        (scoreLift scorePaired)
    model live _ (budget - spent) W Inv AnswerOk phaseKind run entrySize
    ((Nat.sub_le ..).trans budgetBound) stateBound inv ok ?_ ?_
  · intro zm callRequest hSave
    exact (charge rollback history a hSave).choose_spec.2.trans available
  · intro zm callRequest s hSave frameBound _ good
    obtain ⟨tag, rfl, _⟩ := charge rollback history a hSave
    obtain ⟨w, x, mem⟩ := s
    let fm : sysHere.Frame := (phase, some ⟨scoreLift scorePaired, zm⟩)
    let residual := budget - (spent + ((sysHere.encFrame fm).length + 1))
    have site := sites tag fm rfl
    change (P.par ((.inl (productCall tag), fm :: history), a)).motionSite =
      (motionQuery q (if rollback then .undo else .move)).map
        ((P.par ((.inr (.inl .idle), fs :: fc :: waiting), a)).contour.1, ·) at site
    rw [rawEq, address, Option.map_some] at site
    obtain ⟨nextInv, answerOk⟩ := productFits tag w x mem good
    refine ⟨nextInv, ?_⟩
    change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (fm :: history) (((.inl (productCall tag), none), none), (w, x, mem))
      (budget - spent - ((sysHere.encFrame fm).length + 1))
      ((reply tag x).map (Sum.inl ∘ productReply) (w, ·, mem)) AnswerOk
    rw [Nat.sub_sub]
    have direct (t : ProductVisit.Request K) (same : tag = t)
        (left : t ≠ .left) (undo : ∀ i, t ≠ .undo i) :=
      scoredTerminal_product_local_calls_at_site ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision t (fm :: history) a w x mem W
        residual AnswerOk left undo M root request
        (replayRoot_valid rounds depth _).1 (replayRoot_valid rounds depth _).2.1
        (replayRoot_valid rounds depth _).2.2 (by simpa only [same] using site)
        (by simpa only [same] using frameBound) (stateBound _ good) (by
          change AnswerOk (.inl (productReply (reply t x).1))
          rwa [← same])
    have moving (undo : Option (Fin K)) (same : tag = undo.elim .left ProductVisit.Request.undo) :
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (fm :: history) (((.inl (productCall tag), none), none), (w, x, mem)) residual
          ((reply tag x).map (Sum.inl ∘ productReply) (w, ·, mem)) AnswerOk := by
      subst tag
      have call := runProduct coeff degree M hzero (waiting := waiting) (q := q)
        (rollback := rollback) (undo := undo) request w x mem budget W AnswerOk route hc hs hg
        hSave address fixed room budgetBound frameBound (stateBound _ good)
        (stateBound _ nextInv) answerOk (fun child _ context childFixed constants origin =>
          children child _ w x mem good context childFixed constants origin rfl)
      have sameBudget : budget - (spent +
          ((sysHere.encFrame fm).length + 1)) =
          budget - ((sysHere.encFrame fc).length + (sysHere.encFrame fs).length +
            (sysHere.encFrame fg).length + (sysHere.encFrame fm).length + 4) := by
        dsimp only [spent]
        omega
      change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (fm :: history) (((.inl (productCall (undo.elim .left .undo)), none), none), (w, x, mem))
        (budget - (spent + ((sysHere.encFrame fm).length + 1))) _ AnswerOk
      rw [sameBudget]
      exact call
    cases tag with
    | source => exact direct .source rfl (fun h => by cases h) (fun _ h => by cases h)
    | midpoint => exact direct .midpoint rfl (fun h => by cases h) (fun _ h => by cases h)
    | right => exact direct .right rfl (fun h => by cases h) (fun _ h => by cases h)
    | left => exact moving none rfl
    | undo i => exact moving (some i) rfl

/-- A guarded query under a contour dispatches local and paired motion at
the budget remaining after the actual saved frames. Guard and exposure
checks use that same budget and leave the shared registers restored. -/
theorem scoredTerminal_contour_guarded_graph_calls
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (base.par ((scoreCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ D B G : ℕ, ∀ (coeff : ℕ), D ≤ coeff → ∀ (M : PairedRowMotion m K),
      (∀ row dir port cursor, row.clock = 0 → M.move row dir port cursor = none) →
      ∀ {cmd : ContourCommand K} {waiting : List sysHere.Frame} {a : α}
        {req : WalkRequest K} {direction : Bool} {q : Query K}
        {f : (sysHere.proc (scoreControl .contour)).Z}
        {z : (sysHere.proc (scoreControl (.selector direction))).Z}
        (word cursor : ℕ) (memory : C) (budget W : ℕ)
        (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inr (.inr cmd)
      let ask : scoreTerminalCall := .inr (.inl req)
      let motion : scoreTerminalCall := .inl (.inr (.inl q))
      let fc : sysHere.Frame := (entry, some ⟨scoreControl .contour, f⟩)
      let fs : sysHere.Frame := (ask, some ⟨scoreControl (.selector direction), z⟩)
      let history := fs :: fc :: waiting
      let root := scoreRoot waiting a
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let spent := (sysHere.encFrame fc).length + (sysHere.encFrame fs).length + 2
      let graph := SourceTour.graph p rounds N root M.left M.back F a
      let result := transitionReply graph q cursor
      let live := (word, cursor, memory)
      let model : GuardedMotion.Request → (ℕ × ℕ × C) → (Bool ⊕ Answer K) × ℕ × ℕ × C :=
        fun r (w, x, mem) =>
          (GuardedMotion.oracle graph (fun _ => true) q r x).map id (w, ·, mem)
      let tagged r (s : ℕ × ℕ × C) :=
        (guardedOracle (Q := scoreRequest) model (.inr (.inr (routeCallback q r))) s).map
          (Sum.inl : StackReply scoreBaseReply K → scoreTerminalReply) id
      ((direction = true ∧ ∃ k lag o, req = .step (.walk k lag o)) ∨
        (direction = false ∧ ∃ record older token o,
          req = .back (.node (.select (.entered record older))) (.walk token o))) →
      (sysHere.proc (scoreControl .contour)).Saves
        (sysHere.par ((entry, waiting), a)) f ask →
      (sysHere.proc (scoreControl (.selector direction))).Saves
        (sysHere.par ((ask, fc :: waiting), a)) z motion →
      q.Normalized →
      (∀ k i, q = .pre k (.motion i) → SourceTour.Legal p rounds N F.dIn root k ∧
        Candidate.motion i ∈ graph.cands k) →
      (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
      2 * (scoreTerminalEnc entry).length + coeff * clock ≤ budget →
      spent + (2 * (scoreTerminalEnc motion).length + G) + B ≤ budget → budget ≤ W →
      (sysHere.encFrame (motion, none)).length ≤ W →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live →
      AnswerOk (.inl (motionReply result.1)) →
      (∀ r s, Inv s → Inv (tagged r s).2 ∧ AnswerOk (tagged r s).1) →
      (∀ (r : GuardedMotion.Request) request tag w x mem, motionQuery q r = some request →
        Inv (w, x, mem) →
        let product := pairedReply p rounds N M (pairedRequest p rounds N root request) tag x
        Inv (w, product.2, mem) ∧ AnswerOk (.inl (productReply product.1))) →
      (∀ (child : PairedChild m K) (trail : List sysHere.Frame) w x mem,
        let cmd := childContourCommand child
        let childReq : scoreTerminalCall := .inr (.inr cmd)
        let out := walkMotionAnswer child.forward x
          (M.move child.row child.forward child.port x)
        Inv (w, x, mem) →
        (P.par ((childReq, trail), a)).contour = (child.context, cmd) →
        replayRoot rounds depth child.context = child.context →
        (child.context.modulus = root.modulus ∧ child.context.roof = root.roof) →
        (∃ o d u, replayPaired p rounds N root o d = some u ∧ u.row = child.row) →
        trail.drop 5 = waiting →
        (sysHere.encFrame (childReq, none)).length ≤ W →
        2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock ≤ W →
        0 < child.row.clock → child.row.clock < clock →
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          trail (((childReq, none), none), (w, x, mem))
          (2 * (scoreTerminalEnc childReq).length + coeff * child.row.clock)
          (.inr out.1, w, out.2, mem) AnswerOk) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        history (((motion, none), none), live) (budget - spent)
        (result.map (Sum.inl ∘ motionReply) (word, ·, memory)) AnswerOk := by
  intro P sysHere
  obtain ⟨D, B, paired⟩ := scoredTerminal_contour_paired_graph_calls ec e F base rowContext
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision scopeReplay
  obtain ⟨G, charge⟩ := scoredTerminal_guarded_charge ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨D, B, G, ?_⟩
  intro coeff degree M hzero cmd waiting a req direction q f z word cursor memory
    budget W Inv AnswerOk entry ask motion fc fs history root clock spent graph
    result live model tagged route hc hs normalized legal fixed room branchRoom budgetRoom
    entryBound stateBound inv ok replyFits productFits contours
  have fixedInner : (P.par ((.inr (.inl .idle), history), a)).contour.1 =
      scoreRoot history a := fixed
  let oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C :=
    fun request s => request.elim (fun t =>
      (guardedOracle (Q := scoreRequest) model t s).map Sum.inl id) (fun _ => (.inr none, s))
  have run := scoredTerminal_guarded_graph_runsTo ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision q history a M
    oracle word cursor memory normalized legal (fun _ _ => rfl)
  refine scoredTerminal_calls_at_remaining_budget ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision motion history a
        (scoreLift scoreGuard)
    oracle live _ (budget - spent) W Inv AnswerOk rfl run entryBound
    ((Nat.sub_le ..).trans budgetRoom) stateBound inv ok ?_ ?_
  · intro zg callRequest hSave
    have paid := (charge q history a hSave).choose_spec.2.1
    change (sysHere.encFrame (motion, some ⟨scoreLift scoreGuard, zg⟩)).length + 1 +
      2 * (scoreTerminalEnc callRequest).length ≤ 2 * (scoreTerminalEnc motion).length + G at paid
    change (sysHere.encFrame (motion, some ⟨scoreLift scoreGuard, zg⟩)).length + 1 +
      2 * (scoreTerminalEnc callRequest).length ≤ budget - spent
    omega
  · intro zg callRequest s hSave frameBound _ good
    obtain ⟨r, rfl, paid, sourced⟩ := charge q history a hSave
    obtain ⟨w, x, mem⟩ := s
    let fg : sysHere.Frame := (motion, some ⟨scoreLift scoreGuard, zg⟩)
    let remaining := budget - (spent + ((sysHere.encFrame fg).length + 1))
    have paid' : (sysHere.encFrame fg).length + 1 +
        2 * (scoreTerminalEnc (.inl (.inr (.inr (routeCallback q r))))).length ≤
          2 * (scoreTerminalEnc motion).length + G := paid
    obtain ⟨after, accepted⟩ := replyFits r (w, x, mem) good
    refine ⟨after, ?_⟩
    change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (fg :: history) (((.inl (.inr (.inr (routeCallback q r))), none), none), (w, x, mem))
      (budget - spent - ((sysHere.encFrame fg).length + 1)) (tagged r (w, x, mem)) AnswerOk
    rw [Nat.sub_sub]
    refine scoredTerminal_guarded_callback_calls ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision q r history a fg M w x mem
      W remaining AnswerOk rfl fixedInner normalized sourced frameBound (stateBound _ good)
      accepted ?_
    · intro rollback phase request out branch picked phaseBound phaseOk
      let proc := sysHere.proc (scoreLift scoreGuard)
      let params := sysHere.par ((motion, history), a)
      have phaseSave : proc.Saves params zg phase := by
        change proc.Saves params zg (.inl (.inr (.inr (if rollback then .undo else .move))))
        rw [← branch]
        exact hSave
      have phaseRoom : (sysHere.encFrame fc).length + (sysHere.encFrame fs).length +
          (sysHere.encFrame fg).length + 3 + B ≤ budget := by
        dsimp only [spent] at branchRoom
        omega
      have ran := paired coeff degree M hzero (waiting := waiting) (q := q)
        (rollback := rollback) r w x mem budget W Inv AnswerOk route hc hs phaseSave branch
        normalized fixed room phaseRoom budgetRoom phaseBound stateBound good phaseOk
        (fun tag w x mem ready => productFits r request tag w x mem picked ready) contours
      have sameBudget : remaining = budget -
          ((sysHere.encFrame fc).length + (sysHere.encFrame fs).length +
            (sysHere.encFrame fg).length + 3) := by
        dsimp only [remaining, spent]
        omega
      rw [sameBudget]
      exact ran

local notation "scoreBackward" => backwardPortProc scoreCall (scoredOrdinalCall_space e K)
  scoredOrdinalReply (scoredOrdinalReply_space K) p.walk capacity N
  (backwardOnStack (eq := ScoreStack.encRequest e K)
    (eb := ScoreStack.encReply K) p m K rounds N F.dIn depth hN hdepth)

local notation "scoreMotion" =>
  scoredBackend ec (productDirectionProc forward scoreBackward) F p rounds N depth hN hdepth

local notation "scoreChildGuard" =>
  Proc.raw (nativeChildGuard (m := m) (K := K) scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) p rounds capacity N depth hN hdepth)

local notation "scoreBaseFrame" =>
  guardedBaseFrame base (scoreCall (Sum.inr (Sum.inl none))) rowContext hcontext scoreCall
    (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard

local notation "scoreBaseWaiting" =>
  baseWaiting base (scoreCall (Sum.inr (Sum.inl none))) rowContext hcontext scoreCall
    (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard

/-- Frame the guarded motion query before its optional replayed site. -/
private abbrev encScoreQuerySite (m K : ℕ) :=
  encPair (encQuery K) (encOption (encMotionSite m K))

local notation "scoreTerminalBaseFrame" =>
  walkOrdinaryFrame scoreOrdinary (rowContext ∘ Prod.fst)
    (budget_comp_linear (g := rowContext) hcontext
      (fst ep (encScoreQuerySite m K)))
    (fun (_, _, site) => site)
    (ComputableInSpace.snd' (snd ep (encScoreQuerySite m K)))
    scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
    (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth

/-- Include a base frame in the scored terminal evaluator, retaining its saved
controller state and adding the motion and terminal tags. -/
def scoredTerminalBaseFrame (frame : base.Frame) : (scoreTerminal).Frame :=
  scoreTerminalBaseFrame (scoreBaseFrame frame)

/-- The guarded score evaluator expands motion scopes into ordinary requests and
preserves the base history for score, ordinal and arithmetic calls. -/
private def scoredOrdinaryBaseWaiting (waiting : List (scoreOrdinary).Frame) : List base.Frame :=
  scoreBaseWaiting waiting

private theorem scoredOrdinaryBaseWaiting_prepend (requests : List (ScoreStack.StackRequest e K))
    (waiting : List (scoreOrdinary).Frame) :
    let project := scoredOrdinaryBaseWaiting ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth
    project (requests.map (fun q => (.inl q, none)) ++ waiting) =
      requests.map (fun q => (q, none)) ++ project waiting := by
  intro project
  induction requests with
  | nil => rfl
  | cons q qs ih =>
    change (q, none) :: project (qs.map (fun q => (.inl q, none)) ++ waiting) = _
    rw [ih]
    rfl

/-- Replay the row requests at a scored terminal call, including any scopes
installed by the enclosing source and ordinal controllers. -/
def scoredTerminalRowWaiting (waiting : List (scoreTerminal).Frame) : List base.Frame :=
  scoredOrdinaryBaseWaiting ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth ((walkProjection (m := m) scoreOrdinary scoreCall
      (.inl (.inl (scoreCall (.inr (.inl none))))) (waiting.map Prod.fst)).2)

private theorem scoredTerminalRowWaiting_avoids_marker
    (waiting : List (scoreTerminal).Frame) (u : ℕ)
    (noMarker : ∀ f ∈ waiting, f.1 ≠ .inl (.inl (.inl (.inl (some u))))) :
    ∀ f ∈ scoredTerminalRowWaiting ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision waiting,
      f.1 ≠ .inl (.inl (some u)) := by
  let marker : scoreRequest := .inl (.inl (some u))
  let entry : scoreTerminalCall := .inl (.inl (scoreCall (.inr (.inl none))))
  have requests : ∀ r ∈ waiting.map Prod.fst, r ≠ .inl (.inl marker) := by
    intro r hr
    obtain ⟨f, member, rfl⟩ := List.mem_map.mp hr
    exact noMarker f member
  have synthesized : ∀ r, scoreCall r ≠ marker := fun _ => Sum.inr_ne_inl
  have projected := walkProjection_avoids (m := m) scoreOrdinary scoreCall
    marker synthesized entry (waiting.map Prod.fst) requests
  exact waitingStep_avoids (m := m) base scoreCall marker synthesized _ projected

/-- The guarded-motion and terminal projections keep an older scored request.
This lets the rank controller carry a precision marker below the motion callers. -/
theorem scoredTerminalRowWaiting_append_score (waiting : List (scoreTerminal).Frame)
    (q : scoreRequest) (localState : Option (Σ k, ((scoreTerminal).proc k).Z)) :
    scoredTerminalRowWaiting ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision
        (waiting ++ [(.inl (.inl q), localState)]) =
      scoredTerminalRowWaiting ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision waiting ++ [(q, none)] := by
  unfold scoredTerminalRowWaiting
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [walkProjection_append_ordinary]
  exact baseWaiting_append_base base (scoreCall (.inr (.inl none))) rowContext hcontext
    scoreCall (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard _ q none

/-- The guarded source query installs an inner descriptor's scope before a row
callback. The outer exposure uses the enclosing row directly. -/
private theorem scoredTerminalRowWaiting_callback (q : Query K) (outer : Bool)
    (caller source : (scoreTerminal).Frame) (waiting : List (scoreTerminal).Frame)
    (guardTag : caller.1 = .inl (.inr (.inr (if outer then .exposure else .guard))))
    (sourceTag : source.1 = .inl (.inr (.inl q))) :
    let root := (walkProjection (m := m) scoreOrdinary scoreCall
      (.inr (.inl .idle)) (waiting.map Prod.fst)).2
    let scope := (guardedSource q).elim [] childOrdinalScope
    let requests := if outer then [] else (TerminalFrame.scopeRequests K m scope).map
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none))
    scoredTerminalRowWaiting ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision (caller :: source :: waiting) =
        requests ++ scoreBaseWaiting root := by
  intro root scope requests
  unfold scoredTerminalRowWaiting
  rw [List.map_cons, guardTag, List.map_cons, sourceTag]
  let idle := scoreCall (.inr (.inl none))
  let callSpace := scoredOrdinalCall_space e K
  let replySpace := scoredOrdinalReply_space K
  cases outer
  · have scopeReplay := baseWaiting_callback base idle rowContext hcontext scoreCall callSpace
      scoreMotion scoreChildGuard
      q .guard none none root
    have same : (guardedSource q).elim [] childOrdinalScope =
        ((guardedSource q).map childOrdinalScope).getD [] := by
      cases guardedSource q <;> rfl
    simp only [root, scope, requests, Bool.false_eq_true, ↓reduceIte, same,
      walkProjection, walkReplayStep, List.foldr_cons, List.nil_append] at scopeReplay ⊢
    exact scopeReplay
  · have unchanged := baseWaiting_callback base idle rowContext hcontext scoreCall callSpace
      scoreMotion scoreChildGuard
      q .exposure none none root
    simp only [root, requests, ↓reduceIte, walkProjection, walkReplayStep,
      List.foldr_cons, List.nil_append] at unchanged ⊢
    exact unchanged

private theorem scoreTerminal_root_context (waiting : List (scoreTerminal).Frame) (a : α) :
    let root := (walkProjection (m := m) scoreOrdinary scoreCall
      (.inr (.inl .idle)) (waiting.map Prod.fst)).2
    ((scoreTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1 =
      rowContext (base.par ((scoreCall (.inr (.inl none)), scoreBaseWaiting root), a)) :=
  rfl

/-- The scored motion adapter inherits the row committed by the tally frame. A first
ordinary frame absorbs any active selector scope, which the adapter must retain. -/
theorem scoredTerminal_root_under_motionFrame (req tallyReq : ScoreStack.TourCall K)
    (frame tallyFrame : (scoreTerminal).Frame) (waiting : List (scoreTerminal).Frame) (a : α)
    (tag : frame.1 = .inl (.inl (.inl req)))
    (tallyTag : tallyFrame.1 = .inl (.inl (.inl tallyReq)))
    (ignore : ∀ (frames : List base.Frame),
      rowContext (base.par ((scoreCall (.inr (.inl none)), (.inl req, none) :: frames), a)) =
        rowContext (base.par ((scoreCall (.inr (.inl none)), frames), a))) :
    let idle : WalkCall (ScoreStack.StackRequest e K) K := .inr (.inl .idle)
    ((scoreTerminal).par ((idle, frame :: tallyFrame :: waiting), a)).contour.1 =
      ((scoreTerminal).par ((idle, tallyFrame :: waiting), a)).contour.1 := by
  intro idle
  have withFrame := scoreTerminal_root_context ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision (frame :: tallyFrame :: waiting) a
  have without := scoreTerminal_root_context ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision (tallyFrame :: waiting) a
  rw [withFrame, without]
  simp only [walkProjection, List.map_cons, tag, tallyTag, List.foldr_cons, walkReplayStep,
    List.nil_append]
  exact ignore _

/-- A selector's ordinal subcall sees the owner of the entered or inverse-recovered trail. -/
private theorem scoredTerminal_selector_owner (request : WalkRequest K) (k : State K)
    (selector : (scoreTerminal).Frame) (waiting : List (scoreTerminal).Frame) (a : α)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => rowContext (base.par ((scoreCall (.inr (.inl none)), frames), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none)))
    (tag : selector.1 = .inr (.inl request)) (selected : walkSelectionState request = some k)
    {owner : Context m}
    (recovered : TerminalFrame.replay p rounds N
      ((scoreTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1
      (k.records.map SourceRecord.terminal) = some owner) :
    rowContext (base.par ((scoreCall (.inr (.inl none)),
      scoredTerminalRowWaiting ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision (selector :: waiting)), a)) =
      owner := by
  let root := (walkProjection (m := m) scoreOrdinary scoreCall
    (.inr (.inl .idle)) (waiting.map Prod.fst)).2
  let scope := TerminalFrame.scopeRequests K m (k.records.map SourceRecord.terminal)
  have projectionEq := walkProjection_selection (m := m) scoreOrdinary scoreCall request k
    (scoreCall (.inr (.inl none))) (waiting.map Prod.fst) selected
  have law := system_scopeReplay base (scoreCall (.inr (.inl none))) rowContext hcontext
    scoreCall (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard N p rounds replay
  have entered := law.prepend a scope root
  have rootEq := scoreTerminal_root_context ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision waiting a
  change ((scoreTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1 =
    rowContext (base.par ((scoreCall (.inr (.inl none)), scoreBaseWaiting root), a)) at rootEq
  unfold scoredTerminalRowWaiting
  rw [List.map_cons, tag, projectionEq]
  refine entered.trans ?_
  change scope.foldr (fun r c => c.step p rounds N r)
    (rowContext (base.par ((scoreCall (.inr (.inl none)), scoreBaseWaiting root), a))) = owner
  rw [← rootEq]
  exact TerminalFrame.scopeRequests_replay K p rounds N _ recovered

/-- A port bound transports to a new charge and allowance if the old charge fitting the old
allowance makes the new charge fit the new one. -/
private theorem scoredPortBound_transport {capacity precision i B D charge translated : ℕ}
    {r : RetainedScoreRequest}
    (bound : RetainedPortBound capacity precision false i B charge r)
    (pay : charge ≤ B → translated ≤ D) :
    RetainedPortBound capacity precision false i D translated r := by
  cases r with
  | retention r => exact bound.elim
  | idle => exact pay bound
  | exposure j r =>
    obtain ⟨hj, hi, hrequest, hl⟩ := bound
    exact ⟨hj, hi, hrequest, pay hl⟩
  | digit j => exact bound

/-- The charge of a port request fits its allowance. -/
private theorem scoredPortBound_charge {capacity precision i B charge : ℕ}
    {r : RetainedScoreRequest} (bound : RetainedPortBound capacity precision false i B charge r) :
    charge ≤ B := by
  cases r with
  | retention r => exact bound.elim
  | idle => exact bound
  | exposure j r => exact bound.2.2.2
  | digit j => exact bound.elim

/-- A suspended selector asks for graph motion, issues a valid ordinal request in its replayed
row, or issues an exposure request of the port check at the replayed row query and its ordinal.
The ordinal branch pays the saved frame and child request from the addressed group's slack;
the exposure branch addresses that ordinal and is paid within the slack of the scanned group. -/
theorem scoredTerminal_selector_saves :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ C : ℕ, ∀ {req : WalkRequest K} {waiting : List sysHere.Frame} {a : α} {direction : Bool}
      {z : (sysHere.proc (scoreControl (.selector direction))).Z} {next : scoreTerminalCall},
      let entry : scoreTerminalCall := .inr (.inl req)
      let params := sysHere.par ((entry, waiting), a)
      sysHere.kind entry = some (scoreControl (.selector direction)) →
      (∀ k owner row, walkSelectionState req = some k →
        TerminalFrame.replay p rounds N (scoreRoot waiting a)
          (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row →
        row.producingGroup < groups row.budget) →
      (sysHere.proc (scoreControl (.selector direction))).Saves params z next →
      (∃ q : Query K, next = .inl (.inr (.inl q))) ∨
      (∃ k owner row r lag, walkSelectionState req = some k ∧
        TerminalFrame.replay p rounds N (scoreRoot waiting a)
          (k.records.map SourceRecord.terminal) = some owner ∧
        (k.selectionContext owner).query = some row ∧
        next = scoreOrdinalTag (.inr (.inl r)) ∧ lag ≤ row.producingGroup ∧
        (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
          ((⟨lag, i⟩ : TerminalFrame.OrdinalRequest).replay row).validCandidate
            m p.walk capacity N = true) ∧
        (sysHere.encFrame (entry, some ⟨scoreControl (.selector direction), z⟩)).length + 1 +
            2 * (scoreTerminalEnc next).length ≤ 2 * (scoreTerminalEnc entry).length +
          C * Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)) ∨
      ∃ (source : RetainedScoreRequest) (lag : ℕ),
        let query := (walkSelectionState req).bind
          (State.selectionQuery p rounds N (scoreRoot waiting a))
        next = scoreOrdinalTag (exposureRequest (retainedScoreRoute source)) ∧
        (∀ row ∈ query, lag ≤ row.producingGroup) ∧
        (∃ k, walkSelectionState req = some k ∧ k.records = []) ∧
        RetainedPortBound capacity precision false (query.getD ⟨0, 0, 0⟩).ordinal
          (2 * (scoreTerminalEnc entry).length + C * query.elim 1 (fun row =>
            Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)))
          ((sysHere.encFrame (entry, some ⟨scoreControl (.selector direction), z⟩)).length + 1 +
            2 * (scoreTerminalEnc next).length) source := by
  intro P sysHere
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let ownerSpace := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  obtain ⟨C, charge⟩ := walkEvaluator_selector_ordinal_charge scoreOrdinary
    (rowContext ∘ Prod.fst) ownerSpace getSite (snd ep extra).snd'
    scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
    (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth
  obtain ⟨Cp, portBound⟩ := routedRetainedPortExposureProc_saves capacity K classify θ b precision
  refine ⟨C * Cp + C, ?_⟩
  intro req waiting a direction z next entry params kind valid hSave
  classical
  by_cases motion : ∃ q : Query K, next = .inl (sourceCall q)
  · exact .inl motion
  apply Or.inr
  have noMotion (q : Query K) : next ≠ .inl (sourceCall q) := fun eq => motion ⟨q, eq⟩
  have lookup := walkEvaluator_selector_query scoreOrdinary
    (rowContext ∘ Prod.fst) ownerSpace getSite (snd ep extra).snd'
    scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
    (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth req waiting a
      direction kind
  let root := scoreRoot waiting a
  let query := if direction then params.1.forwardSelector.bind WalkForward.query
    else params.1.inverseSelector.bind WalkInverse.query
  change query = (walkSelectionState req).bind (State.selectionQuery p rounds N root) at lookup
  have recover (row : KeptVisitInput) (eq : query = some row) :
      ∃ k owner, walkSelectionState req = some k ∧
        TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner ∧
        (k.selectionContext owner).query = some row := by
    obtain ⟨k, selected, hrow⟩ := Option.bind_eq_some_iff.mp (lookup.symm.trans eq)
    obtain ⟨owner, replay, read⟩ := Option.bind_eq_some_iff.mp hrow
    exact ⟨k, owner, selected, replay, read⟩
  rcases charge direction (entry := entry) (z := z) (next := next) hSave noMotion (by
      intro candidate mem
      obtain ⟨k, owner, selected, replay, read⟩ := recover candidate (Option.mem_def.mp mem)
      exact valid k owner candidate selected replay read) with
    ⟨row, r, lag, found, tag, horizon, route, paid⟩ |
      ⟨lag, frame, r, saved, tag, horizon, ⟨ready, readyEq, empty⟩, paid⟩
  · obtain ⟨k, owner, selected, replay, read⟩ := recover row found
    have widen : C * Cslib.RowCompression.dyadicSlack (groups row.budget)
        (row.producingGroup - lag) ≤ (C * Cp + C) * Cslib.RowCompression.dyadicSlack
          (groups row.budget) (row.producingGroup - lag) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    exact .inl ⟨k, owner, row, r, lag, selected, replay, read, tag, horizon, route,
      paid.trans (Nat.add_le_add_left widen _)⟩
  · apply Or.inr
    obtain ⟨source, rfl, bound⟩ := portBound saved
    refine ⟨source, lag, ?_⟩
    intro query'
    have same : query' = query := lookup.symm
    rw [same]
    have readyLookup := walkEvaluator_selector_ready scoreOrdinary
      (rowContext ∘ Prod.fst) ownerSpace getSite (snd ep extra).snd'
      scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
      (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth req waiting
        a direction kind
    refine ⟨tag, horizon, ⟨ready, readyLookup.symm.trans readyEq, empty⟩, ?_⟩
    let slack := query.elim 1 (fun row =>
      Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag))
    have positive : 1 ≤ slack := by
      have any (o : Option KeptVisitInput) : 1 ≤ o.elim 1 (fun row =>
          Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)) := by
        cases o with
        | none => exact Nat.le_refl 1
        | some row => exact Cslib.RowCompression.dyadicSlack_pos _ _
      exact any query
    let request : OrdinalStack.Request K := exposureRequest (retainedScoreRoute (K := K) source)
    let used :=
      ((scoreExpose).enc frame).length + 2 * (OrdinalStack.encRequest K request).length + 1
    have paid' : (sysHere.encFrame (entry, some ⟨scoreControl (.selector direction), z⟩)).length +
        1 + 2 * (scoreTerminalEnc next).length ≤
          2 * (scoreTerminalEnc entry).length + C * used + C * slack := paid
    refine scoredPortBound_transport bound fun fits => ?_
    have frameCost : C * used ≤ C * Cp := Nat.mul_le_mul_left C fits
    have scaled : C * Cp ≤ C * Cp * slack := Nat.le_mul_of_pos_right _ positive
    have total : C * used + C * slack ≤ (C * Cp + C) * slack := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (frameCost.trans scaled) _
    change _ ≤ _ + (C * Cp + C) * slack
    omega

/-- Run either selector using motion calls, ordinal calls and exposure calls on the shared
evaluator. Each ordinal callback receives its actual replayed row and the budget
left after accounting for the selector frame, delimiter, and child request. An exposure
callback receives the port bound of its request at the selector's query ordinal. -/
theorem scoredTerminal_selector_graph_calls :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    ∃ A : ℕ, ∀ (req : WalkRequest K) (direction : Bool)
      (waiting : List sysHere.Frame) (a : α)
      (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
      (moves : PairedRowMotion m K)
      (reply : Call scoreRequest K → (ℕ × ℕ × C) → StackReply scoreBaseReply K × ℕ × ℕ × C)
      (word x : ℕ) (memory : C)
      (budget W : ℕ) (Inv : ℕ × ℕ × C → Prop) (AnswerOk : scoreTerminalReply → Prop),
      let entry : scoreTerminalCall := .inr (.inl req)
      let kind := scoreControl (.selector direction)
      let params := sysHere.par ((entry, waiting), a)
      let proc := sysHere.proc kind
      let root := scoreRoot waiting a
      let live := (word, x, memory)
      let out := walkGraphReply p rounds N root capacity keep exposed moves F a req x
      let oracle (q : scoreTerminalCall) (s : ℕ × ℕ × C) : scoreTerminalReply × ℕ × ℕ × C :=
        match q with
        | .inl r => (reply r s).map Sum.inl id
        | .inr _ => (.inr none, s)
      let frame z : sysHere.Frame := (entry, some ⟨kind, z⟩)
      let child z next fuel := ∀ s, Inv s → Inv (oracle next s).2 ∧
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (frame z :: waiting) (((next, none), none), s) fuel (oracle next s) AnswerOk
      sysHere.kind entry = some kind →
      (∀ q s, reply (.inr (.inl q)) s =
        sourceStackOracle (Q := scoreRequest) (B := scoreBaseReply)
          (transitionReply (SourceTour.graph p rounds N root moves.left moves.back F a))
          (.inr (.inl q)) s) →
      (∀ k, walkSelectionState req = some k → ∀ lag cursor,
        WalkLookup p rounds N root capacity keep scoreCall (Sum.elim (fun _ => none) some)
          reply k lag word cursor memory) →
      (∀ k, walkSelectionState req = some k → ∀ cursor,
        WalkExposure p rounds N root exposed scoreCall (Sum.elim (fun _ => none) some)
          scoreExpose reply k word cursor memory) →
      (sysHere.encFrame (entry, none)).length ≤ W → budget ≤ W →
      (∀ s, Inv s → ((encMotionState ec) s).length ≤ W) → Inv live → AnswerOk (.inr out.1) →
      (∀ k owner row, walkSelectionState req = some k →
        TerminalFrame.replay p rounds N (scoreRoot waiting a)
          (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row →
        row.producingGroup < groups row.budget) →
      (∀ z (q : Query K),
        let next : scoreTerminalCall := .inl (.inr (.inl q))
        proc.Saves params z next →
        ∃ fuel, (sysHere.encFrame (frame z)).length + 1 + fuel ≤ budget ∧ child z next fuel) →
      (∀ z k owner row (r : Option TerminalFrame.OrdinalRequest) lag,
        let next := scoreOrdinalTag (.inr (.inl r))
        let overhead := 2 * (scoreTerminalEnc entry).length +
          A * Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)
        proc.Saves params z next → walkSelectionState req = some k →
        TerminalFrame.replay p rounds N (scoreRoot waiting a)
          (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row → lag ≤ row.producingGroup →
        (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
          ((⟨lag, i⟩ : TerminalFrame.OrdinalRequest).replay row).validCandidate
            m p.walk capacity N = true) →
        overhead ≤ budget ∧ child z next (2 * (scoreTerminalEnc next).length +
          (budget - overhead))) →
      (∀ z (source : RetainedScoreRequest) lag,
        let next := scoreOrdinalTag (exposureRequest (retainedScoreRoute source))
        let query := (walkSelectionState req).bind
          (State.selectionQuery p rounds N (scoreRoot waiting a))
        let overhead := 2 * (scoreTerminalEnc entry).length + A * query.elim 1 (fun row =>
          Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag))
        let cost := (sysHere.encFrame (frame z)).length + 1 + 2 * (scoreTerminalEnc next).length
        proc.Saves params z next → (∀ row ∈ query, lag ≤ row.producingGroup) →
        (∃ k, walkSelectionState req = some k ∧ k.records = []) →
        RetainedPortBound capacity precision false (query.getD ⟨0, 0, 0⟩).ordinal overhead cost
          source →
        overhead ≤ budget ∧ child z next (2 * (scoreTerminalEnc next).length +
          (budget - overhead))) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        waiting (((entry, none), none), live) budget (.inr out.1, word, out.2, memory)
        AnswerOk := by
  intro P sysHere
  obtain ⟨A, route⟩ := scoredTerminal_selector_saves ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨A, ?_⟩
  intro req direction waiting a keep exposed moves reply word x memory budget W Inv AnswerOk
    entry kind params proc root live out oracle frame child entered hmotion hlookup hexpose initial
    room stateBound inv ok valid motion ordinal exposure
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let ownerSpace := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let getSite (regs : Par × Query K × Option (Context m × Query K)) := regs.2.2
  have raw := walkEvaluator_selector_graph_runsTo scoreOrdinary
    (rowContext ∘ Prod.fst) ownerSpace getSite (snd ep extra).snd'
    scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
    (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth req direction
      waiting a
    keep exposed moves reply oracle word x memory entered (fun _ _ => rfl) hmotion hlookup hexpose
  have run : proc.RunsTo params oracle (proc.start params, none) live
      (.inr out.1, word, out.2, memory) :=
    P.withRequestTrace_runsTo (k := kind) (params := params) raw
  have completeCall : ∀ {z : proc.Z} {next : scoreTerminalCall}, proc.Saves params z next →
      ∃ fuel, (sysHere.encFrame (frame z)).length + 1 + fuel ≤ budget ∧ child z next fuel := by
    intro z callRequest hs
    rcases route entered valid hs with ⟨q, rfl⟩ |
        ⟨k, owner, row, r, lag, selected, replay, query, rfl, horizon, address, paid⟩ |
        ⟨source, lag, rfl, horizon, start, bound⟩
    · exact motion z q hs
    · obtain ⟨fits, exec⟩ := ordinal z k owner row r lag hs selected replay query horizon address
      let next := scoreOrdinalTag (.inr (.inl r))
      let overhead := 2 * (scoreTerminalEnc entry).length +
        A * Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)
      refine ⟨_, ?_, exec⟩
      change (sysHere.encFrame (frame z)).length + 1 + 2 * (scoreTerminalEnc next).length ≤
        overhead at paid
      change overhead ≤ budget at fits
      change (sysHere.encFrame (frame z)).length + 1 +
        (2 * (scoreTerminalEnc next).length + (budget - overhead)) ≤ budget
      rw [← Nat.add_assoc]
      exact (Nat.add_le_add_right paid _).trans (Nat.add_sub_of_le fits).le
    · obtain ⟨fits, exec⟩ := exposure z source lag hs horizon start bound
      have paid := scoredPortBound_charge bound
      refine ⟨_, ?_, exec⟩
      rw [← Nat.add_assoc]
      exact (Nat.add_le_add_right paid _).trans (Nat.add_sub_of_le fits).le
  apply sysHere.calls_raw (Inv := Inv) (oracle := oracle) entered rfl run initial
    ?_ stateBound ?_ inv ok
  · intro z callRequest hs
    obtain ⟨fuel, paid, _⟩ := completeCall hs
    change (sysHere.encFrame (frame z)).length ≤ W
    omega
  · intro z callRequest s hs good
    obtain ⟨fuel, paid, exec⟩ := completeCall hs
    obtain ⟨restores, ran⟩ := exec s good
    exact ⟨restores, fuel, paid, ran⟩

/-- An inner ordinal read sees the exact owner selected by the child check.
Its ordinary idle entry uses only the waiting request tags. -/
private theorem scoredTerminal_childGuard_owner (q : Query K)
    (caller source : (scoreTerminal).Frame) (waiting : List (scoreTerminal).Frame) (a : α)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => rowContext (base.par ((scoreCall (.inr (.inl none)), frames), a)))
      (fun r => (scoreCall (.inr (.inr (.inl (.inl r)))), none)))
    (guardTag : caller.1 = .inl (.inr (.inr .guard)))
    (sourceTag : source.1 = .inl (.inr (.inl q))) {node : Node K} {f : TerminalFrame}
    {owner : Context m} (picked : guardedSource q = some node)
    (checked : childOrdinalCheck p rounds N
      ((scoreTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1 node = .inr (f, owner)) :
    rowContext (base.par ((scoreCall (.inr (.inl none)),
      scoredTerminalRowWaiting ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision (caller :: source :: waiting)),
            a)) =
      owner := by
  let root := (walkProjection (m := m) scoreOrdinary scoreCall
    (.inr (.inl .idle)) (waiting.map Prod.fst)).2
  have waitingEq := scoredTerminalRowWaiting_callback ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision q false caller source waiting
    guardTag sourceTag
  simp only [Bool.false_eq_true, ↓reduceIte, picked, Option.elim_some] at waitingEq
  rw [waitingEq]
  let requests := TerminalFrame.scopeRequests K m (childOrdinalScope node)
  have replayed := replay.prepend a requests (scoreBaseWaiting root)
  have rooted := scoreTerminal_root_context ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision waiting a
  change ((scoreTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1 =
    rowContext (base.par ((scoreCall (.inr (.inl none)), scoreBaseWaiting root), a)) at rooted
  have success := (childOrdinalCheck_scope p rounds N _ checked).2
  have ownerEq := TerminalFrame.scopeRequests_replay K p rounds N _ success
  exact replayed.trans (by rw [← rooted]; exact ownerEq)

private theorem scoreTerminal_project_base (q : scoreRequest)
    (waiting : List (scoreTerminal).Frame) :
    let idle := scoreCall (.inr (.inl none))
    let frames := (walkProjection (m := m) scoreOrdinary scoreCall
      (.inl (.inl idle)) (waiting.map Prod.fst)).2
    walkProjection (m := m) scoreOrdinary scoreCall (.inl (.inl q)) (waiting.map Prod.fst) =
      (.inl q, frames) :=
  rfl

/-- Suspend the adapter for an ordinary scored query which decoded as motion. -/
def scoredTerminalMotionFrame (q : scoreRequest) (waiting : List (scoreTerminal).Frame)
    (a : α) : (scoreTerminal).Frame :=
  let idle := scoreCall (.inr (.inl none))
  let frames := (walkProjection (m := m) scoreOrdinary scoreCall
    (.inl (.inl idle)) (waiting.map Prod.fst)).2
  scoreTerminalBaseFrame (baseMotionFrame base idle rowContext hcontext scoreCall
    (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard q frames a)

/-- The scored motion adapter pays for its unit frame, the delimiter and the
guarded entry request with a constant multiple of the incoming request length. -/
theorem scoredTerminal_score_motion_charge :
    let P := scoreTerminal
    ∃ C : ℕ, ∀ {q : ScoreTerminalTour.Request (Node K) (Candidate K)} {r : Query K}
      (waiting : List P.Frame) (a : α), scoredMotionQuery q = some r →
      let request : scoreRequest := .inl (.inr (.inl q))
      let entry : scoreTerminalCall := .inl (.inl request)
      let child : scoreTerminalCall := .inl (.inr (.inl r))
      let frame := scoredTerminalMotionFrame ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision request waiting a
      (P.encFrame frame).length + 1 + 2 * (scoreTerminalEnc child).length ≤
        C * ((scoreTerminalEnc entry).length + 1) := by
  intro P
  let _ := P.finite
  obtain ⟨D, bound⟩ := (scoredMotionQuery_inSpace K).length_le
  let tagAllowance := 2 * Nat.card P.κ + 10
  refine ⟨2 * D + 2 + tagAllowance, ?_⟩
  intro q r waiting a decoded request entry child frame
  let tag := scoreLift (Sum.inr (Kind.baseMotion (K := K)))
  let localState : (P.proc tag).Z := by exact ()
  have entryLength : (scoreTerminalEnc entry).length = (encScoredQuery K q).length + 5 := rfl
  have childLength : (scoreTerminalEnc child).length = (encQuery K r).length + 3 := rfl
  have answer := bound q
  change (encOption (encQuery K) (scoredMotionQuery q)).length ≤
    D * ((encScoredQuery K q).length + 1) at answer
  rw [decoded, encOption_some, List.length_cons] at answer
  let L := (scoreTerminalEnc entry).length + 1
  have source : (encScoredQuery K q).length + 1 ≤ L := by
    dsimp only [L]
    omega
  have head : (scoreTerminalEnc entry).length ≤ L := Nat.le_succ _
  have childBound : (encQuery K r).length ≤ D * L :=
    (Nat.le_succ _).trans (answer.trans (Nat.mul_le_mul_left D source))
  have tagBound := (length_encFinite_lt tag).le
  have allowance : tagAllowance ≤ tagAllowance * L :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change (P.encFrame (entry, some ⟨tag, localState⟩)).length + 1 +
    2 * (scoreTerminalEnc child).length ≤ _
  rw [P.length_encFrame_some, childLength]
  change 2 * (scoreTerminalEnc entry).length + 2 * (encFinite P.κ tag).length + 0 + 3 + 1 +
    2 * ((encQuery K r).length + 3) ≤ (2 * D + 2 + tagAllowance) * L
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
  change (encFinite P.κ tag).length ≤ Nat.card P.κ at tagBound
  change 2 * Nat.card P.κ + 10 ≤ tagAllowance * L at allowance
  omega

/-- A scored motion request calls the existing guarded motion entry on the
terminal evaluator. The reply returns through the original scored tag. -/
theorem scoredTerminal_score_motion_calls (q : ScoreTerminalTour.Request (Node K) (Candidate K))
    (r : Query K) (decoded : scoredMotionQuery q = some r)
    (waiting : List (scoreTerminal).Frame) (a : α)
    (s t : ℕ × ℕ × C) (answer : Answer K) (W fuel : ℕ)
    (AnswerOk : scoreTerminalReply → Prop) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let request : scoreRequest := .inl (.inr (.inl q))
    let entry : scoreTerminalCall := .inl (.inl request)
    let child : scoreTerminalCall := .inl (.inr (.inl r))
    let suspend := scoredTerminalMotionFrame ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision request waiting a
    let budget := (sysHere.encFrame suspend).length + 1 + fuel
    let result : scoreTerminalReply := .inl (.inl (.inl (.inl (scoredMotionAnswer answer))))
    (sysHere.encFrame (entry, none)).length ≤ W → budget ≤ W →
    ((encMotionState ec) s).length ≤ W → ((encMotionState ec) t).length ≤ W →
    AnswerOk result →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (suspend :: waiting) (((child, none), none), s) fuel
      (.inl (motionReply answer), t) AnswerOk →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), s) budget (result, t) AnswerOk := by
  intro P sysHere request entry child suspend budget result hentry hW hs ht hok hchild
  let idle := scoreCall (.inr (.inl none))
  let frames := (walkProjection (m := m) scoreOrdinary scoreCall
    (.inl (.inl idle)) (waiting.map Prod.fst)).2
  let inner := baseMotionFrame base idle rowContext hcontext scoreCall
    (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard request frames a
  let extra := encScoreQuerySite m K
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  have projection := scoreTerminal_project_base ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision request waiting
  have hbody (stored : Option (Σ k, ((scoreOrdinary).proc k).Z))
      (returned : Option (StackReply scoreBaseReply K)) (live : ℕ × ℕ × C) :
      sysHere.body ((((scoreTerminalBaseFrame (.inl request, stored),
        returned.map Sum.inl), waiting), live), a) =
        (((scoreOrdinary).body (((((.inl request, stored), returned), frames), live), a)).map
          (Sum.map (Prod.map scoreTerminalBaseFrame scoreTerminalBaseFrame) Sum.inl) id) := by
    rw [P.withRequestTrace_body]
    exact walkEvaluator_ordinary_body scoreOrdinary (rowContext ∘ Prod.fst) owner
      (fun (_, _, site) => site) (snd ep extra).snd'
      scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
      (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth a
      (.inl request) rfl waiting frames projection stored returned live
  have hstart : sysHere.body (((((entry, none), none), waiting), s), a) =
      (.inl (suspend, (child, none)), s) := by
    have enter := baseMotion_enter base idle rowContext hcontext scoreCall
      (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard (q := request) decoded frames a s
    exact (hbody none none s).trans (congrArg
      (Prod.map (Sum.map (Prod.map scoreTerminalBaseFrame scoreTerminalBaseFrame) Sum.inl) id)
      enter)
  have hreturn : sysHere.body ((((suspend, some (.inl (motionReply answer))), waiting), t), a) =
      (.inr result, t) := by
    have resume := baseMotion_resume base idle rowContext hcontext scoreCall
      (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard (q := request) decoded frames a t
      answer
    exact (hbody inner.2 (some (motionReply answer)) t).trans (congrArg
      (Prod.map (Sum.map (Prod.map scoreTerminalBaseFrame scoreTerminalBaseFrame) Sum.inl) id)
      resume)
  have hframe : (sysHere.encFrame suspend).length ≤ W := by
    dsimp only [budget] at hW
    omega
  exact .call hstart hentry hs hchild (.ret hreturn hframe ht hok) le_rfl (Nat.zero_le _)

/-- A nested ordinary row request extends the same replay, with its saved local
state kept by the dispatcher and its request seen by parameter reconstruction. -/
private theorem scoredTerminalRowWaiting_cons (frame : base.Frame)
    (waiting : List (scoreTerminal).Frame) :
    scoredTerminalRowWaiting ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision
        (scoredTerminalBaseFrame ec e F base rowContext hcontext forward
          p rounds capacity N depth hN hdepth classify θ b precision frame :: waiting) =
      (frame.1, none) :: scoredTerminalRowWaiting ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision waiting := by
  unfold scoredTerminalRowWaiting scoredTerminalBaseFrame walkOrdinaryFrame guardedBaseFrame
  rfl

/-- Execute an unintercepted base controller, using native terminal calls for its
children. A child's reply may come from guarded motion on the terminal stack. -/
private theorem scoredTerminal_base_calls (q : scoreRequest) (k : base.κ)
    (safe : scoreBaseQuery q = none) (kind : base.kind q = some k)
    (waiting : List (scoreTerminal).Frame) (a : α)
    (s : ℕ × ℕ × C) (out : scoreBaseReply × ℕ × ℕ × C)
    (W fuel : ℕ) (Inv : (ℕ × ℕ × C) → Prop)
    (AnswerOk : scoreTerminalReply → Prop)
    (model : scoreRequest → (ℕ × ℕ × C) → scoreBaseReply × ℕ × ℕ × C) :
    let P := scoreTerminal
    let sysHere := P.withRequestTrace
    let entry : scoreTerminalCall := .inl (.inl q)
    let replay := scoredTerminalRowWaiting ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision waiting
    let params := base.par ((q, replay), a)
    let suspend z := scoredTerminalBaseFrame ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision (q, some ⟨k, z⟩)
    (base.proc k).RunsTo params model ((base.proc k).start params, none) s out →
    (sysHere.encFrame (entry, none)).length ≤ W →
    (∀ live, Inv live → ((encMotionState ec) live).length ≤ W) →
    (∀ z r live, (base.proc k).Saves params z r → Inv live →
      (sysHere.encFrame (suspend z)).length ≤ W ∧ Inv (model r live).2 ∧
        ∃ cost, (sysHere.encFrame (suspend z)).length + 1 + cost ≤ fuel ∧
          Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
            (suspend z :: waiting) ((((.inl (.inl r)), none), none), live) cost
            ((model r live).map (Sum.inl ∘ Sum.inl) id) AnswerOk) →
    Inv s → AnswerOk (.inl (.inl out.1)) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), s) fuel (out.map (Sum.inl ∘ Sum.inl) id) AnswerOk := by
  intro P sysHere entry replay params suspend raw hentry hstate children hs admitted
  let idle := scoreCall (.inr (.inl none))
  let callSpace := scoredOrdinalCall_space e K
  let replySpace := scoredOrdinalReply_space K
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep extra)
  let commonParams := sysHere.par ((entry, waiting), a)
  let tag := scoreLift (Sum.inl k)
  let model' : Call scoreRequest K → (ℕ × ℕ × C) →
      StackReply scoreBaseReply K × ℕ × ℕ × C :=
    fun r live => r.elim (fun q => (model q live).map Sum.inl id)
      (fun _ => (motionReply none, live))
  let oracle : scoreTerminalCall → (ℕ × ℕ × C) → scoreTerminalReply × ℕ × ℕ × C :=
    fun r live => r.elim (fun q => (model' q live).map Sum.inl id) (fun _ => (.inr none, live))
  have hk : sysHere.kind entry = some tag := by
    change (Option.map Sum.inl
      (if (scoreBaseQuery q).isSome then some (Sum.inr (Kind.baseMotion (K := K)))
        else (base.kind q).map Sum.inl)) = _
    rw [safe, kind]
    rfl
  have hp : commonParams.1.ordinary.1 = params := by
    rfl
  have ordinary := guardedBase_runsTo base idle rowContext hcontext scoreCall callSpace
    scoreMotion scoreChildGuard
    k commonParams.1.ordinary model s out (by rw [hp]; exact raw)
  have terminal := walkEvaluator_lifted_runsTo scoreOrdinary (rowContext ∘ Prod.fst) owner
    (fun (_, _, site) => site) (snd ep extra).snd' scoreCall callSpace scoredOrdinalReply replySpace
    scoreExpose p rounds capacity N depth F hN hdepth (.inl k) commonParams.1 model' oracle s
        (out.map Sum.inl id)
    ordinary (fun _ _ => rfl)
  have native := P.withRequestTrace_runsTo terminal
  have decodeSave (z : (base.proc k).Z) (child : scoreTerminalCall)
      (hz : (sysHere.proc tag).Saves commonParams z child) :
      ∃ r, (base.proc k).Saves params z r ∧ child = .inl (.inl r) := by
    change (P.proc tag).Saves commonParams.1 z child at hz
    obtain ⟨r, nativeSave, rfl⟩ := (walkEvaluator_lifted_saves scoreOrdinary
      (rowContext ∘ Prod.fst) owner (fun (_, _, site) => site) (snd ep extra).snd'
      scoreCall callSpace scoredOrdinalReply replySpace scoreExpose p rounds capacity N depth F hN
        hdepth
      (.inl k) commonParams.1 z child).mp hz
    change ∃ request, (base.proc k).Saves commonParams.1.ordinary.1 z request ∧
      r = .inl request at nativeSave
    obtain ⟨request, hSave, rfl⟩ := nativeSave
    rw [hp] at hSave
    exact ⟨request, hSave, rfl⟩
  apply sysHere.calls_raw (Inv := Inv) (oracle := oracle) hk rfl native hentry
    ?_ hstate ?_ hs admitted
  · intro z child hz
    obtain ⟨r, hSave, rfl⟩ := decodeSave z child hz
    exact (children z r s hSave hs).1
  · intro z child live hz hlive
    obtain ⟨r, hSave, rfl⟩ := decodeSave z child hz
    exact (children z r live hSave hlive).2

/-- Both terminal tags preserve each base step whose request bypasses the
guarded-motion adapter. -/
private theorem scoredTerminal_base_body (a : α) (q : scoreRequest)
    (safe : scoreBaseQuery q = none)
    (waiting : List (scoreTerminal).Frame) (stored : Option (Σ k, (base.proc k).Z))
    (answer : Option scoreBaseReply) (s : ℕ × ℕ × C) :
    let P := scoreTerminal
    let lift := scoredTerminalBaseFrame ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision
    let replay := scoredTerminalRowWaiting ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision waiting
    let tag : scoreBaseReply → scoreTerminalReply := Sum.inl ∘ Sum.inl
    P.withRequestTrace.body
        ((((lift (q, stored), answer.map tag), waiting), s), a) =
      (base.body (((((q, stored), answer), replay), s), a)).map
        (Sum.map (Prod.map lift lift) tag) id := by
  intro P lift replay tag
  rw [P.withRequestTrace_body]
  let idle := scoreCall (.inr (.inl none))
  let frames := (walkProjection (m := m) scoreOrdinary scoreCall
    (.inl (.inl idle)) (waiting.map Prod.fst)).2
  let outer := encPair (encQuery K) (encOption (encMotionSite m K))
  let owner := budget_comp_linear (g := rowContext) hcontext (fst ep outer)
  let inner := scoreBaseFrame (q, stored)
  let intermediate : Option (Σ k, ((scoreOrdinary).proc k).Z) := inner.2
  let intermediateAnswer : Option (StackReply scoreBaseReply K) := answer.map Sum.inl
  have terminalStep := walkEvaluator_ordinary_body scoreOrdinary (rowContext ∘ Prod.fst)
    owner (fun (_, _, site) => site) (snd ep outer).snd'
    scoreCall (scoredOrdinalCall_space e K) scoredOrdinalReply
    (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN hdepth a (.inl q) rfl
    waiting frames (scoreTerminal_project_base ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision q waiting)
    intermediate intermediateAnswer s
  have guardedStep := guardedBase_body base idle rowContext hcontext scoreCall
    (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard a q safe
    frames replay rfl stored answer s
  have merged : intermediateAnswer.map
      (Sum.inl : StackReply scoreBaseReply K → scoreTerminalReply) = answer.map tag := by
    cases answer <;> rfl
  rw [← merged]
  change P.body ((((scoreTerminalBaseFrame (.inl q, intermediate),
    intermediateAnswer.map Sum.inl), waiting), s), a) = _
  refine terminalStep.trans ?_
  change ((scoreOrdinary).body ((((scoreBaseFrame (q, stored), answer.map Sum.inl), frames), s),
    a)).map _ _ = _
  erw [guardedStep]
  rcases base.body (((((q, stored), answer), replay), s), a) with ⟨(_ | _), _⟩ <;> rfl

private theorem scoredTerminal_base_leaf_body (a : α) (q : scoreRequest)
    (safe : scoreBaseQuery q = none) (leaf : base.kind q = none)
    (waiting : List (scoreTerminal).Frame) (s : ℕ × ℕ × C) :
    let sysHere := (scoreTerminal).withRequestTrace
    let entry : scoreTerminalCall := .inl (.inl q)
    let replay := scoredTerminalRowWaiting ec e F base rowContext hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision waiting
    sysHere.body (((((entry, none), none), waiting), s), a) =
      (base.leaf (((q, replay), s), a)).map (Sum.inr ∘ Sum.inl ∘ Sum.inl) id := by
  intro sysHere entry replay
  have step := scoredTerminal_base_body ec e F base rowContext hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision a q safe waiting none none s
  dsimp only at step
  rw [base.body_leaf_of_kind leaf] at step
  exact step

/-- The extra guard and terminal tags multiply the suspended row frame charge
by a fixed constant independent of the request, reply, and nesting depth. -/
private theorem scoredTerminal_row_frame_charge :
    let P := scoreTerminal
    ∃ D : ℕ, 0 < D ∧ ∀ frame : base.Frame,
      (P.withRequestTrace.encFrame (scoredTerminalBaseFrame ec e F base rowContext hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision frame)).length + 1 ≤
        D * ((base.encFrame frame).length + 1) := by
  intro P
  let _ := P.finite
  let _ := (scoreOrdinary).finite
  let D := 2 * Nat.card (scoreOrdinary).κ + 3
  let E := 2 * Nat.card P.κ + 3
  refine ⟨E * D, Nat.mul_pos (by dsimp only [E]; omega) (by dsimp only [D]; omega), ?_⟩
  intro frame
  have inner := guardedBaseFrame_charge base (scoreCall (.inr (.inl none))) rowContext hcontext
    scoreCall (scoredOrdinalCall_space e K) scoreMotion scoreChildGuard frame
  let outer := encPair (encQuery K) (encOption (encMotionSite m K))
  have larger := walkOrdinaryFrame_charge scoreOrdinary (rowContext ∘ Prod.fst)
    (budget_comp_linear (g := rowContext) hcontext (fst ep outer))
    (fun (_, _, site) => site) (snd ep outer).snd' scoreCall (scoredOrdinalCall_space e K)
    scoredOrdinalReply (scoredOrdinalReply_space K) scoreExpose p rounds capacity N depth F hN
      hdepth
    (scoreBaseFrame frame)
  let mid := ((scoreOrdinary).encFrame (scoreBaseFrame frame)).length + 1
  change mid ≤ D * ((base.encFrame frame).length + 1) at inner
  change (P.withRequestTrace.encFrame (scoredTerminalBaseFrame ec e F base rowContext hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision frame)).length + 1 ≤
      E * mid at larger
  refine larger.trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left E inner

end ScoredTerminalEvaluator

section ScoredRowCalls

variable {α TPar RPar C : Type} {ea : α ↪ List Bool} {encTallyParams : TPar ↪ List Bool}
  {encRowParams : RPar ↪ List Bool} (ec : C ↪ List Bool) (e : NumExpr RowOutputInput)
  {m K : ℕ} (F : PairedTimeLayerFamily ea)
  (tally : ProcSystem ea encTallyParams (ScoreStack.encTourCall K)
    (ScoreStack.encTourReply K) (encMotionState ec))
  (row : ProcSystem ea encRowParams (RowOutputStack.encRequest e K)
    (OrdinalStack.encReply K) (encPair encNat ec))
  (replayRow : RPar → Context m) (place : TPar → ℕ)
  (replayRowSpace :
    ComputableInSpace replayRow encRowParams encContext fun x => (encRowParams x).length)
  (hplace : ComputableInSpace place encTallyParams encNat fun x => (encTallyParams x).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K) (ScoreStack.encReply K)
    m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
      (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

variable (tourScope : ScoreStack.TourScope encTallyParams m)

local notation "rowBase" =>
  ScoreStack.system
      (scope := tourScope) tally row p.walk capacity N classify θ b precision replayRow
    place replayRowSpace hplace

local notation "rootContext" => (fun x => replayRow (Prod.fst (Prod.snd x)))

/-- Recover the row context from the scored evaluator's replayed row parameters. -/
theorem scoredRowRoot_space (toContext : RPar → Context m)
    (h : ComputableInSpace toContext encRowParams encContext fun x => (encRowParams x).length) :
    ComputableInSpace (fun x => toContext (Prod.fst (Prod.snd x)))
      (ScoreStack.encParameters K encTallyParams encRowParams)
      encContext fun x => ((ScoreStack.encParameters K encTallyParams encRowParams) x).length :=
  budget_comp_linear (g := toContext) h
    (snd encTallyParams (encPair encRowParams (encOption (RowOutputStack.encScoreInput K)))).fst'

local notation "rootSpace" =>
  scoredRowRoot_space (encTallyParams := encTallyParams) (K := K) replayRow replayRowSpace

local notation "rowTerminal" =>
  withScoredTerminalEvaluator ec e F rowBase rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

local notation "rowTrace" =>
  scoredTerminalRowWaiting ec e F rowBase rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

local notation "scoreReader" =>
  ScoreStack.isDigitKind (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
    replayRow place replayRowSpace hplace

local notation "rowBaseWith" node:max =>
  ScoreStack.withOptionalUnitScore rowBase scoreReader replayRow replayRowSpace node

local notation "rowTerminalWith" node:max =>
  withScoredTerminalEvaluator ec e F (rowBaseWith node) rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

local notation "rowTraceWith" node:max =>
  scoredTerminalRowWaiting ec e F (rowBaseWith node) rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

local notation "rowLiftWith" node:max =>
  scoredTerminalBaseFrame ec e F (rowBaseWith node) rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

/-- The scored tour sees a precision marker placed below the native moving and
terminal callers. Earlier projected requests must be ordinary tour or row calls. -/
theorem scoredTerminal_tourPrecision_append_marker (unitScore : Option e.ScheduledNode)
    (waiting : List (rowTerminalWith unitScore).Frame) (t : ℕ)
    (h : ∀ frame ∈ (rowTraceWith unitScore) waiting, ∀ u, frame.1 ≠ .inl (.inl (some u))) :
    let marker : (rowTerminalWith unitScore).Frame := (.inl (.inl (.inl (.inl (some t)))), none)
    ScoreTerminalTour.RoutedTally.replayPrecision
      (ScoreStack.tourWaiting
          (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
        replayRow place replayRowSpace hplace ((rowTraceWith unitScore) (waiting ++ [marker]))) =
      some t := by
  intro marker
  have projected := scoredTerminalRowWaiting_append_score ec e F (rowBaseWith unitScore)
    rootContext rootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    waiting (.inl (.inl (some t))) none
  change (rowTraceWith unitScore) (waiting ++ [marker]) =
    (rowTraceWith unitScore) waiting ++ [(.inl (.inl (some t)), none)] at projected
  rw [projected]
  exact ScoreStack.tourWaiting_replay_append_marker
      (tourScope := tourScope) tally row p.walk capacity N
    classify θ b precision
    replayRow place replayRowSpace hplace ((rowTraceWith unitScore) waiting) t h

open ScoreStack.BucketRank in
/-- The guarded terminal tally reads the current precision on the first pass and
its predecessor on the second. Older rank markers have been removed before replay. -/
theorem scoredTerminal_rank_pass_precision (unitScore : Option e.ScheduledNode)
    (k t : ℕ) (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (previous : Bool) (a : α)
    (waiting : List (withScoredTerminalRank ec e F (rowBaseWith unitScore) rootContext rootSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap).Frame) :
    let protocol := scoredTerminalRankProtocol e K
    let projected := routedWaiting protocol (rowTerminalWith unitScore) k cap hcap waiting
    let passPlace := min t (cap a)
    let history := projected ++ [(protocol.marker (passPlace, previous), none)]
    ScoreTerminalTour.RoutedTally.replayPrecision
      (ScoreStack.tourWaiting
          (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
        replayRow place
        replayRowSpace hplace ((rowTraceWith unitScore) history)) =
      some (if previous then passPlace - 1 else passPlace) := by
  intro protocol projected passPlace history
  refine scoredTerminal_tourPrecision_append_marker (tourScope := tourScope) ec e F tally row
    replayRow place
    replayRowSpace hplace forward p rounds capacity N depth hN hdepth classify θ b precision
    unitScore projected (if previous then passPlace - 1 else passPlace) ?_
  intro f member u
  refine scoredTerminalRowWaiting_avoids_marker ec e F (rowBaseWith unitScore) rootContext rootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision projected u ?_ f member
  intro frame mem
  exact routedWaiting_avoids protocol (rowTerminalWith unitScore) k cap hcap waiting
    (.inl (.inl (.inl (.inl (some u))))) rfl frame mem

local notation "rowLift" =>
  scoredTerminalBaseFrame ec e F rowBase rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

/-- Lift a tour controller through guarded motion and terminal replay. Its recursive
requests are evaluated on the terminal stack, including intercepted motion requests. -/
theorem scoredTerminal_tour_calls
    (q : ScoreStack.TourCall K) (k : tally.κ)
    (native : tally.kind q = some k) (direct : q ≠ ScoreStack.digitCall)
    (safe : scoredMotionQuery (ScoreTerminalTour.RoutedTally.scoreRequest q) = none)
    (unitScore : Option e.ScheduledNode) (waiting : List (rowTerminalWith unitScore).Frame) (a : α)
    (s : ℕ × ℕ × C)
    (out : (ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) × ℕ × ℕ × C)
    (W fuel : ℕ) (Inv : (ℕ × ℕ × C) → Prop)
    (AnswerOk : ScoredTerminalReply K → Prop)
    (model : ScoreStack.TourCall K → (ℕ × ℕ × C) →
      (ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) × ℕ × ℕ × C) :
    let sysHere := (rowTerminalWith unitScore).withRequestTrace
    let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl (.inl q))
    let history := (rowTraceWith unitScore) waiting
    let params := ((rowBaseWith unitScore).par ((.inl q, history), a)).1
    let suspend z := (rowLiftWith unitScore)
      (ScoreStack.tourFrame
          (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
        replayRow place replayRowSpace hplace q k z)
    (tally.proc k).RunsTo params model ((tally.proc k).start params, none) s out →
    (sysHere.encFrame (entry, none)).length ≤ W →
    (∀ live, Inv live → ((encMotionState ec) live).length ≤ W) →
    (∀ z r live, (tally.proc k).Saves params z r → Inv live →
      (sysHere.encFrame (suspend z)).length ≤ W ∧ Inv (model r live).2 ∧
        ∃ cost, (sysHere.encFrame (suspend z)).length + 1 + cost ≤ fuel ∧
          Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
            (suspend z :: waiting) ((((.inl (.inl (.inl r))), none), none), live) cost
            ((model r live).map (Sum.inl ∘ Sum.inl ∘ Sum.inl) id) AnswerOk) →
    Inv s → AnswerOk (.inl (.inl (.inl out.1))) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), s) fuel (out.map (Sum.inl ∘ Sum.inl ∘ Sum.inl) id) AnswerOk := by
  intro sysHere entry history params suspend run hentry hstate children hs admitted
  let request : ScoreStack.StackRequest e K := .inl q
  let tag := ScoreStack.tourKind
      (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
    replayRow place replayRowSpace hplace k
  let oracle : ScoreStack.StackRequest e K → (ℕ × ℕ × C) →
      ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) × ℕ × ℕ × C :=
    fun r live => match r with
      | .inl query => (model query live).map Sum.inl id
      | .inr _ => (.inr (.inl false), live)
  have hk : (rowBase).kind request = some tag := by
    rw [ScoreStack.system_tour_kind (tourScope := tourScope) _ _ _ _ _ _ _ _ _ _ _ _ _ q direct,
      native]
    rfl
  have chosenKind : (rowBaseWith unitScore).kind request = some tag := hk
  have inactive : scoreReader tag = false := rfl
  have lift := ScoreStack.system_tour_runsTo
      (tourScope := tourScope) tally row p.walk capacity N classify
    θ b precision
    replayRow place replayRowSpace hplace history a q k s out model oracle (fun _ _ => rfl)
    run
  have selected := ScoreStack.withOptionalUnitScore_runsTo_of_inactive rowBase scoreReader
    replayRow replayRowSpace unitScore inactive lift
  refine scoredTerminal_base_calls ec e F (rowBaseWith unitScore) rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision request tag safe chosenKind waiting a
    s (out.map Sum.inl id) W fuel Inv AnswerOk oracle selected hentry hstate ?_ hs admitted
  intro z child live hsave hlive
  have unselectedSave := ScoreStack.withOptionalUnitScore_save_of_inactive rowBase scoreReader
    replayRow replayRowSpace unitScore inactive hsave
  obtain ⟨r, original, rfl, nativeSave, frame⟩ :=
    ScoreStack.system_tour_saves
        (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
      replayRow place replayRowSpace hplace history a q k child unselectedSave
  have address : (rowLiftWith unitScore) (request, some ⟨tag, z⟩) = suspend original :=
    congrArg (rowLiftWith unitScore) frame
  let frame' := (rowLiftWith unitScore) (request, some ⟨tag, z⟩)
  change (sysHere.encFrame frame').length ≤ W ∧ Inv (model r live).2 ∧
    ∃ cost, (sysHere.encFrame frame').length + 1 + cost ≤ fuel ∧
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (frame' :: waiting) ((((.inl (.inl (.inl r))), none), none), live) cost
        ((model r live).map (Sum.inl ∘ Sum.inl ∘ Sum.inl) id) AnswerOk
  have he : frame' = suspend original := address
  rw [he]
  exact children original r live nativeSave hlive

local notation "baseLift" =>
  ScoreStack.rowFrame (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
    replayRow place replayRowSpace hplace

local notation "baseRows" =>
  ScoreStack.rowWaiting (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
    replayRow place replayRowSpace hplace

section WalkRowCalls

variable {WPar : Type} {ewp : WPar ↪ List Bool}
  (raw : RawProc ewp (encScoredWalkQuery K) (encScoredWalkAnswer K) (encScoredWalkAnswer K))
  (init : α → WPar) (hinit : ComputableInSpace init ea ewp fun a => (ea a).length.log2)
  (select : WPar × Option ℕ → WPar)
  (hselect : ComputableInSpace select (ScoreTerminalTour.RoutedTally.encPrecisionSelection ewp)
    ewp fun x => (ScoreTerminalTour.RoutedTally.encPrecisionSelection ewp x).length)
  (walkPlace : WPar → ℕ)
  (hwalkPlace : ComputableInSpace walkPlace ewp encNat fun x => (ewp x).length)
  (hwalkBound : walkPlace ≼ fun x => (ewp x).length) (walkScope : ScoreStack.TourScope ewp m)
  (unitScore : Option e.ScheduledNode)

local notation "walkRowBase" => rowBaseWith unitScore
local notation "walkRowSystem" => walkTallyEvaluator e ec F walkRowBase rootContext rootSpace
  forward p rounds capacity N depth hN hdepth classify θ b precision
  raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore

local notation "rowHost" => withScoredEvaluator ec e F walkRowBase rootContext rootSpace forward
  p rounds capacity N depth hN hdepth
local notation "rowCall" => scoredOrdinalCall (e := e) (K := K)
local notation "rowCallSpace" => scoredOrdinalCall_space e K
local notation "rowReplySpace" => scoredOrdinalReply_space K
local notation "rowIdle" => rowCall (Sum.inr (Sum.inl none))
local notation "rowGuard" => Proc.raw (nativeChildGuard (m := m) (K := K)
  rowCall rowCallSpace scoredOrdinalReply rowReplySpace p rounds capacity N depth hN hdepth)
local notation "rowBackward" => backwardPortProc rowCall rowCallSpace scoredOrdinalReply
  rowReplySpace p.walk capacity N (backwardOnStack (eq := ScoreStack.encRequest e K)
    (eb := ScoreStack.encReply K) p m K rounds N F.dIn depth hN hdepth)
local notation "rowMotion" => scoredBackend ec (productDirectionProc forward rowBackward)
  F p rounds N depth hN hdepth
local notation "guardedRowFrame" => guardedBaseFrame walkRowBase rowIdle rootContext rootSpace
  rowCall rowCallSpace rowMotion rowGuard
local notation "guardedRowWaiting" => baseWaiting walkRowBase rowIdle rootContext rootSpace
  rowCall rowCallSpace rowMotion rowGuard
local notation "walkRowHostWaiting" =>
  walkTallyHostWaiting e ec F walkRowBase rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision
    raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore
local notation "walkRowHostFrame" =>
  walkTallyHostFrame e ec F walkRowBase rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision
    raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore

/-- The arithmetic row history seen by an ordinary row request on the walk evaluator. -/
noncomputable def scoredWalkRowWaiting (waiting : List (walkRowSystem).Frame) : List row.Frame :=
  baseRows (guardedRowWaiting (walkRowHostWaiting waiting))

local notation "walkRows" => scoredWalkRowWaiting ec e F tally row replayRow place replayRowSpace
  hplace forward p rounds capacity N depth hN hdepth classify θ b precision tourScope raw init
  hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore

/-- Run a certified row call on the scored walk evaluator. Ordinary row requests pass
through each dispatcher, keep the tally word live and use the projected row history. -/
theorem scoredWalkRow_calls :
    ∃ B, 0 < B ∧ ∀ (a : α) (waiting : List (walkRowSystem).Frame)
      (q : RowOutputStack.Request e K) (word : ℕ)
      {l : List row.Frame} {s : ℕ × C} {out : OrdinalStack.Reply K × ℕ × C} {W W' n : ℕ}
      {Ok : OrdinalStack.Reply K → Prop} {AnswerOk : WalkTallyTopReply K → Prop},
      (∀ r, Ok r → AnswerOk (.inl (.inl (.inr (.inr r))))) →
      (∀ r history, row.par ((r, history.map fun f => (f.1, none)), a) =
        row.par ((r, history), a)) →
      (∀ r history live, row.leaf (((r, history.map fun f => (f.1, none)), live), a) =
        row.leaf (((r, history), live), a)) →
      walkRows waiting = l.map (fun f => (f.1, none)) →
      B * (W + 1) + 2 * (encNat word).length + 1 ≤ W' →
      Calls row.body row.encFrame (encPair encNat ec) a W l (((q, none), none), s) n out Ok →
      Calls (walkRowSystem).body (walkRowSystem).encFrame (encMotionState ec) a W' waiting
        (((.inl (.inl (.inr (.inr (.inr q)))), none), none), (word, s)) (B * n)
        (out.map (fun r => .inl (.inl (.inr (.inr r)))) (word, ·)) AnswerOk := by
  let P := walkRowSystem
  let host := rowHost
  let _ := host.finite
  let _ := (rowBase).finite
  obtain ⟨D, D_pos, hostCharge⟩ :=
    walkTallyHostFrame_charge e ec F walkRowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision
      raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore
  let E := 2 * Nat.card host.κ + 3
  let F' := 2 * Nat.card (rowBase).κ + 5
  let factor := D * (E * F')
  have positive : 0 < factor := by
    refine Nat.mul_pos D_pos (Nat.mul_pos ?_ ?_) <;> (dsimp only [E, F']; omega)
  refine ⟨factor, positive, ?_⟩
  intro a waiting q word l s out W W' n Ok AnswerOk answerOk hpar hleaf replay room run
  let lift (f : row.Frame) : P.Frame := walkRowHostFrame (guardedRowFrame (baseLift f))
  let wrap (r : OrdinalStack.Reply K) : WalkTallyTopReply K := .inl (.inl (.inr (.inr r)))
  let Related (l : List row.Frame) (waiting : List P.Frame) :=
    walkRows waiting = l.map (fun f => (f.1, none))
  have liftCost (f : row.Frame) :
      (P.encFrame (lift f)).length + 1 ≤ factor * ((row.encFrame f).length + 1) := by
    have guarded := guardedBaseFrame_charge walkRowBase rowIdle rootContext rootSpace
      rowCall rowCallSpace rowMotion rowGuard (baseLift f)
    have rowCost := ScoreStack.rowFrame_cost (tourScope := tourScope)
      tally row p.walk capacity N classify θ b precision replayRow place replayRowSpace hplace f
    change (P.encFrame (walkRowHostFrame (guardedRowFrame (baseLift f)))).length + 1 ≤ _
    exact (hostCharge _).trans ((Nat.mul_le_mul_left D
      (guarded.trans (Nat.mul_le_mul_left E rowCost))).trans (by
        simp only [factor, F', Nat.mul_assoc, le_refl]))
  have stateBound (live : ℕ × C) (h : ((encPair encNat ec) live).length ≤ W) :
      (encMotionState ec (word, live)).length ≤ W' := by
    change (encPair encNat (encPair encNat ec) (word, live)).length ≤ W'
    rw [length_encPair]
    change 2 * (encNat word).length + 1 + ((encPair encNat ec) live).length ≤ W'
    have scaled := Nat.le_mul_of_pos_left (W + 1) positive
    omega
  have request (f : row.Frame) : (baseLift f).1 = .inr (.inr f.1) :=
    ScoreStack.rowFrame_request (tourScope := tourScope)
      tally row p.walk capacity N classify θ b precision replayRow place replayRowSpace hplace f
  have push {l waiting} (h : Related l waiting) (f : row.Frame) :
      Related (f :: l) (lift f :: waiting) := by
    change baseRows (guardedRowWaiting (walkRowHostWaiting (lift f :: waiting))) = _
    have cons := walkTallyHostWaiting_cons e ec F walkRowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision
      raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore
      (baseLift f).1 (guardedRowFrame (baseLift f)).2 waiting
    change walkRowHostWaiting (lift f :: waiting) =
      (.inl (baseLift f).1, none) :: walkRowHostWaiting waiting at cons
    rw [cons]
    change baseRows (((baseLift f).1, none) :: guardedRowWaiting (walkRowHostWaiting waiting)) = _
    rw [request f]
    exact congrArg ((f.1, none) :: ·) h
  have step {l waiting} (h : Related l waiting) (control : row.Frame × Option _) (live : ℕ × C) :
      P.body ((((lift control.1, control.2.map wrap), waiting), (word, live)), a) =
        (row.body (((control, l), live), a)).map (Sum.map (Prod.map lift lift) wrap) (word, ·) := by
    obtain ⟨f, answer⟩ := control
    let frame := baseLift f
    let req : ScoreStack.StackRequest e K := .inr (.inr f.1)
    have frameEq : frame = (req, frame.2) := Prod.ext (request f) rfl
    let upper := walkRowHostWaiting waiting
    let baseReplay := guardedRowWaiting upper
    let guarded := guardedRowFrame frame
    have guardedEq : guarded = (.inl req, guarded.2) :=
      Prod.ext (congrArg Sum.inl (request f)) rfl
    let hostAnswer : Option (StackReply (ScoreStack.BucketRank.ScoredReply K) K) :=
      (answer.map Sum.inr).map Sum.inl
    have outer := walkTallyEvaluator_host_body e ec F walkRowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision
      raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore
      req guarded.2 hostAnswer waiting a (word, live)
    dsimp only at outer
    erw [← guardedEq] at outer
    have middle := guardedBase_body walkRowBase rowIdle rootContext rootSpace rowCall rowCallSpace
      rowMotion rowGuard a req rfl upper baseReplay rfl frame.2 (answer.map Sum.inr) (word, live)
    dsimp only at middle
    erw [← frameEq] at middle
    have bottom := ScoreStack.unitScore_rowBody_map (tourScope := tourScope)
      tally row p.walk capacity N classify θ b precision replayRow place replayRowSpace hplace
      unitScore a hpar hleaf h (f, answer) live word
    have answers : hostAnswer.map (Sum.inl ∘ Sum.map Sum.inr id) = answer.map wrap := by
      cases answer <;> rfl
    change P.body ((((walkRowHostFrame guarded, answer.map wrap), waiting), (word, live)), a) = _
    rw [← answers]
    refine outer.trans ?_
    erw [middle, bottom]
    rcases row.body (((((f, answer), l), live)), a) with ⟨(_ | _), _⟩ <;> rfl
  have liftRun := run.map lift wrap (word, ·) Related push step liftCost (by omega) stateBound
    (AnswerOk' := AnswerOk) answerOk replay
  change Calls P.body P.encFrame (encMotionState ec) a W' waiting
    (((lift (q, none), none), (word, s))) (factor * n) (out.map wrap (word, ·)) AnswerOk at liftRun
  have fresh : lift (q, none) = (.inl (.inl (.inr (.inr (.inr q)))), none) := by
    change walkRowHostFrame (guardedRowFrame (baseLift (q, none))) = _
    rw [ScoreStack.rowFrame_fresh (tourScope := tourScope)]
    exact walkTallyHostFrame_fresh e ec F walkRowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision
      raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore
      (.inr (.inr q))
  rwa [fresh] at liftRun

open ScoreTerminalTour in
/-- The digit reader executes its one numeric callback through the row evaluator.
The suspended tally and probe determine the scheduled node, ordinal and place.
The row call sees the enclosing row history. An out-of-range ordinal returns zero. -/
theorem scoredWalkRow_digit_calls :
    ∃ B, 0 < B ∧ ∀ (a : α) (waiting : List (walkRowSystem).Frame)
      (z : raw.Z) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
      (port : Fin K) (offset : ℕ) (visit : KeptVisitInput)
      (out : Dig) (live : ℕ × C) (W W' n : ℕ) (AnswerOk : WalkTallyTopReply K → Prop),
      let P := walkRowSystem
      let tally := walkTallyFrame e ec F walkRowBase rootContext rootSpace forward
        p rounds capacity N depth hN hdepth classify θ b precision
        raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore z
      let probe := walkTallyProbeFrame e ec F walkRowBase rootContext rootSpace forward
        p rounds capacity N depth hN hdepth classify θ b precision
        raw init hinit select hselect walkPlace hwalkPlace hwalkBound walkScope unitScore q true
      let history := probe :: tally :: waiting
      let params := (P.par ((walkTallyEntry e, waiting), a)).2.ordinary
      let owner := rootContext params.1.1
      let t := walkPlace params.2.1.1
      let numeric : RowOutputStack.NumericEntry e :=
        ⟨if ScoreStack.scoreOwner owner then unitScore else none, ⟨port.val, t + 4 - offset⟩⟩
      let req : WalkTallyCall K := .inr (.inr .digit)
      let ask : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl req))
      let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inr (.inr (.inl ()))))
      let _ := P.finite
      let credit := 2 * (encWalkTallyTopCall e K ask).length +
        2 * Nat.card P.κ + 5
      (∀ params root, walkPlace (walkScope.update (params, root)) = walkPlace params) →
      owner.query = some visit →
      digitOffset t q 0 = some (.node (.select (.start port)), offset) →
      (∀ r history, row.par ((r, history.map fun f => (f.1, none)), a) =
        row.par ((r, history), a)) →
      (∀ r history s, row.leaf (((r, history.map fun f => (f.1, none)), s), a) =
        row.leaf (((r, history), s), a)) →
      max credit (P.encFrame (guard, none)).length ≤ W' →
      (encMotionState ec (0, live)).length ≤ W' →
      B * (W + 1) + 2 * (encNat 0).length + 1 ≤ W' →
      let limit := NormalizedMoments.compatibleCapacity capacity 1 0
      let digit := if numeric.position.ordinal < limit then out else zeroDig
      AnswerOk (.inl (.inl (.inr (.inl (.inr (.inl true)))))) →
      AnswerOk (.inl (.inl (.inl (.inr (.inr digit))))) →
      (numeric.position.ordinal < limit →
        Calls row.body row.encFrame (encPair encNat ec) a W (walkRows waiting)
          (((.inr (.inl numeric), none), none), live) n (.inr (.inr (.inr out)), live)
          (fun r => AnswerOk (.inl (.inl (.inr (.inr r)))))) →
      Calls P.body P.encFrame (encMotionState ec) a W' history
        (((ask, none), none), (0, live)) (credit + B * n)
        (.inl (.inl (.inl (.inr (.inr digit)))), 0, live) AnswerOk := by
  obtain ⟨B, positive, drive⟩ :=
    scoredWalkRow_calls ec e F tally row replayRow place replayRowSpace hplace forward
      p rounds capacity N depth hN hdepth classify θ b precision tourScope raw init hinit select
      hselect walkPlace hwalkPlace hwalkBound walkScope unitScore
  refine ⟨B, positive, ?_⟩
  intro a waiting z q port offset visit out live W W' n AnswerOk
    P tallyFrame probe history params owner t numeric req ask guard inst credit
    placeEq active offsetEq hpar hleaf room stateRoom liftRoom limit digit guardOk digitOk child
  have input : (P.par ((ask, history), a)).2.ordinary.2.2 = some numeric :=
    walkTallyEvaluator_digit_parameters e ec F walkRowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
      hselect walkPlace hwalkPlace hwalkBound walkScope unitScore waiting z a q placeEq
      port 0 offset active offsetEq true
  have guardKind : (walkRowBase).kind (.inr (.inl ())) = none := by
    cases unitScore <;> rfl
  have guardReply (history : List (walkRowBase).Frame) :
      (walkRowBase).leaf ((((.inr (.inl ()), history), (0, live)), a)) =
        (.inl (.inr (.inl (decide (0 = (0 : ℕ))))), 0, live) := by
    cases unitScore <;> rfl
  have run := walkTallyEvaluator_digit_calls e ec F walkRowBase rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select hselect
    walkPlace hwalkPlace hwalkBound walkScope unitScore history a (0, live) W' (B * n)
    (fun _ => out) AnswerOk room guardKind guardReply stateRoom guardOk (by
      change AnswerOk (.inl (.inl (.inl (.inr (if 0 = (0 : ℕ) then
        ((P.par ((ask, history), a)).2.ordinary.2.2).elim (.inl false) (fun entry =>
          .inr (if entry.position.ordinal < limit then out else zeroDig)) else .inl false)))))
      rw [ite_eq_left (show 0 = (0 : ℕ) from rfl), input, Option.elim_some]
      exact digitOk)
  have ran := run (by
    intro dz entry chosen inRange saved
    have eq := Option.some.inj (chosen.symm.trans input)
    subst entry
    have eraseGuest := walkTallyHostWaiting_cons_guest e ec F walkRowBase rootContext rootSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
      hselect walkPlace hwalkPlace hwalkBound walkScope unitScore
    refine drive a _ (.inr (.inl numeric)) 0 (fun _ h => h) hpar hleaf ?_ liftRoom (child inRange)
    unfold scoredWalkRowWaiting
    have erased (localState : Option (Σ k, (P.proc k).Z)) :
        walkRowHostWaiting ((ask, localState) :: history) = walkRowHostWaiting waiting := by
      change walkRowHostWaiting ((ask, localState) :: probe :: tallyFrame :: waiting) = _
      rw [eraseGuest req _ (probe :: tallyFrame :: waiting)]
      exact walkTallyHostWaiting_probe e ec F walkRowBase rootContext rootSpace forward
        p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
        hselect walkPlace hwalkPlace hwalkBound walkScope unitScore waiting z q true
    rw [erased]
    exact (ScoreStack.rowWaiting_erase (tourScope := tourScope)
      tally row p.walk capacity N classify θ b precision replayRow place replayRowSpace hplace
      (guardedRowWaiting (walkRowHostWaiting waiting))).symm)
  change Calls P.body P.encFrame (encMotionState ec) a W' history
    (((ask, none), none), (0, live)) (credit + B * n)
    (.inl (.inl (.inl (.inr (if 0 = (0 : ℕ) then
      ((P.par ((ask, history), a)).2.ordinary.2.2).elim (.inl false) (fun entry =>
        .inr (if entry.position.ordinal < _ then out else zeroDig)) else .inl false)))), 0, live)
    AnswerOk at ran
  rwa [ite_eq_left (show 0 = (0 : ℕ) from rfl), input, Option.elim_some] at ran

end WalkRowCalls

/-- An ordinal or arithmetic row call executes natively inside the terminal score
evaluator. It reads the scoped row from the waiting requests and keeps the score
word live. The total charge includes all three frame translations. -/
theorem scoredTerminal_row_calls (unitScore : Option e.ScheduledNode := none) :
    let P := rowTerminalWith unitScore
    let sysHere := P.withRequestTrace
    ∃ D : ℕ, 0 < D ∧ ∀ (a : α),
      (∀ q waiting, row.par ((q, waiting.map fun f => (f.1, none)), a) =
        row.par ((q, waiting), a)) →
      (∀ q waiting live, row.leaf (((q, waiting.map fun f => (f.1, none)), live), a) =
        row.leaf (((q, waiting), live), a)) →
      ∀ {l : List row.Frame} (waiting : List sysHere.Frame)
      (q : RowOutputStack.Request e K) (word : ℕ)
      {s : ℕ × C} {out : OrdinalStack.Reply K × ℕ × C} {W W' n : ℕ}
      {Ok : OrdinalStack.Reply K → Prop}
      {AnswerOk : (StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K)) → Prop},
      (∀ answer, Ok answer → AnswerOk (.inl (.inl (.inr answer)))) →
      baseRows ((rowTraceWith unitScore) waiting) = l.map (fun f => (f.1, none)) →
      D * (W + 1) + 2 * (encNat word).length + 1 ≤ W' →
      Calls row.body row.encFrame (encPair encNat ec) a W l (((q, none), none), s) n out Ok →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W' waiting
        (((.inl (.inl (.inr (.inr q))), none), none), (word, s)) (D * n)
        (out.map (fun answer => .inl (.inl (.inr answer))) (word, ·)) AnswerOk := by
  intro P sysHere
  let _ := (rowBase).finite
  obtain ⟨D, D_pos, frameCharge⟩ := scoredTerminal_row_frame_charge ec e F
    (rowBaseWith unitScore) rootContext rootSpace forward p rounds capacity N depth hN hdepth
    classify θ b precision
  let E := 2 * Nat.card (rowBase).κ + 5
  have factor_pos : 0 < D * E := Nat.mul_pos D_pos (by dsimp only [E]; omega)
  refine ⟨D * E, factor_pos, ?_⟩
  intro a hpar hleaf l waiting q word s out W W' n Ok AnswerOk hanswer hreplay hW run
  let frame (f : row.Frame) : sysHere.Frame := (rowLiftWith unitScore) (baseLift f)
  let tag (answer : OrdinalStack.Reply K) :
      StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K) :=
    .inl (.inl (.inr answer))
  let Related (l : List row.Frame) (waiting : List sysHere.Frame) :=
    baseRows ((rowTraceWith unitScore) waiting) = l.map (fun f => (f.1, none))
  have liftCost (f : row.Frame) :
      (sysHere.encFrame (frame f)).length + 1 ≤ (D * E) * ((row.encFrame f).length + 1) := by
    refine (frameCharge (baseLift f)).trans ?_
    have paid : ((rowBase).encFrame (baseLift f)).length + 1 ≤
        E * ((row.encFrame f).length + 1) :=
      ScoreStack.rowFrame_cost
          (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
        replayRow place replayRowSpace hplace f
    change ((rowBaseWith unitScore).encFrame (baseLift f)).length + 1 ≤
      E * ((row.encFrame f).length + 1) at paid
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D paid
  have total : (D * E) * (W + 1) ≤ W' := by omega
  have stateBound (s : ℕ × C) (hs : ((encPair encNat ec) s).length ≤ W) :
      ((encMotionState ec) (word, s)).length ≤ W' := by
    change ((encPair encNat (encPair encNat ec)) (word, s)).length ≤ W'
    rw [length_encPair]
    change 2 * (encNat word).length + 1 + ((encPair encNat ec) s).length ≤ W'
    have hscaled := Nat.le_mul_of_pos_left (W + 1) factor_pos
    omega
  have request (f : row.Frame) : (baseLift f).1 = .inr (.inr f.1) :=
    ScoreStack.rowFrame_request
        (tourScope := tourScope) tally row p.walk capacity N classify θ b precision
      replayRow place replayRowSpace hplace f
  have asFrame (f : row.Frame) : baseLift f = (.inr (.inr f.1), (baseLift f).2) :=
    Prod.ext (request f) rfl
  have push {l waiting} (hr : Related l waiting) (f : row.Frame) :
      Related (f :: l) (frame f :: waiting) := by
    change baseRows ((rowTraceWith unitScore) ((rowLiftWith unitScore) (baseLift f) :: waiting)) =
      (f.1, none) :: _
    have cons := scoredTerminalRowWaiting_cons ec e F (rowBaseWith unitScore) rootContext
      rootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
          (baseLift f) waiting
    refine (congrArg (fun calls => baseRows calls) cons).trans ?_
    rw [request f]
    change (f.1, none) :: baseRows ((rowTraceWith unitScore) waiting) = _
    exact congrArg ((f.1, none) :: ·) hr
  have step {l waiting} (hr : Related l waiting) (c : row.Frame × Option _) (s : ℕ × C) :
      sysHere.body ((((frame c.1, c.2.map tag), waiting), (word, s)), a) =
        (row.body (((c, l), s), a)).map (Sum.map (Prod.map frame frame) tag) (word, ·) := by
    obtain ⟨f, answer⟩ := c
    have outer := scoredTerminal_base_body ec e F (rowBaseWith unitScore) rootContext rootSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision a (.inr (.inr f.1)) rfl
      waiting (baseLift f).2
      (answer.map Sum.inr) (word, s)
    have inner := ScoreStack.unitScore_rowBody_map
        (tourScope := tourScope) tally row p.walk capacity N
      classify θ b precision replayRow place replayRowSpace hplace unitScore a hpar hleaf hr
      (f, answer) s word
    erw [← asFrame f] at outer
    have answers : (answer.map
        (Sum.inr : OrdinalStack.Reply K → (ScoreTerminalTour.Answer (Node K) ⊕
          (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K)).map (Sum.inl ∘ Sum.inl) =
        answer.map tag := by
      cases answer <;> rfl
    change sysHere.body (((((rowLiftWith unitScore) (baseLift f), answer.map tag), waiting),
      (word, s)), a) = _
    rw [← answers]
    refine outer.trans ?_
    rw [inner]
    rcases row.body (((((f, answer), l), s)), a) with ⟨(_ | _), _⟩ <;> rfl
  have fresh : frame (q, none) = (.inl (.inl (.inr (.inr q))), none) := by
    change (rowLiftWith unitScore) (baseLift (q, none)) = _
    rw [ScoreStack.rowFrame_fresh (tourScope := tourScope)]
    rfl
  have lifted := run.map frame tag (word, ·) Related push step liftCost total stateBound hanswer
    hreplay
  simp only [Prod.map, Option.map_none, fresh, tag] at lifted
  exact lifted

/-- A suspended inverse probe supplies the pending request for the digit
controller. Its tagged frame preserves the enclosing row and tally scope. -/
theorem scoredTerminal_digit_input
    (unitScore : Option e.ScheduledNode) (waiting : List (rowTerminalWith unitScore).Frame) (a : α)
    (q : ScoreTerminalTour.Request (Node K) (Candidate K))
    (probeState : Option (Σ k, ((rowBase).proc k).Z)) :
    let parent := (rowLiftWith unitScore) (.inl (.inr (.inl q)), probeState)
    let (tp, rp, input) :=
      (rowBaseWith unitScore).par
        ((.inl ScoreStack.digitCall, (rowTraceWith unitScore) (parent :: waiting)), a)
    input = RowOutputStack.replayedScoreInput (replayRow rp) (place tp) q := by
  intro parent
  have projected := scoredTerminalRowWaiting_cons ec e F (rowBaseWith unitScore) rootContext
    rootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    (.inl (.inr (.inl q)), probeState) waiting
  change (rowTraceWith unitScore) (parent :: waiting) =
    (.inl (.inr (.inl q)), none) :: (rowTraceWith unitScore) waiting at projected
  rw [projected]
  exact ScoreStack.system_digit_parameters
      (tourScope := tourScope) tally row p.walk capacity N classify θ
    b precision
    replayRow place replayRowSpace hplace ((rowTraceWith unitScore) waiting) a q none

/-- Execute the replayed inverse digit controller under the terminal stack.
The live-word check runs on this stack, and each scheduled row read pays for
the actual suspended digit frame before running its child. -/
theorem scoredTerminal_digit_calls
    (waiting : List (rowTerminal).Frame) (a : α) (s : ℕ × ℕ × C)
    (out : Bool ⊕ Dig) (W fuel : ℕ) (need : RowOutputStack.Request e K → ℕ)
    (AnswerOk : ScoredTerminalReply K → Prop)
    (smallOk : ∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits)))))
    (readRow : RowOutputStack.Request e K → (ℕ × ℕ × C) →
      OrdinalStack.Reply K × (ℕ × ℕ × C)) :
    let sysHere := (rowTerminal).withRequestTrace
    let history := rowTrace waiting
    let request : ScoreStack.StackRequest e K := .inl ScoreStack.digitCall
    let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl request)
    let guard : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inr (.inl ())))
    let rowEntry (r : RowOutputStack.Request e K) :
        WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl (.inr (.inr r)))
    let kind := ScoreStack.digitKind
        (tourScope := tourScope) tally row p.walk capacity N classify θ b
      precision replayRow place replayRowSpace hplace
    let params := (rowBase).par ((request, history), a)
    let input := (fun (_, _, input) => input) params
    let localProc := RowOutputStack.inverseScoreProc e m p.walk capacity N K classify θ b precision
    let suspend z := rowLift (request, some ⟨kind, z⟩)
    let model : Unit ⊕ RowOutputStack.Request e K → (ℕ × ℕ × C) →
        (Bool ⊕ OrdinalStack.Reply K) × (ℕ × ℕ × C) :=
      fun r live => r.elim (fun _ => (.inl (decide (live.1 = 0)), live))
        (fun q => (readRow q live).map Sum.inr id)
    let oracle (q : ScoreStack.StackRequest e K) (live : ℕ × ℕ × C) :
        ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K)
          × (ℕ × ℕ × C) := match q with
      | .inl _ => (.inl (.inl none), live)
      | .inr r => (model r live).map (Sum.elim (fun bit => .inl (.inr (.inl bit))) Sum.inr) id
    fuel ≤ W →
    (encMotionState ec s).length ≤ W →
    (sysHere.encFrame (entry, none)).length ≤ W →
    (sysHere.encFrame (guard, none)).length ≤ W →
    localProc.raw.RunsTo input model (localProc.start input, none) s (out, s) →
    (∀ z r, ((rowBase).proc kind).Saves params z (.inr r) →
      (sysHere.encFrame (suspend z)).length + 1 + r.elim (fun _ => 0) need ≤ fuel) →
    (∀ z r, ((rowBase).proc kind).Saves params z (.inr (.inr r)) →
      (readRow r s).2 = s ∧
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (suspend z :: waiting) (((rowEntry r, none), none), s)
          (need r) ((oracle (.inr (.inr r)) s).map (Sum.inl ∘ Sum.inl) id) AnswerOk) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), s) fuel (.inl (.inl (.inl (.inr out))), s) AnswerOk := by
  intro sysHere history request entry guard rowEntry kind params input localProc suspend
    model oracle hfuel hstate hentry hentryGuard run pay hrow
  have hkind := ScoreStack.system_digit_kind
      (tourScope := tourScope) tally row p.walk capacity N classify
    θ b precision
    replayRow place replayRowSpace hplace
  have safe : scoreBaseQuery request = none := scoredMotionQuery_nop K
  have native := ScoreStack.system_digit_runsTo (tourScope := tourScope) tally row p.walk capacity N
    classify θ b precision
    replayRow place replayRowSpace hplace history a s (out, s) model oracle (fun _ _ => rfl) run
  refine scoredTerminal_base_calls ec e F rowBase rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision request kind safe hkind waiting a s
    (.inl (.inr out), s) W fuel (· = s) AnswerOk oracle native hentry
    (fun _ h => h ▸ hstate) ?_ rfl (smallOk out)
  intro z q live hsave hsame
  subst live
  obtain ⟨source, _, rfl, _, _⟩ := ScoreStack.system_digit_charge (tourScope := tourScope)
    tally row p.walk capacity N classify θ b precision
      replayRow place replayRowSpace hplace history a q hsave
  have bound := pay z source hsave
  have fits : (sysHere.encFrame (suspend z)).length ≤ W := by omega
  refine ⟨fits, ?_⟩
  rcases source with ⟨⟩ | r
  · have projected := scoredTerminalRowWaiting_cons ec e F rowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision (request, some ⟨kind, z⟩) waiting
    have leaves := ScoreStack.system_liveGuard (tourScope := tourScope) tally row p.walk capacity N
      classify θ b precision
      replayRow place replayRowSpace hplace ((request, none) :: history) a s.1 s.2
    have leaf := scoredTerminal_base_leaf_body ec e F rowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision a (.inr (.inl ())) rfl leaves.1
      (suspend z :: waiting) s
    change rowTrace (suspend z :: waiting) = (request, none) :: history at projected
    dsimp only at leaf
    erw [projected, leaves.2] at leaf
    have reply : oracle (.inr (.inl ())) s =
        (.inl (.inr (.inl (decide (s.1 = 0)))), s) := rfl
    change (oracle (.inr (.inl ())) s).2 = s ∧ _
    rw [reply]
    exact ⟨rfl, 0, bound, .ret leaf hentryGuard hstate (smallOk _)⟩
  · obtain ⟨restores, child⟩ := hrow z r hsave
    exact ⟨restores, need r, bound, child⟩

/-- Execute the selected score digit under the guarded terminal evaluator.
Ordinary row certificates supply the selected read, and the terminal tags pay
for the lifted frames while leaving the cursor and catalyst intact. -/
theorem scoredTerminal_unitScore_digit_calls_of_rows {ι : Type} (hθ : 0 ≤ θ)
    (node : e.ScheduledNode) :
    let base := rowBaseWith (some node)
    let terminal := (rowTerminalWith (some node)).withRequestTrace
    let request : ScoreStack.StackRequest e K := .inl ScoreStack.digitCall
    let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl request)
    let guard : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inr (.inl ())))
    ∃ rowFactor frameFactor credit : ℕ, 0 < rowFactor ∧ 0 < frameFactor ∧
    ∀ (waiting : List terminal.Frame) (a : α) (live : ℕ × C)
      (query : KeptVisitInput) (origin : Node K) (j W rowBound localFuel : ℕ)
      (need : RowOutputStack.Request e K → ℕ)
      (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
      (AnswerOk : ScoredTerminalReply K → Prop),
    let history := (rowTraceWith (some node)) waiting
    let params := base.par ((request, history), a)
    let input := (fun (_, _, input) => input) params
    let score := RowOutputStack.scoreProc e m p.walk capacity N K classify θ b precision
      (some node)
    let scoreInput := ((query, origin), j)
    let digit := RowOutputStack.scoreRowDigit e m p.walk capacity N K classify θ b precision
      query origin j keep x pos (some node)
    let reply := RowOutputStack.scoreRowReply e m p.walk capacity N query keep x pos
    let native (r : RowOutputStack.Request e K) :=
      Calls row.body row.encFrame (encPair encNat ec) a rowBound (baseRows history)
        (((r, none), none), live) (need r) (reply r live)
        (fun v => AnswerOk (.inl (.inl (.inr v))))
    (∃ r i, (replayRow ((fun (_, rp, _) => rp) params)).row = some r ∧
      r.task.kind = .score i) →
    input = some scoreInput →
    (∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits))))) →
    (∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a)) →
    (∀ r l s, row.leaf (((r, l.map fun f => (f.1, none)), s), a) =
      row.leaf (((r, l), s), a)) →
    credit + localFuel ≤ W →
    (encMotionState ec (0, live)).length ≤ W →
    (terminal.encFrame (entry, none)).length ≤ W →
    (terminal.encFrame (guard, none)).length ≤ W →
    rowFactor * (rowBound + 1) + 2 * (encNat 0).length + 1 ≤ W →
    (∀ frame r, score.Saves scoreInput frame r →
      frameFactor * ((score.enc frame).length + 1) + rowFactor * need r ≤ localFuel) →
    RowOutputStack.ScoreRowCalls m p.walk capacity N query j precision native
      (some node) →
    Calls terminal.body terminal.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), (0, live)) (credit + localFuel)
      (.inl (.inl (.inl (.inr (.inr digit)))), (0, live)) AnswerOk := by
  intro base terminal request entry guard
  let kind := ScoreStack.digitKind (tourScope := tourScope) tally row p.walk capacity N classify θ b
    precision replayRow place replayRowSpace hplace
  let _ := base.finite
  obtain ⟨D, D_pos, runRow⟩ :=
    scoredTerminal_row_calls (tourScope := tourScope) ec e F tally row replayRow place
      replayRowSpace hplace forward p rounds capacity N depth hN hdepth classify θ b precision
          (some node)
  obtain ⟨E, E_pos, frameCharge⟩ := scoredTerminal_row_frame_charge ec e F base rootContext
    rootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
  let overhead := 2 * (ScoreStack.encRequest e K request).length +
    2 * (encFinite base.κ kind).length + 4
  refine ⟨D, E, E * overhead, D_pos, E_pos, ?_⟩
  intro waiting a live query origin j W rowBound localFuel need keep x pos AnswerOk
    history params input score scoreInput digit reply native owner hinput smallOk hpar hleaf
    hW hstate hentry hguard hrowBound hcost children
  obtain ⟨run, rowChildren⟩ := RowOutputStack.scoreProc_row_calls row a (baseRows history)
    rowBound m p.walk capacity N classify hθ b precision query origin j live keep x pos need
    (some node) children
  let readRow r (state : ℕ × ℕ × C) := (reply r state.2).map id (state.1, ·)
  let model (q : Unit ⊕ RowOutputStack.Request e K) (s : ℕ × ℕ × C) :=
    q.elim (fun _ => (.inl (decide (s.1 = 0)), s)) (fun r => (readRow r s).map Sum.inr id)
  let oracle (q : ScoreStack.StackRequest e K) (s : ℕ × ℕ × C) :
      ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K)
        × (ℕ × ℕ × C) :=
    q.elim (fun _ => (.inl (.inl none), s))
      (fun r => (model r s).map (Sum.elim (fun bit => .inl (.inr (.inl bit))) Sum.inr) id)
  have raw := ScoreStack.system_unitScore_digit_runsTo
      (tourScope := tourScope) tally row p.walk capacity N
    classify θ b precision replayRow place replayRowSpace hplace node history a (0, live)
    (fun _ => digit) model oracle (fun _ _ => rfl) owner (fun _ => rfl) (by
      intro args hi _
      obtain rfl : args = scoreInput := Option.some.inj (hi.symm.trans hinput)
      have agree (r) (s) :
          (model (.inr r) s).map (Sum.elim (fun _ => .inl false) id) id = readRow r s := by
        dsimp only [model, Sum.elim_inr]
        cases readRow r s
        rfl
      simpa only [agree] using run 0 digit rfl)
  let controller := base.proc kind
  have raw' : controller.RunsTo params oracle (controller.start params, none)
      (0, live) (.inl (.inr (.inr digit)), (0, live)) := by
    change controller.RunsTo params oracle (controller.start params, none)
      (0, live) (.inl (.inr (input.elim (.inl false) (fun _ => .inr digit))), (0, live)) at raw
    rw [hinput] at raw
    exact raw
  have hkind : base.kind request = some kind := by
    exact ScoreStack.system_digit_kind
        (tourScope := tourScope) tally row p.walk capacity N classify θ b
      precision replayRow place replayRowSpace hplace
  refine scoredTerminal_base_calls ec e F base rootContext rootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision request kind
        (scoredMotionQuery_nop K)
    hkind waiting a (0, live) (.inl (.inr (.inr digit)), (0, live))
    W (E * overhead + localFuel) (· = (0, live)) AnswerOk oracle raw' hentry
    (fun _ h => h ▸ hstate) ?_ rfl (smallOk _)
  intro z child state hsave hsame
  subst state
  let suspend := (rowLiftWith (some node)) (request, some ⟨kind, z⟩)
  have charge : (terminal.encFrame suspend).length + 1 ≤
      E * ((base.encFrame (request, some ⟨kind, z⟩)).length + 1) := frameCharge _
  obtain ⟨args, hi, ⟨rfl, guardCost⟩ | ⟨r, savedFrame, rfl, hs, frameCost⟩⟩ :=
    ScoreStack.system_unitScore_digit_saves (tourScope := tourScope) tally row p.walk capacity N
      classify θ b precision replayRow place replayRowSpace hplace node history a child owner
      hsave
  · have cost : (terminal.encFrame suspend).length + 1 ≤ E * overhead :=
      charge.trans (Nat.mul_le_mul_left E guardCost)
    have fits : (terminal.encFrame suspend).length ≤ W := by omega
    have pays : (terminal.encFrame suspend).length + 1 + 0 ≤ E * overhead + localFuel := by omega
    refine ⟨fits, rfl, 0, pays, ?_⟩
    have replay := scoredTerminalRowWaiting_cons ec e F base rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision (request, some ⟨kind, z⟩) waiting
    have leaves := ScoreStack.system_liveGuard (tourScope := tourScope) tally row p.walk capacity N
      classify θ b precision replayRow place replayRowSpace hplace ((request, none) :: history)
      a 0 live
    have leaf := scoredTerminal_base_leaf_body ec e F base rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision a (.inr (.inl ())) rfl leaves.1
      (suspend :: waiting) (0, live)
    dsimp only at leaf
    erw [replay, leaves.2] at leaf
    exact .ret leaf hguard hstate (smallOk _)
  · obtain rfl : args = scoreInput := Option.some.inj (hi.symm.trans hinput)
    have cost : (terminal.encFrame suspend).length + 1 ≤
        E * overhead + E * ((score.enc savedFrame).length + 1) := by
      change (base.encFrame (request, some ⟨kind, z⟩)).length + 1 ≤
        overhead + (score.enc savedFrame).length + 1 at frameCost
      have total := charge.trans (Nat.mul_le_mul_left E frameCost)
      rw [Nat.add_assoc, Nat.mul_add] at total
      exact total
    have paid := hcost savedFrame r hs
    obtain ⟨restore, call⟩ := rowChildren savedFrame r hs
    have fits : (terminal.encFrame suspend).length ≤ W := by omega
    have pays : (terminal.encFrame suspend).length + 1 + D * need r ≤
        E * overhead + localFuel := by omega
    refine ⟨fits, ?_, D * need r, pays, ?_⟩
    · change (0, (reply r live).2) = (0, live)
      rw [restore]
    · have projected := scoredTerminalRowWaiting_cons ec e F base rootContext rootSpace forward
        p rounds capacity N depth hN hdepth classify θ b precision (request, some ⟨kind, z⟩) waiting
      have visible : baseRows ((rowTraceWith (some node)) (suspend :: waiting)) =
          (baseRows history).map (fun f => (f.1, none)) := by
        change (rowTraceWith (some node)) (suspend :: waiting) = (request, none) :: history
          at projected
        rw [projected]
        exact (ScoreStack.rowWaiting_erase
            (tourScope := tourScope) tally row p.walk capacity N classify θ b
          precision replayRow place replayRowSpace hplace history).symm
      have forwarded := runRow a hpar hleaf (suspend :: waiting) r 0
        (fun _ h => h) visible hrowBound call
      have eq : oracle (.inr (.inr r)) (0, live) = (reply r live).map Sum.inr (0, ·) := by
        dsimp only [oracle, model, readRow, Sum.elim_inr]
        cases reply r live
        rfl
      rw [eq]
      exact forwarded

/-- Execute the score reader at the selected source and absolute digit place.
The row calls use the scope below the digit frame and preserve the cursor and
catalytic memory. The guard and the lifted digit frames have a fixed setup
charge plus the charge of the underlying score procedure. -/
theorem scoredTerminal_selected_digit_calls :
    let sysHere := (rowTerminal).withRequestTrace
    let request : ScoreStack.StackRequest e K := .inl ScoreStack.digitCall
    let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl request)
    let guard : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inr (.inl ())))
    let score := RowOutputStack.scoreProc e m p.walk capacity N K classify θ b precision
    ∃ rowFactor frameFactor credit : ℕ, 0 < rowFactor ∧ 0 < frameFactor ∧
      ∀ (waiting : List sysHere.Frame) (a : α) (live : ℕ × C)
        (query : KeptVisitInput) (origin : Node K) (j : ℕ) (digit : Dig)
        (W rowBound localFuel : ℕ) (need : RowOutputStack.Request e K → ℕ)
        (reply : RowOutputStack.Request e K → (ℕ × C) →
          OrdinalStack.Reply K × (ℕ × C))
        (AnswerOk : ScoredTerminalReply K → Prop),
      let scoreInput := ((query, origin), j)
      let history := rowTrace waiting
      let visibleRows := baseRows history
      let params := (rowBase).par ((request, history), a)
      let input := (fun (_, _, input) => input) params
      let readRow := fun r (state : ℕ × ℕ × C) => (reply r state.2).map id (state.1, ·)
      let fuel := credit + localFuel
      (∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits))))) →
      input = some scoreInput →
      (∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a)) →
      (∀ r l s, row.leaf (((r, l.map fun f => (f.1, none)), s), a) =
        row.leaf (((r, l), s), a)) →
      fuel ≤ W →
      (encMotionState ec (0, live)).length ≤ W →
      (sysHere.encFrame (entry, none)).length ≤ W →
      (sysHere.encFrame (guard, none)).length ≤ W →
      rowFactor * (rowBound + 1) + 2 * (encNat 0).length + 1 ≤ W →
      score.raw.RunsTo scoreInput readRow
        (score.start scoreInput, none) (0, live) (digit, (0, live)) →
      (∀ z r, score.Saves scoreInput z r →
        frameFactor * ((score.enc z).length + 1) + rowFactor * need r ≤ localFuel) →
      (∀ z r, score.Saves scoreInput z r →
        (reply r live).2 = live ∧
          Calls row.body row.encFrame (encPair encNat ec) a rowBound visibleRows
            (((r, none), none), live) (need r) (reply r live)
            (fun v => AnswerOk (.inl (.inl (.inr v))))) →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
        (((entry, none), none), (0, live)) fuel
        (.inl (.inl (.inl (.inr (.inr digit)))), (0, live)) AnswerOk := by
  intro sysHere request entry guard score
  let _ := (rowBase).finite
  obtain ⟨D, D_pos, runRow⟩ := scoredTerminal_row_calls (tourScope := tourScope) ec e F tally row
    replayRow place
    replayRowSpace hplace forward p rounds capacity N depth hN hdepth classify θ b precision
  obtain ⟨E, E_pos, frameCharge⟩ := scoredTerminal_row_frame_charge ec e F rowBase rootContext
    rootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
  let overhead := 2 * (ScoreStack.encRequest e K request).length +
    2 * Nat.card (rowBase).κ + 6
  refine ⟨D, E, E * overhead, D_pos, E_pos, ?_⟩
  intro waiting a live query origin j digit W rowBound localFuel need reply AnswerOk
    scoreInput history visibleRows params input readRow fuel smallOk hinput hpar hleaf hW
    hstate hentry hguard hrowBound hscore hcost hrow
  let kind := ScoreStack.digitKind (tourScope := tourScope) tally row p.walk capacity N classify θ b
    precision replayRow place replayRowSpace hplace
  let digitController := (rowBase).proc kind
  let suspend z := rowLift (request, some ⟨kind, z⟩)
  let invScore := RowOutputStack.inverseScoreProc e m p.walk capacity N K classify θ b precision
  let model : Unit ⊕ RowOutputStack.Request e K → (ℕ × ℕ × C) →
      (Bool ⊕ OrdinalStack.Reply K) × (ℕ × ℕ × C) :=
    fun r state => r.elim (fun _ => (.inl (decide (state.1 = 0)), state))
      (fun r => (readRow r state).map Sum.inr id)
  have run := RowOutputStack.inverseScoreProc_runsTo (S := ℕ × C) e m p.walk capacity N K
    classify θ b precision input (0, live) model (fun _ => rfl) (fun _ => digit) none
    (fun selected h _ => by
      obtain rfl : selected = scoreInput := Option.some.inj (h.symm.trans hinput)
      exact hscore)
  have readDigit : invScore.raw.RunsTo input model
      (invScore.start input, none) (0, live) (.inr digit, (0, live)) := by
    simpa only [hinput, Prod.fst, ↓reduceIte, Option.elim_some] using run
  have digitSave (z : digitController.Z) (r : Unit ⊕ RowOutputStack.Request e K)
      (hs : digitController.Saves params z (.inr r)) :
      ∃ source, invScore.Saves input source r ∧
        (sysHere.encFrame (suspend z)).length + 1 ≤
          E * (overhead + (invScore.enc source).length) := by
    obtain ⟨r', source, eq, hs', hlen⟩ := ScoreStack.system_digit_charge (tourScope := tourScope)
      tally row p.walk capacity N classify θ b precision replayRow place replayRowSpace hplace
      history a (.inr r) hs
    have same : r' = r := (Sum.inr.inj eq).symm
    subst r'
    refine ⟨source, hs', (frameCharge (request, some ⟨kind, z⟩)).trans ?_⟩
    have htag : (encFinite (rowBase).κ kind).length ≤ Nat.card (rowBase).κ :=
      (length_encFinite_lt kind).le
    apply Nat.mul_le_mul_left E
    dsimp only [overhead]
    change ((rowBase).encFrame (request, some ⟨kind, z⟩)).length + 1 +
        2 * (ScoreStack.encRequest e K (.inr r)).length =
      2 * (ScoreStack.encRequest e K request).length +
        2 * (encFinite (rowBase).κ kind).length +
        ((invScore.enc source).length +
          2 * (RowOutputStack.encInverseScoreRequest e K r).length + 1) + 5 at hlen
    have subrequest : 2 * (ScoreStack.encRequest e K (.inr r)).length =
        2 * (RowOutputStack.encInverseScoreRequest e K r).length + 2 := rfl
    omega
  have visible (z : digitController.Z) :
      baseRows (rowTrace (suspend z :: waiting)) = visibleRows.map (fun f => (f.1, none)) := by
    have projected := scoredTerminalRowWaiting_cons ec e F rowBase rootContext rootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision (request, some ⟨kind, z⟩) waiting
    change rowTrace (suspend z :: waiting) = (request, none) :: history at projected
    rw [projected]
    exact (ScoreStack.rowWaiting_erase
        (tourScope := tourScope) tally row p.walk capacity N classify θ b
      precision replayRow place replayRowSpace hplace history).symm
  refine scoredTerminal_digit_calls (tourScope := tourScope) ec e F tally row replayRow place
    replayRowSpace hplace
    forward p rounds capacity N depth hN hdepth classify θ b precision waiting a (0, live)
        (.inr digit)
    W fuel (fun r => D * need r) AnswerOk smallOk readRow hW hstate hentry hguard readDigit ?_ ?_
  · intro z r hs
    obtain ⟨source, localSave, charged⟩ := digitSave z r hs
    obtain ⟨selected, hs', hguard | ⟨req, frame, rfl, hsrc, hlen⟩⟩ :=
      RowOutputStack.inverseScoreProc_saves e m p.walk capacity N K classify θ b precision none
        localSave
    · obtain ⟨rfl, hlen⟩ := hguard
      rw [hlen, Nat.add_zero] at charged
      exact charged.trans (Nat.le_add_right _ _)
    · obtain rfl : selected = scoreInput := Option.some.inj (hs'.symm.trans hinput)
      change (invScore.enc source).length +
          2 * (RowOutputStack.encInverseScoreRequest e K (.inr req)).length + 1 =
        (score.enc frame).length + 2 * (RowOutputStack.encRequest e K req).length + 4 at hlen
      have encLength : (RowOutputStack.encInverseScoreRequest e K (.inr req)).length =
          (RowOutputStack.encRequest e K req).length + 1 := rfl
      rw [encLength] at hlen
      have localLength : (invScore.enc source).length = (score.enc frame).length + 1 := by omega
      rw [localLength, Nat.mul_add] at charged
      have hpaid := hcost frame req hsrc
      change (sysHere.encFrame (suspend z)).length + 1 + D * need req ≤ E * overhead + localFuel
      omega
  · intro z r hs
    obtain ⟨source, localSave, _⟩ := digitSave z (.inr r) hs
    obtain ⟨selected, hs', noRow | ⟨req, frame, eq, hsrc, _⟩⟩ :=
      RowOutputStack.inverseScoreProc_saves e m p.walk capacity N K classify θ b precision none
        localSave
    · cases noRow.1
    have same : req = r := (Sum.inr.inj eq).symm
    subst req
    obtain rfl : selected = scoreInput := Option.some.inj (hs'.symm.trans hinput)
    obtain ⟨restores, child⟩ := hrow frame r hsrc
    refine ⟨?_, ?_⟩
    · change (0, (reply r live).2) = (0, live)
      rw [restores]
    · exact runRow a hpar hleaf (suspend z :: waiting) r 0
        (fun _ h => h)
        (visible z) hrowBound child

private theorem scoredTerminal_canonical_digit_calls {ι : Type} (hθ : 0 ≤ θ)
    (unitScore : Option e.ScheduledNode) :
    let base := rowBaseWith unitScore
    let terminal := (rowTerminalWith unitScore).withRequestTrace
    let request : ScoreStack.StackRequest e K := .inl ScoreStack.digitCall
    let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl request)
    let guard : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inr (.inl ())))
    ∃ rowFactor frameFactor credit : ℕ, 0 < rowFactor ∧ 0 < frameFactor ∧
    ∀ (waiting : List terminal.Frame) (a : α) (live : ℕ × C)
      (query : KeptVisitInput) (origin : Node K) (j W rowBound localFuel : ℕ)
      (need : RowOutputStack.Request e K → ℕ)
      (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
      (AnswerOk : ScoredTerminalReply K → Prop),
    let history := (rowTraceWith unitScore) waiting
    let params := base.par ((request, history), a)
    let input := (fun (_, _, input) => input) params
    let score := RowOutputStack.scoreProc e m p.walk capacity N K classify θ b precision
      unitScore
    let scoreInput := ((query, origin), j)
    let digit := RowOutputStack.scoreRowDigit e m p.walk capacity N K classify θ b precision
      query origin j keep x pos unitScore
    let reply := RowOutputStack.scoreRowReply e m p.walk capacity N query keep x pos
    let native (r : RowOutputStack.Request e K) :=
      Calls row.body row.encFrame (encPair encNat ec) a rowBound (baseRows history)
        (((r, none), none), live) (need r) (reply r live)
        (fun v => AnswerOk (.inl (.inl (.inr v))))
    (∀ node, unitScore = some node → ∃ r i,
      (replayRow ((fun (_, rp, _) => rp) params)).row = some r ∧ r.task.kind = .score i) →
    input = some scoreInput →
    (∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits))))) →
    (∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a)) →
    (∀ r l s, row.leaf (((r, l.map fun f => (f.1, none)), s), a) =
      row.leaf (((r, l), s), a)) →
    credit + localFuel ≤ W →
    (encMotionState ec (0, live)).length ≤ W →
    (terminal.encFrame (entry, none)).length ≤ W →
    (terminal.encFrame (guard, none)).length ≤ W →
    rowFactor * (rowBound + 1) + 2 * (encNat 0).length + 1 ≤ W →
    (∀ frame r, score.Saves scoreInput frame r →
      frameFactor * ((score.enc frame).length + 1) + rowFactor * need r ≤ localFuel) →
    RowOutputStack.ScoreRowCalls m p.walk capacity N query j precision native
      unitScore →
    Calls terminal.body terminal.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), (0, live)) (credit + localFuel)
      (.inl (.inl (.inl (.inr (.inr digit)))), (0, live)) AnswerOk := by
  cases unitScore with
  | none =>
    intro base terminal request entry guard
    obtain ⟨D, E, credit, hD, hE, execute⟩ :=
      scoredTerminal_selected_digit_calls (tourScope := tourScope) ec e F tally row replayRow place
        replayRowSpace hplace forward p rounds capacity N depth hN hdepth classify θ b precision
    refine ⟨D, E, credit, hD, hE, ?_⟩
    intro waiting a live query origin j W rowBound localFuel need keep x pos AnswerOk
      history params input score scoreInput digit reply native _ hinput smallOk hpar hleaf
      hW hstate hentry hguard hrowBound hcost children
    obtain ⟨run, calls⟩ := RowOutputStack.scoreProc_row_calls row a (baseRows history)
      rowBound m p.walk capacity N classify hθ b precision query origin j live keep x pos need none
      children
    exact execute waiting a live query origin j digit W rowBound localFuel need reply AnswerOk
      smallOk hinput hpar hleaf hW hstate hentry hguard hrowBound (run 0 digit rfl) hcost calls
  | some node =>
    intro base terminal request entry guard
    obtain ⟨D, E, credit, hD, hE, execute⟩ :=
      scoredTerminal_unitScore_digit_calls_of_rows (tourScope := tourScope) (ι := ι) ec e F tally
        row replayRow place replayRowSpace hplace forward p rounds capacity N depth hN hdepth
        classify θ b precision hθ node
    refine ⟨D, E, credit, hD, hE, ?_⟩
    intro waiting a live query origin j W rowBound localFuel need keep x pos AnswerOk
      history params input score scoreInput digit reply native owner hinput smallOk hpar hleaf
      hW hstate hentry hguard hrowBound hcost children
    exact execute waiting a live query origin j W rowBound localFuel need keep x pos AnswerOk
      (owner node rfl) hinput smallOk hpar hleaf hW hstate hentry hguard hrowBound hcost children

/-- Evaluate a score-tour leaf with its projected requests, including the restoring guard. -/
private theorem scoredTerminal_tour_leaf_body (q : ScoreStack.TourCall K)
    (direct : q ≠ ScoreStack.digitCall)
    (safe : scoredMotionQuery (ScoreTerminalTour.RoutedTally.scoreRequest q) = none)
    (leaf : tally.kind q = none)
    (unitScore : Option e.ScheduledNode) (waiting : List (rowTerminalWith unitScore).Frame)
    (a : α) (s : ℕ × ℕ × C) :
    let sysHere := (rowTerminalWith unitScore).withRequestTrace
    let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl (.inl q))
    let projected := ScoreStack.tourWaiting
        (tourScope := tourScope) tally row p.walk capacity N classify
      θ b precision
      replayRow place replayRowSpace hplace ((rowTraceWith unitScore) waiting)
    sysHere.body (((((entry, none), none), waiting), s), a) =
      (tally.leaf (((q, projected), s), a)).map
        (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) id := by
  intro sysHere entry projected
  have kind : (rowBase).kind (.inl q) = none := by
    rw [ScoreStack.system_tour_kind (tourScope := tourScope) _ _ _ _ _ _ _ _ _ _ _ _ _ q direct,
        leaf]
    rfl
  have chosenKind : (rowBaseWith unitScore).kind (.inl q) = none := kind
  have call := scoredTerminal_base_leaf_body ec e F (rowBaseWith unitScore) rootContext
    rootSpace forward p rounds capacity N depth hN hdepth classify θ b precision a (.inl q) safe
    chosenKind waiting s
  dsimp only at call
  erw [ScoreStack.system_tour_leaf (tourScope := tourScope)] at call
  exact call


/-- The scored terminal evaluator adds three request tags and uses its own kind code.
The controller's local-state encoding is shared with the tour. -/
private theorem scoredTerminal_tour_saved_length_le (q : ScoreStack.TourCall K)
    (k : tally.κ) (z : (tally.proc k).Z) :
    let terminal := rowTerminal
    let frame := rowLift (ScoreStack.tourFrame (tourScope := tourScope) tally row p.walk capacity N
      classify θ b precision
      replayRow place replayRowSpace hplace q k z)
    (terminal.encFrame frame).length + 1 ≤
      2 * (ScoreStack.encTourCall K q).length + ((tally.proc k).enc z).length +
        2 * Nat.card terminal.κ + 10 := by
  intro terminal frame
  let _ := terminal.finite
  let tag : terminal.κ := .inl (.inl (.inl k))
  let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl (.inl q))
  let localState : (terminal.proc tag).Z := by exact z
  change (terminal.encFrame (entry, some ⟨tag, localState⟩)).length + 1 ≤ _
  rw [terminal.length_encFrame_some]
  have request : (encWalkCall (ScoreStack.encRequest e K) K entry).length =
      (ScoreStack.encTourCall K q).length + 3 := rfl
  change 2 * (encWalkCall (ScoreStack.encRequest e K) K entry).length +
    2 * (encFinite terminal.κ tag).length + ((tally.proc k).enc z).length + 3 + 1 ≤ _
  rw [request]
  have kind := (length_encFinite_lt tag).le
  omega

end ScoredRowCalls

section ReplayedTerminalTally

variable {α TPar RPar C : Type} {ea : α ↪ List Bool} {encTPar : TPar ↪ List Bool}
  {encRPar : RPar ↪ List Bool} (ec : C ↪ List Bool) (e : NumExpr RowOutputInput)
  {m K : ℕ} (F : PairedTimeLayerFamily ea)
  (row : ProcSystem ea encRPar (RowOutputStack.encRequest e K)
    (OrdinalStack.encReply K) (encPair encNat ec))
  (replayRow : RPar → Context m)
  (hcontext : ComputableInSpace replayRow encRPar encContext fun x => (encRPar x).length)
  (place : TPar → ℕ)
  (hplace : ComputableInSpace place encTPar encNat fun x => (encTPar x).length)
  (forwardProc : ProductRowProc (ScoreStack.encRequest e K)
    (ScoreStack.encReply K) m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
      (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

variable
  (raw : RawProc encTPar (encScoredQuery K) (encScoredAnswer K) (encScoredAnswer K))
  (init : α → TPar) (hinit : ComputableInSpace init ea encTPar fun a => (ea a).length.log2)
  (select : TPar × Option ℕ → TPar)
  (hselect : ComputableInSpace select (ScoreTerminalTour.RoutedTally.encPrecisionSelection encTPar)
    encTPar fun x => (ScoreTerminalTour.RoutedTally.encPrecisionSelection encTPar x).length)
  (readAt : TPar → Node K → (ℕ × C) → ℕ → Dig)
  (hplaceBound : place ≼ fun x => (encTPar x).length)
  (rowScope : ScoreStack.TourScope encTPar m)
  (scopePlace : ∀ params root, place (rowScope.update (params, root)) = place params)

local notation "tallyScope" => rowScope.withRequest (encScoredQuery K)

local notation "localScoreReply" =>
  fun params q s => scoredLocalReply (place params) zeroDig q s

/-- Local score transitions without a digit read fit the dispatcher input budget
when the precision is linear in the encoded tally parameters. -/
theorem localScoreReply_space
    (hplace : ComputableInSpace place encTPar encNat fun x => (encTPar x).length)
    (hplaceBound : place ≼ fun x => (encTPar x).length) :
    ComputableInSpace (fun x => localScoreReply x.1 x.2.1 x.2.2)
      (ScoreTerminalTour.RoutedTally.encOtherInput encTPar (encNode K) (encCandidate K)
        (encPair encNat ec))
      (encPair (encScoredAnswer K) (encMotionState ec))
      fun x => (ScoreTerminalTour.RoutedTally.encOtherInput encTPar (encNode K) (encCandidate K)
        (encPair encNat ec) x).length := by
  let ep := encPair (encScoredQuery K) (encMotionState ec)
  have regs := budget_id (enc := encPair encTPar ep) (.refl _)
  have hsize : (fun x => (encTPar x.1).length) ≼ fun x => (encPair encTPar ep x).length :=
    .of_le fun x => by simp only [length_encPair]; omega
  have ht := budget_comp hplace regs.fst' hsize
  obtain ⟨A, fits⟩ := hplaceBound
  refine scoredLocalReply_inSpace ht (budget_const zeroDig) regs.snd'.fst' regs.snd'.snd'
    ⟨A, fun x => (fits x.1).trans ?_⟩
  apply Nat.mul_le_mul_left
  simp only [length_encPair]
  omega

local notation "localScoreSpace" => localScoreReply_space (K := K) ec place hplace hplaceBound

-- ScoreStack intercepts the digit entry and executes the row procedure. The
-- dispatcher's digit leaf is unused, so its program needs no score-reader witness.
local notation "unusedDigitLeaf" => fun _ _ _ _ => zeroDig

/-- The scored row evaluator uses the selected precision and reconstructs the active row
from the same request history as its digit callbacks. -/
noncomputable abbrev scoredTallyRowSystem (unitScore : Option e.ScheduledNode := none) :=
  let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
    (budget_const zeroDig) localScoreSpace init hinit select hselect raw
  let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
  let base := ScoreStack.system (scope := tallyScope) dispatcher row p.walk capacity N classify θ b
    precision replayRow (place ∘ Prod.fst) hcontext placeSpace
  let reader := ScoreStack.isDigitKind (tourScope := tallyScope) dispatcher row p.walk capacity N
    classify θ b precision replayRow (place ∘ Prod.fst) hcontext placeSpace
  ScoreStack.withOptionalUnitScore base reader replayRow hcontext unitScore

/-- The scored terminal frames retained across a tally's score read. The tally
saves its raw state, and the probe saves its incoming request and one phase bit. -/
noncomputable def scoredTerminal_replayedTallyFrames
    (z : raw.Z) (q : ScoreTerminalTour.Request (Node K) (Candidate K))
    (unitScore : Option e.ScheduledNode := none) :
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
    let contextSpace := scoredRowRoot_space (encTallyParams :=
      ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
      (K := K) replayRow hcontext
    let terminal := withScoredTerminalEvaluator ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    terminal.Frame × (Bool → terminal.Frame) :=
  let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
      (budget_const zeroDig) localScoreSpace init hinit select hselect raw
  let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
  let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
    classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
  let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
  let contextSpace := scoredRowRoot_space (encTallyParams :=
    ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
    (K := K) replayRow hcontext
  let lift := scoredTerminalBaseFrame ec e F scoping readContext contextSpace forwardProc
    p rounds capacity N depth hN hdepth classify θ b precision
  let embed := ScoreStack.embedTourFrame (tourScope := tallyScope) dispatcher row p.walk capacity N
    classify θ b precision
    replayRow (place ∘ Prod.fst) hcontext placeSpace
  let tallyFrame := ScoreTerminalTour.RoutedTally.tallyFrameWithReplay
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
      (budget_const zeroDig) localScoreSpace init hinit select hselect raw
  let probeFrame := ScoreTerminalTour.RoutedTally.probeFrameWithReplay
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
      (budget_const zeroDig) localScoreSpace init hinit select hselect raw
  (lift (embed (tallyFrame z)), fun b => lift (embed (probeFrame q b)))

/-- The two actual terminal frames of a guarded read use relative-place credit.
The digit callback receives the full absolute-place allowance and its additional workspace. -/
theorem scoredTerminal_replayedProbe_charge
    (z : raw.Z) (q : ScoreTerminalTour.Request (Node K) (Candidate K))
    (unitScore : Option e.ScheduledNode := none) :
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
    let contextSpace := scoredRowRoot_space (encTallyParams :=
      ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
      (K := K) replayRow hcontext
    let terminal := withScoredTerminalEvaluator ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let frames := scoredTerminal_replayedTallyFrames ec e F row replayRow hcontext
      place hplace forwardProc p rounds capacity N depth hN hdepth classify θ b precision
      raw init hinit select hselect hplaceBound rowScope z q unitScore
    let suspend := frames.1
    let phase := frames.2
    let probeCredit := max ((terminal.encFrame (phase false)).length + 1)
      ((terminal.encFrame (phase true)).length + 1)
    let localCharge := (terminal.encFrame suspend).length + 1 + probeCredit
    let baseCharge := 2 * ((raw.enc z).length + (encScoredQuery K q).length + 1) +
      4 * Nat.card terminal.κ + 25
    localCharge ≤ baseCharge ∧
    ∀ (t offset D B extra : ℕ), offset ≤ t + 4 → 660 ≤ D →
      (raw.enc z).length + (encScoredQuery K q).length + 1 ≤ 330 * (offset + 1) + B →
      baseCharge + (D * (t + 4 - offset) + extra) ≤
        D * (t + 4) + 2 * B + 4 * Nat.card terminal.κ + 685 + extra := by
  intro scoping readContext contextSpace terminal frames suspend phase probeCredit localCharge
    baseCharge
  let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
      (budget_const zeroDig) localScoreSpace init hinit select hselect raw
  let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
  let tallyKind : dispatcher.κ := false
  let probeKind : dispatcher.κ := true
  have ht := scoredTerminal_tour_saved_length_le (tourScope := tallyScope) ec e F dispatcher row
    replayRow
    (place ∘ Prod.fst) hcontext placeSpace forwardProc p rounds capacity N depth hN hdepth
    classify θ b precision (.inl none) tallyKind z
  change (terminal.encFrame suspend).length + 1 ≤
    2 + (raw.enc z).length + 2 * Nat.card terminal.κ + 10 at ht
  have hp (phaseBit : Bool) := scoredTerminal_tour_saved_length_le (tourScope := tallyScope) ec e
    F dispatcher row replayRow
    (place ∘ Prod.fst) hcontext placeSpace forwardProc p rounds capacity N depth hN hdepth
    classify θ b precision (.inr (.inl q)) probeKind phaseBit
  have hphase (b : Bool) : (terminal.encFrame (phase b)).length + 1 ≤
      2 * (encScoredQuery K q).length + 2 * Nat.card terminal.κ + 15 := by
    have charge := hp b
    change (terminal.encFrame (phase b)).length + 1 ≤
      2 * ((encScoredQuery K q).length + 2) + (encBool b).length +
        2 * Nat.card terminal.κ + 10 at charge
    have bit : (encBool b).length = 1 := by cases b <;> rfl
    omega
  constructor
  · have credit := max_le (hphase false) (hphase true)
    dsimp only [localCharge, baseCharge, probeCredit]
    omega
  · intro t offset D B extra hoffset hD hraw
    have spent := Nat.mul_le_mul_right offset hD
    have split : D * (t + 4) = D * (t + 4 - offset) + D * offset := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hoffset]
    dsimp only [baseCharge]
    rw [split]
    omega

-- Recover both the raw tally arguments and the fixed request tag consumed
-- by the controller. The argument calculation is shared by the generic
-- bucket evaluator and callers that already have a run at the physical input.
private theorem scoredTallyRowSystem_tally_params
    (unitScore : Option e.ScheduledNode := none) :
    let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    ∀ (waiting : List scoping.Frame) (a : α),
      let tourHistory := ScoreStack.tourWaiting (tourScope := tallyScope)
        dispatcher row p.walk capacity N classify θ b precision
        replayRow (place ∘ Prod.fst) hcontext placeSpace waiting
      let args := scoping.par ((.inl (.inl none), waiting), a)
      args.1 = (rowScope.update (select (init a,
        ScoreTerminalTour.RoutedTally.replayPrecision tourHistory), replayRow args.2.1), .nop) := by
  intro dispatcher placeSpace scoping waiting a tourHistory args
  have replay := ScoreStack.system_tour_parameters (tourScope := tallyScope)
    dispatcher row p.walk capacity N classify θ b precision replayRow (place ∘ Prod.fst) hcontext
    placeSpace (.inl none) waiting a
  change _ = (tallyScope).update (dispatcher.par ((.inl none, tourHistory), a),
    replayRow args.2.1) at replay
  erw [replay, ScoreTerminalTour.RoutedTally.systemWithReplay_parameters,
    ScoreStack.TourScope.withRequest_apply]
  rfl

-- The score query uses the selected place, without a digit callback or a
-- motion subcall. This is the leaf shared by the generic and retained tallies.
include scopePlace in
private theorem scoredTerminal_replayedTally_local_body
    (unitScore : Option e.ScheduledNode := none) :
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
    let contextSpace := scoredRowRoot_space (encTallyParams :=
      ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
      (K := K) replayRow hcontext
    let terminal := withScoredTerminalEvaluator ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let historyOf := scoredTerminalRowWaiting ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    ∀ (waiting : List terminal.Frame) (z : raw.Z) (a : α)
      (q : ScoreTerminalTour.Request (Node K) (Candidate K)) (live : ℕ × ℕ × C),
      let suspend := (scoredTerminal_replayedTallyFrames ec e F row replayRow hcontext
        place hplace forwardProc p rounds capacity N depth hN hdepth classify θ b precision
        raw init hinit select hselect hplaceBound rowScope z q unitScore).1
      let params := (fun (tallyArgs, _, _) => tallyArgs.1)
        (scoping.par ((.inl (.inl none), historyOf waiting), a))
      let reply := localScoreReply params q live
      ScoreTerminalTour.usesProbe q = false → scoredMotionQuery q = none →
      terminal.withRequestTrace.body
        (((((.inl (.inl (.inl (.inr (.inl q)))), none), none), suspend :: waiting), live), a) =
        (.inr (.inl (.inl (.inl (.inl reply.1)))), reply.2) := by
  intro scoping readContext contextSpace terminal historyOf
    waiting z a q live suspend params reply noProbe noMotion
  let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
      (budget_const zeroDig) localScoreSpace init hinit select hselect raw
  let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
  let embed := ScoreStack.embedTourFrame (tourScope := tallyScope) dispatcher row p.walk capacity N
    classify θ b precision replayRow (place ∘ Prod.fst) hcontext placeSpace
  let frame := ScoreTerminalTour.RoutedTally.tallyFrameWithReplay
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace (budget_const zeroDig)
    localScoreSpace init hinit select hselect raw z
  have projected : historyOf (suspend :: waiting) =
      (.inl (.inl none), none) :: historyOf waiting :=
    scoredTerminalRowWaiting_cons ec e F scoping readContext contextSpace forwardProc
      p rounds capacity N depth hN hdepth classify θ b precision (embed frame) waiting
  let projectTour := ScoreStack.tourWaiting
      (tourScope := tallyScope) dispatcher row p.walk capacity N
    classify θ b precision replayRow (place ∘ Prod.fst) hcontext placeSpace
  let tourHistory := projectTour (historyOf waiting)
  have childTrace : projectTour (historyOf (suspend :: waiting)) =
      (.inl none, none) :: tourHistory :=
    (congrArg projectTour projected).trans (ScoreStack.tourWaiting_cons (tourScope := tallyScope)
      dispatcher row p.walk capacity N classify θ b precision replayRow (place ∘ Prod.fst)
      hcontext placeSpace (.inl none) none (historyOf waiting))
  have scope : ScoreTerminalTour.RoutedTally.replayPrecision
      (projectTour (historyOf (suspend :: waiting))) =
      ScoreTerminalTour.RoutedTally.replayPrecision tourHistory := by
    rw [childTrace, ScoreTerminalTour.RoutedTally.replayPrecision_cons_tally]
  have replay := scoredTallyRowSystem_tally_params ec e row replayRow hcontext place hplace
    p capacity N classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    (historyOf waiting) a
  let selected := select (init a, ScoreTerminalTour.RoutedTally.replayPrecision tourHistory)
  have precisionEq : place params = place selected := by
    have eq := congrArg (place ∘ Prod.fst) replay
    exact eq.trans (scopePlace _ _)
  let query : ScoreStack.TourCall K := .inr (.inl q)
  have direct : query ≠ ScoreStack.digitCall := by
    intro impossible
    change (.inr (.inl q) : ScoreStack.TourCall K) = .inr (.inr .digit) at impossible
    cases impossible
  have leaf : dispatcher.kind query = none := by
    change (if ScoreTerminalTour.usesProbe q then some true else none) = _
    rw [ite_eq_right (Bool.eq_false_iff.mp noProbe)]
    rfl
  have native := scoredTerminal_tour_leaf_body (tourScope := tallyScope) ec e F dispatcher
    row replayRow
        (place ∘ Prod.fst) hcontext placeSpace forwardProc p rounds capacity N depth hN hdepth
    classify θ b precision query direct noMotion leaf unitScore (suspend :: waiting) a live
  change terminal.withRequestTrace.body
      (((((.inl (.inl (.inl query)), none), none), suspend :: waiting), live), a) =
      (dispatcher.leaf (((query, projectTour (historyOf (suspend :: waiting))), live), a)).map
        (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) id at native
  have localReply : dispatcher.leaf
      (((query, projectTour (historyOf (suspend :: waiting))), live), a) =
        (localScoreReply selected q live).map Sum.inl id :=
    congrArg (fun t => (localScoreReply (select (init a, t)) q live).map Sum.inl id) scope
  rw [localReply] at native
  have eq : localScoreReply selected q live = reply := by
    change scoredLocalReply (place selected) zeroDig q live =
      scoredLocalReply (place params) zeroDig q live
    rw [precisionEq]
  rw [eq] at native
  simpa only [Prod.map, Function.comp_apply, id_eq, Prod.eta] using native

/-- At the precision selected by the marker, the raw tally issues its score
queries to the native terminal stack. Each child certificate runs above the
actual saved tally frame and pays for its own nested calls. -/
theorem scoredTerminal_replayedTally_calls (unitScore : Option e.ScheduledNode := none) :
    let scoreQuery := ScoreTerminalTour.Request (Node K) (Candidate K)
    let scoreAnswer := ScoreTerminalTour.Answer (Node K)
    let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
    let contextSpace := scoredRowRoot_space (encTallyParams :=
      ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
      (K := K) replayRow hcontext
    let terminal := withScoredTerminalEvaluator ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let historyOf := scoredTerminalRowWaiting ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let savedFrame := ScoreTerminalTour.RoutedTally.tallyFrameWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let embed := ScoreStack.embedTourFrame
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace
    ∀ (waiting : List terminal.Frame) (a : α)
      (s : ℕ × ℕ × C) (out : scoreAnswer × ℕ × ℕ × C)
      (W fuel : ℕ) (Inv : (ℕ × ℕ × C) → Prop)
      (AnswerOk : ScoredTerminalReply K → Prop)
      (model : scoreQuery → (ℕ × ℕ × C) → scoreAnswer × ℕ × ℕ × C),
    let sysHere := terminal.withRequestTrace
    let entry : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inl (.inl none)))
    let params := (fun (tallyArgs, _, _) => tallyArgs.1)
      (scoping.par ((.inl (.inl none), historyOf waiting), a))
    let suspend (z : raw.Z) : terminal.Frame :=
      scoredTerminalBaseFrame ec e F scoping readContext contextSpace forwardProc
        p rounds capacity N depth hN hdepth classify θ b precision
        (embed (savedFrame z))
    raw.RunsTo params model (raw.start params, none) s out →
    (sysHere.encFrame (entry, none)).length ≤ W →
    (∀ live, Inv live → (encMotionState ec live).length ≤ W) →
    (∀ z q live, raw.Saves params z q → Inv live →
      (sysHere.encFrame (suspend z)).length ≤ W ∧ Inv (model q live).2 ∧
        ∃ cost, (sysHere.encFrame (suspend z)).length + 1 + cost ≤ fuel ∧
          Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
            (suspend z :: waiting) ((((.inl (.inl (.inl (.inr (.inl q))))), none), none), live) cost
            ((model q live).map (fun r => .inl (.inl (.inl (.inl r)))) id) AnswerOk) →
    Inv s → AnswerOk (.inl (.inl (.inl (.inl out.1)))) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), s) fuel
      (out.map (fun r => .inl (.inl (.inl (.inl r)))) id) AnswerOk := by
  intro scoreQuery scoreAnswer dispatcher placeSpace scoping readContext contextSpace
    terminal historyOf savedFrame embed waiting a s out W fuel Inv AnswerOk model
    sysHere entry params suspend run hentry hstate children hs
      admitted
  let model' (q : ScoreStack.TourCall K) (live : ℕ × ℕ × C) :
      (ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) × ℕ × ℕ × C :=
    (model (ScoreTerminalTour.RoutedTally.scoreRequest q) live).map Sum.inl id
  have replay := scoredTallyRowSystem_tally_params ec e row replayRow hcontext place hplace
    p capacity N classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    (historyOf waiting) a
  have he : (scoping.par ((.inl (.inl none), historyOf waiting), a)).1 = (params, .nop) := by
    exact Prod.ext rfl (congrArg Prod.snd replay)
  have rawRun := ScoreTerminalTour.RoutedTally.system_tally_runsTo
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
    (budget_const zeroDig) localScoreSpace
    hinit raw params s out model model' (fun _ _ => rfl) run
  let kind : dispatcher.κ := false
  have native : dispatcher.kind (.inl none) = some kind := rfl
  refine scoredTerminal_tour_calls (tourScope := tallyScope) ec e F dispatcher row replayRow
    (place ∘ Prod.fst)
    hcontext placeSpace forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    (.inl none) kind native (by intro impossible; cases impossible)
    (scoredMotionQuery_nop K) unitScore waiting a s
    (out.map Sum.inl id) W fuel Inv AnswerOk model' (by erw [he]; exact rawRun)
    hentry hstate ?_ hs admitted
  intro z r live hsave hlive
  change (dispatcher.proc kind).Saves
    (scoping.par ((.inl (.inl none), historyOf waiting), a)).1 z r at hsave
  erw [he] at hsave
  obtain ⟨q, original, rfl, nativeSave, frameEq⟩ :=
    ScoreTerminalTour.RoutedTally.system_tally_saves (readAt := unusedDigitLeaf)
      (other := localScoreReply) hplace (budget_const zeroDig) localScoreSpace
      hinit raw params hsave
  let liftedFrame := scoredTerminalBaseFrame ec e F scoping readContext contextSpace forwardProc
    p rounds capacity N depth hN hdepth classify θ b precision
  let frame' := liftedFrame (embed (.inl none, some ⟨kind, z⟩))
  have same : frame' = suspend original := congrArg (liftedFrame ∘ embed) frameEq
  change (sysHere.encFrame frame').length ≤ W ∧ Inv (model q live).2 ∧
    ∃ cost, (sysHere.encFrame frame').length + 1 + cost ≤ fuel ∧
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (frame' :: waiting) ((((.inl (.inl (.inl (.inr (.inl q))))), none), none), live) cost
        ((model q live).map (fun r => .inl (.inl (.inl (.inl r)))) id) AnswerOk
  rw [same]
  exact children original q live nativeSave hlive

include scopePlace in
/-- Execute either score probe at the precision selected by terminal replay.
An accepted read uses the restoring digit controller in the replayed row scope.
A forward step with no read returns its local result, including the clipped word. -/
theorem scoredTerminal_replayedProbe_calls {φ β : Type}
    (motion : Tour (ℕ × C) (Node K) (Candidate K) φ β)
    (motionReply : φ → (ℕ × C) → β × (ℕ × C))
    (hmark : motion.mark = SourceTour.mark)
    (q : ScoreTerminalTour.Request (Node K) (Candidate K))
    (hprobe : ScoreTerminalTour.usesProbe q) (unitScore : Option e.ScheduledNode := none) :
    let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
    let contextSpace := scoredRowRoot_space (encTallyParams :=
      ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
      (K := K) replayRow hcontext
    let terminal := withScoredTerminalEvaluator ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let historyOf := scoredTerminalRowWaiting ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let lift := scoredTerminalBaseFrame ec e F scoping readContext contextSpace forwardProc
      p rounds capacity N depth hN hdepth classify θ b precision
    let rawPhase := ScoreTerminalTour.RoutedTally.probeFrameWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let query : ScoreStack.TourCall K := .inr (.inl q)
    let embed := ScoreStack.embedTourFrame
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace
    let phase (b : Bool) := lift (embed (rawPhase q b))
    ∀ (waiting : List terminal.Frame) (a : α) (s : ℕ × ℕ × C) (W digitFuel : ℕ)
      (AnswerOk : ScoredTerminalReply K → Prop),
    let sysHere := terminal.withRequestTrace
    let tourWaiting := ScoreStack.tourWaiting
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace (historyOf waiting)
    let params := select (init a, ScoreTerminalTour.RoutedTally.replayPrecision tourWaiting)
    let t := place params
    let digitRequest : ScoreStack.StackRequest e K := .inl ScoreStack.digitCall
    let rowParams := (fun (_, root, _) => root)
      (scoping.par ((digitRequest, historyOf waiting), a))
    let read := readAt (rowScope.update (params, replayRow rowParams))
    let digitInput := (fun (_, _, input) => input)
      (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a))
    let enabled := (ScoreTerminalTour.digitOffset t q s.1).isSome
    let route (r : ScoreStack.TourCall K) : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inl r))
    let guard : ScoreStack.TourCall K := .inr (.inr .guard)
    let result := ScoreTerminalTour.reply motion t read motionReply q s
    let credit := max ((sysHere.encFrame (phase false)).length + 1)
      ((sysHere.encFrame (phase true)).length + 1)
    let fuel := credit + if enabled then digitFuel else 0
    (sysHere.encFrame (route query, none)).length ≤ W →
    (sysHere.encFrame (route guard, none)).length ≤ W →
    (encMotionState ec s).length ≤ W →
    (encMotionState ec result.2).length ≤ W →
    fuel ≤ W →
    (∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits))))) →
    AnswerOk (.inl (.inl (.inl (.inl result.1)))) →
    (∀ node j, ScoreTerminalTour.digitOffset t q s.1 = some (node, j) →
      digitInput = RowOutputStack.replayedScoreInput (replayRow rowParams) t q →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
      (phase true :: waiting) ((((route ScoreStack.digitCall), none), none), s)
      digitFuel (.inl (.inl (.inl (.inr (.inr (read node s.2 (t + 4 - j)))))), s)
      AnswerOk) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((route query, none), none), s) fuel
      (result.map (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) id) AnswerOk := by
  intro dispatcher placeSpace scoping readContext contextSpace terminal historyOf lift rawPhase
    query embed phase waiting a s W digitFuel AnswerOk sysHere tourWaiting params t
    digitRequest rowParams read digitInput enabled route guard result credit fuel
    hentry hentryGuard hstate hresult hW smallOk admitted hdigit
  let request : ScoreStack.StackRequest e K := .inl query
  let tag := ScoreStack.tourKind
      (tourScope := tallyScope) dispatcher row p.walk capacity N classify θ b
    precision replayRow (place ∘ Prod.fst) hcontext placeSpace (by exact true)
  let bitReply (r : Bool ⊕ Dig) :
      (ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K :=
    .inl (.inr r)
  let replyTag : ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply K) →
      StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K) :=
    Sum.inl ∘ Sum.inl
  let answer (r : ScoreTerminalTour.Answer (Node K)) := replyTag (.inl (.inl r))
  have directQuery : query ≠ ScoreStack.digitCall := by
    intro eq
    change (.inr (.inl q) : ScoreStack.TourCall K) = .inr (.inr .digit) at eq
    cases eq
  have dispatch : dispatcher.kind query = some (show dispatcher.κ from true) := by
    change (if ScoreTerminalTour.usesProbe q then some true else none) = some true
    rw [ite_eq_left hprobe]
  let plain := ScoreStack.system (scope := tallyScope) dispatcher row p.walk capacity N classify θ b
    precision replayRow (place ∘ Prod.fst) hcontext placeSpace
  have kind : plain.kind request = some tag := by
    change (ScoreStack.system (scope := tallyScope) dispatcher row p.walk capacity N classify θ b
      precision replayRow (place ∘ Prod.fst) hcontext placeSpace).kind (.inl query) = some tag
    rw [ScoreStack.system_tour_kind (tourScope := tallyScope) _ _ _ _ _ _ _ _ _ _ _ _ _ _
      directQuery, dispatch]
    rfl
  have storedPhase (phaseBit : Bool) : (embed (rawPhase q phaseBit)).2 =
      some ⟨tag, (show (scoping.proc tag).Z from phaseBit)⟩ := rfl
  have decodePhase (phaseBit : Bool) : (embed (rawPhase q phaseBit)).2.bind (untag tag) =
      some (show (scoping.proc tag).Z from phaseBit) := by
    rw [storedPhase, Option.bind_some]
    exact untag_mk _ _
  have safe : scoreBaseQuery request = none := scoredMotionQuery_of_probe hprobe
  have step (z : Option (Σ k, (scoping.proc k).Z)) (r : Option _) (live : ℕ × ℕ × C) :=
    (scoredTerminal_base_body ec e F scoping readContext contextSpace forwardProc
      p rounds capacity N depth hN hdepth classify θ b precision a request safe waiting z r
          live).trans
      (congrArg (fun result => result.map (Sum.map (Prod.map lift lift) replyTag) id)
        (ScoreStack.optionalUnitScore_tourBody (tourScope := tallyScope) dispatcher row
          p.walk capacity N classify θ b precision replayRow (place ∘ Prod.fst) hcontext placeSpace
          unitScore a query directQuery z r (historyOf waiting) live))
  have start : sysHere.body (((((route query, none), none), waiting), s), a) =
      (.inl (phase false, (route guard, none)), s) := by
    refine (step none none s).trans ?_
    erw [plain.body_proc_of_kind kind]
    rfl
  have proceed (b : Bool) :
      sysHere.body ((((phase false, some (replyTag (bitReply (.inl b)))), waiting), s), a) =
        if b then (.inl (phase true, (route ScoreStack.digitCall, none)), s)
        else (.inr (answer none), s) := by
    refine (step (embed (rawPhase q false)).2 (some (bitReply (.inl b))) s).trans ?_
    erw [plain.body_proc_of_kind kind, decodePhase]
    cases b <;> rfl
  have resume (d : Dig) :
      sysHere.body ((((phase true, some (replyTag (bitReply (.inr d)))), waiting), s), a) =
        (.inr (answer (ScoreTerminalTour.probeAnswer q d)), s) := by
    refine (step (embed (rawPhase q true)).2 (some (bitReply (.inr d))) s).trans ?_
    erw [plain.body_proc_of_kind kind, decodePhase]
    rfl
  have finishLocal : sysHere.body
      ((((phase false, some (answer result.1)), waiting), result.2), a) =
        (.inr (answer result.1), result.2) := by
    refine (step (embed (rawPhase q false)).2 (some (.inl (.inl result.1))) result.2).trans ?_
    erw [plain.body_proc_of_kind kind, decodePhase]
    rfl
  have parent (phaseBit : Bool) :
      historyOf (phase phaseBit :: waiting) = (request, none) :: historyOf waiting :=
    scoredTerminalRowWaiting_cons ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
      (embed (rawPhase q phaseBit)) waiting
  have direct : guard ≠ ScoreStack.digitCall := by
    intro impossible
    change (.inr (.inr .guard) : ScoreStack.TourCall K) = .inr (.inr .digit) at impossible
    cases impossible
  have guardNative := scoredTerminal_tour_leaf_body (tourScope := tallyScope) ec e F dispatcher
    row replayRow
    (place ∘ Prod.fst) hcontext placeSpace forwardProc p rounds capacity N depth hN hdepth classify
        θ b
    precision guard direct (scoredMotionQuery_nop K) rfl
    unitScore (phase false :: waiting) a s
  let projectTour := ScoreStack.tourWaiting
      (tourScope := tallyScope) dispatcher row p.walk capacity N
    classify θ b precision
    replayRow (place ∘ Prod.fst) hcontext placeSpace
  change sysHere.body (((((route guard, none), none), phase false :: waiting), s), a) =
    (dispatcher.leaf (((guard, projectTour (historyOf (phase false :: waiting))), s), a)).map
      (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) id at guardNative
  have projected (phaseBit : Bool) : projectTour (historyOf (phase phaseBit :: waiting)) =
      (query, none) :: tourWaiting :=
    (congrArg projectTour (parent phaseBit)).trans
      (ScoreStack.tourWaiting_cons
          (tourScope := tallyScope) dispatcher row p.walk capacity N classify θ b
        precision replayRow (place ∘ Prod.fst) hcontext placeSpace query none (historyOf waiting))
  erw [projected false] at guardNative
  have guardReply := ScoreTerminalTour.RoutedTally.systemWithReplay_score_probe_leaf
    (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    .guard q a s tourWaiting none
  erw [guardReply] at guardNative
  let guardValue :=
    ScoreTerminalTour.RoutedTally.scoreProbeCallback place unusedDigitLeaf localScoreReply
      params q .guard s
  change sysHere.body (((((route guard, none), none), phase false :: waiting), s), a) =
    (guardValue).map
      (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) id at guardNative
  have selection := ScoreTerminalTour.RoutedTally.probeOffset_eq_digitOffset place params q s.1
    hprobe
  have guardBit (v : Bool)
      (eq : guardValue =
        (.inr (.inl v), s)) :
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
        (phase false :: waiting) (((route guard, none), none), s) 0
        (replyTag (bitReply (.inl v)), s) AnswerOk := by
    rw [eq] at guardNative
    exact .ret guardNative hentryGuard hstate (smallOk (.inl v))
  have payGuard : (sysHere.encFrame (phase false)).length + 1 ≤ fuel :=
    (Nat.le_max_left _ _).trans (Nat.le_add_right _ _)
  have payDigit : (sysHere.encFrame (phase true)).length + 1 ≤ credit := Nat.le_max_right _ _
  have fitGuard : (sysHere.encFrame (phase false)).length ≤ W := by omega
  have fitDigit : (sysHere.encFrame (phase true)).length ≤ W := by
    have hc : credit ≤ fuel := Nat.le_add_right _ _
    omega
  by_cases accept : enabled
  · have edge : (sysHere.encFrame (phase true)).length + 1 + digitFuel ≤ fuel := by
      change _ ≤ credit + if enabled then digitFuel else 0
      rw [ite_eq_left accept]
      exact Nat.add_le_add_right payDigit _
    obtain ⟨⟨node, j⟩, found⟩ := Option.isSome_iff_exists.mp accept
    have guardEq : guardValue = (.inr (.inl true), s) := by
      change ScoreTerminalTour.digitOffset (place params) q s.1 = some (node, j) at found
      simp [guardValue, ScoreTerminalTour.RoutedTally.scoreProbeCallback,
        ScoreTerminalTour.RoutedTally.callback, selection, found]
    have checkedGuard := guardBit true guardEq
    have rowSame := ScoreStack.system_digit_row_parameters (tourScope := tallyScope) dispatcher
      row p.walk capacity N classify θ b
      precision replayRow (place ∘ Prod.fst) hcontext placeSpace (historyOf waiting) a query none
    have tourSame := ScoreStack.system_tour_parameters (tourScope := tallyScope)
      dispatcher row p.walk capacity N classify θ b precision replayRow (place ∘ Prod.fst) hcontext
      placeSpace ScoreStack.digitCall (historyOf (phase true :: waiting)) a
    change (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)).1 =
      (tallyScope).update
        (dispatcher.par ((ScoreStack.digitCall, projectTour (historyOf (phase true :: waiting))),
          a), replayRow ((scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)).2.1))
      at tourSame
    erw [projected true, ScoreTerminalTour.RoutedTally.systemWithReplay_parameters,
      ScoreTerminalTour.RoutedTally.replayPrecision_cons_query,
      ScoreStack.TourScope.withRequest_apply] at tourSame
    have same : place (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)).1.1 =
        t := (congrArg (place ∘ Prod.fst) tourSame).trans (scopePlace _ _)
    have input := scoredTerminal_digit_input (tourScope := tallyScope) ec e F dispatcher row
      replayRow (place ∘ Prod.fst)
      hcontext placeSpace forwardProc p rounds capacity N depth hN hdepth classify θ b precision
      unitScore waiting a q (embed (rawPhase q true)).2
    change digitInput = RowOutputStack.replayedScoreInput
      (replayRow (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)).2.1)
      (place (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)).1.1) q at input
    rw [same] at input
    have rowEq : (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)).2.1 =
        rowParams := by
      rw [parent true]
      exact rowSame
    rw [rowEq] at input
    have digit := hdigit node j found input
    let d := read node s.2 (t + 4 - j)
    have resultEq : result = (ScoreTerminalTour.probeAnswer q d, s) :=
      ScoreTerminalTour.reply_probeAnswer_of_offset (encK := encNode K) (encI := encCandidate K)
        motion t read motionReply q s hprobe found
    rw [resultEq] at admitted ⊢
    refine .call start hentry hstate checkedGuard
      (.call (proceed true) fitGuard hstate digit ?_ edge (Nat.zero_le _)) payGuard le_rfl
    exact .ret (resume d) fitDigit hstate admitted
  · have missing : ScoreTerminalTour.digitOffset (place params) q s.1 = none :=
      Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr accept))
    by_cases hf : ScoreTerminalTour.isForwardRead q
    · have localEq : localScoreReply params q s = result := by
        refine scoredLocalReply_eq motion hmark t read motionReply zeroDig q s
          (scoredMotionQuery_of_probe hprobe) ?_
        intro node j found
        rw [missing] at found
        cases found
      have guardEq : guardValue = result.map Sum.inl id := by
        simp [guardValue, ScoreTerminalTour.RoutedTally.scoreProbeCallback, selection, missing, hf,
          localEq]
      rw [guardEq] at guardNative
      have checked : Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          (phase false :: waiting) (((route guard, none), none), s) 0
          (answer result.1, result.2) AnswerOk :=
        .ret guardNative hentryGuard hstate admitted
      refine .call start hentry hstate checked ?_ payGuard (Nat.zero_le _)
      exact .ret finishLocal fitGuard hresult admitted
    · have hi : ScoreTerminalTour.isInverseRead q := by
        simpa [ScoreTerminalTour.usesProbe, Bool.eq_false_iff.mpr hf] using hprobe
      have resultEq : result = (none, s) := by
        obtain ⟨a, i, w, d, rfl⟩ := ScoreTerminalTour.isInverseRead_iff.mp hi
        change ScoreTerminalTour.reply motion t read motionReply
          (.pre (.score a (.pending i w d)) (.score .read)) s = _
        rw [ScoreTerminalTour.reply_inverseProbe_eq (encK := encNode K) (encI := encCandidate K),
          (show ScoreTerminalTour.digitOffset t _ s.1 = none from missing)]
        rfl
      have guardEq : guardValue = (.inr (.inl false), s) := by
        simp [guardValue, ScoreTerminalTour.RoutedTally.scoreProbeCallback,
          ScoreTerminalTour.RoutedTally.callback, selection, missing, Bool.eq_false_iff.mpr hf]
      rw [resultEq] at admitted ⊢
      refine .call start hentry hstate (guardBit false guardEq) ?_ payGuard (Nat.zero_le _)
      exact .ret (proceed false) fitGuard hstate admitted


include scopePlace in
/-- Execute a replayed probe using the certified score reader and its row calls.
The row calls use the retained reader's canonical replies on the projected
waiting stack. A probe that selects no digit returns directly from the guard. -/
theorem scoredTerminal_replayedProbe_calls_of_rows {φ β ι : Type} (hθ : 0 ≤ θ)
    (unitScore : Option e.ScheduledNode := none) :
    let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
    let contextSpace := scoredRowRoot_space (encTallyParams :=
      ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
      (K := K) replayRow hcontext
    let terminal := withScoredTerminalEvaluator ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let historyOf := scoredTerminalRowWaiting ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let lift := scoredTerminalBaseFrame ec e F scoping readContext contextSpace forwardProc
      p rounds capacity N depth hN hdepth classify θ b precision
    let rawPhase := ScoreTerminalTour.RoutedTally.probeFrameWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let embed := ScoreStack.embedTourFrame
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace
    ∃ rowFactor frameFactor digitCredit : ℕ, 0 < rowFactor ∧ 0 < frameFactor ∧
    ∀ (readAt : TPar → Node K → (ℕ × C) → ℕ → Dig)
      (motion : Tour (ℕ × C) (Node K) (Candidate K) φ β)
      (motionReply : φ → (ℕ × C) → β × (ℕ × C))
      (_ : motion.mark = SourceTour.mark)
      (q : ScoreTerminalTour.Request (Node K) (Candidate K))
      (_ : ScoreTerminalTour.usesProbe q),
    let queryCall : ScoreStack.TourCall K := .inr (.inl q)
    let phase (b : Bool) := lift (embed (rawPhase q b))
    ∀ (waiting : List terminal.Frame) (a : α) (s : ℕ × ℕ × C)
      (W rowBound localFuel : ℕ) (need : RowOutputStack.Request e K → ℕ)
      (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
      (AnswerOk : ScoredTerminalReply K → Prop),
    let sysHere := terminal.withRequestTrace
    let tourWaiting := ScoreStack.tourWaiting
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace (historyOf waiting)
    let params := select (init a, ScoreTerminalTour.RoutedTally.replayPrecision tourWaiting)
    let t := place params
    let digitRequest : ScoreStack.StackRequest e K := .inl ScoreStack.digitCall
    let rowParams := (fun (_, root, _) => root)
      (scoping.par ((digitRequest, historyOf waiting), a))
    let read := readAt (rowScope.update (params, replayRow rowParams))
    let rowStack := ScoreStack.rowWaiting (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace (historyOf waiting)
    let enabled := (ScoreTerminalTour.digitOffset t q s.1).isSome
    let route (r : ScoreStack.TourCall K) : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inl r))
    let guard : ScoreStack.TourCall K := .inr (.inr .guard)
    let result := ScoreTerminalTour.reply motion t read motionReply q s
    let credit := max ((sysHere.encFrame (phase false)).length + 1)
      ((sysHere.encFrame (phase true)).length + 1)
    let digitFuel := digitCredit + localFuel
    let fuel := credit + if enabled then digitFuel else 0
    (sysHere.encFrame (route queryCall, none)).length ≤ W →
    (sysHere.encFrame (route guard, none)).length ≤ W →
    (encMotionState ec s).length ≤ W →
    (encMotionState ec result.2).length ≤ W →
    fuel ≤ W →
    (∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits))))) →
    AnswerOk (.inl (.inl (.inl (.inl result.1)))) →
    (∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a)) →
    (∀ r l live, row.leaf (((r, l.map fun f => (f.1, none)), live), a) =
      row.leaf (((r, l), live), a)) →
    (∀ selected, unitScore = some selected → ∃ r i,
      (replayRow rowParams).row = some r ∧ r.task.kind = .score i) →
    (∀ node offset, ScoreTerminalTour.digitOffset t q s.1 = some (node, offset) →
      ∃ rowQuery, (replayRow rowParams).query = some rowQuery ∧
        let j := t + 4 - offset
        let scoreInput := ((rowQuery, node), j)
        let score := RowOutputStack.scoreProc e m p.walk capacity N K classify θ b precision
          unitScore
        let reply := RowOutputStack.scoreRowReply (S := ℕ × C)
            (K := K) e m p.walk capacity N rowQuery
          keep x pos
        let native (r : RowOutputStack.Request e K) :=
          Calls row.body row.encFrame (encPair encNat ec) a rowBound rowStack
            (((r, none), none), s.2) (need r) (reply r s.2)
            (fun v => AnswerOk (.inl (.inl (.inr v))))
        (sysHere.encFrame (route ScoreStack.digitCall, none)).length ≤ W ∧
        (sysHere.encFrame (.inl (.inl (.inr (.inl ()))), none)).length ≤ W ∧
        rowFactor * (rowBound + 1) + 2 * (encNat 0).length + 1 ≤ W ∧
        read node s.2 j = RowOutputStack.scoreRowDigit e m p.walk capacity N K classify θ b
          precision rowQuery node j keep x pos unitScore ∧
        (∀ z r, score.Saves scoreInput z r →
          frameFactor * ((score.enc z).length + 1) + rowFactor * need r ≤ localFuel) ∧
        RowOutputStack.ScoreRowCalls m p.walk capacity N rowQuery j precision native
          unitScore) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((route queryCall, none), none), s) fuel
      (result.map (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) id) AnswerOk := by
  intro dispatcher placeSpace scoping readContext contextSpace terminal historyOf lift
    rawPhase embed
  obtain ⟨D, E, digitCredit, D_pos, E_pos, selected⟩ :=
    scoredTerminal_canonical_digit_calls (tourScope := tallyScope) (ι := ι) ec e F dispatcher
      row replayRow
          (place ∘ Prod.fst) hcontext placeSpace forwardProc p rounds capacity N depth hN hdepth
      classify θ b precision hθ unitScore
  refine ⟨D, E, digitCredit, D_pos, E_pos, ?_⟩
  intro readAt motion motionReply hmark q hprobe queryCall phase
    waiting a s W rowBound localFuel need keep x pos AnswerOk sysHere tourWaiting params t
    digitRequest rowParams read rowStack enabled route guard result credit digitFuel fuel
    hentry hentryGuard hstate hresult hW smallOk admitted hpar hleaf owner rows
  refine scoredTerminal_replayedProbe_calls ec e F row replayRow hcontext place hplace
    forwardProc p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
        hselect
    readAt hplaceBound rowScope scopePlace motion motionReply hmark q hprobe unitScore waiting a s W
    digitFuel AnswerOk hentry hentryGuard hstate hresult hW smallOk admitted ?_
  intro node offset pending input
  have hoffset : ScoreTerminalTour.digitOffset t q s.1 = some (node, offset) := pending
  have hw := ScoreTerminalTour.digitOffset_zero hoffset
  obtain ⟨rowQuery, rowQueryEq, hentryDigit, hguardDigit, hrowBound, hread, hcost, calls⟩ :=
    rows node offset hoffset
  let j := t + 4 - offset
  let digitInput := (fun (_, _, input) => input)
    (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a))
  have hinput : digitInput = some ((rowQuery, node), t + 4 - offset) :=
    input.trans (RowOutputStack.replayedScoreInput_of_offset rowQueryEq hoffset)
  have hbudget : digitFuel ≤ W := by
    have active : enabled := by
      change (ScoreTerminalTour.digitOffset t q s.1).isSome
      rw [hoffset]
      rfl
    change credit + (if enabled then digitFuel else 0) ≤ W at hW
    rw [ite_eq_left active] at hW
    exact (Nat.le_add_left digitFuel credit).trans hW
  have projection := scoredTerminalRowWaiting_cons ec e F scoping readContext contextSpace
    forwardProc p rounds capacity N depth hN hdepth classify θ b precision (embed
        (rawPhase q true)) waiting
  change historyOf (phase true :: waiting) = (.inl queryCall, none) :: historyOf waiting
    at projection
  let rowWaiting := ScoreStack.rowWaiting (tourScope := tallyScope) dispatcher row p.walk capacity N
    classify θ b precision
    replayRow (place ∘ Prod.fst) hcontext placeSpace
  have sameRows : rowWaiting (historyOf (phase true :: waiting)) = rowStack := by
    rw [projection]
    rfl
  let d := read node s.2 (t + 4 - offset)
  change Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
    (phase true :: waiting) (((route ScoreStack.digitCall, none), none), s)
    digitFuel (.inl (.inl (.inl (.inr (.inr d)))), s) AnswerOk
  have live : (0, s.2) = s := Prod.ext hw.symm rfl
  rw [← live] at hstate ⊢
  have rowSame : (fun (_, rp, _) => rp)
      (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)) = rowParams := by
    rw [projection]
    exact ScoreStack.system_digit_row_parameters
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision replayRow (place ∘ Prod.fst) hcontext placeSpace
      (historyOf waiting) a queryCall none
  have selectedOwner (value : e.ScheduledNode) (chosen : unitScore = some value) :
      ∃ r i, (replayRow ((fun (_, rp, _) => rp)
        (scoping.par ((digitRequest, historyOf (phase true :: waiting)), a)))).row = some r ∧
        r.task.kind = .score i := by
    rw [rowSame]
    exact owner value chosen
  have calls' : RowOutputStack.ScoreRowCalls m p.walk capacity N rowQuery
      (t + 4 - offset) precision
      (fun r => Calls row.body row.encFrame (encPair encNat ec) a rowBound
        (rowWaiting (historyOf (phase true :: waiting))) (((r, none), none), s.2)
        (need r) (RowOutputStack.scoreRowReply e m p.walk capacity N rowQuery keep x pos r s.2)
        (fun v => AnswerOk (.inl (.inl (.inr v))))) unitScore := by
    rw [sameRows]
    exact calls
  change d = RowOutputStack.scoreRowDigit e m p.walk capacity N K classify θ b precision
    rowQuery node (t + 4 - offset) keep x pos unitScore at hread
  rw [hread]
  exact selected (phase true :: waiting) a s.2 rowQuery node (t + 4 - offset) W
    rowBound localFuel need keep x pos AnswerOk selectedOwner hinput smallOk hpar hleaf hbudget
    hstate hentryDigit hguardDigit hrowBound hcost calls'


include scopePlace in
/-- Realize a bucket tally run on the terminal stack. Either score read
enters the row-backed probe, a motion request enters guarded motion,
and the remaining requests use the tour leaves. All children inherit the
precision selected by the tally. The reply predicate covers the tally's
answers and all replies from its motion and row calls. The workspace factors
are uniform over the motion graph and its oracle. The tally preserves the supplied
word limit whenever that limit covers the selected precision's clip. The guarded
motion child inherits the root beneath the tally and the unit adapter. The
selected digit reader charges its own frame above the certified row-call budget. -/
theorem scoredTerminal_bucketTally_calls {ι : Type} (hθ : 0 ≤ θ)
    (unitScore : Option e.ScheduledNode := none) :
    let scoreQuery := ScoreTerminalTour.Request (Node K) (Candidate K)
    let scoreAnswer := ScoreTerminalTour.Answer (Node K)
    let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let placeSpace := budget_comp_linear (g := place) hplace (fst encTPar (encScoredQuery K))
    let scoping := scoredTallyRowSystem ec e row replayRow hcontext place hplace p capacity N
      classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    let readContext := replayRow ∘ Prod.fst ∘ Prod.snd
    let contextSpace := scoredRowRoot_space (encTallyParams :=
      ScoreTerminalTour.RoutedTally.encParams encTPar (encNode K) (encCandidate K))
      (K := K) replayRow hcontext
    let terminal := withScoredTerminalEvaluator ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let historyOf := scoredTerminalRowWaiting ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
    let lift := scoredTerminalBaseFrame ec e F scoping readContext contextSpace forwardProc
      p rounds capacity N depth hN hdepth classify θ b precision
    let tallyFrame := ScoreTerminalTour.RoutedTally.tallyFrameWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let embed := ScoreStack.embedTourFrame
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace
    ∃ rowFactor frameFactor digitCredit motionCharge scoreCharge : ℕ,
    0 < rowFactor ∧ 0 < frameFactor ∧
    ∀ (motion : Tour (ℕ × C) (Node K) (Candidate K) (Query K) (Answer K))
      (moves : PairedRowMotion m K) (move : Query K → (ℕ × C) → Answer K × (ℕ × C))
      (t : ℕ) (waiting : List terminal.Frame) (a : α) (s : ℕ × ℕ × C)
      (out : scoreAnswer × ℕ × ℕ × C) (W fuel rowBound wordLimit : ℕ)
      (Inv : (ℕ × ℕ × C) → Prop) (AnswerOk : ScoredTerminalReply K → Prop)
      (rowCredit : scoreQuery → (ℕ × ℕ × C) → ℕ)
      (rowWork : scoreQuery → (ℕ × ℕ × C) → RowOutputStack.Request e K → ℕ)
      (keep : (ℕ × C) → ℕ → ℕ → Bool)
      (streams : (ℕ × C) → RetentionInputDigits ι)
      (positions : (ℕ × C) → ℕ → Option ι),
    let sysHere := terminal.withRequestTrace
    let tourWaiting := ScoreStack.tourWaiting
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace (historyOf waiting)
    let route (r : ScoreStack.TourCall K) : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inl r))
    let entry := route (.inl none)
    let queryEntry (q : scoreQuery) := route (.inr (.inl q))
    let guard := route (.inr (.inr .guard))
    let idle : WalkCall (ScoreStack.StackRequest e K) K := .inr (.inl .idle)
    let rootAt (trail : List terminal.Frame) := (terminal.par ((idle, trail), a)).contour.1
    let params := select (init a, some t)
    let suspend (z : raw.Z) := lift (embed (tallyFrame z))
    let Active (live : ℕ × ℕ × C) := Inv live ∧ live.1 ≤ wordLimit
    let digitRequest : ScoreStack.StackRequest e K := .inl ScoreStack.digitCall
    let rowParams := (fun (_, root, _) => root)
      (scoping.par ((digitRequest, historyOf waiting), a))
    let tallyRoot := replayRow rowParams
    let digitWork (q : scoreQuery) (live : ℕ × ℕ × C) :=
      let clock := (tallyRoot.query.map KeptVisitInput.budget).getD 0
      let offset := (ScoreTerminalTour.digitOffset (place params) q live.1).map Prod.snd
      let j := place params + 4 - offset.getD 0
      frameFactor * (scoreCharge * (clock + 1) + 2 * (encNat j).length) +
        rowFactor * rowCredit q live
    let digitFuel (q : scoreQuery) (live : ℕ × ℕ × C) :=
      if (ScoreTerminalTour.digitOffset (place params) q live.1).isSome
      then digitCredit + digitWork q live else 0
    let scopedParams := rowScope.update (params, tallyRoot)
    let read := readAt scopedParams
    let model := ScoreTerminalTour.reply motion (place params) read move
    let rowStack := ScoreStack.rowWaiting (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace (historyOf waiting)
    ScoreTerminalTour.RoutedTally.replayPrecision tourWaiting = some t →
    raw.RunsTo scopedParams model (raw.start scopedParams, none) s out →
    motion.toControl =
      (SourceTour.graph p rounds N tallyRoot moves.left moves.back F a).toControl →
    2 ^ place params ≤ wordLimit →
    (∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits))))) →
    fuel ≤ W →
    (sysHere.encFrame (entry, none)).length ≤ W →
    (∀ live, Active live → (encMotionState ec live).length ≤ W) →
    (∀ z q live, raw.Saves scopedParams z q → Active live →
      (sysHere.encFrame (suspend z)).length + 1 ≤ fuel ∧
        (sysHere.encFrame (queryEntry q, none)).length ≤ W ∧ Inv (model q live).2 ∧
        AnswerOk (.inl (.inl (.inl (.inl (model q live).1))))) →
    (∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a)) →
    (∀ r l live, row.leaf (((r, l.map fun f => (f.1, none)), live), a) =
      row.leaf (((r, l), live), a)) →
    (∀ z q live, raw.Saves scopedParams z q → Active live → ScoreTerminalTour.usesProbe q →
      (sysHere.encFrame (guard, none)).length ≤ W ∧
        2 * ((raw.enc z).length + (encScoredQuery K q).length + 1) +
          4 * Nat.card terminal.κ + 25 + digitFuel q live ≤ fuel) →
    (∀ value, unitScore = some value → ∃ r i,
      tallyRoot.row = some r ∧ r.task.kind = .score i) →
    (∀ z q live, raw.Saves scopedParams z q → Active live →
      ∀ node offset, ScoreTerminalTour.digitOffset (place params) q live.1 =
          some (node, offset) →
      ∃ rowQuery, (replayRow rowParams).query = some rowQuery ∧
        let j := place params + 4 - offset
        let reply := RowOutputStack.scoreRowReply e m p.walk capacity N rowQuery
          (keep live.2) (streams live.2) (positions live.2)
        let native (r : RowOutputStack.Request e K) :=
          rowWork q live r ≤ rowCredit q live ∧
          Calls row.body row.encFrame (encPair encNat ec) a rowBound rowStack
            (((r, none), none), live.2) (rowWork q live r) (reply r live.2)
            (fun v => AnswerOk (.inl (.inl (.inr v))))
        (sysHere.encFrame (route ScoreStack.digitCall, none)).length ≤ W ∧
        (sysHere.encFrame (.inl (.inl (.inr (.inl ()))), none)).length ≤ W ∧
        rowFactor * (rowBound + 1) + 2 * (encNat 0).length + 1 ≤ W ∧
        read node live.2 j = RowOutputStack.scoreRowDigit e m p.walk capacity N K classify θ b
          precision rowQuery node j (keep live.2) (streams live.2) (positions live.2) unitScore ∧
        RowOutputStack.ScoreRowCalls m p.walk capacity N rowQuery j precision native
          unitScore) →
    (∀ z q live, raw.Saves scopedParams z q → Active live → ∀ r, scoredMotionQuery q = some r →
      let frame := scoredTerminalMotionFrame ec e F scoping readContext contextSpace forwardProc
        p rounds capacity N depth hN hdepth classify θ b precision
        (.inl (.inr (.inl q))) (suspend z :: waiting) a
      let history := frame :: suspend z :: waiting
      let (reply, target) := move r live.2
      rootAt history = tallyRoot →
      ∃ childFuel,
        (sysHere.encFrame (suspend z)).length + 1 +
          motionCharge * ((encWalkCall (ScoreStack.encRequest e K) K
            (queryEntry q)).length + 1) + childFuel ≤ fuel ∧
        Calls sysHere.body sysHere.encFrame (encMotionState ec) a W
          history (((.inl (.inr (.inl r)), none), none), live)
          childFuel (.inl (motionReply reply), live.1, target) AnswerOk) →
    Active s → AnswerOk (.inl (.inl (.inl (.inl out.1)))) →
    Calls sysHere.body sysHere.encFrame (encMotionState ec) a W waiting
      (((entry, none), none), s) fuel
      (out.map (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) id) AnswerOk := by
  intro scoreQuery scoreAnswer dispatcher placeSpace scoping readContext contextSpace terminal
    historyOf lift tallyFrame embed
  obtain ⟨D, E, digitCredit, D_pos, E_pos, probe⟩ :=
    scoredTerminal_replayedProbe_calls_of_rows (φ := Query K) (β := Answer K) (ι := ι)
      ec e F row replayRow hcontext
      place hplace forwardProc p rounds capacity N depth hN hdepth classify θ b precision
      raw init hinit select hselect hplaceBound rowScope scopePlace hθ unitScore
  obtain ⟨motionCharge, payMotion⟩ := scoredTerminal_score_motion_charge ec e F scoping
    readContext contextSpace forwardProc p rounds capacity N depth hN hdepth classify θ b precision
  obtain ⟨scoreCharge, chargeScore⟩ :=
    RowOutputStack.scoreProc_saved_stack_charge e m p.walk capacity N K classify θ b precision
      unitScore
  refine ⟨D, E, digitCredit, motionCharge, scoreCharge, D_pos, E_pos, ?_⟩
  intro motion moves move t waiting a s out W fuel rowBound wordLimit Inv AnswerOk rowCredit
    rowWork keep streams positions sysHere tourWaiting route entry queryEntry guard idle rootAt
    params suspend Active digitRequest rowParams tallyRoot digitWork digitFuel scopedParams read
    model
    rowStack hprecision run hcontrol hclip smallOk fuelFits hentry hstate hrequests
    hpar hleaf hprobe owner hrows hmotion hs admitted
  have committed : rootAt ((entry, none) :: waiting) = tallyRoot := by
    change (terminal.par ((idle, (entry, none) :: waiting), a)).contour.1 = _
    rw [scoreTerminal_root_context ec e F scoping readContext contextSpace forwardProc
      p rounds capacity N depth hN hdepth classify θ b precision ((entry, none) :: waiting) a]
    have projected := scoredTerminalRowWaiting_cons ec e F scoping readContext contextSpace
      forwardProc p rounds capacity N depth hN hdepth classify θ b precision
      (.inl (.inl none), none) waiting
    change historyOf ((entry, none) :: waiting) = (.inl (.inl none), none) :: historyOf waiting
      at projected
    change replayRow ((scoping.par ((scoredOrdinalCall (.inr (.inl none)),
      historyOf ((entry, none) :: waiting)), a)).2.1) = _
    rw [projected]
    rfl
  have hmark : motion.mark = SourceTour.mark :=
    (congrArg Tour.Control.mark hcontrol).trans
      (SourceTour.graph_mark p rounds N tallyRoot moves.left moves.back F a)
  have replay := scoredTallyRowSystem_tally_params ec e row replayRow hcontext place hplace
    p capacity N classify θ b precision raw init hinit select hselect hplaceBound rowScope unitScore
    (historyOf waiting) a
  change (scoping.par ((.inl (.inl none), historyOf waiting), a)).1 =
    (rowScope.update (select (init a, ScoreTerminalTour.RoutedTally.replayPrecision tourWaiting),
      tallyRoot), .nop) at replay
  rw [hprecision] at replay
  have nativeParams : (fun (tallyArgs, _, _) => tallyArgs.1)
      (scoping.par ((.inl (.inl none), historyOf waiting), a)) = scopedParams := by
    rcases loaded : scoping.par ((.inl (.inl none), historyOf waiting), a) with
      ⟨⟨actual, call⟩, row, request⟩
    rw [loaded] at replay
    exact congrArg Prod.fst replay
  refine scoredTerminal_replayedTally_calls ec e F row replayRow hcontext place hplace
    forwardProc p rounds capacity N depth hN hdepth classify θ b precision raw init hinit select
        hselect
    hplaceBound rowScope unitScore waiting a s out W fuel Active AnswerOk model
    (nativeParams ▸ run) hentry hstate ?_ hs admitted
  intro z q live physicalSave active
  have tallySave : raw.Saves scopedParams z q := nativeParams ▸ physicalSave
  obtain ⟨fits, queryFits, remains, replyOk⟩ := hrequests z q live tallySave active
  have projected : historyOf (suspend z :: waiting) =
      (.inl (.inl none), none) :: historyOf waiting :=
    scoredTerminalRowWaiting_cons ec e F scoping readContext contextSpace forwardProc
      p rounds capacity N depth hN hdepth classify θ b precision (embed (tallyFrame z)) waiting
  let projectTour := ScoreStack.tourWaiting
      (tourScope := tallyScope) dispatcher row p.walk capacity N
    classify θ b precision
    replayRow (place ∘ Prod.fst) hcontext placeSpace
  have childTrace : projectTour (historyOf (suspend z :: waiting)) =
      (.inl none, none) :: tourWaiting :=
    (congrArg projectTour projected).trans (ScoreStack.tourWaiting_cons (tourScope := tallyScope)
      dispatcher row p.walk capacity N
      classify θ b precision replayRow (place ∘ Prod.fst) hcontext placeSpace
      (.inl none) none (historyOf waiting))
  have scope : ScoreTerminalTour.RoutedTally.replayPrecision
      (projectTour (historyOf (suspend z :: waiting))) = some t := by
    rw [childTrace, ScoreTerminalTour.RoutedTally.replayPrecision_cons_tally, hprecision]
  have frameFits : (sysHere.encFrame (suspend z)).length ≤ W :=
    (Nat.le_succ _).trans (fits.trans fuelFits)
  have wordFits := ScoreTerminalTour.reply_word_le motion (place params) read
    move q live active.2 hclip
  refine ⟨frameFits, ⟨remains, wordFits⟩, ?_⟩
  by_cases useProbe : ScoreTerminalTour.usesProbe q
  · obtain ⟨guardFits, bound⟩ := hprobe z q live tallySave active useProbe
    have charge := (scoredTerminal_replayedProbe_charge ec e F row replayRow hcontext
      place hplace forwardProc p rounds capacity N depth hN hdepth classify θ b precision
      raw init hinit select hselect hplaceBound rowScope z q unitScore).1
    let probeFrame := ScoreTerminalTour.RoutedTally.probeFrameWithReplay
      (readAt := unusedDigitLeaf) (other := localScoreReply) hplace
        (budget_const zeroDig) localScoreSpace init hinit select hselect raw
    let phase (q : scoreQuery) (b : Bool) := lift (embed (probeFrame q b))
    let probeFuel (q : scoreQuery) (live : ℕ × ℕ × C) :=
      max ((sysHere.encFrame (phase q false)).length + 1)
        ((sysHere.encFrame (phase q true)).length + 1) + digitFuel q live
    have paid : (sysHere.encFrame (suspend z)).length + 1 + probeFuel q live ≤ fuel :=
      (Nat.add_assoc ..).symm.le.trans ((Nat.add_le_add_right charge _).trans bound)
    refine ⟨probeFuel q live, paid, ?_⟩
    have budget : probeFuel q live ≤ W :=
      (Nat.le_add_left _ _).trans (paid.trans fuelFits)
    have native := probe readAt motion move hmark q useProbe (suspend z :: waiting) a live
      W rowBound (digitWork q live) (rowWork q live) (keep live.2) (streams live.2)
      (positions live.2) AnswerOk
    dsimp only at native
    change ScoreTerminalTour.RoutedTally.replayPrecision
      (ScoreStack.tourWaiting
          (tourScope := tallyScope) dispatcher row p.walk capacity N classify θ b
        precision replayRow
        (place ∘ Prod.fst) hcontext placeSpace (historyOf (suspend z :: waiting))) = some t
      at scope
    erw [scope] at native
    have chosenRow : (fun (_, root, _) => root)
        (scoping.par ((digitRequest, historyOf (suspend z :: waiting)), a)) = rowParams := by
      rw [projected]
      exact ScoreStack.system_digit_row_parameters (tourScope := tallyScope) dispatcher row
        p.walk capacity N classify θ b precision
        replayRow (place ∘ Prod.fst) hcontext placeSpace (historyOf waiting) a (.inl none) none
    refine native queryFits guardFits (hstate live active)
      (hstate _ ⟨remains, wordFits⟩) budget smallOk replyOk hpar hleaf ?_ ?_
    · intro value chosen
      obtain ⟨r, i, hr, hi⟩ := owner value chosen
      exact ⟨r, i, (congrArg (fun rp => (replayRow rp).row) chosenRow).trans hr, hi⟩
    intro node j found
    let projectRows := ScoreStack.rowWaiting
        (tourScope := tallyScope) dispatcher row p.walk capacity N
      classify θ b precision
      replayRow (place ∘ Prod.fst) hcontext placeSpace
    have chosenTrace : projectRows (historyOf (suspend z :: waiting)) = rowStack := by
      rw [projected]
      rfl
    change ∃ rowQuery, (replayRow ((fun (_, root, _) => root)
        (scoping.par ((digitRequest, historyOf (suspend z :: waiting)), a)))).query =
      some rowQuery ∧ _
    erw [chosenRow]
    have rows := hrows z q live tallySave active node j found
    obtain ⟨rowQuery, hquery, hdigit, hdigitGuard, hrowSpace, hread, hchild⟩ := rows
    have readerWork : digitWork q live =
        E * (scoreCharge * (rowQuery.budget + 1) + 2 * (encNat (place params + 4 - j)).length) +
          D * rowCredit q live := by
      change E * (scoreCharge * (((replayRow rowParams).query.map KeptVisitInput.budget).getD 0 + 1)
        + 2 * (encNat (place params + 4 - ((ScoreTerminalTour.digitOffset (place params) q
          live.1).map Prod.snd).getD 0)).length) + D * rowCredit q live = _
      rw [hquery, found]
      rfl
    refine ⟨rowQuery, hquery, hdigit, hdigitGuard, hrowSpace, hread, ?_, ?_⟩
    · intro frame request save
      have bound := chargeScore save
      let score := RowOutputStack.scoreProc e m p.walk capacity N K classify θ b precision
        unitScore
      have frameFits : (score.enc frame).length + 1 ≤ scoreCharge * (rowQuery.budget + 1) +
                2 * (encNat (place params + 4 - j)).length := by
        refine le_trans ?_ bound
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left ((by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _)) _
      have work := (hchild.saved classify θ b save).1
      change E * ((score.enc frame).length + 1) + D * rowWork q live request ≤ digitWork q live
      rw [readerWork]
      exact Nat.add_le_add (Nat.mul_le_mul_left E frameFits) (Nat.mul_le_mul_left D work)
    · let reply := RowOutputStack.scoreRowReply (S := ℕ × C) (K := K) e m p.walk capacity N rowQuery
        (keep live.2) (streams live.2) (positions live.2)
      change RowOutputStack.ScoreRowCalls m p.walk capacity N rowQuery
        (place params + 4 - j) precision (fun r =>
          Calls row.body row.encFrame (encPair encNat ec) a rowBound
            (projectRows (historyOf (suspend z :: waiting))) (((r, none), none), live.2)
            (rowWork q live r) (reply r live.2) (fun v => AnswerOk (.inl (.inl (.inr v)))))
        unitScore
      rw [chosenTrace]
      exact hchild.imp (fun _ cert => cert.2)
  · have missing : ScoreTerminalTour.digitOffset (place params) q live.1 = none := by
      cases eq : ScoreTerminalTour.digitOffset (place params) q live.1 with
      | none => rfl
      | some found =>
        obtain ⟨_, _⟩ := found
        exact (useProbe (ScoreTerminalTour.digitOffset_usesProbe eq)).elim
    cases decode : scoredMotionQuery q with
    | none =>
      refine ⟨0, fits, ?_⟩
      have native := scoredTerminal_replayedTally_local_body ec e F row replayRow hcontext
        place hplace forwardProc p rounds capacity N depth hN hdepth classify θ b precision raw
            init hinit
        select hselect hplaceBound rowScope scopePlace unitScore waiting z a q live
        (Bool.eq_false_iff.mpr useProbe) decode
      change sysHere.body
          (((((queryEntry q, none), none), suspend z :: waiting), live), a) =
        (let reply := localScoreReply
          ((fun (tallyArgs, _, _) => tallyArgs.1)
            (scoping.par ((.inl (.inl none), historyOf waiting), a))) q live
         (.inr (.inl (.inl (.inl (.inl reply.1)))), reply.2)) at native
      rw [nativeParams] at native
      have localPlace : place scopedParams = place params := scopePlace ..
      have localEq : localScoreReply params q live = model q live := by
        refine scoredLocalReply_eq motion hmark (place params) read move zeroDig q live
          decode ?_
        intro node j found
        rw [missing] at found
        cases found
      have replyEq : localScoreReply scopedParams q live = model q live := by
        change scoredLocalReply (place scopedParams) zeroDig q live = _
        rw [localPlace]
        exact localEq
      rw [replyEq] at native
      have ret := native
      exact .ret ret queryFits (hstate live active) replyOk
    | some r =>
      let frame := scoredTerminalMotionFrame ec e F scoping readContext contextSpace forwardProc
        p rounds capacity N depth hN hdepth classify θ b precision
        (.inl (.inr (.inl q))) (suspend z :: waiting) a
      have rootMotion := scoredTerminal_root_under_motionFrame ec e F
        scoping readContext contextSpace forwardProc p rounds capacity N depth hN hdepth
        classify θ b precision (.inr (.inl q)) (.inl none) frame (suspend z) waiting a rfl rfl
        (fun _ => rfl)
      have rootTally : rootAt (suspend z :: waiting) = tallyRoot := by
        rw [← committed]
        change (terminal.par ((idle, suspend z :: waiting), a)).contour.1 =
          (terminal.par ((idle, (entry, none) :: waiting), a)).contour.1
        rw [scoreTerminal_root_context ec e F scoping readContext contextSpace forwardProc
          p rounds capacity N depth hN hdepth classify θ b precision (suspend z :: waiting) a,
          scoreTerminal_root_context ec e F scoping readContext contextSpace forwardProc
            p rounds capacity N depth hN hdepth classify θ b precision ((entry, none) :: waiting) a]
        simp only [List.map_cons, show (suspend z).1 = entry from rfl]
      have replayed : rootAt (frame :: suspend z :: waiting) = tallyRoot :=
        rootMotion.trans rootTally
      obtain ⟨childFuel, paid, child⟩ := hmotion z q live tallySave active r decode replayed
      let answer := (move r live.2).1
      let state := (live.1, (move r live.2).2)
      have reply : model q live = (scoredMotionAnswer answer, state) := by
        rcases live with ⟨word, cursor, memory⟩
        exact scoredMotion_reply F a p rounds N tallyRoot moves.left moves.back
          motion hcontrol (place params) read move q word (cursor, memory) decode
      let work := (sysHere.encFrame frame).length + 1 + childFuel
      have unitCharge : (sysHere.encFrame frame).length + 1 ≤
          motionCharge * ((encWalkCall (ScoreStack.encRequest e K) K
            (queryEntry q)).length + 1) :=
        (Nat.le_add_right _ _).trans (payMotion (suspend z :: waiting) a decode)
      have paid' : (sysHere.encFrame (suspend z)).length + 1 + work ≤ fuel := by
        have cost := Nat.add_le_add_right
          (Nat.add_le_add_left unitCharge ((sysHere.encFrame (suspend z)).length + 1))
          childFuel
        simpa only [work, Nat.add_assoc] using cost.trans paid
      refine ⟨work, paid', ?_⟩
      have workFits : work ≤ W := (Nat.le_add_left _ _).trans (paid'.trans fuelFits)
      have finalFits : (encMotionState ec state).length ≤ W := by
        have total : Active (model q live).2 := ⟨remains, wordFits⟩
        rw [reply] at total
        exact hstate _ total
      rw [reply] at replyOk ⊢
      exact scoredTerminal_score_motion_calls ec e F scoping readContext contextSpace forwardProc
        p rounds capacity N depth hN hdepth classify θ b precision q r decode
            (suspend z :: waiting) a
        live state answer W childFuel AnswerOk queryFits workFits (hstate live active)
        finalFits replyOk child

end ReplayedTerminalTally

section NativeRankTally

/-- View parameters for a rank pass. The unary roof bounds score arithmetic even when
the binary precision marker is malformed. The row is reconstructed for each tally. -/
structure RankTallyParams (m : ℕ) where
  /-- The precision roof computed from the read-only input. -/
  roof : ℕ
  /-- The requested precision before applying the roof. -/
  requested : ℕ
  /-- The active row recovered from the enclosing calls. -/
  owner : Context m

/-- Encode a unary precision roof, a binary request, and the replayed row context. -/
enc_structure encRankTallyParams : RankTallyParams m where
  roof : encUnary, requested : encNat, owner : (encContext (m := m))

namespace RankTallyParams

/-- The precision used by the score tour. -/
def place (x : RankTallyParams m) : ℕ := min x.requested x.roof

/-- Frame the unary tally roof before the enclosing row and the replayed detector address. -/
abbrev encScopedDetectorRegisters (m : ℕ) :=
  encPair encUnary (encPair (encContext (m := m)) (encDetectorRankCall (m := m)))

/-- Admit the walked detector row before entering its native rank. The enclosing row
supplies the modulus and exponent roof, and the detector supplies the digit place. -/
def enterDetector (rounds precisionRoof : ℕ) (parent : Context m) (call : DetectorRankCall m) :
    Option (RankTallyParams m) :=
  (enterScopedRow rounds parent call.score).map fun owner =>
    ⟨precisionRoof, call.place, owner⟩

/-- Build the detector tally parameters within the enclosing frame's register budget. -/
theorem enterDetector_inSpace (rounds : ℕ) :
    ComputableInSpace (fun (roof, parent, call) => enterDetector rounds roof parent call)
      (encScopedDetectorRegisters m) (encOption (encRankTallyParams (m := m)))
      fun x => (encScopedDetectorRegisters m x).length := by
  let ec := encContext (m := m)
  let ed := encDetectorRankCall (m := m)
  let roof := fst encUnary (encPair ec ed)
  let input := snd encUnary (encPair ec ed)
  let addr := encDetectorRankCall_score_budget input.snd'
  let digit := encDetectorRankCall_place_budget input.snd'
  let context := budget_comp_linear (enterScopedRow_inSpace (m := m) rounds)
    (budget_prod input.fst' addr)
  let regs := encPair encUnary encNat
  let make := encRankTallyParams_mk_budget (fst regs ec).fst' (fst regs ec).snd' (snd regs ec)
  exact (budget_comp_linear (optionElimSnd (budget_const none) (budget_optionSome make))
    (budget_prod (budget_prod roof digit) context)).of_enc_eq fun ⟨roof, parent, call⟩ => by
      cases h : enterScopedRow rounds parent call.score <;>
        simp [enterDetector, h]

/-- Every admitted detector rank has the requested clock and environment at port zero.
The tally's own root guard leaves this scope unchanged. -/
theorem enterDetector_root (rounds depth precisionRoof : ℕ)
    {parent : Context m} {call : DetectorRankCall m} {params : RankTallyParams m}
    (hdepth : 20 + 8 * rounds ≤ depth)
    (h : enterDetector rounds precisionRoof parent call = some params) :
    params.place = min call.place precisionRoof ∧
      params.owner.row = some (Row.ofCall call.score) ∧
      params.owner.rowBudget < parent.rowBudget ∧
      replayRoot rounds depth params.owner = params.owner := by
  unfold enterDetector at h
  obtain ⟨owner, found, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, hclock, _, henv, hgroup, hkind, _, _⟩ :=
    (enterScopedRow_eq_some_iff rounds).mp found
  refine ⟨rfl, rfl, ?_, replayRoot_of_valid rounds depth henv hgroup ?_⟩
  · rw [Context.rowBudget_ofCall _ call.score rfl]
    exact hclock
  · exact fun r hr => (hkind r hr).trans hdepth

/-- Frame the unary rank roof, enclosing row, and detector selector before the
waiting prefix registers. These registers are reconstructed at detector entry. -/
abbrev encDetectorReplay (m : ℕ) :=
  encPair encUnary (encPair (encContext (m := m))
    (encPair encDetectorSite encVectorPrefixContext))

private def detectorReplayFits (rounds : ℕ) (site : DetectorSite) (row : Row m)
    (waiting : VectorPrefixContext) : Bool :=
  decide (waiting.clock ≤ (site.vector row.portCall).clock) &&
    (decide (row.slack ≤ waiting.slack) && decide (site.index ≤ rounds))

private theorem detectorReplayFits_iff {rounds : ℕ} {site : DetectorSite} {row : Row m}
    {waiting : VectorPrefixContext} :
    detectorReplayFits rounds site row waiting = true ↔
      waiting.clock ≤ (site.vector row.portCall).clock ∧
        row.slack ≤ waiting.slack ∧ site.index ≤ rounds := by
  simp only [detectorReplayFits, Bool.and_eq_true, decide_eq_true_eq]

/-- Recover a detector score row from its enclosing row and waiting digit phase.
The waiting clock must fit the selected detector, and its group slack must cover
the enclosing producing group. The rank uses the earlier row
admitted by the shared scope guard. -/
def replayDetector (walk scale rounds precisionRoof : ℕ) (parent : Context m)
    (site : DetectorSite) (waiting : VectorPrefixContext) : Option (RankTallyParams m) :=
  parent.row.bind fun row =>
    let vector := site.vector row.portCall
    if detectorReplayFits rounds site row waiting then
      (waiting.detectorRankAddress walk scale vector parent.modulus).bind
        (enterDetector rounds precisionRoof parent)
    else none

/-- The guarded score row recovered from a detector request is already in
the form used by the root of the native tally. -/
theorem replayDetector_root (walk scale rounds roof depth : ℕ)
    {parent : Context m} {site : DetectorSite} {waiting : VectorPrefixContext}
    {params : RankTallyParams m} (hdepth : 20 + 8 * rounds ≤ depth)
    (replayed : replayDetector walk scale rounds roof parent site waiting = some params) :
    replayRoot rounds depth params.owner = params.owner := by
  obtain ⟨row, _, admitted⟩ := Option.bind_eq_some_iff.mp replayed
  change (if detectorReplayFits rounds site row waiting then
    (waiting.detectorRankAddress walk scale (site.vector row.portCall) parent.modulus).bind
      (enterDetector rounds roof parent) else none) = some params at admitted
  split at admitted
  · obtain ⟨call, _, entered⟩ := Option.bind_eq_some_iff.mp admitted
    exact (enterDetector_root rounds depth roof (call := call) hdepth entered).2.2.2
  · cases admitted

/-- A successful detector replay selects the score call of its scheduled vector
walk. The same plan provides the row clock and the moved environment. -/
theorem replayDetector_owner (walk scale rounds roof : ℕ)
    {parent : Context m} {site : DetectorSite} {waiting : VectorPrefixContext}
    {params : RankTallyParams m} {row : Row m} (hr : parent.row = some row)
    (replayed : replayDetector walk scale rounds roof parent site waiting = some params) :
    ∃ plan, waiting.operandPlan walk = some plan ∧
      let target := (plan.target (site.vector row.portCall) parent.modulus).request.context
      params.owner = {parent with row := some (Row.ofCall (target.scoreCall site.index 0))} := by
  unfold replayDetector at replayed
  rw [hr, Option.bind_some] at replayed
  split at replayed
  · obtain ⟨call, address, entered⟩ := Option.bind_eq_some_iff.mp replayed
    obtain ⟨_, plan, planned, line⟩ :=
      (VectorPrefixContext.detectorRankAddress_eq_some_iff walk scale).mp address
    obtain ⟨i, detector, _, _, rfl⟩ := DetectorRankCall.ofLine_eq_some_iff.mp line
    have targetKind : (site.vector row.portCall).task.kind = .detector site.index := by
      unfold DetectorSite.vector
      split <;> rfl
    have index : site.index = i := VecKind.detector.inj (targetKind.symm.trans detector)
    subst i
    unfold enterDetector at entered
    obtain ⟨owner, enteredRow, rfl⟩ := Option.map_eq_some_iff.mp entered
    exact ⟨plan, planned, ((enterScopedRow_eq_some_iff rounds).mp enteredRow).1⟩
  · cases replayed

/-- The guarded owner recovered at a detector rank has the requested score index. -/
theorem replayDetector_score_row (walk scale rounds roof : ℕ)
    {parent : Context m} {site : DetectorSite} {waiting : VectorPrefixContext}
    {params : RankTallyParams m}
    (replayed : replayDetector walk scale rounds roof parent site waiting = some params) :
    ∃ r, params.owner.row = some r ∧ r.task.kind = .score site.index := by
  obtain ⟨row, present, _⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨plan, _, owner⟩ := replayDetector_owner walk scale rounds roof present replayed
  rw [owner]
  exact ⟨_, rfl, rfl⟩

open Cslib.Probability in
/-- The replayed score row is the mathematical detector score in the environment
moved by the scheduled word. Its budget is the walk's earlier budget and its
ordinal starts at zero. -/
theorem replayDetector_owner_ofTask {P : ℕ} [Fact P.Prime]
    {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    (walk scale rounds roof : ℕ) {parent : Context HP.m} {row : Row HP.m}
    {site : DetectorSite} {waiting : VectorPrefixContext} {params : RankTallyParams HP.m}
    (v : VecTask P) (M : ℕ) (σ : Environment P 3)
    (hr : parent.row = some row) (hmod : parent.modulus = P)
    (vector : site.vector row.portCall = ⟨.ofTask v, M, ofEnv σ⟩)
    (replayed : replayDetector walk scale rounds roof parent site waiting = some params) :
    ∃ plan, waiting.operandPlan walk = some plan ∧
      let moved := v.frame.move 0 (plan.digit.walk.word.map Letter.wrapped) σ
      let score : RowCallData HP.m :=
        ⟨.ofTask (v.score (HP := HP) site.index), plan.digit.walk.clock, ofEnv moved, 0⟩
      params.owner = ⟨P, parent.roof, some (Row.ofCall score)⟩ := by
  obtain ⟨plan, planned, owner⟩ := replayDetector_owner walk scale rounds roof hr replayed
  refine ⟨plan, planned, ?_⟩
  rw [owner, vector, hmod]
  have target : (plan.target ⟨.ofTask v, M, ofEnv σ⟩ P).request.context =
      ⟨.ofTask v, plan.digit.walk.clock,
        ofEnv (v.frame.move 0 (plan.digit.walk.word.map Letter.wrapped) σ)⟩ := by
    change (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).walkTarget P plan.digit.walk.clock
      plan.digit.walk.word = _
    unfold VecCallData.walkTarget
    rw [VecTaskData.frame_ofTask, RowFrameData.move_ofFrame]
  rw [target, VecCallData.scoreCall_ofTask (HP := HP)]

/-- Test the precision budget of the score row selected by detector replay. -/
def detectorOpen (rounds A : ℕ) (params : RankTallyParams m) : Bool :=
  params.owner.row.any fun row => row.task.isOpen rounds A row.query.budget

/-- The selected row's binary clock and task suffice to evaluate its precision guard. -/
theorem detectorOpen_inSpace (rounds A : ℕ) :
    ComputableInSpace (detectorOpen (m := m) rounds A) encRankTallyParams encBool
      fun x => (encRankTallyParams x).length := by
  let args := budget_id (enc := encRankTallyParams (m := m)) (.refl _)
  let row := budget_id (enc := encRow (m := m)) (.refl _)
  let clock := budget_unaryToNat (encKeptVisitInput_budget_budget (encRow_query_budget row))
  let opened := RowTaskData.budget_isOpen rounds A (encRow_task_budget row) clock
  refine (budget_comp_linear (optionElim (encE := encBool) false opened)
    (encContext_row_budget (encRankTallyParams_owner_budget args))).of_enc_eq ?_
  intro x
  cases h : x.owner.row <;> simp [detectorOpen, h]

open Cslib.Probability in
/-- The guard on the replayed score checks the mathematical score task and the
clock of the selected walk, including when that clock closes the row. -/
theorem detectorOpen_of_walk {P : ℕ} [Fact P.Prime]
    {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    (walk scale roof A : ℕ) {parent : Context HP.m} {row : Row HP.m}
    {site : DetectorSite} {waiting : VectorPrefixContext} {params : RankTallyParams HP.m}
    (v : VecTask P) (M : ℕ) (σ : Environment P 3)
    (hr : parent.row = some row) (hmod : parent.modulus = P)
    (vector : site.vector row.portCall = ⟨.ofTask v, M, ofEnv σ⟩)
    (replayed : replayDetector walk scale HP.k roof parent site waiting = some params) :
    ∃ plan, waiting.operandPlan walk = some plan ∧
      detectorOpen HP.k A params =
        decide (Open A plan.digit.walk.clock (v.score (HP := HP) site.index).rank
          v.scoreFrame.a v.scoreFrame.u) := by
  obtain ⟨plan, planned, owner⟩ := replayDetector_owner_ofTask walk scale HP.k roof v M σ
    hr hmod vector replayed
  refine ⟨plan, planned, ?_⟩
  rw [detectorOpen, owner]
  exact RowTaskData.isOpen_ofTask _ _ _

/-- Recover the rank scope in the live register budget. The walked task and its
unary clock are recomputed from the enclosing row and the waiting prefix. -/
theorem replayDetector_inSpace (walk scale rounds : ℕ) :
    ComputableInSpace (fun (roof, parent, site, waiting) =>
      replayDetector walk scale rounds roof parent site waiting)
      (encDetectorReplay m) (encOption (encRankTallyParams (m := m)))
      fun x => (encDetectorReplay m x).length := by
  let ec := encContext (m := m)
  let ep := encPair encDetectorSite encVectorPrefixContext
  let e := encDetectorReplay m
  let regs := encPair e (encRow (m := m))
  let top := fst e (encRow (m := m))
  let parent := top.snd'.fst'
  let waiting := top.snd'.snd'.snd'
  let vector := DetectorSite.budget_vector top.snd'.snd'.fst'
    (Row.budget_portCall (snd e encRow))
  let clock := budget_unaryToNat (encVectorPrefixContext_clock_budget waiting)
  let row := snd e (encRow (m := m))
  let rowSlack := budget_comp_linear KeptVisitInput.slack_space (encRow_query_budget row)
  let vectorSlack := VectorPrefixContext.budget_slack waiting
  let index := encDetectorSite_index_budget top.snd'.snd'.fst'
  let admits := budget_boolAnd (budget_natLe clock (encVecCallData_clock_budget vector))
    (budget_boolAnd (budget_natLe rowSlack vectorSlack) (budget_natLe index (budget_const rounds)))
  let address := budget_comp_linear (VectorPrefixContext.detectorRankAddress_space
    (m := m) walk scale)
    (budget_prod waiting (budget_prod vector (encContext_modulus_budget parent)))
  let pre := encPair encUnary ec
  let convert := budget_comp_linear (enterDetector_inSpace (m := m) rounds)
    (budget_prod (fst pre (encDetectorRankCall (m := m))).fst'
      (budget_prod (fst pre (encDetectorRankCall (m := m))).snd'
        (snd pre (encDetectorRankCall (m := m)))))
  let enter := budget_comp_linear (optionElimSnd (budget_const none) convert)
    (budget_prod (budget_prod top.fst' parent) address)
  have pick : ComputableInSpace (fun ((roof, parent, site, waiting), row) =>
      if detectorReplayFits rounds site row waiting then
        (waiting.detectorRankAddress walk scale (site.vector row.portCall) parent.modulus).bind
          (enterDetector rounds roof parent)
      else none) regs (encOption encRankTallyParams) fun x => (regs x).length := by
    refine (budget_ite admits enter (budget_const none)).of_enc_eq ?_
    rintro ⟨⟨roof, parent, site, waiting⟩, row⟩
    apply congrArg (encOption (encRankTallyParams (m := m)))
    let target := waiting.detectorRankAddress (m := m) walk scale (site.vector row.portCall)
      parent.modulus
    change (if detectorReplayFits rounds site row waiting then
        target.bind (enterDetector rounds roof parent) else none) =
      if detectorReplayFits rounds site row waiting then
        target.elim none (enterDetector rounds roof parent) else none
    cases target <;> rfl
  refine (budget_comp_linear (optionElimSnd (budget_const none) pick)
    (budget_prod (budget_id (enc := e) (.refl _))
      (encContext_row_budget (snd encUnary (encPair ec ep)).fst'))).of_enc_eq ?_
  rintro ⟨roof, parent, site, waiting⟩
  cases hrow : parent.row <;> simp [replayDetector, hrow]

private theorem place_space :
    ComputableInSpace (place (m := m)) encRankTallyParams encNat
      fun x => (encRankTallyParams x).length :=
  let args := budget_id (enc := encRankTallyParams (m := m)) (.refl _)
  budget_natMin (encRankTallyParams_requested_budget args)
    (budget_unaryToNat (encRankTallyParams_roof_budget args))

private theorem place_bound :
    place (m := m) ≼ fun x => (encRankTallyParams x).length :=
  .of_le fun x => by
    have roof := Nat.min_le_right x.requested x.roof
    simp only [encRankTallyParams_apply, length_encPair, encUnary_apply, List.length_replicate]
    exact roof.trans (by omega)

private def initial (roof : ℕ) : RankTallyParams m := ⟨roof, 0, default⟩

private theorem initial_space {α : Type} {ea : α ↪ List Bool} (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2) :
    ComputableInSpace (initial (m := m) ∘ cap) ea encRankTallyParams
      fun a => (ea a).length.log2 :=
  encRankTallyParams_mk_budget hcap (budget_const 0) (budget_const default)

private def select (x : RankTallyParams m × Option ℕ) : RankTallyParams m :=
  { x.1 with requested := x.2.getD x.1.requested }

private theorem select_space :
    let selection := ScoreTerminalTour.RoutedTally.encPrecisionSelection
      (encRankTallyParams (m := m))
    ComputableInSpace select selection encRankTallyParams fun x => (selection x).length := by
  intro selection
  let args := fst (encRankTallyParams (m := m)) (encOption encNat)
  have old := encRankTallyParams_requested_budget
    (budget_id (enc := encRankTallyParams (m := m)) (.refl _))
  have option := optionElimSnd old (snd (encRankTallyParams (m := m)) encNat)
  refine (encRankTallyParams_mk_budget (encRankTallyParams_roof_budget args) option
    (encRankTallyParams_owner_budget args)).of_enc_eq ?_
  rintro ⟨x, _ | _⟩ <;> rfl

private theorem place_select_initial (roof t : ℕ) (h : t ≤ roof) :
    (select (initial (m := m) roof, some t)).place = t := by
  exact Nat.min_eq_left h

private def scope : ScoreStack.TourScope (encRankTallyParams (m := m)) m :=
  let args := fst (encRankTallyParams (m := m)) (encContext (m := m))
  ⟨fun (params, row) => { params with owner := row },
    encRankTallyParams_mk_budget (encRankTallyParams_roof_budget args)
      (encRankTallyParams_requested_budget args) (snd encRankTallyParams encContext)⟩

private theorem scope_place (params : RankTallyParams m) (row : Context m) :
    (scope.update (params, row)).place = params.place := rfl

private def root (rounds depth : ℕ) (x : RankTallyParams m) : Context m :=
  replayRoot rounds depth x.owner

private theorem root_space (rounds depth : ℕ) :
    ComputableInSpace (root (m := m) rounds depth) encRankTallyParams encContext
      fun x => (encRankTallyParams x).length := by
  unfold root
  exact budget_comp_linear (replayRoot_inSpace m rounds depth)
    (encRankTallyParams_owner_budget (budget_id (.refl _)))

end RankTallyParams

private theorem detectorScore_environment (plan : VecGroupDigitPlan)
    (vector : VecCallData) (modulus i : ℕ) (hprime : modulus.Prime)
    (hvec : ∃ σ : Environment modulus 3, vector.environment = ofEnv σ) :
    ∃ σ : Environment modulus 3,
      ((plan.target vector modulus).request.context.scoreCall (m := m) i 0).environment =
        ofEnv σ := by
  let _ : Fact modulus.Prime := ⟨hprime⟩
  obtain ⟨σ, env⟩ := hvec
  change ∃ moved : Environment modulus 3,
    vector.task.frame.move modulus 0 plan.digit.walk.word vector.environment = ofEnv moved
  rw [env, RowFrameData.move_ofEnv]
  exact ⟨_, rfl⟩

/-- A source or terminal detector walk enters the addressed score row in the
enclosing context. The saved group's positive slack pays for the clock drop.
The score frame keeps only the corresponding endpoint suffix. -/
theorem RankTallyParams.enterDetector_of_walk (walk scale rounds precisionRoof : ℕ)
    (terminal : Bool) {parent : Context m} {r : Row m}
    {waiting : VectorPrefixContext} {i : ℕ} {address : DetectorRankCall m}
    (hr : parent.row = some r) (hprime : parent.modulus.Prime) (hi : i ≤ rounds)
    (henv : ∃ σ : Environment parent.modulus 3, r.environment = ofEnv σ) :
    let vector := (⟨terminal, i⟩ : DetectorSite).vector r.portCall
    waiting.clock ≤ vector.clock →
    waiting.detectorRankAddress walk scale vector parent.modulus = some address →
    RankTallyParams.enterDetector rounds precisionRoof parent address =
      some ⟨precisionRoof, address.place,
        {parent with row := some (Row.ofCall address.score)}⟩ := by
  intro vector hwaiting haddress
  have hvector_clock : vector.clock ≤ r.query.budget := by
    cases terminal
    · exact le_rfl
    · exact Nat.sub_le _ _
  have hclock := VectorPrefixContext.detectorRankAddress_clock_add_slack_le walk scale haddress
  have hslack := waiting.slack_pos
  have hdrop : address.score.clock < r.query.budget := by omega
  obtain ⟨_, plan, _, rank⟩ :=
    (VectorPrefixContext.detectorRankAddress_eq_some_iff walk scale).mp haddress
  obtain ⟨j, detectorKind, _, _, rfl⟩ := DetectorRankCall.ofLine_eq_some_iff.mp rank
  have hkind : vector.task.kind = .detector i := by cases terminal <;> rfl
  have hj : i = j := VecKind.detector.inj (hkind.symm.trans detectorKind)
  subst j
  let score := (plan.target vector parent.modulus).request.context.scoreCall (m := m) i 0
  obtain ⟨hexp, hframe⟩ :=
    (⟨terminal, i⟩ : DetectorSite).score_frameBounds r.portCall
      (v := (plan.target vector parent.modulus).request.context) rfl
  have hvec : ∃ σ : Environment parent.modulus 3, vector.environment = ofEnv σ := by
    cases terminal <;> exact henv
  have hadmit := enterScopedRow_of_call rounds (call := score) hr hdrop rfl hprime
    (detectorScore_environment plan vector parent.modulus i hprime hvec)
    (show 10 + 6 * i ≤ 20 + 8 * rounds by omega) hexp hframe
  unfold RankTallyParams.enterDetector
  rw [hadmit]
  rfl

/-- Replaying the waiting digit selects the very same guarded owner as directly
entering its walked address. Later precision selection does not rerun or rescope the walk. -/
theorem RankTallyParams.replayDetector_of_walk (walk scale rounds precisionRoof : ℕ)
    (site : DetectorSite) {parent : Context m} {r : Row m}
    {waiting : VectorPrefixContext} {address : DetectorRankCall m}
    (hr : parent.row = some r) (hprime : parent.modulus.Prime) (hi : site.index ≤ rounds)
    (henv : ∃ σ : Environment parent.modulus 3, r.environment = ofEnv σ)
    (hwaiting : waiting.clock ≤ (site.vector r.portCall).clock)
    (hslack : r.slack ≤ waiting.slack)
    (haddress : waiting.detectorRankAddress walk scale (site.vector r.portCall) parent.modulus =
      some address) :
    replayDetector walk scale rounds precisionRoof parent site waiting =
      some ⟨precisionRoof, address.place,
        {parent with row := some (Row.ofCall address.score)}⟩ := by
  simp only [replayDetector, hr, Option.bind_some,
    ite_eq_left (detectorReplayFits_iff.mpr ⟨hwaiting, hslack, hi⟩), haddress]
  exact enterDetector_of_walk walk scale rounds precisionRoof site.terminal
    (i := site.index) hr hprime hi henv hwaiting haddress

/-- The selected detector operand supplies an ordinary replay frame. Its row is
exactly the guarded owner used to read the rank. Its encoding is charged to
the clock drop, including the scheduled word. -/
theorem RankTallyParams.replayDetector_scope (p : EstimatorParams)
    (walk scale rounds N K precisionRoof : ℕ) {site : DetectorSite}
    {parent : Context m} {waiting : VectorPrefixContext} {params : RankTallyParams m}
    (found : replayDetector walk scale rounds precisionRoof parent site waiting = some params) :
    ∃ plan, waiting.operandPlan walk = some plan ∧
      let scope := DetectorScope.ofWalk parent.rowBudget site plan.digit.walk
      parent.step p rounds N (.detectorScope scope : ForwardTerminal.Request K) = params.owner ∧
        (encDetectorScope scope).length ≤ 2 * rounds + 2 * scope.clockDrop +
          (4 * walk * scope.clockDrop) * (2 * Nat.card (Letter 3) + 1) + 8 ∧
        (encNat params.requested).length ≤ (encNat waiting.place).length +
          (encOption encIndexedDigitOffset waiting.pending).length + 1 ∧
        params.owner.rowBudget = plan.digit.walk.clock ∧
        params.owner.rowBudget + waiting.slack ≤ parent.rowBudget := by
  unfold replayDetector at found
  obtain ⟨row, hrow, ready⟩ := Option.bind_eq_some_iff.mp found
  let vector := site.vector row.portCall
  change (if detectorReplayFits rounds site row waiting then
    (waiting.detectorRankAddress walk scale vector parent.modulus).bind
      (enterDetector rounds precisionRoof parent) else none) = some params at ready
  split at ready
  · rename_i fits
    obtain ⟨hclock, group, hi⟩ := detectorReplayFits_iff.mp fits
    change waiting.clock ≤ vector.clock at hclock
    obtain ⟨address, haddress, admitted⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨_, plan, hplan, rank⟩ :=
      (VectorPrefixContext.detectorRankAddress_eq_some_iff walk scale).mp haddress
    have exactClock := (DetectorRankCall.clock_ofLine rank).trans
      (VecGroupDigitPlan.target_clock plan vector parent.modulus)
    obtain ⟨j, detectorKind, _, _, rfl⟩ := DetectorRankCall.ofLine_eq_some_iff.mp rank
    have hkind : vector.task.kind = .detector site.index := by
      unfold vector DetectorSite.vector
      split <;> rfl
    have hj : site.index = j := VecKind.detector.inj (hkind.symm.trans detectorKind)
    subst j
    obtain ⟨budget, words, place⟩ := VectorPrefixContext.operandPlan_bounds walk hplan
    have positive := waiting.slack_pos
    have earlier : plan.digit.walk.clock < vector.clock := by omega
    have hvector_clock : vector.clock ≤ row.query.budget := by
      unfold vector DetectorSite.vector
      split
      · exact Nat.sub_le ..
      · exact le_rfl
    have charge : plan.digit.walk.clock + row.slack ≤ row.query.budget := by omega
    unfold enterDetector at admitted
    obtain ⟨owner, entered, rfl⟩ := Option.map_eq_some_iff.mp admitted
    have ownerEq := ((enterScopedRow_eq_some_iff rounds).mp entered).1
    have ownerClock : owner.rowBudget = plan.digit.walk.clock := by
      rw [ownerEq]
      exact (Context.rowBudget_ofCall _ _ rfl).trans exactClock
    have parentBudget := Context.rowBudget_eq hrow
    refine ⟨plan, hplan, ?_, ?_, ?_, ownerClock, ?_⟩
    · exact (Context.step_detectorScope p rounds N K site plan.digit.walk
        hrow hi earlier charge).trans ownerEq.symm
    · have hdrop : waiting.slack ≤ parent.rowBudget - plan.digit.walk.clock := by omega
      have hsize := words.trans (Nat.mul_le_mul_left (4 * walk) hdrop)
      have hletters := Nat.mul_le_mul_right (2 * Nat.card (Letter 3) + 1) hsize
      have hbits := DetectorScope.ofWalk_length_le parent.rowBudget rounds site plan.digit.walk hi
      change _ ≤ 2 * rounds + 2 * (parent.rowBudget - plan.digit.walk.clock) +
        (4 * walk * (parent.rowBudget - plan.digit.walk.clock)) *
          (2 * Nat.card (Letter 3) + 1) + 8
      omega
    · change (encNat ((plan.target vector parent.modulus).request.place - scale)).length ≤ _
      rw [plan.target_place]
      simp only [length_encNat_eq_size] at place ⊢
      exact (Nat.size_le_size (Nat.sub_le plan.digit.place scale)).trans place
    · change owner.rowBudget + waiting.slack ≤ parent.rowBudget
      omega
  · cases ready

open ScoreStack.BucketRank in
/-- Tag a detector scope as an ordinary row replay request on the terminal stack. -/
def detectorScopeCall (e : NumExpr RowOutputInput) (K : ℕ) (scope : DetectorScope) :
    WalkCall (ScoreStack.StackRequest e K) K :=
  .inl (.inl (scoredOrdinalCall (.inr (.inr (.inl (.inl (.detectorScope scope)))))))

/-- The pass projection keeps the detector frame while filtering obsolete precision markers. -/
theorem detectorScopeCall_keep (e : NumExpr RowOutputInput) (K : ℕ)
    (scope : DetectorScope) :
    (scoredTerminalRankProtocol e K).keep
      (detectorScopeCall e K scope) = true := by
  unfold detectorScopeCall scoredTerminalRankProtocol ScoreStack.BucketRank.Protocol.liftLeft
    ScoreStack.BucketRank.Protocol.liftRequests
    ScoreStack.BucketRank.scoredProtocol
  rfl

private def detectorOrdinalRequest (scope : DetectorScope) : OrdinalStack.Request K :=
  .inr (.inr (.inl (.inl (.detectorScope scope))))

private theorem detectorOrdinalRequest_space (K : ℕ) :
    ComputableInSpace (detectorOrdinalRequest (K := K)) encDetectorScope
      (OrdinalStack.encRequest K) fun scope => (encDetectorScope scope).length := by
  let core := ForwardTerminal.budget_detectorScope K (budget_id (enc := encDetectorScope) (.refl _))
  have route : ComputableInSpace (fun scope => (.inl (.inl (.detectorScope scope)) :
      ContributionStack.Route K)) encDetectorScope (ContributionStack.encRoute K)
      fun scope => (encDetectorScope scope).length :=
    budget_sumInl (budget_sumInl core)
  exact budget_sumInr (budget_sumInr route)

/-- The ordinary request that installs the walked detector scope, with its space certificate. -/
structure DetectorScopeRouting {Q : Type} (eq : Q ↪ List Bool) where
  /-- Embed the detector scope in the rank evaluator's ordinary request type. -/
  request : DetectorScope → Q
  /-- Encode the request in linear space in the detector scope. -/
  request_space : ComputableInSpace request encDetectorScope eq
    fun scope => (encDetectorScope scope).length

/-- Lift a detector scope through an extension of the ordinary request type. -/
def DetectorScopeRouting.liftRequests {Q Q' : Type} {eq : Q ↪ List Bool}
    (route : DetectorScopeRouting eq) (eq' : Q' ↪ List Bool) :
    DetectorScopeRouting (encSum eq eq') where
  request := Sum.inl ∘ route.request
  request_space := budget_sumInl route.request_space

/-- The detector scope on the retained-source rank evaluator. -/
def sourceDetectorScopeRouting (e : NumExpr RowOutputInput) (K : ℕ) :
    DetectorScopeRouting (encWalkCall (ScoreStack.encRequest e K) K) where
  request := detectorScopeCall e K
  request_space := budget_sumInl (budget_sumInl
    (budget_comp_linear (scoredOrdinalCall_space e K) (detectorOrdinalRequest_space K)))

/-- The detector scope on the walk rank evaluator. -/
def walkDetectorScopeRouting (e : NumExpr RowOutputInput) (K : ℕ) :
    DetectorScopeRouting (encWalkTallyTopCall e K) where
  request scope := .inl (.inl (walkTallyOrdinalCall e (detectorOrdinalRequest scope)))
  request_space := budget_sumInl (budget_sumInl
    (budget_comp_linear (walkTallyOrdinalCall_space e) (detectorOrdinalRequest_space K)))

/-- The walk rank projection keeps the detector scope when it discards older precision markers. -/
theorem walkDetectorScopeRouting_keep (e : NumExpr RowOutputInput) (K : ℕ)
    (scope : DetectorScope) :
    (walkTallyRankProtocol e K).keep ((walkDetectorScopeRouting e K).request scope) = true := by
  rfl

section DetectorRankEntry

variable {Q : Type} {eq : Q ↪ List Bool} (routing : DetectorScopeRouting eq)

open ScoreStack.BucketRank in
/-- Convert the admitted vector digit into a scoped rank entry. Its precision is
the line place after the common delay, and the walk itself supplies the ordinary
scope frame. The rank call requires an open score row at the walked clock. -/
def detectorRankEntry (A walk scale rounds roof : ℕ)
    (parent : Context m) (site : DetectorSite) (waiting : VectorPrefixContext) :
    Option (RankEntry Q) := do
  let params ← (RankTallyParams.replayDetector walk scale rounds roof parent site waiting).filter
    (RankTallyParams.detectorOpen rounds A)
  let plan ← waiting.operandPlan walk
  let scope := DetectorScope.ofWalk parent.rowBudget site plan.digit.walk
  return ⟨params.requested, some (routing.request scope)⟩

open ScoreStack.BucketRank in
/-- Lifting the detector's ordinary requests translates the scope of its rank entry. -/
theorem detectorRankEntry_liftRequests {Q' : Type} (eq' : Q' ↪ List Bool)
    (A walk scale rounds roof : ℕ) (parent : Context m) (site : DetectorSite)
    (waiting : VectorPrefixContext) :
    detectorRankEntry (routing.liftRequests eq') A walk scale rounds roof parent site waiting =
      (detectorRankEntry routing A walk scale rounds roof parent site waiting).map
        (RankEntry.map Sum.inl) := by
  unfold detectorRankEntry
  cases (RankTallyParams.replayDetector walk scale rounds roof parent site waiting).filter
    (RankTallyParams.detectorOpen rounds A) with
  | none => rfl
  | some params => cases waiting.operandPlan walk <;> rfl

open ScoreStack.BucketRank in
/-- Reconstruct the outgoing rank request within the waiting vector's register budget. -/
theorem detectorRankEntry_inSpace (A walk scale rounds : ℕ) :
    ComputableInSpace
      (fun (roof, parent, site, waiting) =>
        detectorRankEntry routing A walk scale rounds roof parent site waiting)
      (RankTallyParams.encDetectorReplay m)
      (encOption (encRankEntry (eq)))
      fun x => (RankTallyParams.encDetectorReplay m x).length := by
  let base := RankTallyParams.encDetectorReplay m
  let encParam := encRankTallyParams (m := m)
  let encPlan := encVecGroupDigitPlan
  let selector := encPair encNat encDetectorSite
  let values := encPair selector encParam
  let registers := snd encUnary (encPair (encContext (m := m))
    (encPair encDetectorSite encVectorPrefixContext))
  let clock := budget_unaryToNat
    (budget_comp_linear (rowBudget_inSpace m) registers.fst')
  let tail := registers.snd'
  let replay := RankTallyParams.replayDetector_inSpace (m := m) walk scale rounds
  have filter : ComputableInSpace (Option.filter (RankTallyParams.detectorOpen rounds A))
      (encOption encParam) (encOption encParam) fun x => (encOption encParam x).length :=
    (optionElim (encE := encOption encParam) none
      (budget_ite (RankTallyParams.detectorOpen_inSpace (m := m) rounds A)
        (budget_optionSome (budget_id (enc := encParam) (.refl _))) (budget_const none))).of_enc_eq
        (by rintro (_ | x) <;> rfl)
  let params := budget_comp_linear filter replay
  let plan := VectorPrefixContext.budget_operandPlan walk tail.snd'
  let args := fst values encPlan
  let digit := encVecGroupDigitPlan_digit_budget (snd values encPlan)
  let wordPlan := encVecWalkDigitPlan_walk_budget digit
  let drop := budget_natSub args.fst'.fst' (encVecWalkPlan_clock_budget wordPlan)
  let scope := encDetectorScope_mk_budget args.fst'.snd' drop (encVecWalkPlan_word_budget wordPlan)
  let marker := budget_comp_linear routing.request_space scope
  let entry := encRankEntry_mk_budget eq
    (encRankTallyParams_requested_budget args.snd') (budget_optionSome marker)
  let build := optionElimSnd (budget_const none) (budget_optionSome entry)
  let withPlan := budget_comp_linear build
    (budget_prod (budget_prod (fst (encPair selector (encOption encPlan)) encParam).fst'
        (snd (encPair selector (encOption encPlan)) encParam))
      (fst (encPair selector (encOption encPlan)) encParam).snd')
  refine (budget_comp_linear (optionElimSnd (budget_const none) withPlan)
    (budget_prod (budget_prod (budget_prod clock tail.fst') plan) params)).of_enc_eq ?_
  rintro ⟨roof, parent, site, waiting⟩
  cases h : (RankTallyParams.replayDetector walk scale rounds roof parent site waiting).filter
    (RankTallyParams.detectorOpen rounds A) <;>
      cases hp : waiting.operandPlan walk <;>
        simp [detectorRankEntry, h, hp, DetectorScope.ofWalk]

variable {R : Type}

open ScoreStack.BucketRank in
/-- A ready detector digit calls the rank controller once. The suspended vector
leaf keeps no additional local state. A rejected digit returns zero locally. -/
noncomputable def detectorRankEntryProc (encBaseReply : R ↪ List Bool)
    (A walk scale rounds k : ℕ) :
    Proc (RankTallyParams.encDetectorReplay m)
      (encRoutedRequest eq)
      (encRoutedReply encBaseReply k)
      (encRoutedReply encBaseReply k) :=
  let base := RankTallyParams.encDetectorReplay m
  let h := detectorRankEntry_inSpace (m := m) routing A walk scale rounds
  let ask := budget_sumInr (budget_sumInl (budget_optionGetD ⟨0, none⟩ h))
  (Proc.ask
    (fun (roof, parent, site, waiting) =>
      let entry := detectorRankEntry routing A walk scale rounds roof parent site waiting
      .inr (.inl (entry.getD ⟨0, none⟩))) Prod.snd ask (snd base _)).guard
        (.inl zeroDig) (budget_optionIsSome h)

open ScoreStack.BucketRank in
/-- The rank entry script returns zero on rejection and forwards
the selected rank call on acceptance. -/
theorem detectorRankEntryProc_run {S : Type} (encBaseReply : R ↪ List Bool)
    (A walk scale rounds k roof : ℕ) (parent : Context m)
    (site : DetectorSite) (waiting : VectorPrefixContext)
    (oracle : RoutedRequest Q →
      S → RoutedReply R k × S) (s : S) :
    let proc := detectorRankEntryProc (m := m) routing encBaseReply A walk scale rounds k
    let x := (roof, parent, site, waiting)
    (proc.script x).run oracle s =
      (detectorRankEntry routing A walk scale rounds roof parent site waiting).elim
        (.inl zeroDig, s) (fun entry => oracle (.inr (.inl entry)) s) := by
  intro proc x
  dsimp only [proc, detectorRankEntryProc]
  rw [Proc.run_guard]
  let entry := detectorRankEntry routing A walk scale rounds roof parent site waiting
  change (if entry.isSome then _ else _) =
    entry.elim (.inl zeroDig, s) (fun r => oracle (.inr (.inl r)) s)
  cases h : entry with
  | none => rfl
  | some selected =>
    simp only [Option.isSome_some, ↓reduceIte, Option.elim_some]
    change oracle (.inr (.inl (entry.getD ⟨0, none⟩))) s = _
    rw [h]
    rfl

open ScoreStack.BucketRank in
/-- The selected rank call supplies the digit and state. A rejected digit never
calls the rank evaluator and returns signed zero with the original state. -/
theorem detectorRankEntryProc_runsTo {S : Type} (encBaseReply : R ↪ List Bool)
    (A walk scale rounds k roof : ℕ) (parent : Context m)
    (site : DetectorSite) (waiting : VectorPrefixContext)
    (oracle : RoutedRequest Q →
      S → RoutedReply R k × S) (s : S) :
    let proc := detectorRankEntryProc (m := m) routing encBaseReply A walk scale rounds k
    let x := (roof, parent, site, waiting)
    proc.raw.RunsTo x oracle (proc.start x, none) s
      ((detectorRankEntry routing A walk scale rounds roof parent site waiting).elim
        (.inl zeroDig, s) (fun entry => oracle (.inr (.inl entry)) s)) := by
  intro proc x
  exact (detectorRankEntryProc_run routing encBaseReply A walk scale rounds k roof parent site
    waiting oracle s) ▸ proc.runsTo_raw x oracle s

open ScoreStack.BucketRank in
/-- A suspended detector has an empty local frame and issues its admitted rank entry. -/
theorem detectorRankEntryProc_saves (encBaseReply : R ↪ List Bool)
    (A walk scale rounds k roof : ℕ) (parent : Context m)
    (site : DetectorSite) (waiting : VectorPrefixContext) :
    let proc := detectorRankEntryProc (m := m) routing encBaseReply A walk scale rounds k
    ∀ z q, proc.Saves (roof, parent, site, waiting) z q →
      (proc.enc z).length = 0 ∧
        ∃ entry, detectorRankEntry routing A walk scale rounds roof parent site waiting =
          some entry ∧ q = .inr (.inl entry) := by
  intro proc z q hframe
  let entry := detectorRankEntry routing A walk scale rounds roof parent site waiting
  change (if entry.isSome then q = .inr (.inl (entry.getD ⟨0, none⟩)) else False) at hframe
  cases h : entry with
  | none => simp [h] at hframe
  | some r => exact ⟨rfl, r, h, by simpa [h] using hframe⟩

open ScoreStack.BucketRank in
/-- A successful detector entry carries the very scope that recovers its guarded rank owner. -/
theorem detectorRankEntry_scope (p : EstimatorParams)
    (K walk scale rounds N roof : ℕ) {parent : Context m}
    {site : DetectorSite} {waiting : VectorPrefixContext}
    {entry : RankEntry Q}
    (found : detectorRankEntry routing p.A walk scale rounds roof parent site waiting =
      some entry) :
    ∃ params plan,
      RankTallyParams.replayDetector walk scale rounds roof parent site waiting = some params ∧
      waiting.operandPlan walk = some plan ∧
      let scope := DetectorScope.ofWalk parent.rowBudget site plan.digit.walk
      entry = ⟨params.requested, some (routing.request scope)⟩ ∧
      parent.step p rounds N (.detectorScope scope : ForwardTerminal.Request K) =
          params.owner ∧
        (encDetectorScope scope).length ≤ 2 * rounds + 2 * scope.clockDrop +
          (4 * walk * scope.clockDrop) * (2 * Nat.card (Letter 3) + 1) + 8 ∧
        (encNat entry.place).length ≤ (encNat waiting.place).length +
          (encOption encIndexedDigitOffset waiting.pending).length + 1 ∧
        params.owner.rowBudget = plan.digit.walk.clock ∧
        params.owner.rowBudget + waiting.slack ≤ parent.rowBudget := by
  unfold detectorRankEntry at found
  obtain ⟨params, admitted, forwarded⟩ := Option.bind_eq_some_iff.mp found
  have rank := Option.filter_eq_some_iff.mp admitted |>.1
  obtain ⟨plan, planned, sameEntry⟩ := Option.bind_eq_some_iff.mp forwarded
  obtain rfl := Option.some.inj sameEntry
  obtain ⟨expected, hplan, scope, charge, place, clock, drop⟩ :=
    RankTallyParams.replayDetector_scope p walk scale rounds N K roof rank
  have same := Option.some.inj (hplan.symm.trans planned)
  subst expected
  exact ⟨params, plan, rank, planned, rfl, scope, charge, place, clock, drop⟩

open ScoreStack.BucketRank in
/-- The walked scope in an admitted rank request costs linear space in the row clock
drop. Its rank precision uses the waiting place and saved relative operand. -/
theorem detectorRankEntry_length_le (p : EstimatorParams)
    (K walk scale rounds N : ℕ) :
    ∃ C : ℕ, ∀ {roof : ℕ} {parent : Context m} {site : DetectorSite}
      {waiting : VectorPrefixContext}
      {entry : RankEntry Q},
      detectorRankEntry routing p.A walk scale rounds roof parent site waiting = some entry →
      ∃ plan, waiting.operandPlan walk = some plan ∧
        (encRankEntry eq entry).length ≤ 2 * ((encNat waiting.place).length +
          (encOption encIndexedDigitOffset waiting.pending).length + 1) +
          C * (parent.rowBudget - plan.digit.walk.clock + 1) := by
  obtain ⟨A, hA⟩ := routing.request_space.length_le
  let L := 2 + 4 * walk * (2 * Nat.card (Letter 3) + 1)
  let B := 2 * rounds + 9
  refine ⟨A * (L + B) + 2, ?_⟩
  intro roof parent site waiting entry found
  obtain ⟨child, plan, _, planned, rfl, _, hbits, hplace, _, _⟩ :=
    detectorRankEntry_scope routing p K walk scale rounds N roof found
  change (encNat child.requested).length ≤ _ at hplace
  let scope := DetectorScope.ofWalk parent.rowBudget site plan.digit.walk
  refine ⟨plan, planned, ?_⟩
  have hscope : (encDetectorScope scope).length + 1 ≤ (L + B) * (scope.clockDrop + 1) := by
    change (encDetectorScope scope).length ≤ 2 * rounds + 2 * scope.clockDrop +
      (4 * walk * scope.clockDrop) * (2 * Nat.card (Letter 3) + 1) + 8 at hbits
    have hlinear : (encDetectorScope scope).length + 1 ≤ L * scope.clockDrop + B := by
      unfold L B
      have rearrange : (4 * walk * scope.clockDrop) * (2 * Nat.card (Letter 3) + 1) =
          (4 * walk * (2 * Nat.card (Letter 3) + 1)) * scope.clockDrop := by ac_rfl
      rw [rearrange] at hbits
      rw [Nat.add_mul]
      omega
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    exact hlinear.trans (Nat.add_le_add (Nat.le_add_right ..)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hsize := (hA scope).trans (Nat.mul_le_mul_left A hscope)
  change (eq (routing.request scope)).length ≤ _ at hsize
  change (encRankEntry eq
    ⟨child.requested, some (routing.request scope)⟩).length ≤ _
  simp only [encRankEntry_apply, length_encPair, encOption_some, List.length_cons]
  change 2 * (encNat child.requested).length + 1 +
    ((eq (routing.request scope)).length + 1) ≤
    2 * ((encNat waiting.place).length +
      (encOption encIndexedDigitOffset waiting.pending).length + 1) +
      (A * (L + B) + 2) * (scope.clockDrop + 1)
  rw [Nat.add_mul, Nat.mul_assoc]
  have htag : 2 ≤ 2 * (scope.clockDrop + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

end DetectorRankEntry

/-- Instantiate the native source tally with the replayed row and the capped rank
precision. The cap for the count is the requested order statistic. -/
noncomputable def nativeRankTally (m : ℕ) (p : EstimatorParams) (rounds N K depth ports k : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :=
  SourceTour.scoredTallyProc p rounds N K depth (RankTallyParams.root (m := m) rounds depth)
    RankTallyParams.place (fun _ => k) (RankTallyParams.root_space rounds depth)
    RankTallyParams.place_space RankTallyParams.place_bound (budget_const k) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.owner).1)
    (fun x => let ⟨_, group, _⟩ := replayRoot_valid rounds depth x.owner; group)
    (fun x => let ⟨_, _, kind⟩ := replayRoot_valid rounds depth x.owner; kind) ports

/-- Carry catalytic memory through the retained tour. It is independent of
the source control and the digit-address calculation. -/
def retainedTallyMotion {K : ℕ} (C : Type)
    (retained : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K)) :
    Tour (ℕ × C) (Node K) (Candidate K) (Query K) (Answer K) :=
  { toControl := retained.toControl
    step := fun (state, node) =>
      (retained.step (state.1, node)).map fun (target, next) => ((target, state.2), next)
    pre := fun (state, node) i =>
      (retained.pre (state.1, node) i).map fun (target, prev) => ((target, state.2), prev) }

/-- Interpret the source and digit requests of a retained bucket, carrying the
catalytic register through each reply. -/
noncomputable def retainedTallyReply {C : Type} {K : ℕ}
    (retained : Tour ℕ (Node K) (Candidate K) (Query K) (Answer K))
    (place : ℕ) (read : Node K → ℕ → ℕ → Dig) :
    ScoreTerminalTour.Request (Node K) (Candidate K) → (ℕ × ℕ × C) →
      ScoreTerminalTour.Answer (Node K) × ℕ × ℕ × C :=
  ScoreTerminalTour.reply (retainedTallyMotion C retained) place (fun node s => read node s.1)
    (fun q state => (transitionReply retained q state.1).map id (fun target => (target, state.2)))

/-- The bucket count of the unguarded source graph at a replayed owner: the marked starts
of its score tour with the queried rounded word. -/
@[expose] noncomputable def nativeSourceBucketCount {α : Type} {ea : α ↪ List Bool} {m K : ℕ}
    (F : PairedTimeLayerFamily ea) (a : α) (p : EstimatorParams) (rounds N : ℕ)
    (owner : Context m) (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (back : RowCallData m → Fin K → ℕ → Option ℕ) (read : Node K → ℕ → ℕ → Dig)
    (cursor place word : ℕ) : ℕ :=
  let graph := SourceTour.graph p rounds N owner left back F a
  let height := 2 * TerminalFrame.stackClock p rounds N owner [] + 3 + (2 * (place + 5) + 2)
  let scored := ScoreTerminalTour.tour graph place read
  (scored.marks true height ((word, cursor), .motion (.motion (.complete [])))).length

/-- A rank tally runs the source graph with its replayed row and leaves the word,
cursor, and catalytic memory intact. The motion model retains the source
graph's control, and the rank uses the saturated count of marked starts. -/
theorem nativeRankTally_graph_runsTo {α C : Type} {ea : α ↪ List Bool}
    (m : ℕ) (F : PairedTimeLayerFamily ea) (a : α) (p : EstimatorParams)
    (rounds N K depth k : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (params : RankTallyParams m) (moves : PairedRowMotion m K)
    (read : Node K → ℕ → ℕ → Dig) (word cursor : ℕ) (memory : C) :
    let tally := nativeRankTally m p rounds N K depth F.dIn k hN hdepth
    let owner := replayRoot rounds depth params.owner
    let graph := SourceTour.graph p rounds N owner moves.left moves.back F a
    let motion := retainedTallyMotion C graph
    let count := nativeSourceBucketCount F a p rounds N owner moves.left moves.back read
      cursor params.place word
    motion.toControl = graph.toControl ∧
      tally.RunsTo params (retainedTallyReply graph params.place read)
        (tally.start params, none) (word, cursor, memory)
        (some (.inl (min k count)), word, cursor, memory) := by
  intro tally owner graph motion count
  refine ⟨rfl, ?_⟩
  have run := SourceTour.scoredTally_guarded_runsTo F a p rounds N K depth
    (RankTallyParams.root rounds depth) (fun _ => moves) (fun _ => read)
    RankTallyParams.place (fun _ => k) (RankTallyParams.root_space rounds depth)
    RankTallyParams.place_space RankTallyParams.place_bound (budget_const k) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.owner).1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.2)
    params (fun _ => true) word cursor
  dsimp only at run
  rw [Tour.guardSteps_true] at run
  refine run.mapState (fun (word, cursor) => (word, cursor, memory)) ?_
  rintro q ⟨word, cursor⟩
  exact ScoreTerminalTour.reply_mapState graph motion (·, memory) params.place
    (fun k s => read k s.1) (transitionReply graph) _ rfl (fun _ _ => rfl) q word cursor

/-- Bound the native tally's saved queries and replies in terms of the normalized
row clock. A motion query also carries the guarded graph's legality certificate,
and a digit query releases credit proportional to the suffix already traversed. -/
theorem nativeRankTally_saved_bounds {α : Type} {ea : α ↪ List Bool}
    (m : ℕ) (F : PairedTimeLayerFamily ea) (p : EstimatorParams)
    (rounds N K depth k : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let tally := nativeRankTally m p rounds N K depth F.dIn k hN hdepth
    ∃ B : ℕ, ∀ (params : RankTallyParams m),
      let owner := replayRoot rounds depth params.owner
      let base := TerminalFrame.stackClock p rounds N owner [] + (encNat (k + 1)).length + 1
      let absolute := B * base + 246 * params.place
      (∀ n ≤ k, (encScoredAnswer K (some (.inl n))).length ≤ absolute) ∧
      ∀ (a : α) (moves : PairedRowMotion m K) (read : Node K → ℕ → ℕ → Dig)
        {z : tally.Z} {askq},
        tally.Saves params z askq → ∀ word cursor : ℕ,
        let motion := SourceTour.graph p rounds N owner moves.left moves.back F a
        (tally.enc z).length + (encScoredQuery K askq).length + 1 ≤ absolute ∧
        (encScoredAnswer K
          (ScoreTerminalTour.reply motion params.place read (transitionReply motion)
            askq (word, cursor)).1).length ≤ absolute ∧
        (∀ {r}, scoredMotionQuery askq = some r →
          r.Normalized ∧ (∀ node i, r = .pre node (.motion i) →
            Legal p rounds N F.dIn owner node ∧ Candidate.motion i ∈ motion.cands node)) ∧
        ∀ {origin offset}, ScoreTerminalTour.digitOffset params.place askq word =
          some (origin, offset) →
          word = 0 ∧ offset ≤ params.place + 4 ∧
          (tally.enc z).length + (encScoredQuery K askq).length + 1 ≤
            330 * (offset + 1) + B * base := by
  intro tally
  obtain ⟨C, bounds⟩ := SourceTour.scoredTally_guarded_saved_bounds F p rounds N K depth
    (RankTallyParams.root (m := m) rounds depth) RankTallyParams.place (fun _ => k)
    (RankTallyParams.root_space rounds depth) RankTallyParams.place_space
    RankTallyParams.place_bound (budget_const k) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.owner).1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.2)
  let d := Nat.card Dig
  refine ⟨30 * C + 18 * d + 1600, ?_⟩
  intro params owner base absolute
  let clock := TerminalFrame.stackClock p rounds N owner [] + 1
  let countBits := (encNat (k + 1)).length
  have room : (30 * C + 18 * d + 1600) * base ≥
      30 * (C * clock) + 18 * d + 4 * countBits + 1600 := by
    have hclock : clock ≤ base := by dsimp only [clock, base]; omega
    have hcount : countBits ≤ base := by dsimp only [countBits, base]; omega
    have hpos : 0 < base := by dsimp only [base]; omega
    have hc := Nat.mul_le_mul_left (30 * C) hclock
    have hd := Nat.le_mul_of_pos_right (18 * d) hpos
    have hb := Nat.mul_le_mul_left 4 hcount
    have hs := Nat.mul_le_mul_left 1600 (Nat.succ_le_of_lt hpos)
    rw [Nat.mul_one] at hs
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 30]
    simp only [Nat.mul_assoc] at hc
    omega
  have countSize : (encNat k).length ≤ countBits :=
    Turing.MultiTapeTM.length_encNat_mono (Nat.le_succ _)
  constructor
  · intro n hn
    simp only [encScoredAnswer, ScoreTerminalTour.encAnswer, encOption_some, List.length_cons,
      length_encSum, Sum.elim_inl]
    have := (Turing.MultiTapeTM.length_encNat_mono hn).trans countSize
    dsimp only [absolute]
    omega
  intro a moves read z askq hsave word cursor motion
  let accept : ℕ × Node K → Bool := fun _ => true
  have hg : motion = motion.guardSteps accept := (Tour.guardSteps_true motion).symm
  obtain ⟨frame, reply, route, digit⟩ := (bounds a params).2 moves read accept hsave word cursor
  have hreply : (encScoredAnswer K
      (ScoreTerminalTour.reply (motion.guardSteps accept) params.place read
        (transitionReply (motion.guardSteps accept)) askq (word, cursor)).1).length ≤
      absolute := by
    change _ ≤ max (5 + 4 * (C * clock) + 2 * (20 * (params.place + 6) + d) + 2)
      ((encNat k).length + 2) at reply
    apply reply.trans (max_le ?_ ?_) <;> dsimp only [absolute] <;> omega
  refine ⟨?_, ?_, route, ?_⟩
  · change (tally.enc z).length + (encScoredQuery K askq).length + 1 ≤
      30 + 4 * countBits +
      6 * (5 + 4 * (C * clock) + 2 * (20 * (params.place + 6) + d)) +
      3 * (5 + 2 * (C * clock) + 2 * (params.place + 11 + d)) at frame
    dsimp only [absolute]
    omega
  · rw [hg]
    exact hreply
  · intro origin offset found
    obtain ⟨clear, offsetLe, charge⟩ := digit found
    change (tally.enc z).length + (encScoredQuery K askq).length + 1 ≤
      330 * (offset + 1) + (24 * (C * clock) + 18 * d + 4 * countBits) at charge
    exact ⟨clear, offsetLe, by omega⟩

/-- Instantiate the scored walk tally with the replayed row and the capped rank precision. The
cap for the count is the requested order statistic. -/
noncomputable def nativeWalkRankTally (m : ℕ) (p : EstimatorParams)
    (rounds N capacity K depth ports k : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :=
  scoredWalkTallyProc p rounds N capacity K depth (RankTallyParams.root (m := m) rounds depth)
    RankTallyParams.place (fun _ => k) (RankTallyParams.root_space rounds depth)
    RankTallyParams.place_space RankTallyParams.place_bound (budget_const k) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.owner).1)
    (fun x => let ⟨_, group, _⟩ := replayRoot_valid rounds depth x.owner; group)
    (fun x => let ⟨_, _, kind⟩ := replayRoot_valid rounds depth x.owner; kind) ports

/-- Carry catalytic memory through the walk contour. It is independent of the walk control and
the digit-address calculation. -/
def walkTallyMotion {K : ℕ} (C : Type)
    (walk : Tour ℕ (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K))) :
    Tour (ℕ × C) (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K)) :=
  { toControl := walk.toControl
    step := fun (state, node) =>
      (walk.step (state.1, node)).map fun (target, next) => ((target, state.2), next)
    pre := fun (state, node) i =>
      (walk.pre (state.1, node) i).map fun (target, prev) => ((target, state.2), prev) }

/-- Carrying catalytic memory leaves the native walk's start-port marks intact. -/
theorem walkTallyMotion_walkGraph_mark {α C : Type} {ea : α ↪ List Bool} {m K : ℕ}
    (p : EstimatorParams) (rounds N : ℕ) (owner : Context m) (capacity : ℕ)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (F : PairedTimeLayerFamily ea) (a : α) :
    (walkTallyMotion C (walkGraph p rounds N owner capacity keep exposed moves F a)).mark =
      walkMark :=
  walkControl_mark p rounds N owner capacity F.dIn

/-- Interpret the walk and digit requests of a scored walk tally by the walk reply `move`,
carrying the catalytic register through each reply. -/
noncomputable def walkTallyReply {C : Type} {K : ℕ}
    (walk : Tour ℕ (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K)))
    (place : ℕ) (read : WalkState K → ℕ → ℕ → Dig)
    (move : WalkRequest K → ℕ → Option (ℕ ⊕ WalkState K) × ℕ) :
    ScoreTerminalTour.Request (WalkState K) (WalkIndex K) → (ℕ × ℕ × C) →
      ScoreTerminalTour.Answer (WalkState K) × ℕ × ℕ × C :=
  ScoreTerminalTour.reply (walkTallyMotion C walk) place (fun node s => read node s.1)
    (fun q state => (move q state.1).map id (fun target => (target, state.2)))

/-- A walk rank tally runs the walk contour of its replayed row and leaves the word, cursor,
and catalytic memory intact. The memory-carrying motion keeps the walk control, and the rank
uses the saturated walk bucket count. -/
theorem nativeWalkRankTally_runsTo {α C : Type} {ea : α ↪ List Bool}
    (m : ℕ) (F : PairedTimeLayerFamily ea) (a : α) (p : EstimatorParams)
    (rounds N capacity K depth k : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (params : RankTallyParams m) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (moves : PairedRowMotion m K)
    (read : WalkState K → ℕ → ℕ → Dig) (word cursor : ℕ) (memory : C) :
    let tally := nativeWalkRankTally m p rounds N capacity K depth F.dIn k hN hdepth
    let owner := replayRoot rounds depth params.owner
    let walk := walkGraph p rounds N owner capacity keep exposed moves F a
    let move := walkGraphReply p rounds N owner capacity keep exposed moves F a
    let count := nativeWalkBucketCount F a p rounds N owner capacity keep exposed moves read
      cursor params.place word
    (walkTallyMotion C walk).toControl = walk.toControl ∧
      tally.RunsTo params (walkTallyReply walk params.place read move)
        (tally.start params, none) (word, cursor, memory)
        (some (.inl (min k count)), word, cursor, memory) := by
  intro tally owner walk move count
  refine ⟨rfl, ?_⟩
  have run := scoredWalkTally_runsTo p rounds N capacity F a K depth
    (RankTallyParams.root rounds depth) (fun _ => read)
    RankTallyParams.place (fun _ => k) (RankTallyParams.root_space rounds depth)
    RankTallyParams.place_space RankTallyParams.place_bound (budget_const k) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.owner).1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.2)
    params keep exposed moves word cursor
  refine run.mapState (fun (word, cursor) => (word, cursor, memory)) ?_
  rintro q ⟨word, cursor⟩
  exact ScoreTerminalTour.reply_mapState walk (walkTallyMotion C walk) (·, memory) params.place
    (fun k s => read k s.1) move _ rfl (fun _ _ => rfl) q word cursor

/-- Bound the walk rank tally's saved queries and replies in terms of the normalized row clock.
A decoded walk request is posed at a legal walk state, with one of its candidates for a probe,
and a digit query releases credit proportional to the suffix already traversed. -/
theorem nativeWalkRankTally_saved_bounds {α : Type} {ea : α ↪ List Bool}
    (m : ℕ) (F : PairedTimeLayerFamily ea) (p : EstimatorParams)
    (rounds N capacity K depth k : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let tally := nativeWalkRankTally m p rounds N capacity K depth F.dIn k hN hdepth
    ∃ B : ℕ, ∀ (params : RankTallyParams m),
      let owner := replayRoot rounds depth params.owner
      let base := TerminalFrame.stackClock p rounds N owner [] + (encNat (k + 1)).length + 1
      let absolute := B * base + 246 * params.place
      (∀ n ≤ k, (encScoredWalkAnswer K (some (.inl n))).length ≤ absolute) ∧
      ∀ (a : α) (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
        (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
        {z : tally.Z} {askq},
        tally.Saves params z askq → ∀ word cursor : ℕ,
        let walk := walkGraph p rounds N owner capacity keep exposed moves F a
        (tally.enc z).length + (encScoredWalkQuery K askq).length + 1 ≤ absolute ∧
        (encScoredWalkAnswer K
          (ScoreTerminalTour.reply walk params.place read
            (walkGraphReply p rounds N owner capacity keep exposed moves F a)
            askq (word, cursor)).1).length ≤ absolute ∧
        (∀ {r}, scoredWalkQuery askq = some r →
          (∃ s, WalkLegal p rounds N owner capacity F.dIn s ∧
            (r = .step s ∨ ∃ i ∈ walk.cands s, r = .back s i)) ∧
          (∃ frame, (walkControl p rounds N owner capacity F.dIn).Saves
            (WalkLegal p rounds N owner capacity F.dIn) k frame r) ∧
          (tally.enc z).length + (encScoredWalkQuery K askq).length + 1 ≤
            55 + 4 * (encNat (k + 1)).length + 4 * (encWalkRequest K r).length) ∧
        ∀ {origin offset}, ScoreTerminalTour.digitOffset params.place askq word =
          some (origin, offset) →
          word = 0 ∧ (∃ i : Fin K, origin = .node (.select (.start i))) ∧
          offset ≤ params.place + 4 ∧
          (tally.enc z).length + (encScoredWalkQuery K askq).length + 1 ≤
            330 * (offset + 1) + 24 * (8 * K + 30) + 18 * Nat.card Dig +
              4 * (encNat (k + 1)).length := by
  intro tally
  obtain ⟨C, bounds⟩ := scoredWalkTally_saved_bounds p rounds N capacity F K depth
    (RankTallyParams.root (m := m) rounds depth) RankTallyParams.place (fun _ => k)
    (RankTallyParams.root_space rounds depth) RankTallyParams.place_space
    RankTallyParams.place_bound (budget_const k) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.owner).1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.1)
    (fun x => (replayRoot_valid rounds depth x.owner).2.2)
  let d := Nat.card Dig
  refine ⟨30 * C + 18 * d + 1600, ?_⟩
  intro params owner base absolute
  let clock := TerminalFrame.stackClock p rounds N owner [] + 1
  let countBits := (encNat (k + 1)).length
  have room : (30 * C + 18 * d + 1600) * base ≥
      30 * (C * clock) + 18 * d + 4 * countBits + 1600 := by
    have hclock : clock ≤ base := by dsimp only [clock, base]; omega
    have hcount : countBits ≤ base := by dsimp only [countBits, base]; omega
    have hpos : 0 < base := by dsimp only [base]; omega
    have hc := Nat.mul_le_mul_left (30 * C) hclock
    have hd := Nat.le_mul_of_pos_right (18 * d) hpos
    have hb := Nat.mul_le_mul_left 4 hcount
    have hs := Nat.mul_le_mul_left 1600 (Nat.succ_le_of_lt hpos)
    rw [Nat.mul_one] at hs
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 30]
    simp only [Nat.mul_assoc] at hc
    omega
  have countSize : (encNat k).length ≤ countBits :=
    Turing.MultiTapeTM.length_encNat_mono (Nat.le_succ _)
  constructor
  · intro n hn
    simp only [encScoredWalkAnswer, ScoreTerminalTour.encAnswer, encOption_some,
      List.length_cons, length_encSum, Sum.elim_inl]
    have := (Turing.MultiTapeTM.length_encNat_mono hn).trans countSize
    dsimp only [absolute]
    omega
  intro a keep exposed moves read z askq hsave word cursor walk
  obtain ⟨frame, reply, route, digit⟩ :=
    (bounds a params).2 keep exposed moves read hsave word cursor
  refine ⟨?_, ?_, route, ?_⟩
  · change (tally.enc z).length + (encScoredWalkQuery K askq).length + 1 ≤
      30 + 4 * countBits +
      6 * (5 + 4 * (C * clock) + 2 * (20 * (params.place + 6) + d)) +
      3 * (5 + 2 * (C * clock) + 2 * (params.place + 11 + d)) at frame
    dsimp only [absolute]
    omega
  · change _ ≤ max (5 + 4 * (C * clock) + 2 * (20 * (params.place + 6) + d) + 2)
      ((encNat k).length + 2) at reply
    apply reply.trans (max_le ?_ ?_) <;> dsimp only [absolute] <;> omega
  · intro origin offset found
    obtain ⟨clear, port, offsetLe, charge⟩ := digit found
    change (tally.enc z).length + (encScoredWalkQuery K askq).length + 1 ≤
      330 * (offset + 1) + (24 * (8 * K + 30) + 18 * Nat.card Dig + 4 * countBits) at charge
    exact ⟨clear, port, offsetLe, by omega⟩

variable {α RPar C : Type} {ea : α ↪ List Bool} {encRPar : RPar ↪ List Bool}
  (ec : C ↪ List Bool) (e : NumExpr RowOutputInput) {m K : ℕ}
  (F : PairedTimeLayerFamily ea)
  (row : ProcSystem ea encRPar (RowOutputStack.encRequest e K)
    (OrdinalStack.encReply K) (encPair encNat ec))
  (replayRow : RPar → Context m)
  (hcontext : ComputableInSpace replayRow encRPar encContext fun x => (encRPar x).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K)
    (ScoreStack.encReply K) m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
      (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision k : ℕ)
  (cap : α → ℕ) (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)

local notation "nativeTally" => nativeRankTally m p rounds N K depth F.dIn k hN hdepth

/-- The scored row and its bounded retained-source tally execute on the same stack.
When supplied, the unit-score node is used by score-row digit callbacks. -/
noncomputable def nativeScoredRow (unitScore : Option e.ScheduledNode := none) :=
  scoredTallyRowSystem ec e row replayRow hcontext RankTallyParams.place
    RankTallyParams.place_space p capacity N classify θ b precision nativeTally
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place_bound
    RankTallyParams.scope unitScore

local notation "nativeRowWith" node:max =>
  nativeScoredRow (K := K) ec e F row replayRow hcontext p rounds capacity N depth hN hdepth
    classify θ b precision k cap hcap node

local notation "nativeRow" => nativeRowWith none

local notation "nativeRoot" => replayRow ∘ Prod.fst ∘ Prod.snd
local notation "nativeRootSpace" =>
  scoredRowRoot_space (K := K) (encTallyParams := ScoreTerminalTour.RoutedTally.encParams
    (encRankTallyParams (m := m)) (encNode K) (encCandidate K)) replayRow hcontext

local notation "nativeWalkRaw" =>
  nativeWalkRankTally m p rounds N capacity K depth F.dIn k hN hdepth

section WalkRank

variable (unitScore : Option e.ScheduledNode)

local notation "nativeWalkRow" => nativeRowWith unitScore

local notation "nativeWalkOrdinary" =>
  walkTallyOrdinary e ec F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore

/-- The native walk controllers before the scored-motion redirect. -/
noncomputable def nativeWalkRankBase :=
  walkTallyBase e ec F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore

local notation "nativeWalkBase" =>
  nativeWalkRankBase ec e F row replayRow hcontext forward p rounds capacity N depth
    hN hdepth classify θ b precision k cap hcap unitScore

local notation "nativeWalkForwarding" =>
  walkTallyEvaluator_walkForwarding e ec F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore

local notation "nativeWalkExposure" =>
  routedRetainedPortExposureProc capacity K classify θ b precision
local notation "nativeWalkContext" => (nativeRoot ∘ Prod.fst ∘ Prod.fst)
local notation "nativeWalkContextSpace" => walkTallyReplayContext_space e nativeRoot nativeRootSpace
local notation "nativeWalkSite" => (Prod.snd ∘ Prod.snd ∘ Prod.fst)
local notation "nativeWalkSiteSpace" => walkTallyMotionSite_space e
local notation "nativeOrdinalSpace" => walkTallyOrdinalCall_space e

/-- The controller kind for a native forward or backward walk selector. -/
def nativeWalkRankSelectorKind (direction : Bool) : (nativeWalkBase).κ :=
  walkSelectorKind nativeWalkOrdinary nativeWalkContext nativeWalkContextSpace nativeWalkSite
    nativeWalkSiteSpace (walkTallyOrdinalCall e) nativeOrdinalSpace walkTallyOrdinalReply
    walkTallyOrdinalReply_space nativeWalkExposure p rounds capacity N depth F hN hdepth direction

/-- The selector reads its contour root from the waiting walk frames. -/
def nativeWalkRankSelectorRoot (waiting : List (nativeWalkBase).Frame) (a : α) : Context m :=
  walkEvaluatorRoot nativeWalkOrdinary nativeWalkContext nativeWalkContextSpace nativeWalkSite
    nativeWalkSiteSpace (walkTallyOrdinalCall e) nativeOrdinalSpace walkTallyOrdinalReply
    walkTallyOrdinalReply_space nativeWalkExposure p rounds capacity N depth F hN hdepth waiting a

/-- The native walk leaf computes a local graph move and restores the word and
catalyst. Its contour root is the one read by the native selector. -/
theorem nativeWalkRankBase_local (r : WalkRequest K) (waiting : List (nativeWalkBase).Frame)
    (a : α) (word cursor : ℕ) (memory : C) (localMove : walkNeedsSelection r = false)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K) :
    let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore waiting a
    let answer := walkGraphReply p rounds N root capacity keep exposed motion F a r cursor
    (nativeWalkBase).kind (.inr (.inl r)) = none ∧
      (nativeWalkBase).leaf ((((.inr (.inl r), waiting), word, cursor, memory), a)) =
        (.inr answer.1, word, answer.2, memory) := by
  exact walkEvaluator_local nativeWalkOrdinary nativeWalkContext nativeWalkContextSpace
    nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e) nativeOrdinalSpace
    walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure p rounds capacity
    N depth F hN hdepth keep exposed motion r waiting a word cursor memory localMove

/-- The native selector computes one `walkGraphReply` when its retention, exposure
and paired-motion requests receive the replies of their respective models. -/
theorem nativeWalkRankSelector_runsTo (r : WalkRequest K) (waiting : List (nativeWalkBase).Frame)
    (a : α) (word cursor : ℕ) (memory : C) (selected : walkNeedsSelection r = true)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K)
    (reply : Call (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
      StackReply (WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K) K × ℕ × ℕ × C)
    (oracle : WalkCall (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
      WalkTallyTopReply K × ℕ × ℕ × C) :
    let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore waiting a
    let entry : WalkCall (WalkTallyRequest e K) K := .inr (.inl r)
    let tag := nativeWalkRankSelectorKind ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      (walkForwardRoute r)
    let proc := (nativeWalkBase).proc tag
    let params := (nativeWalkBase).par ((entry, waiting), a)
    let out := walkGraphReply p rounds N root capacity keep exposed motion F a r cursor
    (∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) →
    (∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := WalkTallyRequest e K)
        (B := WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K)
        (transitionReply (SourceTour.graph p rounds N root motion.left motion.back F a))
        (.inr (.inl q)) live) →
    (∀ s, walkSelectionState r = some s → ∀ lag x,
      WalkLookup p rounds N root capacity keep (walkTallyOrdinalCall e) walkTallyOrdinalReply
        reply s lag word x memory) →
    (∀ s, walkSelectionState r = some s → ∀ x,
      WalkExposure p rounds N root exposed (walkTallyOrdinalCall e) walkTallyOrdinalReply
        nativeWalkExposure reply s word x memory) →
    (nativeWalkBase).kind entry = some tag ∧
      proc.RunsTo params oracle (proc.start params, none) (word, cursor, memory)
        (.inr out.1, word, out.2, memory) := by
  intro root entry tag proc params out answers moves lookup exposure
  have found := walkEvaluator_selector_kind nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth r selected
  exact ⟨found, walkEvaluator_selector_graph_runsTo nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth r (walkForwardRoute r) waiting a keep exposed motion
    reply oracle word cursor memory found answers moves lookup exposure⟩

/-- A saved walk selector request with its geometric scope and frame allowance.
The movement case leaves the charge to the selected product route. -/
inductive NativeWalkSelectorChild (e : NumExpr RowOutputInput) {m K : ℕ}
    (p : EstimatorParams) (rounds capacity N precision : ℕ) (root : Context m)
    (request : WalkRequest K) (next : WalkCall (WalkTallyRequest e K) K)
    (entryCharge coefficient charge : ℕ) : Prop
  /-- A product or local motion request on the underlying row. -/
  | motion (q : Query K) (call : next = .inl (.inr (.inl q)))
  /-- The selector looks up a retained ordinal in an admitted producing group. -/
  | ordinal (ready : State K) (owner : Context m) (q : KeptVisitInput)
      (address : Option TerminalFrame.OrdinalRequest) (lag : ℕ)
      (selected : walkSelectionState request = some ready)
      (replayed : TerminalFrame.replay p rounds N root (ready.records.map SourceRecord.terminal) =
        some owner)
      (row : (ready.selectionContext owner).query = some q)
      (call : next = .inl (.inl (walkTallyOrdinalCall e (.inr (.inl address)))))
      (lagLe : lag ≤ q.producingGroup)
      (valid : address = none ∨ ∃ i, address = some ⟨lag, i⟩ ∧
        ((⟨lag, i⟩ : TerminalFrame.OrdinalRequest).replay q).validCandidate
          m p.walk capacity N = true)
      (paid : charge ≤ entryCharge + coefficient * Cslib.RowCompression.dyadicSlack
        (groups q.budget) (q.producingGroup - lag))
  /-- At a start port, the retained row's exposure check reads a bounded operand. -/
  | exposure (source : RetainedScoreRequest) (lag : ℕ)
      (call : next =
        .inl (.inl (walkTallyOrdinalCall e (exposureRequest (retainedScoreRoute source)))))
      (lagLe : ∀ q ∈ (walkSelectionState request).bind (State.selectionQuery p rounds N root),
        lag ≤ q.producingGroup)
      (start : ∃ ready, walkSelectionState request = some ready ∧ ready.records = [])
      (paid :
        let query := (walkSelectionState request).bind (State.selectionQuery p rounds N root)
        RetainedPortBound capacity precision false (query.getD ⟨0, 0, 0⟩).ordinal
          (entryCharge + coefficient * query.elim 1 (fun q =>
            Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag)))
          charge source)

/-- Translating the frame encoding preserves the selected row and operand. It
suffices to pay the translated charge at each positive group slack. -/
theorem NativeWalkSelectorChild.translate_charge
    {request : WalkRequest K} {next : WalkCall (WalkTallyRequest e K) K} {root : Context m}
    {oldEntry oldCoefficient oldCharge entryCharge coefficient charge : ℕ}
    (h : NativeWalkSelectorChild e p rounds capacity N precision root request next
      oldEntry oldCoefficient oldCharge)
    (pay : ∀ slack, 0 < slack → oldCharge ≤ oldEntry + oldCoefficient * slack →
      charge ≤ entryCharge + coefficient * slack) :
    NativeWalkSelectorChild e p rounds capacity N precision root request next
      entryCharge coefficient charge := by
  cases h with
  | motion q call => exact .motion q call
  | ordinal ready owner q address lag selected replayed row call lagLe valid paid =>
    exact .ordinal ready owner q address lag selected replayed row call lagLe valid
      (pay _ (Cslib.RowCompression.dyadicSlack_pos _ _) paid)
  | exposure source lag call lagLe start paid =>
    refine .exposure source lag call lagLe start (scoredPortBound_transport paid ?_)
    apply pay
    generalize (walkSelectionState request).bind (State.selectionQuery p rounds N root) = query
    cases query
    · exact Nat.zero_lt_one
    · exact Cslib.RowCompression.dyadicSlack_pos _ _

/-- A saved native selector sends a motion request, a retained-ordinal query in
its replayed group, or an arithmetic operand of the exposure check. The scan's
dyadic slack pays for its saved frame and child request. -/
theorem nativeWalkRankSelector_saves :
    let P := nativeWalkBase
    ∃ B : ℕ, ∀ (request : WalkRequest K) (waiting : List P.Frame) (a : α)
        (_selected : walkNeedsSelection request = true),
      let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore waiting a
      let entry : WalkCall (WalkTallyRequest e K) K := .inr (.inl request)
      let direction := walkForwardRoute request
      let kind := nativeWalkRankSelectorKind ec e F row replayRow hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore direction
      let params := P.par ((entry, waiting), a)
      let query := (walkSelectionState request).bind (State.selectionQuery p rounds N root)
      (∀ q ∈ query, q.producingGroup < groups q.budget) →
      ∀ {z : (P.proc kind).Z} {next : WalkCall (WalkTallyRequest e K) K},
      (P.proc kind).Saves params z next →
      let encoded := encWalkTallyTopCall e K
      let charge := (P.encFrame (entry, some ⟨kind, z⟩)).length + 1 + 2 * (encoded next).length
      NativeWalkSelectorChild e p rounds capacity N precision root request next
        (2 * (encoded entry).length) B charge := by
  intro P
  obtain ⟨B, bound⟩ := walkEvaluator_selector_ordinal_charge nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth
  obtain ⟨E, exposureBound⟩ :=
    routedRetainedPortExposureProc_saves capacity K classify θ b precision
  refine ⟨B * E + B, ?_⟩
  intro request waiting a selected root entry direction kind params query valid z next saved
    encoded charge
  by_cases motion : ∃ q : Query K, next = .inl (.inr (.inl q))
  · obtain ⟨q, call⟩ := motion
    exact .motion q call
  have found := walkEvaluator_selector_kind nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth request selected
  have lookup := walkEvaluator_selector_query nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth request waiting a direction found
  let internal := if direction then params.forwardSelector.bind WalkForward.query
    else params.inverseSelector.bind WalkInverse.query
  have selectedQuery : internal = query := lookup
  have validInternal : ∀ q ∈ internal, q.producingGroup < groups q.budget := by
    rw [selectedQuery]
    exact valid
  rcases bound direction saved (fun q eq => motion ⟨q, eq⟩) validInternal with
    ⟨q, r, lag, queryEq, tag, lagLe, route, paid⟩ |
    ⟨lag, localState, r, exposure, tag, lagLe, ⟨ready, readyEq, empty⟩, paid⟩
  · have chosen : query = some q := selectedQuery.symm.trans queryEq
    obtain ⟨ready, selection, hq⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨owner, replayed, row⟩ := Option.bind_eq_some_iff.mp hq
    refine .ordinal ready owner q r lag selection replayed row tag lagLe route ?_
    exact paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) _)
  · change (nativeWalkExposure).Saves (readyPort internal) localState r at exposure
    obtain ⟨source, rfl, portBound⟩ := exposureBound exposure
    have readyLookup := walkEvaluator_selector_ready nativeWalkOrdinary nativeWalkContext
      nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
      nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
      p rounds capacity N depth F hN hdepth request waiting a direction found
    have readySelected : walkSelectionState request = some ready := readyLookup.symm.trans readyEq
    change ∀ q ∈ internal, lag ≤ q.producingGroup at lagLe
    rw [selectedQuery] at lagLe
    refine .exposure source lag tag lagLe ⟨ready, readySelected, empty⟩ ?_
    change RetainedPortBound capacity precision false (internal.getD ⟨0, 0, 0⟩).ordinal _ _ _
      at portBound
    rw [selectedQuery] at portBound
    apply scoredPortBound_transport portBound
    intro small
    let slack := query.elim 1 (fun row =>
      Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag))
    have positive : 0 < slack := by
      unfold slack
      cases query
      · exact Nat.zero_lt_one
      · exact Cslib.RowCompression.dyadicSlack_pos _ _
    let req := exposureRequest (retainedScoreRoute (K := K) source)
    let used := (nativeWalkExposure).enc localState |>.length
    let exposureCharge := used + 2 * (OrdinalStack.encRequest K req).length + 1
    change exposureCharge ≤ E at small
    change charge ≤ 2 * (encoded entry).length + B * exposureCharge +
      B * internal.elim 1 (fun row =>
        Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)) at paid
    rw [selectedQuery] at paid
    have payExposure : B * exposureCharge ≤ B * E * slack :=
      (Nat.mul_le_mul_left B small).trans (Nat.le_mul_of_pos_right _ positive)
    have pay : B * exposureCharge + B * slack ≤ (B * E + B) * slack := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right payExposure _
    exact (by simpa only [Nat.add_assoc] using paid :
      charge ≤ 2 * (encoded entry).length + (B * exposureCharge + B * slack)).trans
      (Nat.add_le_add_left pay _)

/-- The guarded product controller of the native walk host. -/
def nativeWalkRankProductKind (undo : Option (Fin K)) : (nativeWalkBase).κ :=
  walkProductKind nativeWalkOrdinary nativeWalkContext nativeWalkContextSpace nativeWalkSite
    nativeWalkSiteSpace (walkTallyOrdinalCall e) nativeOrdinalSpace walkTallyOrdinalReply
    walkTallyOrdinalReply_space nativeWalkExposure p rounds capacity N depth F hN hdepth undo

/-- A native moving product runs its checked child and translates its reply.
The controller retains only its phase and the product request while it waits. -/
theorem nativeWalkRankProduct_controller :
    ∃ B : ℕ, ∀ (undo : Option (Fin K))
      (waiting : List (nativeWalkBase).Frame) (a : α)
      (oracle : WalkCall (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
        WalkTallyTopReply K × ℕ × ℕ × C) (live : ℕ × ℕ × C) ,
    let P := nativeWalkBase
    let entry : WalkCall (WalkTallyRequest e K) K := .inl (productCall (undo.elim .left .undo))
    let tag := nativeWalkRankProductKind ec e F row replayRow hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision k cap hcap unitScore undo
    let params := P.par ((entry, waiting), a)
    let proc := P.proc tag
    let checked := productRowInput p rounds N depth (undo.elim .left .undo) params.motionSite
    let answer := checked.elim (.inl (productReply (.inr (.inl false))), live) fun child =>
      (oracle (.inr (.inr (childContourCommand child))) live).map (walkProductReply undo) id
    P.kind entry = some tag ∧
      proc.RunsTo params oracle (proc.start params, none) live answer ∧
      ∀ {z : proc.Z} {next}, proc.Saves params z next →
        ∃ child, checked = some child ∧ next = .inr (.inr (childContourCommand child)) ∧
          (P.encFrame (entry, some ⟨tag, z⟩)).length + 1 +
            2 * (encWalkTallyTopCall e K next).length ≤ B := by
  obtain ⟨B, charge⟩ := walkEvaluator_product_charge nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth
  refine ⟨B, ?_⟩
  intro undo waiting a oracle live P entry tag params proc checked answer
  have kind := walkEvaluator_product_kind nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth undo
  have run := walkEvaluator_product_runsTo nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth undo waiting a oracle live
  exact ⟨kind, run, fun saved => charge (undo := undo) saved⟩

/-- The guarded contour controller on the native walk host. -/
def nativeWalkRankContourKind : (nativeWalkBase).κ :=
  walkContourKind nativeWalkOrdinary nativeWalkContext nativeWalkContextSpace nativeWalkSite
    nativeWalkSiteSpace (walkTallyOrdinalCall e) nativeOrdinalSpace walkTallyOrdinalReply
    walkTallyOrdinalReply_space nativeWalkExposure p rounds capacity N depth F hN hdepth

/-- A raw contour execution uses the native host's recovered row. Each
suspension exposes a legal walk request from that same contour. -/
theorem nativeWalkRankContour_controller (cmd : ContourCommand K)
    (waiting : List (nativeWalkBase).Frame) (a : α)
    (reply : WalkRequest K → ℕ → Option (ℕ ⊕ WalkState K) × ℕ)
    (oracle : WalkCall (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
      WalkTallyTopReply K × ℕ × ℕ × C)
    (word cursor : ℕ) (memory : C) (out : Option (ℕ ⊕ WalkState K) × ℕ) :
    let P := nativeWalkBase
    let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore waiting a
    let entry : WalkCall (WalkTallyRequest e K) K := .inr (.inr cmd)
    let params := P.par ((entry, waiting), a)
    let tag := nativeWalkRankContourKind ec e F row replayRow hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    let proc := P.proc tag
    let contour := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let args := params.contour
    (∀ q w x mem, oracle (.inr (.inl q)) (w, x, mem) =
      (reply q x).map Sum.inr (fun y => (w, y, mem))) →
    contour.RunsTo args reply (contour.start args, none) cursor out →
    P.kind entry = some tag ∧
      proc.RunsTo params oracle (proc.start params, none)
        (word, cursor, memory) (.inr out.1, word, out.2, memory) ∧
      ∀ {z : proc.Z} {next}, proc.Saves params z next →
        ∃ q frame, next = .inr (.inl q) ∧
          (walkControl p rounds N root capacity F.dIn).Saves
            (WalkLegal p rounds N root capacity F.dIn) cmd.cap frame q := by
  intro P root entry params tag proc contour args answers raw
  have kind := walkEvaluator_contour_kind nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth cmd
  have projected := walkEvaluator_contour_runsTo nativeWalkOrdinary nativeWalkContext
    nativeWalkContextSpace nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e)
    nativeOrdinalSpace walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure
    p rounds capacity N depth F hN hdepth cmd waiting a reply oracle answers word cursor memory
    out raw
  refine ⟨kind, projected, ?_⟩
  exact walkEvaluator_contour_saved nativeWalkOrdinary nativeWalkContext nativeWalkContextSpace
    nativeWalkSite nativeWalkSiteSpace (walkTallyOrdinalCall e) nativeOrdinalSpace
    walkTallyOrdinalReply walkTallyOrdinalReply_space nativeWalkExposure p rounds capacity N depth
    F hN hdepth cmd waiting a

/-- The native walk tally runs beside the scored row system, with the input precision roof
and the replayed row and precision recovered by the native rank parameters.
Score rows read the scheduled unit-score node when supplied. -/
noncomputable def nativeWalkRankEvaluator :=
  walkTallyEvaluator e ec F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore

local notation "nativeWalkSystem" =>
  nativeWalkRankEvaluator ec e F row replayRow hcontext forward p rounds capacity N depth
    hN hdepth classify θ b precision k cap hcap unitScore

/-- The native tally reads its replayed row and bounded precision from the installed entry. -/
noncomputable def nativeWalkRankParams (waiting : List (nativeWalkSystem).Frame)
    (a : α) : RankTallyParams m :=
  walkTallyParams e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds capacity N depth
    hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope
    unitScore waiting a

/-- The immediate rank marker selects the native walk tally's digit place, capped by the
precision roof of the input. -/
theorem nativeWalkRankParams_place_of_marker (waiting : List (nativeWalkSystem).Frame)
    (a : α) (t : ℕ) :
    let marker : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inl (some t))))
    (nativeWalkRankParams ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore ((marker, none) :: waiting) a).place =
      min t (cap a) := by
  exact walkTallyParams_place_of_marker e ec F nativeWalkRow nativeRoot nativeRootSpace forward p
    rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope
    unitScore waiting a t RankTallyParams.scope_place

/-- Recover the numeric address for a score probe from the native host history. -/
noncomputable def nativeWalkRankNumericEntry (x : List (nativeWalkSystem).Frame × α) :
    Option (RowOutputStack.NumericEntry e) :=
  walkTallyNumericEntry e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore x

local notation "nativeNumericEntry" => nativeWalkRankNumericEntry ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore

/-- Recovering the native score's numeric entry uses the host trace and input registers. -/
theorem nativeWalkRankNumericEntry_space :
    let enc := encList (nativeWalkSystem).encFrame
    ComputableInSpace nativeNumericEntry (encPair enc ea)
      (encOption (RowOutputStack.encNumericEntry e))
      fun x => (enc x.1).length + (ea x.2).length.log2 :=
  walkTallyNumericEntry_space e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore

/-- The native walk tally with its guarded relative port scheduler. -/
@[expose] noncomputable def nativeRelativeWalkRankEvaluator (numericCap : α → ℕ)
    (numericCap_space : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2) :=
  RowOutputStack.PortSchedule.system (nativeWalkSystem) (walkPortScheduleProtocol e) e
    (NormalizedMoments.compatibleCapacity capacity 1 0) numericCap numericCap_space
    nativeNumericEntry
    (nativeWalkRankNumericEntry_space ec e F row replayRow hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision k cap hcap unitScore)

/-- Run both rank passes over the walk tally with a relative port schedule.
The rank's precision markers remain ordinary walk requests. -/
noncomputable abbrev withNativeRelativeWalkRank (numericCap : α → ℕ)
    (numericCap_space : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2) :=
  let terminal := nativeRelativeWalkRankEvaluator ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCap_space
  let protocol := (walkTallyRankProtocol e K).liftRequests
    (NumExpr.ScopedSchedule.encRootedOperand e)
  ScoreStack.BucketRank.routedSystem protocol terminal k cap hcap

private theorem nativeWalkRankParams_place_of_appended_marker
    (base : List (nativeWalkSystem).Frame) (a : α) (place' : ℕ) (limit : place' ≤ cap a)
    (clean : ∀ f ∈ base, ∀ u, f.1 ≠ walkPassMarker e K u) :
    (nativeWalkRankParams ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore
      (base ++ [(walkPassMarker e K place', none)]) a).place = place' := by
  have replay := walkTallyParams_place_of_appended_marker e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    nativeWalkRaw (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    base a place' RankTallyParams.scope_place clean
  exact replay.trans (RankTallyParams.place_select_initial _ _ limit)

section RelativeRankPass

variable (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)

local notation "relativeTerminal" => nativeRelativeWalkRankEvaluator ec e F row replayRow
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace

local notation "relativeProtocol" =>
  ScoreStack.BucketRank.Protocol.liftRequests (walkTallyRankProtocol e K)
    (NumExpr.ScopedSchedule.encRootedOperand e)

local notation "relativeRanked" =>
  ScoreStack.BucketRank.routedSystem relativeProtocol relativeTerminal k cap hcap

/-- Include an ordinary row call on the native relative rank. -/
abbrev relativeRankRowCall (e : NumExpr RowOutputInput) (q : RowOutputStack.Request e K) :
    ScoreStack.BucketRank.RoutedRequest
      (WalkCall (WalkTallyRequest e K) K ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) :=
  .inl (.inl (.inl (.inl (.inr (.inr (.inr q))))))

/-- Include an ordinal call of the native rank's ordinary row evaluator. -/
abbrev relativeRankOrdinalCall (e : NumExpr RowOutputInput) (q : OrdinalStack.Request K) :
    ScoreStack.BucketRank.RoutedRequest
      (WalkCall (WalkTallyRequest e K) K ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) :=
  relativeRankRowCall e (.inl q)

private def nativeRankWalkHistory (waiting : List (relativeRanked).Frame) (a : α) :
    List (nativeWalkSystem).Frame :=
  let raw := ScoreStack.BucketRank.routedHistory relativeProtocol relativeTerminal k cap hcap
    a waiting
  NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) raw

local notation "rankWalkHistory" =>
  nativeRankWalkHistory ec e F row replayRow hcontext forward p rounds capacity N depth hN hdepth
    classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "rankScoreOrdinary" =>
  withScoredEvaluator ec e F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth

private def nativeRankHostHistory (waiting : List (nativeWalkSystem).Frame) :
    List (rankScoreOrdinary).Frame :=
  let ordinary := nativeWalkOrdinary
  let base := nativeWalkBase
  let idle := walkTallyOrdinalCall e (K := K) (.inr (.inl none))
  let projected := (walkLiftedProjection (m := m) ordinary (walkTallyOrdinalCall e)
    (.inl (.inl idle), base.eraseFrames waiting)).2
  (guestHostTrace rankScoreOrdinary (.inr (.inl .nop)) (.inl idle, projected)).2

local notation "rankHostHistory" =>
  nativeRankHostHistory ec e F row replayRow hcontext forward p rounds capacity N depth hN hdepth
    classify θ b precision k cap hcap unitScore

/-- The native rank projects its waiting scopes onto the shared arithmetic row. -/
noncomputable def nativeRelativeWalkRank_rowHistory (waiting : List (relativeRanked).Frame)
    (a : α) : List row.Frame :=
  let host := rankHostHistory (rankWalkHistory waiting a)
  let score := scoredOrdinaryBaseWaiting ec e F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth host
  score.filterMap fun f => (ScoreStack.rowPart f.1).map (·, none)

private theorem nativeRankHostHistory_selected (request : WalkRequest K) (ready : State K)
    (score : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (waiting : List (nativeWalkSystem).Frame)
    (selected : walkSelectionState request = some ready) :
    let adapter : (nativeWalkSystem).Frame := (walkTallyRequest e score, none)
    let scope := TerminalFrame.scopeRequests K m (ready.records.map SourceRecord.terminal)
    let includeScope (r : ForwardTerminal.Request K) : (rankScoreOrdinary).Frame :=
      (.inl (scoredOrdinalCall (.inr (.inr (.inl (.inl r))))), none)
    rankHostHistory ((.inr (.inl request), none) :: adapter :: waiting) =
      scope.map includeScope ++ rankHostHistory (adapter :: waiting) := by
  intro adapter scope includeScope
  unfold nativeRankHostHistory
  simp only [walkLiftedProjection, ProcSystem.eraseFrames, List.map_cons]
  rw [walkProjection_selection _ _ request ready _ _ selected]
  simp only [guestHostTrace, List.filterMap_append, List.filterMap_map]
  change List.filterMap (some ∘ includeScope) scope ++ _ = _
  rw [List.filterMap_eq_map]
  rfl

/-- Above a waiting scored motion, the selector adds the terminal scopes of its
ready state to the ordinary row history. -/
theorem nativeRelativeWalkRank_rowHistory_selector (a : α) (request : WalkRequest K)
    (ready : State K) (score : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (waiting : List (relativeRanked).Frame) (selected : walkSelectionState request = some ready) :
    let selector : (relativeRanked).Frame := (.inl (.inl (.inr (.inl request))), none)
    let adapter : (relativeRanked).Frame := (.inl (.inl (walkTallyRequest e score)), none)
    let scopes := TerminalFrame.scopeRequests K m (ready.records.map SourceRecord.terminal)
    let toRow (r : ForwardTerminal.Request K) : row.Frame :=
      (.inl (.inr (.inr (.inl (.inl r)))), none)
    let history l := nativeRelativeWalkRank_rowHistory ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace l a
    history (selector :: adapter :: waiting) =
      scopes.map toRow ++ history (adapter :: waiting) := by
  intro selector adapter scopes toRow history
  let rest := rankWalkHistory waiting a
  have older : rankWalkHistory (adapter :: waiting) a =
      (walkTallyRequest e score, none) :: rest := rfl
  have newer : rankWalkHistory (selector :: adapter :: waiting) a =
      (.inr (.inl request), none) :: (walkTallyRequest e score, none) :: rest := rfl
  let toBase (r : ForwardTerminal.Request K) : ScoreStack.StackRequest e K :=
    scoredOrdinalCall (.inr (.inr (.inl (.inl r))))
  let project := scoredOrdinaryBaseWaiting ec e F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth
  have scopeExpanded := nativeRankHostHistory_selected ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    request ready score rest selected
  unfold history nativeRelativeWalkRank_rowHistory
  rw [newer, older, scopeExpanded]
  have framed : (scopes.map (fun r => ((.inl (toBase r), none) : (rankScoreOrdinary).Frame))) =
      (scopes.map toBase).map (fun q => (.inl q, none)) := by
    rw [List.map_map]
    rfl
  rw [framed]
  let older := rankHostHistory ((walkTallyRequest e score, none) :: rest)
  have rows : project ((scopes.map toBase).map (fun q => (.inl q, none)) ++ older) =
      (scopes.map toBase).map (fun q => (q, none)) ++ project older :=
    scoredOrdinaryBaseWaiting_prepend ec e F nativeWalkRow nativeRoot nativeRootSpace forward
      p rounds capacity N depth hN hdepth (scopes.map toBase) older
  change (project ((scopes.map toBase).map (fun q => (.inl q, none)) ++ older)).filterMap _ = _
  rw [rows, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  change scopes.filterMap (some ∘ toRow) ++ _ = _
  rw [List.filterMap_eq_map]

/-- The arithmetic replay retains requests and erases saved local states. -/
theorem nativeRelativeWalkRank_rowHistory_erase (waiting : List (relativeRanked).Frame) (a : α) :
    let history := nativeRelativeWalkRank_rowHistory ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace waiting a
    history.map (fun f => (f.1, none)) = history := by
  intro history
  unfold history nativeRelativeWalkRank_rowHistory
  simp only [List.map_filterMap, Option.map_map]
  rfl

private def relativeRankRowTag (tag : row.κ) : (relativeRanked).κ :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inr (.inr tag)))))))

private theorem relativeRankRow_kind (q : RowOutputStack.Request e K) :
    (relativeRanked).kind (relativeRankRowCall e q) =
      (row.kind q).map (relativeRankRowTag ec e F row replayRow hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
        numericCap numericCapSpace) := by
  let w : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inr (.inr (.inr q))))
  have neq : w ≠ (walkPortScheduleProtocol e).read := by
    simp [w, walkPortScheduleProtocol]
  have regular : RowOutputStack.PortSchedule.entry (walkPortScheduleProtocol e) w = false := by
    unfold RowOutputStack.PortSchedule.entry
    exact decide_eq_false_iff_not.mpr neq
  simp only [relativeRankRowCall, ScoreStack.BucketRank.routedSystem,
    ScoreStack.BucketRank.routedKind, nativeRelativeWalkRankEvaluator,
    RowOutputStack.PortSchedule.system, NumExpr.ScopedSchedule.system,
    RowOutputStack.PortSchedule.kind]
  erw [regular]
  change (((((((row.kind q).map (fun tag => Sum.inr (Sum.inr tag))).map Sum.inl).map
    Sum.inl).map Sum.inl).map Sum.inl).map Sum.inl).map Sum.inl = _
  cases row.kind q <;> rfl

/-- The native relative rank dispatches two ordinal calls to the same controller
whenever their ordinary row requests have the same kind. -/
theorem nativeRelativeWalkRank_kind_ordinal_congr (first second : OrdinalStack.Request K)
    (aligned : row.kind (.inl first) = row.kind (.inl second)) :
    (relativeRanked).kind (relativeRankOrdinalCall e first) =
      (relativeRanked).kind (relativeRankOrdinalCall e second) := by
  change (relativeRanked).kind (relativeRankRowCall e (.inl first)) =
    (relativeRanked).kind (relativeRankRowCall e (.inl second))
  rw [relativeRankRow_kind, relativeRankRow_kind, aligned]

/-- Embed an ordinary row reply in the native rank’s reply language. -/
abbrev relativeRankRowReply {k : ℕ} (r : OrdinalStack.Reply K) :
    ScoreStack.BucketRank.RoutedReply (WalkTallyTopReply K) k :=
  .inr (.inr (.inl (.inl (.inr (.inr r)))))

private theorem relativeRankRow_again (a : α) (q : RowOutputStack.Request e K)
    (waiting : List (relativeRanked).Frame) (tag : row.κ)
    (saved : Option (row.proc tag).Z) (answer : Option (OrdinalStack.Reply K)) :
    let T := relativeRanked
    let rankTag := relativeRankRowTag ec e F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace tag
    let history := nativeRelativeWalkRank_rowHistory ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace waiting a
    (T.proc rankTag).again (T.par ((relativeRankRowCall e q, waiting), a)) saved
      (answer.map relativeRankRowReply) =
      ((row.proc tag).again (row.par ((q, history), a)) saved answer).map
        (Prod.map id (relativeRankRowCall e)) relativeRankRowReply := by
  intro T rankTag history
  have regular : RowOutputStack.PortSchedule.entry (walkPortScheduleProtocol e)
      (.inl (.inl (.inr (.inr (.inr q))))) = false := by
    unfold RowOutputStack.PortSchedule.entry
    exact decide_eq_false_iff_not.mpr (by simp [walkPortScheduleProtocol])
  let w : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inr (.inr (.inr q))))
  let raw := ScoreStack.BucketRank.routedHistory relativeProtocol relativeTerminal k cap hcap
    a waiting
  let walk := NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) raw
  let params := T.par ((relativeRankRowCall e q, waiting), a)
  have configured : params.1 = ((nativeWalkSystem).par ((w, walk), a), none) := by
    change (relativeTerminal).par ((.inl w, raw), a) = _
    simp only [w, nativeRelativeWalkRankEvaluator,
      RowOutputStack.PortSchedule.system, NumExpr.ScopedSchedule.system,
      NumExpr.ScopedSchedule.numericTrace, regular, Bool.false_eq_true, ↓reduceIte]
    rfl
  have parEq : params = (((nativeWalkSystem).par ((w, walk), a), none), params.2) :=
    Prod.ext configured rfl
  change (T.proc rankTag).again params saved (answer.map relativeRankRowReply) = _
  rw [parEq]
  rcases unitScore with _ | node <;> rcases saved with _ | z <;> rcases answer with _ | reply <;>
    simp only [T, rankTag, relativeRankRowTag,
      relativeRankRowReply, ScoreStack.BucketRank.routedSystem,
      ScoreStack.BucketRank.routedStackController, nativeRelativeWalkRankEvaluator,
      RowOutputStack.PortSchedule.system, NumExpr.ScopedSchedule.system, nativeWalkRankEvaluator,
      walkTallyEvaluator, withScoredWalkEvaluator, ProcSystem.redirect, ProcSystem.redirectProc,
      withWalkEvaluator, walkController, ordinaryWalkController, walkTallyOrdinary,
      withGuest, guestStackController, guestHostController, withScoredEvaluator,
      GuardedMotion.Stack.system, GuardedMotion.Stack.controller, baseController,
      nativeScoredRow, scoredTallyRowSystem, ScoreStack.withOptionalUnitScore,
      ScoreStack.withUnitScore, ScoreStack.system, ScoreStack.isDigitKind, ScoreStack.controller,
      ScoreStack.rowController,
      RawProc.again, RawProc.mapAsk, RawProc.mapAnswers, RawProc.comap, Option.map, Option.elim,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.map_map, Function.id_comp,
      Function.comp_id] <;> rfl

private theorem relativeRankRow_leaf (a : α) (word cursor : ℕ) (memory : C)
    (q : RowOutputStack.Request e K) (waiting : List (relativeRanked).Frame) :
    let ask := relativeRankRowCall e q
    let history := nativeRelativeWalkRank_rowHistory ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace waiting a
    (relativeRanked).leaf (((ask, waiting), word, cursor, memory), a) =
      (row.leaf ((((q, history), cursor, memory), a))).map relativeRankRowReply
        (fun s => (word, s)) := by
  intro ask history
  change (row.leaf ((((q, history), cursor, memory), a))).map relativeRankRowReply
    (fun s => (word, s)) = _
  rfl

/-- Lift a row frame without changing the saved local state of its controller. -/
noncomputable def nativeRelativeWalkRank_rowFrame (frame : row.Frame) : (relativeRanked).Frame :=
  (relativeRankRowCall e frame.1, frame.2.map fun ⟨tag, saved⟩ =>
    ⟨relativeRankRowTag ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace tag, saved⟩)

/-- The native rank frame carries its ordinary row request. -/
theorem nativeRelativeWalkRank_rowFrame_request (frame : row.Frame) :
    let lift := nativeRelativeWalkRank_rowFrame ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    (lift frame).1 = relativeRankRowCall e frame.1 := by
  rfl

/-- An ordinary row call starts on the rank with an empty saved state. -/
theorem nativeRelativeWalkRank_rowFrame_fresh (q : RowOutputStack.Request e K) :
    let lift := nativeRelativeWalkRank_rowFrame ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    lift (q, none) = (relativeRankRowCall e q, none) := by
  rfl

/-- Suspending an ordinary row controller extends the replayed row scope by one request. -/
theorem nativeRelativeWalkRank_rowHistory_cons (a : α) (frame : row.Frame)
    (waiting : List (relativeRanked).Frame) :
    let lift := nativeRelativeWalkRank_rowFrame ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    let history l := nativeRelativeWalkRank_rowHistory ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace l a
    history (lift frame :: waiting) = (frame.1, none) :: history waiting := by
  rfl

/-- The extra dispatch tags add a fixed charge to each suspended row frame. -/
theorem nativeRelativeWalkRank_rowFrame_charge (f : row.Frame) :
    let T := relativeRanked
    let lift := nativeRelativeWalkRank_rowFrame ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    (T.encFrame (lift f)).length + 1 ≤
      (2 * Nat.card T.κ + 15) * ((row.encFrame f).length + 1) := by
  intro T lift
  let _ := T.finite
  let _ := row.finite
  let D := 2 * Nat.card T.κ + 14
  let enc := ScoreStack.BucketRank.encRoutedRequest
    (encSum (encWalkTallyTopCall e K) (NumExpr.ScopedSchedule.encRootedOperand e))
  have overhead : (T.encFrame (lift f)).length ≤ (row.encFrame f).length + D := by
    rcases f with ⟨q, _ | ⟨tag, saved⟩⟩
    · have h : (T.encFrame (lift (q, none))).length =
          (row.encFrame (q, none)).length + 14 := by
        change (encPair enc (encOption T.encZ) (relativeRankRowCall e q, none)).length =
          (encPair (RowOutputStack.encRequest e K) (encOption row.encZ) (q, none)).length + 14
        simp only [length_encPair, encOption_none, List.length_nil]
        rw [show (enc (relativeRankRowCall e q)).length =
          ((RowOutputStack.encRequest e K) q).length + 7 from rfl]
        omega
      rw [h]
      dsimp only [D]
      omega
    · let rankTag := relativeRankRowTag ec e F row replayRow hcontext forward p rounds
        capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
        numericCap numericCapSpace tag
      have request : (enc (relativeRankRowCall e q)).length =
          ((RowOutputStack.encRequest e K) q).length + 7 := rfl
      have localSize : ((T.proc rankTag).enc saved).length =
          ((row.proc tag).enc saved).length := rfl
      have bound := (length_encFinite_lt (α := T.κ) rankTag).le
      have lifted := T.length_encFrame_some (relativeRankRowCall e q) rankTag saved
      have original := row.length_encFrame_some q tag saved
      rw [request, localSize] at lifted
      change (T.encFrame (relativeRankRowCall e q, some ⟨rankTag, saved⟩)).length ≤ _
      dsimp only [D]
      omega
  change (T.encFrame (lift f)).length + 1 ≤ (D + 1) * ((row.encFrame f).length + 1)
  rw [Nat.add_mul, Nat.one_mul]
  have paid := Nat.le_mul_of_pos_right D
    (show 0 < (row.encFrame f).length + 1 from Nat.succ_pos _)
  omega

/-- Each row step of the relative rank uses the row controller with the replayed
arithmetic scope. New subcalls retain the same saved local states. -/
theorem nativeRelativeWalkRank_rowBody (a : α) (word : ℕ) (s : ℕ × C)
    (waiting : List (relativeRanked).Frame) (frame : row.Frame)
    (answer : Option (OrdinalStack.Reply K)) :
    let T := relativeRanked
    let lift := nativeRelativeWalkRank_rowFrame ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    let history := nativeRelativeWalkRank_rowHistory ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace waiting a
    T.body ((((lift frame, answer.map relativeRankRowReply), waiting), word, s), a) =
      (row.body ((((frame, answer), history), s), a)).map
        (Sum.map (Prod.map lift lift) relativeRankRowReply) (fun live => (word, live)) := by
  intro T lift history
  obtain ⟨q, saved⟩ := frame
  let includeTag := relativeRankRowTag ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  let rank := relativeRankRowCall e q
  have kind : T.kind rank = (row.kind q).map includeTag :=
    relativeRankRow_kind ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace q
  change T.body (((((rank, saved.map (fun v => ⟨includeTag v.1, v.2⟩)),
    answer.map relativeRankRowReply), waiting), word, s), a) = _
  cases selected : row.kind q with
  | none =>
    have noKind : T.kind rank = none := kind.trans (by rw [selected]; rfl)
    rw [T.body_leaf_of_kind noKind, row.body_leaf_of_kind selected]
    rw [relativeRankRow_leaf ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      a word s.1 s.2 q waiting]
    rfl
  | some tag =>
    have active : T.kind rank = some (includeTag tag) := kind.trans (by rw [selected]; rfl)
    rw [T.body_proc_of_kind active, row.body_proc_of_kind selected]
    let embed : row.κ ↪ T.κ := ⟨includeTag, by
      intro x y h
      exact Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj
        (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))))))⟩
    have decode := untag_map (Z' := fun k => (T.proc k).Z) embed
      (fun _ z => z) tag saved
    rw [Option.map_id_fun'] at decode
    erw [decode]
    have run := relativeRankRow_again ec e F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      a q waiting tag (saved.bind (untag tag)) answer
    erw [run]
    cases (row.proc tag).again (row.par ((q, history), a)) (saved.bind (untag tag)) answer <;> rfl

open ScoreStack.BucketRank in
/-- The idle ordinal reply crosses the walk and rank wrappers without a subcall. -/
theorem nativeRelativeWalkRank_idleOrdinal (a : α) (word cursor : ℕ) (memory : C)
    (rowKind : row.kind (.inl (.inr (.inl none))) = none)
    (rowLeaf : ∀ l, row.leaf ((((.inl (.inr (.inl none)), l), cursor, memory), a)) =
      (.inr (.inl none), cursor, memory)) :
    let ask := relativeRankOrdinalCall e (K := K) (.inr (.inl none))
    let reply : RoutedReply (WalkTallyTopReply K) k :=
      .inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl none)))))))
    (relativeRanked).kind ask = none ∧
      ∀ waiting : List (relativeRanked).Frame,
        (relativeRanked).leaf (((ask, waiting), word, cursor, memory), a) =
          (reply, word, cursor, memory) := by
  intro ask reply
  let ordinal : OrdinalStack.Request K := .inr (.inl none)
  constructor
  · change (relativeRanked).kind (relativeRankOrdinalCall e ordinal) = none
    change (relativeRanked).kind (relativeRankRowCall e (.inl ordinal)) = none
    simp only [relativeRankRow_kind, ordinal, rowKind, Option.map_none]
  · intro waiting
    change (relativeRanked).leaf ((((relativeRankRowCall e (.inl ordinal), waiting),
      word, cursor, memory), a)) = _
    rw [relativeRankRow_leaf ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace a word cursor memory (.inl ordinal) waiting, rowLeaf]
    rfl

open ScoreStack.BucketRank in
/-- The projected pass history includes its capped marker after the ordinary scope. -/
theorem nativeRelativeWalkRankPass_history
    (entry : RankEntry (WalkCall (WalkTallyRequest e K) K ⊕
      (e.ScheduledNode ⊕ Option e.RelativeOperandCall))) (previous : Bool) (a : α)
    (waiting : List (relativeRanked).Frame) :
    let host (fs : List (relativeTerminal).Frame) :=
      NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) fs
    let t := min entry.place (cap a)
    let place' := if previous then t - 1 else t
    host (routedPassHistory relativeProtocol relativeTerminal k cap hcap entry previous a waiting) =
      host (routedWaiting relativeProtocol relativeTerminal k cap hcap
        ((.inr (.inl entry), none) :: waiting)) ++ [(walkPassMarker e K place', none)] := by
  intro host t place'
  let callers : List (relativeRanked).Frame := (.inr (.inl entry), none) :: waiting
  let projected := routedWaiting relativeProtocol relativeTerminal k cap hcap callers
  have marker : (relativeProtocol).marker (t, previous) = .inl (walkPassMarker e K place') := by
    cases previous <;> rfl
  change host (projected ++ [((relativeProtocol).marker (t, previous), none)]) = _
  rw [marker]
  exact NumExpr.ScopedSchedule.hostWaiting_append_host nativeWalkSystem (walkTallyEntry e)
    projected (walkPassMarker e K place') none

open ScoreStack.BucketRank in
/-- Each rank pass in the relative evaluator supplies its own capped precision
to the original walk tally. Numeric requests and older precision markers are
discarded from the history seen by the tally. -/
theorem nativeRelativeWalkRankPass_place
    (entry : RankEntry (WalkCall (WalkTallyRequest e K) K ⊕
      (e.ScheduledNode ⊕ Option e.RelativeOperandCall))) (previous : Bool) (a : α)
    (waiting : List (relativeRanked).Frame) :
    let routed := routedPassHistory relativeProtocol relativeTerminal k cap hcap entry previous
      a waiting
    let history := NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) routed
    let t := min entry.place (cap a)
    (nativeWalkRankParams ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore history a).place =
      if previous then t - 1 else t := by
  intro routed history t
  let callers : List (relativeRanked).Frame := (.inr (.inl entry), none) :: waiting
  let projected := routedWaiting relativeProtocol relativeTerminal k cap hcap callers
  let host (fs : List (relativeTerminal).Frame) :=
    NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) fs
  let place' := if previous then t - 1 else t
  have limit : place' ≤ cap a := by
    cases previous
    · exact Nat.min_le_right ..
    · exact (Nat.sub_le ..).trans (Nat.min_le_right ..)
  have historyEq : history = host projected ++ [(walkPassMarker e K place', none)] :=
    nativeRelativeWalkRankPass_history ec e F row replayRow hcontext forward p rounds capacity
      N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      entry previous a waiting
  rw [historyEq]
  apply nativeWalkRankParams_place_of_appended_marker ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    (host projected) a place' limit
  intro frame mem u equal
  change frame ∈ projected.filterMap (fun f =>
    (Sum.elim some (fun _ => none) f.1).map (fun q => (q, none))) at mem
  obtain ⟨parent, found, keep⟩ := List.mem_filterMap.mp mem
  cases h : parent.1 with
  | inl r =>
    have same := Option.some.inj (show some (r, none) = some frame by
      simpa only [h, Sum.elim_inl, Option.map_some] using keep)
    have request : parent.1 = .inl (walkPassMarker e K u) :=
      h.trans (congrArg Sum.inl ((congrArg Prod.fst same).trans equal))
    exact routedWaiting_avoids relativeProtocol relativeTerminal k cap hcap callers
      (.inl (walkPassMarker e K u)) rfl parent found request
  | inr _ => simp [h] at keep

end RelativeRankPass


local notation "nativeWalkHost" => withScoredEvaluator ec e F nativeWalkRow nativeRoot
  nativeRootSpace forward p rounds capacity N depth hN hdepth
local notation "nativeWalkHostWaiting" =>
  walkTallyHostWaiting e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds capacity N
    depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
local notation "nativeWalkParams" =>
  nativeWalkRankParams ec e F row replayRow hcontext forward p rounds capacity N depth
    hN hdepth classify θ b precision k cap hcap unitScore

private theorem nativeWalkRankParams_owner (history : List (nativeWalkSystem).Frame) (a : α) :
    (nativeWalkParams history a).owner =
      nativeRoot (((nativeWalkHost).par
        ((.inr (.inl .nop), nativeWalkHostWaiting history), a)).1) :=
  walkTallyParams_owner e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    history a RankTallyParams.owner (fun _ _ => rfl)

/-- The detector reads the ordinary contour parent through the relative
schedule's host parameters. -/
def nativeRelativeWalkRankParent {H Par : Type} {e : NumExpr RowOutputInput}
    (x : ((H × WalkParameters Par m K) × Option (RowOutputRegisters e)) × ℕ) : Context m :=
  match x with | (((_, ordinary), _), _) => ordinary.contour.1

/-- The relative port schedule leaves the contour parent directly accessible. -/
theorem nativeRelativeWalkRankParent_space {H Par : Type} {e : NumExpr RowOutputInput}
    (eh : H ↪ List Bool) (ep : Par ↪ List Bool) :
    let eWalk := encWalkParameters (m := m) (K := K) ep
    let eArgs := RowOutputStack.PortSchedule.encPortParameters (encPair eh eWalk) e
    let enc := encPair eArgs encNat
    ComputableInSpace (nativeRelativeWalkRankParent (m := m) (K := K) (e := e)) enc
      encContext fun x => (enc x).length := by
  intro eWalk eArgs enc
  let input := fst eArgs encNat
  exact (encWalkParameters_contour_budget ep input.fst'.snd').fst'

section RelativeRankParent

variable (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)

local notation "relativeTerminal" => nativeRelativeWalkRankEvaluator ec e F row replayRow
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace

local notation "relativeProtocol" =>
  ScoreStack.BucketRank.Protocol.liftRequests (walkTallyRankProtocol e K)
    (NumExpr.ScopedSchedule.encRootedOperand e)

local notation "relativeRanked" =>
  ScoreStack.BucketRank.routedSystem relativeProtocol relativeTerminal k cap hcap

open ScoreStack.BucketRank in
/-- The guarded detector and the walk tally recover the same contour parent
through the relative scheduler. A precision marker has no effect on the row. -/
theorem nativeRelativeWalkRank_parent (a : α) (waiting : List (relativeRanked).Frame) :
    let host (l : List (relativeTerminal).Frame) :=
      NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) l
    nativeRelativeWalkRankParent
        ((relativeRanked).par ((.inl (.inl (walkTallyEntry e)), waiting), a)) =
      (nativeWalkParams (host (routedWaiting relativeProtocol relativeTerminal k cap hcap waiting))
        a).owner := by
  intro host
  let history := routedHistory relativeProtocol relativeTerminal k cap hcap a waiting
  have terminal := relativeWalkTallyEvaluator_tally_parameters e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace a history
  change ((relativeTerminal).par ((.inl (walkTallyEntry e), history), a)).1 =
    (nativeWalkSystem).par ((walkTallyEntry e, host history), a) at terminal
  change ((relativeTerminal).par ((.inl (walkTallyEntry e), history), a)).1.2.contour.1 = _
  rw [terminal]
  have contour := walkTallyParams_contour e ec F nativeWalkRow nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    (host history) a RankTallyParams.owner (fun _ _ => rfl)
  change (nativeWalkParams (host history) a).owner =
    ((nativeWalkSystem).par ((walkTallyEntry e, host history), a)).2.contour.1 at contour
  rw [← contour, nativeWalkRankParams_owner, nativeWalkRankParams_owner]
  have neutral := walkTallyHostWaiting_append_marker e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    nativeWalkRaw (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
  have projected := routedHistory_observe relativeProtocol relativeTerminal k cap hcap
    (nativeWalkHostWaiting ∘ host) (fun l t previous => by
      change nativeWalkHostWaiting (host (l ++ [((relativeProtocol).marker (t, previous), none)])) =
        nativeWalkHostWaiting (host l)
      let place' := if previous then t - 1 else t
      have tag : (relativeProtocol).marker (t, previous) = .inl (walkPassMarker e K place') := by
        cases previous <;> rfl
      rw [tag]
      have appended : host (l ++ [(.inl (walkPassMarker e K place'), none)]) =
          host l ++ [(walkPassMarker e K place', none)] := by
        exact NumExpr.ScopedSchedule.hostWaiting_append_host nativeWalkSystem (walkTallyEntry e)
          l (walkPassMarker e K place') none
      rw [appended]
      exact neutral (host l) place') a waiting
  exact congrArg (fun fs => nativeRoot (((nativeWalkHost).par ((.inr (.inl .nop), fs), a)).1))
    projected

open ScoreStack.BucketRank in
/-- Each detector rank pass recovers its admitted owner from the ordinary scope request.
The pass marker supplies the precision independently of the row replay. -/
theorem nativeRelativeWalkRankPassParams_detector
    (scale roof : ℕ) (parent : Context m) (site : DetectorSite)
    (current : VectorPrefixContext) (a : α) (waiting : List (relativeRanked).Frame)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => nativeRoot ((nativeWalkRow).par
        ((scoredOrdinalCall (.inr (.inl none)), frames), a)))
      (fun r => (scoredOrdinalCall (.inr (.inr (.inl (.inl r)))), none)))
    (parentEq : (nativeWalkParams
      (NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e)
        (routedWaiting relativeProtocol relativeTerminal k cap hcap waiting)) a).owner = parent)
    {rank : RankEntry (WalkCall (WalkTallyRequest e K) K ⊕
      (e.ScheduledNode ⊕ Option e.RelativeOperandCall))}
    (found : detectorRankEntry
      ((walkDetectorScopeRouting e K).liftRequests (NumExpr.ScopedSchedule.encRootedOperand e))
      p.A p.walk scale rounds
      roof parent site current = some rank) :
    ∃ detector, RankTallyParams.replayDetector p.walk scale rounds roof parent site current =
      some detector ∧ detector.owner.rowBudget + current.slack ≤ parent.rowBudget ∧
      ∀ previous : Bool,
        let history := routedPassHistory relativeProtocol relativeTerminal k cap hcap rank
          previous a waiting
        let host := NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) history
        let params := nativeWalkParams host a
        params.owner = detector.owner ∧
          params.place =
            if previous then min rank.place (cap a) - 1 else min rank.place (cap a) := by
  let route := (walkDetectorScopeRouting e K).liftRequests
    (NumExpr.ScopedSchedule.encRootedOperand e)
  obtain ⟨detector, plan, selected, _, rfl, replayed, _, _, _, drop⟩ :=
    detectorRankEntry_scope route p K p.walk scale rounds N roof found
  let scope := DetectorScope.ofWalk parent.rowBudget site plan.digit.walk
  let call := (walkDetectorScopeRouting e K).request scope
  let rank : RankEntry (WalkCall (WalkTallyRequest e K) K ⊕
      (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) := ⟨detector.requested, some (.inl call)⟩
  let host (fs : List (relativeTerminal).Frame) :=
    NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) fs
  let history := host (routedWaiting relativeProtocol relativeTerminal k cap hcap waiting)
  refine ⟨detector, selected, drop, fun previous => ?_⟩
  · intro passHistory hostHistory params
    have placeEq := nativeRelativeWalkRankPass_place ec e F row replayRow hcontext forward p
      rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace rank previous a waiting
    refine ⟨?_, placeEq⟩
    rw [nativeWalkRankParams_owner]
    let t := if previous then min rank.place (cap a) - 1 else min rank.place (cap a)
    have replayPass := nativeRelativeWalkRankPass_history ec e F row replayRow hcontext forward p
      rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace rank previous a waiting
    change hostHistory =
      host (routedWaiting relativeProtocol relativeTerminal k cap hcap
        ((.inr (.inl rank), none) :: waiting)) ++ [(walkPassMarker e K t, none)] at replayPass
    rw [replayPass]
    have ordinaryMarker := walkTallyHostWaiting_append_marker e ec F nativeWalkRow nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
      nativeWalkRaw (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
      (host (routedWaiting relativeProtocol relativeTerminal k cap hcap
        ((.inr (.inl rank), none) :: waiting))) t
    refine (congrArg (fun fs => nativeRoot
      (((nativeWalkHost).par ((.inr (.inl .nop), fs), a)).1)) ordinaryMarker).trans ?_
    have projected :
        host (routedWaiting relativeProtocol relativeTerminal k cap hcap
          ((.inr (.inl rank), none) :: waiting)) = (call, none) :: history := by
      rw [routedWaiting_rankEntry]
      change host (((Option.filter (relativeProtocol).keep (some (.inl call))).map
        (fun q => (q, none))).toList ++
          routedWaiting relativeProtocol relativeTerminal k cap hcap waiting) = _
      have kept : (relativeProtocol).keep (.inl call) = true :=
        walkDetectorScopeRouting_keep e K scope
      simp only [Option.filter, kept, ↓reduceIte, Option.map_some, Option.toList_some,
        List.singleton_append]
      rfl
    rw [projected]
    let scopeReq : ScoreStack.StackRequest e K :=
      scoredOrdinalCall (.inr (.inr (.inl (.inl (.detectorScope scope)))))
    have fresh := walkTallyHostFrame_fresh e ec F nativeWalkRow nativeRoot nativeRootSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope
      unitScore scopeReq
    change _ = (call, none) at fresh
    erw [← fresh, walkTallyHostWaiting_cons]
    have hostReplay : Context.ScopeReplay p rounds N
        (fun l a => nativeRoot (((nativeWalkHost).par ((.inr (.inl .nop), l), a)).1))
        (fun r => (.inl (scoredOrdinalCall (.inr (.inr (.inl (.inl r))))), none)) :=
      system_scopeReplay _ _ nativeRoot nativeRootSpace scoredOrdinalCall
        (scoredOrdinalCall_space e K) _ _ N p rounds replay
    refine (hostReplay a (.detectorScope scope) (nativeWalkHostWaiting history)).trans ?_
    have parentHost := (nativeWalkRankParams_owner ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      history a).symm.trans parentEq
    exact (congrArg (fun c => c.step p rounds N (.detectorScope scope : ForwardTerminal.Request K))
      parentHost).trans replayed

open ScoreStack.BucketRank in
/-- The two restoring walk tallies supply the relative evaluator’s rank digit. A tally must be
certified at the replayed place of each pass, even when the previous pass receives
a word outside that pass's bucket range. -/
theorem nativeRelativeWalkRank_calls_of_tallies (replyBudget : α → ℕ) :
    let terminal := relativeTerminal
    let protocol := relativeProtocol
    let ranked := relativeRanked
    let encReply := encWalkTallyTopReply K
    let walkReq := encWalkTallyTopCall e K
    let encoded := RowOutputStack.encPortScheduleRequest walkReq e
    let request := encRoutedRequest encoded
    ∃ R D : ℕ, ∀ (rank : RankEntry (WalkCall (WalkTallyRequest e K) K ⊕
      (e.ScheduledNode ⊕ Option e.RelativeOperandCall)))
      (a : α) (waiting : List ranked.Frame)
      (count : ℕ → ℕ → ℕ) (s : ℕ × C) (W W' n fuel : ℕ),
      let u := min rank.place (cap a)
      let entry := .inr (.inl rank)
      let factor := 2 * Nat.card ranked.κ + 5
      let pass (previous : Bool) := routedPassFrame protocol terminal k cap hcap previous
      let passCharge := max (ranked.encFrame (pass false)).length
        (ranked.encFrame (pass true)).length
      let history (previous : Bool) :=
        routedPassHistory protocol terminal k cap hcap rank previous a waiting
      let tallyParams (previous : Bool) :=
        nativeWalkRankParams ec e F row replayRow hcontext forward
          p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
          (NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e)
            (history previous)) a
      factor * (W + 1) ≤ W' →
      passCharge ≤ W' →
      2 * (request entry).length + R + 1 ≤ W' →
      2 * (request entry).length + R + (passCharge + 1 + factor * n) ≤ fuel →
      (encMotionState ec (2 ^ u, s)).length ≤ W' →
      (∀ previous q, q ≤ 2 ^ u →
        Calls terminal.body terminal.encFrame (encMotionState ec)
          a W (history previous) (((protocol.tally, none), none), q, s) n
          (walkTallyLift (some (.inl (min k (count (tallyParams previous).place q)))), q, s)
          (fun v => (encReply v).length ≤ replyBudget a)) →
      Calls ranked.body ranked.encFrame (encMotionState ec) a W' waiting
        (((entry, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => min k (count v q)) k u), 0, s)
        (fun v => (encRoutedReply encReply k v).length ≤ replyBudget a + D) := by
  intro terminal protocol ranked encReply walkReq encoded request
  let encodeCount (n : ℕ) : WalkTallyTopReply K := walkTallyLift (some (.inl n))
  have erases := relativeWalkTallyEvaluator_erases_waiting e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace
  obtain ⟨R, D, drive⟩ := routed_rank_calls_of_base_counts protocol terminal k cap hcap
    encodeCount (fun _ => rfl) rfl replyBudget
    (fun a q fs => (erases a q fs).1) (fun a q fs live => (erases a q fs).2 live)
  refine ⟨R, D, ?_⟩
  intro rank a waiting count s W W' n fuel u entry factor pass passCharge history tallyParams
    hsize hpass hentry hcost hmax runs
  let bucket (v q : ℕ) : Fin (k + 1) :=
    ⟨min k (count v q), Nat.lt_succ_of_le (Nat.min_le_left ..)⟩
  let passCount (previous : Bool) := bucket (if previous then u - 1 else u)
  have keep : ∀ q, terminal.kind q ≠ none → protocol.keep q := by
    intro q hq
    rcases q with (((((_ | marker) | _) | _) | _) | _ | _) | _
    · rfl
    · have neutral := relativeWalkTallyEvaluator_marker_kind e ec F nativeWalkRow nativeRoot
        nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
        nativeWalkRaw (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
        RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
        RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
        numericCap numericCapSpace marker
      exact (hq neutral).elim
    all_goals rfl
  refine drive rank a waiting bucket passCount s W W' n fuel keep (fun _ _ _ _ => rfl)
    hsize hpass hentry hcost hmax ?_
  intro previous q hq
  have placeEq : (tallyParams previous).place = if previous then u - 1 else u :=
    nativeRelativeWalkRankPass_place ec e F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      rank previous a waiting
  have child := runs previous q hq
  rwa [placeEq] at child

end RelativeRankParent

/-- The state saved by the native walk tally above its score request. -/
noncomputable def nativeWalkRankFrame (z : (nativeWalkRaw).Z) : (nativeWalkSystem).Frame :=
  walkTallyFrame e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore z

local notation "nativeWalkFrame" =>
  nativeWalkRankFrame ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore

/-- The native tally suspension retains the tally entry request. -/
theorem nativeWalkRankFrame_request (z : (nativeWalkRaw).Z) :
    (nativeWalkFrame z).1 = walkTallyEntry e := by
  rfl

/-- The native tally adds only the fixed entry and controller tags to its raw state. -/
theorem nativeWalkRankFrame_charge (z : (nativeWalkRaw).Z) :
    ((nativeWalkSystem).encFrame (nativeWalkFrame z)).length + 1 ≤
      ((nativeWalkRaw).enc z).length + 2 * Nat.card (nativeWalkSystem).κ + 12 :=
  walkTallyFrame_charge e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore z

/-- The native count or score probe controller on the scored walk host. -/
noncomputable def nativeWalkRankTallyKind (probe : Bool := false) : (nativeWalkSystem).κ :=
  walkTallyKind e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore probe

/-- The state saved above one of the native score probe's two callbacks. -/
noncomputable def nativeWalkRankProbeFrame
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (phase : Bool) :
    (nativeWalkSystem).Frame :=
  walkTallyProbeFrame e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore q phase

local notation "nativeProbeFrame" => nativeWalkRankProbeFrame ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "nativeProbeKind" => nativeWalkRankTallyKind ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore true

/-- The native probe keeps the scored request in its suspended frame. -/
theorem nativeWalkRankProbeFrame_request
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (phase : Bool) :
    (nativeProbeFrame q phase).1 = walkTallyRequest e q := by
  rfl

/-- The native score probe saves its request and a phase bit. -/
theorem nativeWalkRankProbeFrame_charge
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (phase : Bool) :
    ((nativeWalkSystem).encFrame (nativeProbeFrame q phase)).length + 1 ≤
      2 * (encScoredWalkQuery K q).length + 2 * Nat.card (nativeWalkSystem).κ + 15 :=
  walkTallyProbeFrame_charge e ec F nativeWalkRow nativeRoot nativeRootSpace forward p rounds
    capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore q phase

/-- Each typed state of the native probe is its guard or digit phase. -/
theorem nativeWalkRankProbeFrame_cases
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (phase : ((nativeWalkSystem).proc nativeProbeKind).Z) :
    ∃ b, ((walkTallyRequest e q, some ⟨nativeProbeKind, phase⟩) : (nativeWalkSystem).Frame) =
      nativeProbeFrame q b := by
  exact ⟨phase, rfl⟩

open ScoreTerminalTour in
/-- The native score probe uses its own guard leaf, followed by a digit callback
exactly when the current request has a live digit offset. The stack that executes
the probe provides the place to run each callback. -/
theorem nativeWalkRankProbe_control {M R : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (waiting : List (nativeWalkSystem).Frame) (z : (nativeWalkRaw).Z) (a : α)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
    (used : usesProbe q) (LiveOk : ℕ × ℕ × C → Prop)
    (ChildOk : (nativeWalkSystem).Frame → WalkCall (WalkTallyRequest e K) K →
      (ℕ × ℕ × C) → (WalkTallyTopReply K × ℕ × ℕ × C) → Prop) :
    let P := nativeWalkSystem
    let params := nativeWalkParams waiting a
    let bodyWaiting := (walkTallyEntry e, none) :: waiting
    let ask := walkTallyRequest e q
    let tag := nativeProbeKind
    let proc := P.proc tag
    let args := P.par ((ask, bodyWaiting), a)
    let guard : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .guard))))
    let digit : WalkCall (WalkTallyRequest e K) K := .inl (.inl (.inl (.inr (.inr .digit))))
    let out := ScoreTerminalTour.reply motion params.place read move q s
    LiveOk s → LiveOk out.2 →
    (∀ guardOut, P.kind guard = none →
      P.leaf (((guard, (ask, none) :: bodyWaiting), s), a) = guardOut →
      ChildOk (nativeProbeFrame q false) guard s guardOut) →
    (∀ origin offset, digitOffset params.place q s.1 = some (origin, offset) →
      ChildOk (nativeProbeFrame q true) digit s
        (.inl (.inl (.inl (.inr (.inr (read origin s.2 (params.place + 4 - offset)))))), s)) →
    ∃ (oracle : WalkCall (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
          WalkTallyTopReply K × ℕ × ℕ × C)
      (Ready : (proc.Z × Option (WalkTallyTopReply K)) → (ℕ × ℕ × C) → Prop),
      P.kind ask = some tag ∧
      proc.RunsTo args oracle (proc.start args, none) s (walkTallyLift out.1, out.2) ∧
      Ready (proc.start args, none) s ∧
      (∀ c live, Ready c live → LiveOk live) ∧
      ∀ c phase child live, proc.view (args, c) = .inl (phase, child) → Ready c live →
        Ready (phase, some (oracle child live).1) (oracle child live).2 ∧
        ChildOk (ask, some ⟨tag, phase⟩) child live (oracle child live) := by
  intro P params bodyWaiting ask tag proc args guard digit out stateRoom outRoom guardCall digits
  obtain ⟨kind, value⟩ := walkTallyEvaluator_probe_guard_leaf e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    waiting z a q s RankTallyParams.scope_place (nativeProbeFrame q false).2
  exact walkTallyEvaluator_probe_control e ec F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    motion marks read move waiting z a q s used LiveOk ChildOk stateRoom outRoom
    (guardCall _ kind value) digits

open ScoreTerminalTour RowOutputStack in
/-- The native reader recovers the probe's active port and digit place. Only the
probe and tally requests enter replay, so their saved phase and local states can
be erased from this calculation. -/
theorem nativeWalkRankProbe_digit_entry (waiting : List (nativeWalkSystem).Frame)
    (a : α) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (port : Fin K) (word offset : ℕ) {visit : KeptVisitInput} :
    let params := nativeWalkParams waiting a
    let node := if ScoreStack.scoreOwner params.owner then unitScore else none
    params.owner.query = some visit →
    digitOffset params.place q word = some (.node (.select (.start port)), offset) →
    nativeNumericEntry
      ((walkTallyRequest e q, none) :: (walkTallyEntry e, none) :: waiting, a) =
      some ⟨node, ⟨port.val, params.place + 4 - offset⟩⟩ := by
  intro params node active found
  -- The numeric replay inspects only the two saved requests.
  have address :=
    walkTallyEvaluator_digit_parameters e ec F nativeWalkRow nativeRoot nativeRootSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
  let z := (nativeWalkRaw).start params
  exact address waiting z a q RankTallyParams.scope_place port word offset active found true

open ScoreTerminalTour in
/-- A non-motion score request without a probe is a leaf on the native walk host. -/
theorem nativeWalkRankScore_leaf {M R : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (waiting : List (nativeWalkSystem).Frame) (a : α)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
    (noProbe : usesProbe q = false) (noMotion : scoredWalkQuery q = none) :
    let P := nativeWalkSystem
    let ask := walkTallyRequest e q
    let params := nativeWalkParams waiting a
    let out := ScoreTerminalTour.reply motion params.place read move q s
    P.kind ask = none ∧
      P.leaf (((ask, (walkTallyEntry e, none) :: waiting), s), a) =
        (walkTallyLift out.1, out.2) := by
  intro P ask params out
  exact walkTallyEvaluator_local_score_leaf e ec F nativeWalkRow nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    motion marks read move waiting ((nativeWalkRaw).start params) a q s noProbe noMotion
    RankTallyParams.scope_place

/-- The native port reader's live-word check forwards the scored row's guard
and leaves the live registers unchanged. -/
theorem nativeWalkRank_word_guard_leaf (waiting : List (nativeWalkSystem).Frame)
    (a : α) (s : ℕ × ℕ × C) :
    let guard := (walkPortScheduleProtocol e).guard
    (nativeWalkSystem).kind guard = none ∧
      (nativeWalkSystem).leaf (((guard, waiting), s), a) =
        (.inl (.inl (.inr (.inl (.inr (.inl (decide (s.1 = 0))))))), s) := by
  intro guard
  dsimp only [guard]
  rw [walkPortScheduleProtocol_guard]
  have kind : (nativeWalkRow).kind (.inr (.inl ())) = none := by
    cases unitScore <;> rfl
  have value (callers) : (nativeWalkRow).leaf ((((.inr (.inl ()), callers), s), a)) =
      (.inl (.inr (.inl (decide (s.1 = 0)))), s) := by
    cases unitScore <;> rfl
  exact walkTallyEvaluator_live_guard e ec F nativeWalkRow nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    waiting a s kind value

/-- The native tally returns the saturated walk count and exposes its score
children at the host controller's actual saved states. -/
theorem nativeWalkRankTally_controller (waiting : List (nativeWalkSystem).Frame) (a : α)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
    (word cursor : ℕ) (memory : C) :
    let P := nativeWalkSystem
    let params := nativeWalkParams waiting a
    let owner := replayRoot rounds depth params.owner
    let walk := walkGraph p rounds N owner capacity keep exposed moves F a
    let move := walkGraphReply p rounds N owner capacity keep exposed moves F a
    let reply := walkTallyReply (C := C) walk params.place read move
    let count := nativeWalkBucketCount F a p rounds N owner capacity keep exposed moves read
      cursor params.place word
    let kind := nativeWalkRankTallyKind ec e F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore
    let args := P.par ((walkTallyEntry e, waiting), a)
    let proc := P.proc kind
    P.kind (walkTallyEntry e) = some kind ∧
      proc.RunsTo args (walkTallyOracle (e := e) reply) (proc.start args, none)
        (word, cursor, memory) (walkTallyLift (some (.inl (min k count))), word, cursor, memory) ∧
      ∀ {z : proc.Z} {request}, proc.Saves args z request →
        ∃ localState : (nativeWalkRaw).Z, ∃ q, (nativeWalkRaw).Saves params localState q ∧
          request = walkTallyRequest e q ∧
          ((walkTallyEntry e, some ⟨kind, z⟩) : P.Frame) = nativeWalkFrame localState := by
  intro P params owner walk move reply count kind args proc
  have run := (nativeWalkRankTally_runsTo m F a p rounds N capacity K depth k hN hdepth
    params keep exposed moves read word cursor memory).2
  refine ⟨?_, ?_, ?_⟩
  · exact walkTallyEvaluator_entry_kind e ec F nativeWalkRow nativeRoot nativeRootSpace forward p
      rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
  · exact walkTallyEvaluator_entry_runsTo e ec F nativeWalkRow nativeRoot nativeRootSpace forward p
      rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
      waiting a reply (word, cursor, memory) (some (.inl (min k count)), word, cursor, memory) run
  · exact walkTallyEvaluator_entry_saved e ec F nativeWalkRow nativeRoot nativeRootSpace forward p
      rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
      waiting a

section RelativeTally

variable (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)

local notation "relativeTerminal" => nativeRelativeWalkRankEvaluator ec e F row replayRow
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace

/-- The ordinary walk controllers inside the native relative evaluator. -/
noncomputable def nativeRelativeWalkRankForwarding :
    (nativeWalkSystem).Forwarding relativeTerminal :=
  relativeWalkTallyEvaluator_forwarding e ec F nativeWalkRow nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace

local notation "nativeRelativeLift" => nativeRelativeWalkRankForwarding ec e F row replayRow
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace

/-- Project the native port schedule's history to the requests of its walk host. -/
theorem nativeRelativeWalkRankForwarding_waiting (waiting : List (relativeTerminal).Frame) :
    (nativeRelativeLift).waiting waiting =
      NumExpr.ScopedSchedule.hostWaiting (nativeWalkSystem) (walkTallyEntry e) waiting := by
  exact relativeWalkTallyEvaluator_forwarding_waiting e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace waiting

/-- An ordinary walk request other than the port reader retains its tag in the schedule. -/
theorem nativeRelativeWalkRankForwarding_ordinary (q : WalkCall (WalkTallyRequest e K) K)
    (ordinary : q ≠ (walkPortScheduleProtocol e).read) :
    let lift := nativeRelativeLift
    lift.admits q ∧ lift.request q = .inl q := by
  refine ⟨?_, rfl⟩
  exact relativeWalkTallyEvaluator_admits_ordinary e ec F nativeWalkRow nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace q ordinary

/-- The relative port scheduler forwards the tally entry as an ordinary walk request. -/
theorem nativeRelativeWalkRankForwarding_entry :
    let lift := nativeRelativeLift
    lift.admits (walkTallyEntry e) ∧ lift.request (walkTallyEntry e) = .inl (walkTallyEntry e) :=
  nativeRelativeWalkRankForwarding_ordinary ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace (walkTallyEntry e) (by intro eq; cases eq)

/-- A fresh walk request enters the relative port schedule on its ordinary route. -/
theorem nativeRelativeWalkRankForwarding_fresh (q : WalkCall (WalkTallyRequest e K) K) :
    (nativeRelativeLift).frame (q, none) = (.inl q, none) := by
  rfl

/-- Direct walk requests retain their controllers through the redirect
and the relative port schedule. -/
noncomputable def nativeRelativeWalkRankWalkForwarding :
    (nativeWalkBase).Forwarding relativeTerminal :=
  (nativeRelativeLift).comp nativeWalkForwarding

/-- A walk request outside both interceptors retains its native tag and controller. -/
theorem nativeRelativeWalkRankWalkForwarding_ordinary (q : WalkCall (WalkTallyRequest e K) K)
    (direct : scoredWalkCall walkTallyScored q = none)
    (ordinary : q ≠ (walkPortScheduleProtocol e).read) :
    let lift := nativeRelativeWalkRankWalkForwarding ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    lift.admits q ∧ lift.request q = .inl q := by
  intro lift
  have visible := walkTallyEvaluator_walkForwarding_ordinary e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore q direct
  have allowed := nativeRelativeWalkRankForwarding_ordinary ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace q ordinary
  refine ⟨⟨visible.1, ?_⟩, rfl⟩
  change (nativeRelativeLift).admits ((nativeWalkForwarding).request q)
  rw [visible.2]
  exact allowed.1

/-- A direct walk request bypasses both interceptors and keeps its native tag. -/
theorem nativeRelativeWalkRankWalkForwarding_movement (r : WalkRequest K) :
    let lift := nativeRelativeWalkRankWalkForwarding ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    lift.admits (.inr (.inl r)) ∧ lift.request (.inr (.inl r)) = .inl (.inr (.inl r)) :=
  nativeRelativeWalkRankWalkForwarding_ordinary ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace (.inr (.inl r)) rfl (by rw [walkPortScheduleProtocol_read]; intro h; cases h)

/-- The scored adapter remains an ordinary controller in the port schedule. -/
noncomputable def nativeRelativeWalkRankAdapterForwarding :
    ((nativeWalkBase).redirect (scoredWalkRedirect (m := m) walkTallyScored walkTallyScored_space
      walkTallyEmbed walkTallyEmbed_space)).Forwarding relativeTerminal :=
  nativeRelativeLift

/-- The port schedule admits a scored motion request and keeps its ordinary tag. -/
theorem nativeRelativeWalkRankAdapterForwarding_score
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) :
    let lift := nativeRelativeWalkRankAdapterForwarding ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    lift.admits (walkTallyRequest e q) ∧
      lift.request (walkTallyRequest e q) = .inl (walkTallyRequest e q) := by
  intro lift
  refine ⟨?_, rfl⟩
  exact relativeWalkTallyEvaluator_admits_score e ec F nativeWalkRow nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace q

/-- A new redirected call starts with an empty saved state. -/
theorem nativeRelativeWalkRankAdapterForwarding_fresh (q : WalkCall (WalkTallyRequest e K) K) :
    let lift := nativeRelativeWalkRankAdapterForwarding ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    lift.frame (q, none) = (.inl q, none) := by
  rfl

/-- A new direct walk request has the same physical entry as its redirected call. -/
theorem nativeRelativeWalkRankWalkForwarding_fresh (q : WalkCall (WalkTallyRequest e K) K) :
    let lift := nativeRelativeWalkRankWalkForwarding ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    lift.frame (q, none) = (.inl q, none) := by
  rfl

/-- The native relative evaluator reads waiting requests without their local states. -/
theorem nativeRelativeWalkRank_erases_waiting (a : α)
    (q : WalkCall (WalkTallyRequest e K) K ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall))
    (waiting : List (relativeTerminal).Frame) :
    let T := relativeTerminal
    T.par ((q, waiting.map fun f => (f.1, none)), a) = T.par ((q, waiting), a) ∧
      ∀ s, T.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
        T.leaf (((q, waiting), s), a) := by
  exact relativeWalkTallyEvaluator_erases_waiting e ec F nativeWalkRow nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace a q waiting

/-- Read the native tally parameters from the ordinary part of a relative stack. -/
noncomputable def nativeRelativeWalkRankParams (waiting : List (relativeTerminal).Frame)
    (a : α) : RankTallyParams m :=
  nativeWalkParams ((nativeRelativeLift).waiting waiting) a

local notation "nativeRelativeParams" => nativeRelativeWalkRankParams ec e F row replayRow
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace

/-- The relative stack passes its projected host requests to the native tally. -/
theorem nativeRelativeWalkRankParams_waiting (waiting : List (relativeTerminal).Frame) (a : α) :
    nativeRelativeParams waiting a = nativeWalkParams ((nativeRelativeLift).waiting waiting) a := by
  rfl

/-- The native tally reads the host request projection of its waiting frames. -/
theorem nativeRelativeWalkRankParams_project (waiting : List (relativeTerminal).Frame) (a : α) :
    nativeRelativeParams waiting a =
      nativeWalkParams
        (NumExpr.ScopedSchedule.hostWaiting nativeWalkSystem (walkTallyEntry e) waiting) a := by
  have projected := relativeWalkTallyEvaluator_forwarding_waiting e ec F nativeWalkRow
    nativeRoot nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    nativeWalkRaw (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace waiting
  exact congrArg (fun fs => nativeWalkParams fs a) projected

/-- Immediate child certificates for the rank tally on the native relative stack. -/
noncomputable abbrev NativeRelativeWalkTallyChildren (waiting : List (relativeTerminal).Frame)
    (a : α) (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
    (W fuel : ℕ) (Inv : ℕ × ℕ × C → Prop) (AnswerOk : WalkTallyTopReply K → Prop) :=
  let params := nativeRelativeParams waiting a
  let owner := replayRoot rounds depth params.owner
  let walk := walkGraph p rounds N owner capacity keep exposed moves F a
  let move := walkGraphReply p rounds N owner capacity keep exposed moves F a
  let reply := walkTallyReply (C := C) walk params.place read move
  WalkTallyChildCalls (ec := ec) (raw := nativeWalkRaw) relativeTerminal
    (.inl (walkTallyEntry e), none) (fun q => (.inl (walkTallyRequest e q), none))
    params ((nativeRelativeLift).frame ∘ nativeWalkFrame) reply waiting a W fuel Inv id AnswerOk

/-- The native tally on the relative evaluator returns the saturated walk
bucket count when its immediate score children have certified calls. -/
theorem nativeRelativeWalkTally_entry_calls (waiting : List (relativeTerminal).Frame) (a : α)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
    (word cursor : ℕ) (memory : C) (W fuel : ℕ) (Inv : ℕ × ℕ × C → Prop)
    (AnswerOk : WalkTallyTopReply K → Prop) :
    let T := relativeTerminal
    let params := nativeRelativeParams waiting a
    let owner := replayRoot rounds depth params.owner
    let count := nativeWalkBucketCount F a p rounds N owner capacity keep exposed moves read
      cursor params.place word
    NativeRelativeWalkTallyChildren ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      waiting a keep exposed moves read W fuel Inv AnswerOk →
    Inv (word, cursor, memory) → AnswerOk (walkTallyLift (some (.inl (min k count)))) →
    Calls T.body T.encFrame (encMotionState ec) a W waiting
      (((.inl (walkTallyEntry e), none), none), (word, cursor, memory)) fuel
      (walkTallyLift (some (.inl (min k count))), word, cursor, memory) AnswerOk := by
  intro T params owner count children active accepted
  let walk := walkGraph p rounds N owner capacity keep exposed moves F a
  let move := walkGraphReply p rounds N owner capacity keep exposed moves F a
  let reply := walkTallyReply (C := C) walk params.place read move
  have run := (nativeWalkRankTally_runsTo m F a p rounds N capacity K depth k hN hdepth
    params keep exposed moves read word cursor memory).2
  exact relativeWalkTallyEvaluator_entry_calls e ec F nativeWalkRow nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope
    unitScore numericCap numericCapSpace waiting a reply (word, cursor, memory)
    (some (.inl (min k count)), word, cursor, memory) W fuel Inv AnswerOk
    run children active accepted

/-- The selected walk trail determines the owner seen by ordinary children of
its selector on the native compact stack. -/
theorem nativeRelativeWalkTally_selector_owner
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => nativeRoot ((nativeWalkRow).par
        ((scoredOrdinalCall (.inr (.inl none)), frames), a)))
      (fun r => (scoredOrdinalCall (.inr (.inr (.inl (.inl r)))), none)))
    (waiting : List (relativeTerminal).Frame) (a : α) (z : (nativeWalkRaw).Z)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (adapter selector : (nativeWalkSystem).Frame) {r : WalkRequest K} {ready : State K}
    {owner : Context m}
    (adapted : adapter.1 = walkTallyRequest e q) (requested : selector.1 = .inr (.inl r))
    (selected : walkSelectionState r = some ready)
    (recovered : TerminalFrame.replay p rounds N (nativeRelativeParams waiting a).owner
      (ready.records.map SourceRecord.terminal) = some owner) :
    let lift := nativeRelativeLift
    (nativeRelativeParams
      (lift.frame selector :: lift.frame adapter :: lift.frame (nativeWalkFrame z) :: waiting)
      a).owner = owner := by
  intro lift
  have hostReplay : Context.ScopeReplay p rounds N
      (fun l a => nativeRoot (((nativeWalkHost).par ((.inr (.inl .nop), l), a)).1))
      (fun r => (.inl (scoredOrdinalCall (.inr (.inr (.inl (.inl r))))), none)) :=
    system_scopeReplay _ _ nativeRoot nativeRootSpace scoredOrdinalCall
      (scoredOrdinalCall_space e K) _ _ N p rounds replay
  have hostOwner := nativeWalkRankParams_owner ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore (lift.waiting waiting) a
  change (nativeRelativeParams waiting a).owner = _ at hostOwner
  rw [hostOwner] at recovered
  have target := walkTallyEvaluator_selector_host_owner e ec F nativeWalkRow nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    lift waiting a z q adapter selector adapted requested selected hostReplay recovered
  exact (nativeWalkRankParams_owner ec e F row replayRow hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision k cap hcap unitScore
    (lift.waiting (lift.frame selector :: lift.frame adapter ::
      lift.frame (nativeWalkFrame z) :: waiting)) a).trans target

/-- A local child of the native tally runs its score leaf or its local walk move
at the replayed owner. A bound on the raw suspension and query pays for the
saved tally and any adapter. -/
theorem nativeRelativeWalkTally_local_child_calls
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig) :
    let T := relativeTerminal
    let lift := nativeRelativeLift
    ∃ B : ℕ, ∀ (waiting : List T.Frame) (z : (nativeWalkRaw).Z) (a : α)
      {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)},
      (scoredWalkQuery q = none ∧ ScoreTerminalTour.usesProbe q = false ∨
        ∃ r, scoredWalkQuery q = some r ∧ walkNeedsSelection r = false) →
      ∀ (word cursor : ℕ) (memory : C) (W fuel : ℕ) (AnswerOk : WalkTallyTopReply K → Prop),
      let params := nativeRelativeParams waiting a
      let root := replayRoot rounds depth params.owner
      let graph := walkGraph p rounds N root capacity keep exposed moves F a
      let move := walkGraphReply p rounds N root capacity keep exposed moves F a
      let out := walkTallyReply graph params.place read move q (word, cursor, memory)
      let charge := B * (((nativeWalkRaw).enc z).length + (encScoredWalkQuery K q).length + 2)
      charge ≤ W → charge ≤ fuel →
      (encMotionState ec (word, cursor, memory)).length ≤ W →
      (encMotionState ec out.2).length ≤ W →
      (∀ r, scoredWalkQuery q = some r → AnswerOk (.inr (move r cursor).1)) →
      AnswerOk (walkTallyLift out.1) →
      ∃ remaining, (T.encFrame (lift.frame (nativeWalkFrame z))).length + 1 + remaining ≤ fuel ∧
        Calls T.body T.encFrame (encMotionState ec) a W
          (lift.frame (nativeWalkFrame z) :: waiting)
          (((.inl (walkTallyRequest e q), none), none), (word, cursor, memory)) remaining
          (walkTallyLift out.1, out.2) AnswerOk := by
  intro T lift
  obtain ⟨B, localCalls⟩ := relativeWalkTallyEvaluator_local_move_calls e ec F nativeWalkRow
    nativeRoot nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    nativeWalkRaw (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
    RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
    numericCap numericCapSpace keep exposed moves RankTallyParams.owner (fun _ _ => rfl)
  let extra := 2 * Nat.card (nativeWalkSystem).κ + 12
  refine ⟨B + lift.factor * extra, ?_⟩
  intro waiting z a q localCall word cursor memory W fuel AnswerOk params root graph move
    out charge width enough live outRoom walkOk scoreOk
  let tally := nativeWalkFrame z
  let ask := walkTallyRequest e q
  let tallySize := ((nativeWalkRaw).enc z).length
  let querySize := (encScoredWalkQuery K q).length
  let work := tallySize + querySize + 2
  rcases localCall with ⟨noMotion, noProbe⟩ | ⟨r, decoded, isLocal⟩
  · have tallyBill := nativeWalkRankFrame_charge ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore z
    change ((nativeWalkSystem).encFrame tally).length + 1 ≤ tallySize + extra at tallyBill
    have tallyFits : tallySize + extra ≤ extra * work := by
      have positive : 0 < extra := by dsimp only [extra]; omega
      have product := Nat.le_mul_of_pos_left tallySize positive
      change _ ≤ extra * (tallySize + querySize + 2)
      simp only [Nat.mul_add]
      omega
    have askFits : ((nativeWalkSystem).encFrame (ask, none)).length + 1 ≤ extra * work := by
      simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil]
      change 2 * (querySize + 5) + 1 + 0 + 1 ≤ _
      have coefficient : 2 ≤ extra := by dsimp only [extra]; omega
      have overhead : 12 ≤ extra * 2 := by dsimp only [extra]; omega
      have product := Nat.mul_le_mul_right querySize coefficient
      change _ ≤ extra * (tallySize + querySize + 2)
      simp only [Nat.mul_add]
      omega
    have paid : lift.factor * (extra * work) ≤ charge :=
      (Nat.mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    have frameRoom : (T.encFrame (lift.frame (ask, none))).length ≤ W :=
      (Nat.le_succ _).trans ((lift.charge _).trans
        ((Nat.mul_le_mul_left _ askFits).trans (paid.trans width)))
    have admitted := relativeWalkTallyEvaluator_admits_score e ec F nativeWalkRow nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
      nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
      numericCap numericCapSpace q
    have fresh := relativeWalkTallyEvaluator_fresh e ec F nativeWalkRow nativeRoot nativeRootSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
      numericCap numericCapSpace ask
    have marks : (walkTallyMotion C graph).mark = walkMark := walkControl_mark ..
    have run := walkTallyEvaluator_local_score_calls e ec F nativeWalkRow nativeRoot nativeRootSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision nativeWalkRaw
      (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
      RankTallyParams.select RankTallyParams.select_space RankTallyParams.place
      RankTallyParams.place_space RankTallyParams.place_bound RankTallyParams.scope unitScore
      lift waiting (walkTallyMotion C graph) marks (fun node (state : ℕ × C) => read node state.1)
      (fun r state => (move r state.1).map id (fun x => (x, state.2))) z a q
      (word, cursor, memory) W noProbe noMotion RankTallyParams.scope_place AnswerOk
      admitted frameRoom live scoreOk
    have room := (lift.charge tally).trans
      ((Nat.mul_le_mul_left _ (tallyBill.trans tallyFits)).trans (paid.trans enough))
    change lift.frame (ask, none) = (.inl ask, none) at fresh
    refine ⟨0, by simpa only [Nat.add_zero] using room, ?_⟩
    rw [← fresh]
    exact run
  · have smaller : B * work ≤ charge := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    have answer : out = (scoredWalkAnswer (move r cursor).1, word, (move r cursor).2, memory) :=
      scoredWalk_reply p rounds N root capacity F.dIn (walkTallyMotion C graph) rfl
        params.place (fun node state => read node state.1)
        (fun r state => (move r state.1).map id (fun x => (x, state.2))) q word (cursor, memory)
        decoded
    rw [answer] at outRoom scoreOk ⊢
    exact localCalls waiting z a decoded isLocal word cursor memory W fuel AnswerOk
      (smaller.trans width) (smaller.trans enough) live outRoom (walkOk r decoded) scoreOk

end RelativeTally

end WalkRank

/-- The scored terminal evaluator below the native rank controller. -/
noncomputable abbrev nativeScoredTerminal (unitScore : Option e.ScheduledNode := none) :=
  withScoredTerminalEvaluator ec e F (nativeRowWith unitScore) nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision

local notation "nativeTerminalWith" node:max =>
  nativeScoredTerminal ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap node

local notation "nativeTerminal" => nativeTerminalWith none

/-- The native tally's suspended frame and the probe's two waiting frames on
the terminal evaluator. Both use the same scoped dispatcher as the tally. -/
noncomputable def nativeScoredRank_tallyFrames (z : (nativeTally).Z)
    (askq : ScoreTerminalTour.Request (Node K) (Candidate K))
    (unitScore : Option e.ScheduledNode := none) :
    (nativeTerminalWith unitScore).Frame × (Bool → (nativeTerminalWith unitScore).Frame) :=
  scoredTerminal_replayedTallyFrames ec e F row replayRow hcontext
    RankTallyParams.place RankTallyParams.place_space forward p rounds capacity N depth hN hdepth
    classify θ b precision nativeTally (RankTallyParams.initial ∘ cap)
    (RankTallyParams.initial_space cap hcap) RankTallyParams.select RankTallyParams.select_space
    RankTallyParams.place_bound RankTallyParams.scope z askq unitScore

/-- Charge the frames that a native tally saves while invoking a digit callback.
The offset pays for the numerical part of the tally and probe frames. The
caller must release the remaining charge between its structural rank and the
reader's rank. The reader keeps its own structural and absolute digit credit. -/
theorem nativeScoredRank_tally_digit_charge :
    let terminal := nativeTerminal
    let raw := nativeTally
    ∃ B : ℕ, ∀ (params : RankTallyParams m) (_a : α) (_moves : PairedRowMotion m K)
      (_read : Node K → ℕ → ℕ → Dig) {z : raw.Z} {askq},
      raw.Saves params z askq → ∀ {word origin offset},
      ScoreTerminalTour.digitOffset params.place askq word = some (origin, offset) →
      let owner := replayRoot rounds depth params.owner
      let base := TerminalFrame.stackClock p rounds N owner [] + (encNat (k + 1)).length + 1
      let (tallyFrame, probeFrame) := nativeScoredRank_tallyFrames ec e F row replayRow hcontext
        forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z askq
      word = 0 ∧ offset ≤ params.place + 4 ∧
      ∀ D A parent child extra : ℕ, 660 ≤ D →
        B * base + A * child ≤ A * parent →
        (terminal.encFrame tallyFrame).length + 1 +
          max ((terminal.encFrame (probeFrame false)).length + 1)
            ((terminal.encFrame (probeFrame true)).length + 1) +
          (D * (params.place + 4 - offset) + (A * child + extra)) ≤
            D * (params.place + 4) + (A * parent + extra) := by
  intro terminal raw
  obtain ⟨C, bounds⟩ := nativeRankTally_saved_bounds m F p rounds N K depth k hN hdepth
  let framing := 4 * Nat.card terminal.κ + 685
  refine ⟨2 * C + framing, ?_⟩
  intro params a moves read z askq hsave word origin offset found owner base
  dsimp only
  let frames := nativeScoredRank_tallyFrames ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z askq
  obtain ⟨_, _, _, digitBound⟩ := (bounds params).2 a moves read hsave word 0
  obtain ⟨clear, offsetLe, rawCharge⟩ := digitBound found
  have localCharge := scoredTerminal_replayedProbe_charge ec e F row replayRow hcontext
    RankTallyParams.place RankTallyParams.place_space forward p rounds capacity N depth hN hdepth
    classify θ b precision nativeTally (RankTallyParams.initial ∘ cap)
    (RankTallyParams.initial_space cap hcap) RankTallyParams.select RankTallyParams.select_space
    RankTallyParams.place_bound RankTallyParams.scope z askq
  refine ⟨clear, offsetLe, ?_⟩
  intro D A parent child extra hD release
  let reserve := A * child + extra
  have phases : (terminal.encFrame frames.1).length + 1 +
      max ((terminal.encFrame (frames.2 false)).length + 1)
        ((terminal.encFrame (frames.2 true)).length + 1) ≤
      2 * ((raw.enc z).length + (encScoredQuery K askq).length + 1) +
        4 * Nat.card terminal.κ + 25 := localCharge.1
  have cost := (Nat.add_le_add_right phases (D * (params.place + 4 - offset) + reserve)).trans
    (localCharge.2 params.place offset D (C * base) reserve offsetLe hD rawCharge)
  have positive : 0 < base := by dsimp only [base]; omega
  have frameFits : 2 * (C * base) + 4 * Nat.card terminal.κ + 685 ≤
      (2 * C + framing) * base := by
    have overhead := Nat.le_mul_of_pos_right framing positive
    rw [Nat.add_mul, Nat.mul_assoc]
    change 4 * Nat.card terminal.κ + 685 ≤ framing * base at overhead
    clear phases localCharge cost
    omega
  have release' : (2 * C + framing) * base + reserve ≤ A * parent + extra := by
    change _ + (A * child + extra) ≤ _
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right release extra
  have room : D * (params.place + 4) + 2 * (C * base) + 4 * Nat.card terminal.κ + 685 + reserve ≤
      D * (params.place + 4) + (A * parent + extra) := by
    have paid := (Nat.add_le_add_right frameFits reserve).trans release'
    simpa only [← Nat.add_assoc] using Nat.add_le_add_left paid (D * (params.place + 4))
  exact cost.trans room

/-- Run both rank passes over the native scored source traversal. The request precision
comes from the rank marker, and each tally starts in the row determined by the ordinary calls. -/
noncomputable abbrev withNativeScoredRank (unitScore : Option e.ScheduledNode := none) :=
  let scored := nativeScoredRow
      (K := K) ec e F row replayRow hcontext p rounds capacity N depth hN hdepth
    classify θ b precision k cap hcap unitScore
  withScoredTerminalRank ec e F scored nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap

local notation "nativeRankedWith" node:max =>
  withNativeScoredRank ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap node

local notation "nativeRanked" => nativeRankedWith none

open ScoreStack.BucketRank in
/-- The ordinary row requests visible below the native rank wrapper. -/
def nativeScoredRankRowWaiting (unitScore : Option e.ScheduledNode := none)
    (waiting : List (nativeRankedWith unitScore).Frame) : List row.Frame :=
  let history := routedWaiting (scoredTerminalRankProtocol e K)
    (nativeTerminalWith unitScore) k cap hcap waiting
  let projected := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision history
  projected.filterMap fun f => (ScoreStack.rowPart f.1).map (fun q => (q, none))

local notation "nativeRowsWith" node:max =>
  nativeScoredRankRowWaiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap node

local notation "nativeRows" => nativeRowsWith none

open ScoreStack.BucketRank in
/-- Read the detector's parent through an ordinary row request. -/
abbrev nativeRankIdle (e : NumExpr RowOutputInput) (K : ℕ) :
    RoutedRequest (WalkCall (ScoreStack.StackRequest e K) K) :=
  .inl (.inl (.inl (scoredOrdinalCall (.inr (.inl none)))))

/-- The parent field of the ranked evaluator's replayed parameters. -/
def nativeRankParent {Par : Type} (x : WalkParameters Par m K × ℕ) : Context m :=
  x.1.contour.1

open ScoreStack.BucketRank in
/-- The detector reads the parent through the framed contour component. -/
theorem nativeRankParent_space {Par : Type} (ep : Par ↪ List Bool) :
    ComputableInSpace (nativeRankParent (m := m) (K := K))
      (encStackPar (encWalkParameters (m := m) (K := K) ep)) encContext
      fun x => (encStackPar (encWalkParameters (m := m) (K := K) ep) x).length := by
  let eT := encWalkParameters (m := m) (K := K) ep
  exact (encWalkParameters_contour_budget ep (fst eT encNat)).fst'

private theorem nativeScoredRank_rows_append_marker (unitScore : Option e.ScheduledNode)
    (waiting : List (nativeTerminalWith unitScore).Frame) (place : ℕ) :
    let replay := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    let marker : ScoreStack.StackRequest e K := .inl (.inl (some place))
    let projected (frames : List (nativeTerminalWith unitScore).Frame) : List row.Frame :=
      (replay frames).filterMap fun f => (ScoreStack.rowPart f.1).map (fun q => (q, none))
    projected (waiting ++ [(.inl (.inl marker), none)]) = projected waiting := by
  intro replay marker projected
  have appended := scoredTerminalRowWaiting_append_score ec e F (nativeRowWith unitScore) nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision waiting
        marker none
  dsimp only [projected, replay]
  rw [appended, List.filterMap_append]
  exact List.append_nil _

open ScoreStack.BucketRank in
/-- The detector's idle read has the same row history as the rank. A waiting
rank pass can add a precision marker, which the ordinary row projection drops. -/
theorem nativeScoredRank_parent (unitScore : Option e.ScheduledNode := none)
    (a : α) (waiting : List (nativeRankedWith unitScore).Frame) :
    nativeRankParent ((nativeRankedWith unitScore).par
      ((nativeRankIdle e K, waiting), a)) =
      replayRow (row.par ((.inl (.inr (.inl none)), (nativeRowsWith unitScore) waiting), a)) := by
  let protocol := scoredTerminalRankProtocol e K
  let rootHistory := routedWaiting protocol (nativeTerminalWith unitScore) k cap hcap waiting
  let replay := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot nativeRootSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision
  let projected (frames : List (nativeTerminalWith unitScore).Frame) : List row.Frame :=
    (replay frames).filterMap fun f => (ScoreStack.rowPart f.1).map (fun q => (q, none))
  let history := routedHistory protocol (nativeTerminalWith unitScore) k cap hcap a waiting
  change replayRow (row.par ((ScoreStack.rowIdle, projected history), a)) =
    replayRow (row.par ((ScoreStack.rowIdle, projected rootHistory), a))
  have neutral := nativeScoredRank_rows_append_marker ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
  have rows := routedHistory_observe protocol (nativeTerminalWith unitScore) k cap hcap projected
    (fun l t previous => neutral l (if previous then t - 1 else t)) a waiting
  rw [rows]

open ScoreStack.BucketRank in
/-- The detector scope survives both projections as an ordinary row request. -/
theorem nativeScoredRankRowWaiting_detector (unitScore : Option e.ScheduledNode := none)
    (t : ℕ) (scope : DetectorScope) (waiting : List (nativeRankedWith unitScore).Frame) :
    let entry : (nativeRankedWith unitScore).Frame :=
      (.inr (.inl ⟨t, some (detectorScopeCall e K scope)⟩), none)
    (nativeRowsWith unitScore) (entry :: waiting) =
      (.inl (.inr (.inr (.inl (.inl (.detectorScope scope))))), none) ::
        (nativeRowsWith unitScore) waiting := by
  intro entry
  unfold nativeScoredRankRowWaiting
  rw [routedWaiting_rankEntry]
  simp only [Option.filter, Option.map_some, detectorScopeCall_keep, ↓reduceIte,
    Option.toList_some, List.cons_append, List.nil_append]
  let scopeFrame : (nativeRowWith unitScore).Frame :=
    (scoredOrdinalCall (.inr (.inr (.inl (.inl (.detectorScope scope))))), none)
  have projectedCons := scoredTerminalRowWaiting_cons ec e F (nativeRowWith unitScore)
    nativeRoot nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
        scopeFrame
    (routedWaiting (scoredTerminalRankProtocol e K)
      (nativeTerminalWith unitScore) k cap hcap waiting)
  change scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
      ((detectorScopeCall e K scope, none) :: _) = _ at projectedCons
  rw [projectedCons]
  rfl

open ScoreStack.BucketRank in
/-- The scored source parameters used by an individual rank pass on the terminal
stack. The rank frame contributes its selected precision and the enclosing stack
supplies the row. -/
noncomputable def nativeScoredRankPassParams (unitScore : Option e.ScheduledNode := none)
    (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
    (previous : Bool) (a : α)
    (waiting : List (nativeRankedWith unitScore).Frame) : RankTallyParams m :=
  let protocol := scoredTerminalRankProtocol e K
  let history := routedPassHistory protocol (nativeTerminalWith unitScore) k cap hcap
      rank previous a waiting
  let projected := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision history
  let (params, _, _) := (nativeRowWith unitScore).par ((.inl (.inl none), projected), a)
  params.1

open ScoreStack.BucketRank in
private theorem nativeScoredRankPass_motion_context (unitScore : Option e.ScheduledNode)
    (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
    (previous : Bool) (a : α) (waiting : List (nativeRankedWith unitScore).Frame)
    (z : (nativeTally).Z) (q : ScoreTerminalTour.Request (Node K) (Candidate K)) :
    let history := routedPassHistory (scoredTerminalRankProtocol e K)
      (nativeTerminalWith unitScore)
      k cap hcap rank previous a waiting
    let params := nativeScoredRankPassParams ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
        rank previous a waiting
    let suspended := (nativeScoredRank_tallyFrames ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z q unitScore).1
    let frame := scoredTerminalMotionFrame ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
      (.inl (.inr (.inl q))) (suspended :: history) a
    ((nativeTerminalWith unitScore).par
      ((.inr (.inl .idle), frame :: suspended :: history), a)).contour.1 =
      params.owner := by
  intro history params suspended frame
  have inherited := scoredTerminal_root_under_motionFrame ec e F
    (nativeRowWith unitScore) nativeRoot nativeRootSpace forward p rounds capacity N depth hN hdepth
    classify θ b precision (.inr (.inl q)) (.inl none) frame suspended history a rfl rfl
    (fun _ => rfl)
  refine inherited.trans ?_
  rw [scoreTerminal_root_context ec e F (nativeRowWith unitScore) nativeRoot nativeRootSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision (suspended :: history) a]
  let projected := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision history
  let loaded := (nativeRowWith unitScore).par ((.inl (.inl none), projected), a)
  have gathered := scoredTallyRowSystem_tally_params ec e row replayRow hcontext
    RankTallyParams.place RankTallyParams.place_space p capacity N classify θ b precision
        nativeTally
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap)
    RankTallyParams.select RankTallyParams.select_space RankTallyParams.place_bound
    RankTallyParams.scope unitScore projected a
  change _ = (loaded.1.1).owner
  have ownerEq := congrArg (fun (args : RankTallyParams m × _) => args.1.owner) gathered
  change (loaded.1.1).owner = nativeRoot loaded at ownerEq
  rw [ownerEq]
  rfl

open ScoreStack.BucketRank in
private theorem nativeScoredRank_pass_rows (unitScore : Option e.ScheduledNode)
    (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
    (previous : Bool) (a : α) (waiting : List (nativeRankedWith unitScore).Frame) :
    let protocol := scoredTerminalRankProtocol e K
    let history := routedPassHistory protocol (nativeTerminalWith unitScore) k cap hcap
      rank previous a waiting
    let projected := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision history
    projected.filterMap (fun f => (ScoreStack.rowPart f.1).map (fun r => (r, none))) =
      (nativeRowsWith unitScore) ((.inr (.inl rank), none) :: waiting) := by
  intro protocol history projected
  let rootHistory := routedWaiting protocol (nativeTerminalWith unitScore) k cap hcap
    ((.inr (.inl rank), none) :: waiting)
  exact nativeScoredRank_rows_append_marker ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore rootHistory
    (if previous then min rank.place (cap a) - 1 else min rank.place (cap a))

private theorem nativeScoredRank_probe_replay (unitScore : Option e.ScheduledNode)
    (a : α) (waiting : List (nativeTerminalWith unitScore).Frame)
    (z : (nativeTally).Z) (q : ScoreTerminalTour.Request (Node K) (Candidate K)) :
    let replay := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    let frames := nativeScoredRank_tallyFrames ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z q unitScore
    let original := (nativeRowWith unitScore).par ((.inl (.inl none), replay waiting), a)
    let request := (.inl ScoreStack.digitCall : ScoreStack.StackRequest e K)
    let resumed := (nativeRowWith unitScore).par ((request, replay (frames.1 :: waiting)), a)
    RankTallyParams.place resumed.1.1 = RankTallyParams.place original.1.1 ∧
      nativeRoot resumed = original.1.1.owner := by
  intro replay frames original request resumed
  have projected : replay (frames.1 :: waiting) = (.inl (.inl none), none) :: replay waiting := by
    rfl
  change RankTallyParams.place
      ((nativeRowWith unitScore).par ((request, replay (frames.1 :: waiting)), a)).1.1 =
      RankTallyParams.place original.1.1 ∧ nativeRoot
      ((nativeRowWith unitScore).par ((request, replay (frames.1 :: waiting)), a)) =
        original.1.1.owner
  rw [projected]
  exact ⟨rfl, rfl⟩

open ScoreStack.BucketRank in
/-- The lower calls of a retained tally on the actual rank-pass stack.
The reader uses the row controller, and the motion proof uses its guarded callbacks. -/
@[expose] def NativeRetainedTallyChildren {ι : Type}
    (unitScore : Option e.ScheduledNode := none)
    (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
    (previous : Bool) (a : α) (waiting : List (nativeRankedWith unitScore).Frame)
    (moves : PairedRowMotion m K) (read : Node K → ℕ → ℕ → Dig)
    (W fuel rowFactor frameFactor digitCredit guardCharge motionBase coeff : ℕ)
    (Inv : ℕ × ℕ × C → Prop) (AnswerOk : ScoredTerminalReply K → Prop)
    (keep : (ℕ × C) → ℕ → ℕ → Bool) (streams : (ℕ × C) → RetentionInputDigits ι)
    (positions : (ℕ × C) → ℕ → Option ι) : Prop :=
  let terminal := nativeTerminalWith unitScore
  let protocol := scoredTerminalRankProtocol e K
  let history := routedPassHistory protocol terminal k cap hcap rank previous a waiting
  let params := nativeScoredRankPassParams ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore rank previous a
        waiting
  let rowStack := (nativeRowsWith unitScore) ((.inr (.inl rank), none) :: waiting)
  let owner := replayRoot rounds depth params.owner
  let graph := SourceTour.graph p rounds N owner moves.left moves.back F a
  let model : ScoreTerminalTour.Request (Node K) (Candidate K) → (ℕ × ℕ × C) →
      ScoreTerminalTour.Answer (Node K) × ℕ × ℕ × C :=
    retainedTallyReply graph params.place read
  ∀ z q live, (nativeTally).Saves params z q → Inv live →
    let (suspended, phase) := nativeScoredRank_tallyFrames ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z q unitScore
    let query : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inl (.inr (.inl q))))
    let reply := (model q live).map (fun r => .inl (.inl (.inl (.inl r)))) id
    (terminal.encFrame suspended).length + 1 ≤ fuel ∧
      (terminal.encFrame suspended).length ≤ W ∧ Inv reply.2 ∧
      (terminal.encFrame (query, none)).length ≤ W ∧ AnswerOk reply.1 ∧
      (ScoreTerminalTour.usesProbe q = true →
        let route (r : ScoreStack.TourCall K) :
            WalkCall (ScoreStack.StackRequest e K) K := .inl (.inl (.inl r))
        let credit := max ((terminal.encFrame (phase false)).length + 1)
          ((terminal.encFrame (phase true)).length + 1)
        let offset := ScoreTerminalTour.digitOffset params.place q live.1
        (terminal.encFrame (route (.inr (.inr .guard)), none)).length ≤ W ∧
        ∃ (localFuel rowBound : ℕ) (need : RowOutputStack.Request e K → ℕ),
          (terminal.encFrame suspended).length + 1 +
              (credit + if offset.isSome then digitCredit + localFuel else 0) ≤ fuel ∧
          ∀ node offsetValue, offset = some (node, offsetValue) →
            ∃ rowQuery, params.owner.query = some rowQuery ∧
              let j := params.place + 4 - offsetValue
              let (_, rowState) := live
              let (source, _) := rowState
              let score := RowOutputStack.scoreProc e m p.walk capacity N K classify θ b
                precision unitScore
              let reply := RowOutputStack.scoreRowReply (S := ℕ × C) (K := K) e m p.walk capacity N
                rowQuery (keep rowState) (streams rowState) (positions rowState)
              let native (r : RowOutputStack.Request e K) :=
                Calls row.body row.encFrame (encPair encNat ec) a rowBound rowStack
                  (((r, none), none), rowState) (need r) (reply r rowState)
                  (fun v => AnswerOk (.inl (.inl (.inr v))))
              (terminal.encFrame (route ScoreStack.digitCall, none)).length ≤ W ∧
              (terminal.encFrame (.inl (.inl (.inr (.inl ()))), none)).length ≤ W ∧
              rowFactor * (rowBound + 1) + 2 * (encNat 0).length + 1 ≤ W ∧
              read node source j = RowOutputStack.scoreRowDigit e m p.walk capacity N K
                classify θ b precision rowQuery node j (keep rowState) (streams rowState)
                (positions rowState) unitScore ∧
              (∀ f r, score.Saves ((rowQuery, node), j) f r →
                frameFactor * ((score.enc f).length + 1) + rowFactor * need r ≤ localFuel) ∧
              RowOutputStack.ScoreRowCalls m p.walk capacity N rowQuery j precision
                native unitScore) ∧
      (∀ r, scoredMotionQuery q = some r →
        let frame := scoredTerminalMotionFrame ec e F (nativeRowWith unitScore) nativeRoot
          nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
          (.inl (.inr (.inl q))) (suspended :: history) a
        let (_, source, _) := live
        let moved := transitionReply graph r source
        let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inr (.inl r))
        let clock := (owner.query.getD ⟨0, 0, 0⟩).budget
        (terminal.encFrame (entry, none)).length ≤ W ∧
        AnswerOk (.inl (motionReply moved.1)) ∧
        ∃ fixedCost : ℕ,
          let lowerFuel := motionBase + coeff * clock + fixedCost
          let cost := 2 * (encWalkCall (ScoreStack.encRequest e K) K entry).length +
            guardCharge + lowerFuel
          (terminal.encFrame suspended).length + 1 +
              ((terminal.encFrame frame).length + 1 + cost) ≤ fuel ∧
          ScoredGuardedChildren ec e F (nativeRowWith unitScore) nativeRoot nativeRootSpace forward
            p rounds capacity N depth hN hdepth classify θ b precision
            moves owner r a W coeff Inv AnswerOk)

open ScoreStack.BucketRank in
/-- Execute one source bucket on its physical rank-pass history.
The source graph's tally supplies the raw run at the controller's actual parameters.
Queries that need neither a digit read nor motion are answered locally.
The guarded digit reader uses the row registered by the rank pass. Its recursive calls
are the retained-ordinal, exposure, and arithmetic routes of that row. Source guards accept
without a call, so the count is `nativeSourceBucketCount`.
The motion callback receives the replayed owner and the predecessor's legality. -/
theorem nativeScoredRankPass_calls_of_retained {ι : Type} (hθ : 0 ≤ θ)
    (scopeReplay : Context.ScopeReplay p rounds N
      (fun frames a => replayRow (row.par ((.inl (.inr (.inl none)), frames), a)))
      (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)))
    (unitScore : Option e.ScheduledNode := none) :
    ∃ rowFactor frameFactor digitCredit guardCharge motionBase minCoeff : ℕ,
    0 < rowFactor ∧ 0 < frameFactor ∧
    ∀ coeff : ℕ, minCoeff ≤ coeff →
    ∀ (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
    (previous : Bool) (a : α) (waiting : List (nativeRankedWith unitScore).Frame)
    (moves : PairedRowMotion m K) (read : Node K → ℕ → ℕ → Dig)
    (word cursor : ℕ) (memory : C) (W fuel : ℕ)
    (Inv : ℕ × ℕ × C → Prop) (AnswerOk : ScoredTerminalReply K → Prop)
    (keep : (ℕ × C) → ℕ → ℕ → Bool) (streams : (ℕ × C) → RetentionInputDigits ι)
    (positions : (ℕ × C) → ℕ → Option ι),
    let terminal := nativeTerminalWith unitScore
    let protocol := scoredTerminalRankProtocol e K
    let history := routedPassHistory protocol terminal k cap hcap rank previous a waiting
    let params := nativeScoredRankPassParams ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      rank previous a waiting
    let owner := replayRoot rounds depth params.owner
    let count := nativeSourceBucketCount F a p rounds N owner moves.left moves.back read
      cursor params.place word
    let output : ScoredTerminalReply K :=
      .inl (.inl (.inl (.inl (some (.inl (min k count))))))
    (∀ row dir port cursor, row.clock = 0 → moves.move row dir port cursor = none) →
    params.owner = owner →
    (terminal.encFrame (protocol.tally, none)).length ≤ W → fuel ≤ W →
    (∀ bits, AnswerOk (.inl (.inl (.inl (.inr bits))))) →
    (∀ live, Inv live → (encMotionState ec live).length ≤ W) →
    (∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a)) →
    (∀ r l live, row.leaf (((r, l.map fun f => (f.1, none)), live), a) =
      row.leaf (((r, l), live), a)) →
    (∀ value, unitScore = some value → ∃ r i,
      params.owner.row = some r ∧ r.task.kind = .score i) →
    NativeRetainedTallyChildren ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      rank previous a waiting moves read
      W fuel rowFactor frameFactor digitCredit guardCharge motionBase coeff
      Inv AnswerOk keep streams positions →
    Inv (word, cursor, memory) →
    AnswerOk output →
    Calls terminal.withRequestTrace.body terminal.encFrame (encMotionState ec) a W history
      (((protocol.tally, none), none), word, cursor, memory) fuel
      (output, word, cursor, memory) AnswerOk := by
  obtain ⟨rowFactor, frameFactor, digitCredit, rowFactorPos, frameFactorPos, runProbe⟩ :=
    scoredTerminal_replayedProbe_calls_of_rows (φ := Query K) (β := Answer K) (ι := ι)
      ec e F row replayRow hcontext
      RankTallyParams.place RankTallyParams.place_space forward p rounds capacity N depth hN hdepth
      classify θ b precision nativeTally (RankTallyParams.initial ∘ cap)
      (RankTallyParams.initial_space cap hcap) RankTallyParams.select
      RankTallyParams.select_space RankTallyParams.place_bound RankTallyParams.scope
      RankTallyParams.scope_place hθ unitScore
  have scoreScope : Context.ScopeReplay p rounds N
      (fun waiting a => nativeRoot ((nativeRowWith unitScore).par
        ((scoredOrdinalCall (.inr (.inl none)), waiting), a)))
      (fun r => (scoredOrdinalCall (.inr (.inr (.inl (.inl r)))), none)) :=
    scopeReplay.transport (fun fs => fs.filterMap fun f =>
      (ScoreStack.rowPart f.1).map (fun r => (r, none))) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨guardCharge, motionBase, minCoeff, runGuard⟩ :=
    scoredTerminal_guarded_graph_calls ec e F (nativeRowWith unitScore) nativeRoot nativeRootSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision scoreScope
  refine ⟨rowFactor, frameFactor, digitCredit, guardCharge, motionBase, minCoeff,
    rowFactorPos, frameFactorPos, ?_⟩
  intro coeff coeffFits rank previous a waiting moves read word cursor memory
    W fuel Inv AnswerOk keep streams positions terminal protocol history params owner count output
    zeroMotion fixedOwner frameSpace fuelFits smallOk stateSpace hpar hleaf scoreOwner children
    valid good
  let rowStack := (nativeRowsWith unitScore) ((.inr (.inl rank), none) :: waiting)
  let graph := SourceTour.graph p rounds N owner moves.left moves.back F a
  let model : ScoreTerminalTour.Request (Node K) (Candidate K) → (ℕ × ℕ × C) →
      ScoreTerminalTour.Answer (Node K) × ℕ × ℕ × C :=
    retainedTallyReply graph params.place read
  have ⟨control, rawRun⟩ := nativeRankTally_graph_runsTo m F a p rounds N K depth k hN hdepth
    params moves read word cursor memory
  refine scoredTerminal_replayedTally_calls ec e F row replayRow hcontext
    RankTallyParams.place RankTallyParams.place_space forward p rounds capacity N depth hN hdepth
    classify θ b precision nativeTally (RankTallyParams.initial ∘ cap)
    (RankTallyParams.initial_space cap hcap) RankTallyParams.select RankTallyParams.select_space
    RankTallyParams.place_bound RankTallyParams.scope unitScore history a (word, cursor, memory)
    (some (.inl (min k count)), word, cursor, memory) W fuel Inv AnswerOk model
    rawRun frameSpace stateSpace ?_ valid good
  intro z q live physicalSave hInv
  have save : (nativeTally).Saves params z q := physicalSave
  unfold NativeRetainedTallyChildren at children
  obtain ⟨localBudget, frameFits, remains, queryFits, goodReply, probeRun, motionRun⟩ :=
    children z q live save hInv
  change Inv (model q live).2 at remains
  change AnswerOk (.inl (.inl (.inl (.inl (model q live).1)))) at goodReply
  refine ⟨frameFits, remains, ?_⟩
  let tour := retainedTallyMotion C graph
  let move (r : Query K) (s : ℕ × C) := (transitionReply graph r s.1).map id
    (fun target => (target, s.2))
  have mark : tour.mark = SourceTour.mark :=
    (congrArg Tour.Control.mark control).trans
      (SourceTour.graph_mark p rounds N owner moves.left moves.back F a)
  by_cases probe : ScoreTerminalTour.usesProbe q = true
  · let frames := nativeScoredRank_tallyFrames ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z q unitScore
    obtain ⟨guardFits, localFuel, rowBound, need, paid, reader⟩ := probeRun probe
    refine ⟨_, paid, ?_⟩
    have budget := (Nat.le_add_left _ _).trans (paid.trans fuelFits)
    have replay := nativeScoredRank_probe_replay ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore a history z q
    obtain ⟨placeEq, rowEq⟩ := replay
    have run := runProbe (fun _ node s => read node s.1) tour move mark q probe
      (frames.1 :: history) a live W rowBound
      localFuel need (keep live.2) (streams live.2) (positions live.2) AnswerOk
    let projected := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
      (frames.1 :: history)
    change replayRow
      ((nativeRowWith unitScore).par ((.inl ScoreStack.digitCall, projected), a)).2.1 =
        params.owner at rowEq
    let projectRows (l : List (nativeRowWith unitScore).Frame) : List row.Frame :=
      l.filterMap fun f => (ScoreStack.rowPart f.1).map (fun r => (r, none))
    have sameRows : projectRows projected = rowStack :=
      nativeScoredRank_pass_rows ec e F row replayRow hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      rank previous a waiting
    dsimp only at run placeEq
    erw [placeEq, rowEq] at run
    refine run queryFits guardFits (stateSpace _ hInv) (stateSpace _ remains) budget
      smallOk goodReply hpar hleaf scoreOwner ?_
    intro node offset found
    obtain ⟨rowQuery, rowQueryEq, entryFits, checkFits, rowsFit, digitEq, charge, calls⟩ :=
      reader node offset found
    refine ⟨rowQuery, rowQueryEq, entryFits, checkFits, rowsFit, digitEq, charge, ?_⟩
    let j := params.place + 4 - offset
    let reply := RowOutputStack.scoreRowReply (S := ℕ × C) (K := K) e m p.walk capacity N rowQuery
      (keep live.2) (streams live.2) (positions live.2)
    change RowOutputStack.ScoreRowCalls m p.walk capacity N rowQuery j precision
      (fun r => Calls row.body row.encFrame (encPair encNat ec) a rowBound
        (projectRows projected) (((r, none), none), live.2) (need r) (reply r live.2)
        (fun v => AnswerOk (.inl (.inl (.inr v))))) unitScore
    rw [sameRows]
    exact calls
  cases motion : scoredMotionQuery q with
  | some r =>
    let suspended := (nativeScoredRank_tallyFrames ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z q unitScore).1
    let frame := scoredTerminalMotionFrame ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
      (.inl (.inr (.inl q))) (suspended :: history) a
    obtain ⟨_, bounds⟩ := nativeRankTally_saved_bounds m F p rounds N K depth k hN hdepth
    obtain ⟨_, _, legal, _⟩ := (bounds params).2 a moves read save
      (Prod.fst live) (Prod.fst (Prod.snd live))
    obtain ⟨normalized, predecessor⟩ := legal motion
    have replay := nativeScoredRankPass_motion_context ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      rank previous a waiting z q
    obtain ⟨entryFits, admitted, fixedCost, paid, children⟩ := motionRun r motion
    let trail := frame :: suspended :: history
    let entry : WalkCall (ScoreStack.StackRequest e K) K := .inl (.inr (.inl r))
    let lowerFuel := motionBase + coeff * (owner.query.getD ⟨0, 0, 0⟩).budget + fixedCost
    let childFuel := 2 * (encWalkCall (ScoreStack.encRequest e K) K entry).length +
      guardCharge + lowerFuel
    have childFits : childFuel ≤ W := by
      exact (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (paid.trans fuelFits))
    have rooted : scoredTerminalRoot ec e F (nativeRowWith unitScore) nativeRoot nativeRootSpace
        forward p rounds capacity N depth hN hdepth classify θ b precision trail a = owner := by
      change replayRoot rounds depth
        ((terminal.par ((.inr (.inl .idle), trail), a)).contour.1) = owner
      exact congrArg (replayRoot rounds depth) replay
    have child : Calls terminal.withRequestTrace.body terminal.encFrame (encMotionState ec)
        a W trail (((entry, none), none), live) childFuel
        ((transitionReply graph r (Prod.fst (Prod.snd live))).map
          (Sum.inl ∘ motionReply) (live.1, ·, Prod.snd (Prod.snd live))) AnswerOk := by
      obtain ⟨w, x, mem⟩ := live
      have run := runGuard coeff fixedCost coeffFits moves zeroMotion r trail a
        w x mem W Inv AnswerOk
      dsimp only at run
      erw [rooted] at run
      exact run normalized predecessor (replay.trans fixedOwner) entryFits childFits
        stateSpace hInv admitted children
    let moved := move r live.2
    let target := (live.1, moved.2)
    have modelEq : model q live = (scoredMotionAnswer moved.1, target) := by
      rcases live with ⟨word, cursor, memory⟩
      exact scoredMotion_reply F a p rounds N owner moves.left moves.back
        tour control params.place (fun node s => read node s.1) move q word
        (cursor, memory) motion
    let work := (terminal.encFrame frame).length + 1 + childFuel
    have budget : (terminal.encFrame suspended).length + 1 + work ≤ fuel := paid
    have workFits : work ≤ W := (Nat.le_add_left _ _).trans (budget.trans fuelFits)
    have targetFits : (encMotionState ec target).length ≤ W := by
      rw [modelEq] at remains
      exact stateSpace _ remains
    rw [modelEq] at goodReply
    refine ⟨work, budget, ?_⟩
    rw [modelEq]
    exact scoredTerminal_score_motion_calls ec e F (nativeRowWith unitScore) nativeRoot
      nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision q r motion
      (suspended :: history)
      a live target moved.1 W childFuel AnswerOk queryFits workFits (stateSpace live hInv)
      targetFits goodReply child
  | none =>
    refine ⟨0, ?_, ?_⟩
    · rw [Nat.add_zero]
      exact localBudget
    have native := scoredTerminal_replayedTally_local_body ec e F row replayRow hcontext
      RankTallyParams.place RankTallyParams.place_space forward p rounds capacity N depth hN hdepth
      classify θ b precision nativeTally (RankTallyParams.initial ∘ cap)
      (RankTallyParams.initial_space cap hcap) RankTallyParams.select
      RankTallyParams.select_space RankTallyParams.place_bound RankTallyParams.scope
      RankTallyParams.scope_place unitScore history z a q live (Bool.eq_false_iff.mpr probe) motion
    have modelEq : scoredLocalReply params.place zeroDig q live = model q live := by
      change _ = ScoreTerminalTour.reply tour params.place (fun node s => read node s.1)
        move q live
      refine scoredLocalReply_eq tour mark params.place (fun node s => read node s.1)
        move zeroDig q live motion ?_
      intro node offset found
      exact (probe (ScoreTerminalTour.digitOffset_usesProbe found)).elim
    let query : WalkCall (ScoreStack.StackRequest e K) K :=
      .inl (.inl (.inl (.inr (.inl q))))
    let suspended := (nativeScoredRank_tallyFrames ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap z q unitScore).1
    change terminal.withRequestTrace.body
        (((((query, none), none), suspended :: history), live), a) =
      (let reply := scoredLocalReply params.place zeroDig q live
       (.inr (.inl (.inl (.inl (.inl reply.1)))), reply.2)) at native
    rw [modelEq] at native
    exact .ret native queryFits (stateSpace live hInv) goodReply

open ScoreStack.BucketRank in
/-- The first pass uses the capped precision and the second uses its predecessor.
Both recover the same row and the input's precision roof. The equality gives
the complete parameter record required by the raw tally run. -/
theorem nativeScoredRankPassParams_replay (unitScore : Option e.ScheduledNode := none)
    (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
    (previous : Bool) (a : α)
    (waiting : List (nativeRankedWith unitScore).Frame) :
    let callers := (.inr (.inl rank), none) :: waiting
    let params := nativeScoredRankPassParams ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      rank previous a waiting
    let v := if previous then min rank.place (cap a) - 1 else min rank.place (cap a)
    params.place = v ∧
      params =
        ⟨cap a, v, replayRow (row.par
          ((.inl (.inr (.inl none)), (nativeRowsWith unitScore) callers), a))⟩ := by
  intro callers params
  let protocol := scoredTerminalRankProtocol e K
  let ordinary := routedWaiting protocol (nativeTerminalWith unitScore) k cap hcap callers
  let ordinaryRequests := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision ordinary
  let v := if previous then min rank.place (cap a) - 1 else min rank.place (cap a)
  have valid : v ≤ cap a := by
    cases previous
    · exact Nat.min_le_right ..
    · exact (Nat.sub_le ..).trans (Nat.min_le_right ..)
  let history := ordinary ++
    [(protocol.marker (min rank.place (cap a), previous), none)]
  let projected := scoredTerminalRowWaiting ec e F (nativeRowWith unitScore) nativeRoot
    nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision history
  let dispatcher := ScoreTerminalTour.RoutedTally.systemWithReplay
    (readAt := fun _ _ _ _ => zeroDig)
    (other := fun params q s => scoredLocalReply (RankTallyParams.place params) zeroDig q s)
    RankTallyParams.place_space (budget_const zeroDig)
    (localScoreReply_space ec RankTallyParams.place RankTallyParams.place_space
      RankTallyParams.place_bound)
    (RankTallyParams.initial ∘ cap) (RankTallyParams.initial_space cap hcap) RankTallyParams.select
    RankTallyParams.select_space nativeTally
  let update := (RankTallyParams.scope (m := m)).withRequest (encScoredQuery K)
  let placeSpace := budget_comp_linear (g := RankTallyParams.place) RankTallyParams.place_space
    (fst (encRankTallyParams (m := m)) (encScoredQuery K))
  let tourHistory := ScoreStack.tourWaiting (tourScope := update) dispatcher row p.walk capacity N
    classify θ b precision replayRow (RankTallyParams.place ∘ Prod.fst) hcontext placeSpace
    projected
  have marker : ScoreTerminalTour.RoutedTally.replayPrecision tourHistory = some v :=
    scoredTerminal_rank_pass_precision (tourScope := update) ec e F dispatcher row replayRow
      (RankTallyParams.place ∘ Prod.fst) hcontext placeSpace forward p rounds capacity N depth hN
          hdepth
      classify θ b precision unitScore k rank.place cap hcap previous a callers
  have selected : dispatcher.par ((.inl none, tourHistory), a) =
      (RankTallyParams.select (RankTallyParams.initial (cap a), some v), .nop) := by
    rw [ScoreTerminalTour.RoutedTally.systemWithReplay_parameters, marker]
    rfl
  have prepared := ScoreStack.system_tour_parameters (tourScope := update) dispatcher row
    p.walk capacity N classify θ b precision replayRow
        (RankTallyParams.place ∘ Prod.fst) hcontext placeSpace
    (.inl none) projected a
  change ((nativeRowWith unitScore).par ((.inl (.inl none), projected), a)).1 = update.update
    (dispatcher.par ((.inl none, tourHistory), a),
      replayRow ((nativeRowWith unitScore).par ((.inl (.inl none), projected), a)).2.1) at prepared
  let viewParams := (nativeRowWith unitScore).par ((.inl (.inl none), projected), a)
  change viewParams.1.1.place = v ∧
    viewParams.1.1 = ⟨cap a, v,
      nativeRoot ((nativeRowWith unitScore).par ((.inl (.inl none), ordinaryRequests), a))⟩
  dsimp only [viewParams]
  rw [prepared, selected, ScoreStack.TourScope.withRequest_apply]
  constructor
  · exact (RankTallyParams.scope_place _ _).trans (RankTallyParams.place_select_initial _ _ valid)
  · change RankTallyParams.mk (cap a) v
      (nativeRoot ((nativeRowWith unitScore).par ((.inl (.inl none), projected), a))) = _
    apply congrArg (RankTallyParams.mk (cap a) v)
    exact congrArg (fun requests =>
      replayRow (row.par ((ScoreStack.rowIdle, requests), a)))
      (nativeScoredRank_pass_rows ec e F row replayRow hcontext forward p rounds capacity N depth
        hN hdepth classify θ b precision k cap hcap unitScore rank previous a waiting)

open ScoreStack.BucketRank in
/-- An admitted detector rank installs the same walked score row for each pass.
The precision bit selects the capped place or its predecessor. -/
theorem nativeScoredRankPassParams_detector (unitScore : Option e.ScheduledNode := none)
    (scale roof : ℕ) (parent : Context m) (site : DetectorSite)
    (current : VectorPrefixContext) (a : α) (waiting : List (nativeRankedWith unitScore).Frame)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => replayRow (row.par ((.inl (.inr (.inl none)), frames), a)))
      (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)))
    (parentEq : replayRow (row.par ((.inl (.inr (.inl none)), (nativeRowsWith unitScore) waiting),
      a)) = parent)
    {rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K)}
    (found : detectorRankEntry (sourceDetectorScopeRouting e K) p.A p.walk scale rounds
        roof parent site current =
      some rank) :
    ∃ detector, RankTallyParams.replayDetector p.walk scale rounds roof parent site current =
      some detector ∧ detector.owner.rowBudget + current.slack ≤ parent.rowBudget ∧
        ∀ previous : Bool,
      let params := nativeScoredRankPassParams ec e F row replayRow hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
          rank previous a waiting
      let v := if previous then min rank.place (cap a) - 1 else min rank.place (cap a)
      params.place = v ∧ params = ⟨cap a, v, detector.owner⟩ := by
  obtain ⟨detector, plan, selected, _, rfl, replayed, _, _, _, drop⟩ :=
    detectorRankEntry_scope (sourceDetectorScopeRouting e K) p K p.walk scale rounds N roof found
  let scope := DetectorScope.ofWalk parent.rowBudget site plan.digit.walk
  let rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K) :=
    ⟨detector.requested, some (detectorScopeCall e K scope)⟩
  refine ⟨detector, selected, drop, fun previous => ?_⟩
  obtain ⟨place, actual⟩ :=
    nativeScoredRankPassParams_replay ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
        rank previous a waiting
  refine ⟨place, actual.trans ?_⟩
  apply congrArg (RankTallyParams.mk _ _)
  change replayRow (row.par ((.inl (.inr (.inl none)),
    (nativeRowsWith unitScore) ((.inr (.inl rank), none) :: waiting)), a)) = detector.owner
  rw [nativeScoredRankRowWaiting_detector (unitScore := unitScore)]
  have entered := replay.prepend a [.detectorScope scope] ((nativeRowsWith unitScore) waiting)
  simp only [List.map_singleton, List.singleton_append, List.foldr_cons, List.foldr_nil,
    parentEq] at entered
  exact entered.trans replayed

open ScoreStack.BucketRank in
/-- Compose the two passes of the native scoped rank evaluator from its restoring
tally calls. The counts passed back to the rank controller use its actual replayed
precision and saturate at the requested order statistic. -/
theorem nativeScoredRank_calls_of_tallies (replyBudget : α → ℕ)
    (unitScore : Option e.ScheduledNode := none) :
    let terminal := nativeTerminalWith unitScore
    let protocol := scoredTerminalRankProtocol e K
    let ranked := nativeRankedWith unitScore
    let encReply := encWalkReply (ScoreStack.encReply K) K
    let request := encRoutedRequest (encWalkCall (ScoreStack.encRequest e K) K)
    ∃ R D : ℕ, ∀ (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
      (a : α) (waiting : List ranked.Frame)
      (count : ℕ → ℕ → ℕ) (s : ℕ × C) (W W' n fuel : ℕ),
      let u := min rank.place (cap a)
      let entry := .inr (.inl rank)
      let factor := 2 * Nat.card ranked.κ + 5
      let pass (previous : Bool) := routedPassFrame protocol terminal k cap hcap previous
      let passCharge := max (ranked.encFrame (pass false)).length
        (ranked.encFrame (pass true)).length
      let history (previous : Bool) :=
        routedPassHistory protocol terminal k cap hcap rank previous a waiting
      let tallyParams (previous : Bool) :=
        nativeScoredRankPassParams ec e F row replayRow hcontext forward
          p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
          rank previous a waiting
      factor * (W + 1) ≤ W' →
      passCharge ≤ W' →
      2 * (request entry).length + R + 1 ≤ W' →
      2 * (request entry).length + R + (passCharge + 1 + factor * n) ≤ fuel →
      (encMotionState ec (2 ^ u, s)).length ≤ W' →
      (∀ previous q, q ≤ 2 ^ u →
        Calls terminal.withRequestTrace.body terminal.encFrame (encMotionState ec)
          a W (history previous) (((protocol.tally, none), none), q, s) n
          (.inl (.inl (.inl (.inl (some (.inl (min k (count (tallyParams previous).place q))))))),
            q, s)
          (fun v => (encReply v).length ≤ replyBudget a)) →
      Calls ranked.body ranked.encFrame (encMotionState ec) a W' waiting
        (((entry, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => min k (count v q)) k u), 0, s)
        (fun v => (encRoutedReply encReply k v).length ≤ replyBudget a + D) := by
  intro terminal protocol ranked encReply request
  obtain ⟨R, D, drive⟩ := scoredTerminal_rank_calls_of_counts ec e F (nativeRowWith unitScore)
    nativeRoot nativeRootSpace forward p rounds capacity N depth hN hdepth classify θ b precision
    k cap hcap replyBudget
  refine ⟨R, D, ?_⟩
  intro rank a waiting count s W W' n fuel u entry factor pass passCharge history tallyParams
    hsize hpass hentry hcost hmax runs
  let bucket (v q : ℕ) : Fin (k + 1) :=
    ⟨min k (count v q), Nat.lt_succ_of_le (Nat.min_le_left ..)⟩
  let passCount (previous : Bool) := bucket (if previous then u - 1 else u)
  have markerKind (j : ℕ) :
      terminal.kind (.inl (.inl (.inl (.inl (some j))))) = none := by
    simp only [terminal, nativeScoredTerminal, withScoredTerminalEvaluator, withWalkEvaluator,
      walkEvaluatorKind,
      productMoveToken, Option.elim_none, withScoredEvaluator, system, kind, scoredBackend,
      scoreBaseQuery, ScoreTerminalTour.RoutedTally.scoreRequest, scoredMotionQuery_nop,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine drive rank a waiting bucket passCount s W W' n fuel markerKind
    (fun _ _ _ _ => rfl) hsize hpass hentry hcost hmax ?_
  intro previous q hq
  have readPlace : (tallyParams previous).place = if previous then u - 1 else u :=
    (nativeScoredRankPassParams_replay ec e F row replayRow hcontext forward p rounds capacity N
        depth
      hN hdepth classify θ b precision k cap hcap unitScore rank previous a waiting).1
  have child := runs previous q hq
  rw [readPlace] at child
  exact child

open ScoreStack.BucketRank in
/-- Evaluate a detector's scoped rank from tallies of its walked score row.
Both precision passes use that owner, including its clock and environment, and
restore the original cursor and catalytic state. -/
theorem nativeScoredRank_calls_of_detector_tallies (replyBudget : α → ℕ)
    (unitScore : Option e.ScheduledNode := none) :
    let terminal := nativeTerminalWith unitScore
    let protocol := scoredTerminalRankProtocol e K
    let ranked := nativeRankedWith unitScore
    let encReply := encWalkReply (ScoreStack.encReply K) K
    let request := encRoutedRequest (encWalkCall (ScoreStack.encRequest e K) K)
    ∃ R D : ℕ, ∀ (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
      (a : α) (waiting : List ranked.Frame)
      (scale roof : ℕ) (parent : Context m) (site : DetectorSite) (current : VectorPrefixContext)
      (lower : RankTallyParams m) (count : Context m → ℕ → ℕ → ℕ)
      (s : ℕ × C) (W W' n fuel : ℕ),
      let u := min rank.place (cap a)
      let entry : RoutedRequest (WalkCall (ScoreStack.StackRequest e K) K) :=
        .inr (.inl rank)
      let factor := 2 * Nat.card ranked.κ + 5
      let pass (previous : Bool) := routedPassFrame protocol terminal k cap hcap previous
      let passCharge := max (ranked.encFrame (pass false)).length
        (ranked.encFrame (pass true)).length
      let history (previous : Bool) :=
        routedPassHistory protocol terminal k cap hcap rank previous a waiting
      Context.ScopeReplay p rounds N
        (fun frames a => replayRow (row.par ((.inl (.inr (.inl none)), frames), a)))
        (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)) →
      replayRow (row.par ((.inl (.inr (.inl none)), (nativeRowsWith unitScore) waiting), a)) =
        parent →
      detectorRankEntry (sourceDetectorScopeRouting e K) p.A p.walk scale rounds
        roof parent site current =
        some rank →
      RankTallyParams.replayDetector p.walk scale rounds roof parent site current = some lower →
      factor * (W + 1) ≤ W' →
      passCharge ≤ W' →
      2 * (request entry).length + R + 1 ≤ W' →
      2 * (request entry).length + R + (passCharge + 1 + factor * n) ≤ fuel →
      (encMotionState ec (2 ^ u, s)).length ≤ W' →
      (∀ previous q, q ≤ 2 ^ u →
        let v := if previous then u - 1 else u
        let actual := nativeScoredRankPassParams ec e F row replayRow hcontext forward
          p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
          rank previous a waiting
        actual = ⟨cap a, v, lower.owner⟩ →
        replayRoot rounds depth lower.owner = lower.owner →
        Calls terminal.withRequestTrace.body terminal.encFrame (encMotionState ec)
          a W (history previous) (((protocol.tally, none), none), q, s) n
          (.inl (.inl (.inl (.inl (some (.inl (min k (count lower.owner v q))))))), q, s)
          (fun v => (encReply v).length ≤ replyBudget a)) →
      Calls ranked.body ranked.encFrame (encMotionState ec) a W' waiting
        (((entry, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => min k (count lower.owner v q)) k u), 0, s)
        (fun v => (encRoutedReply encReply k v).length ≤ replyBudget a + D) := by
  intro terminal protocol ranked encReply request
  obtain ⟨R, D, run⟩ := nativeScoredRank_calls_of_tallies ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap replyBudget unitScore
  refine ⟨R, D, ?_⟩
  intro rank a waiting scale roof parent site current lower count s W W' n fuel
    u entry factor pass passCharge history replay owner found selected
    width passRoom entryRoom cost live tally
  obtain ⟨walked, replayed, _, both⟩ := nativeScoredRankPassParams_detector
    ec e F row replayRow hcontext forward p rounds capacity N depth hN hdepth classify θ b precision
    k cap hcap unitScore scale roof parent site current a waiting replay owner found
  have same := Option.some.inj (replayed.symm.trans selected)
  subst walked
  refine run rank a waiting (count lower.owner) s W W' n fuel
    width passRoom entryRoom cost live ?_
  intro previous q hq
  have place := (both previous).1
  have stable := RankTallyParams.replayDetector_root p.walk scale rounds roof depth hdepth selected
  have child := tally previous q hq (both previous).2 stable
  rw [place]
  exact child

open ScoreStack.BucketRank in
/-- Space, state, and lower-call requirements for both passes of a retained rank.
The ranked controller uses the larger workspace, with the same tally allowance
for either pass. -/
@[expose] def NativeDetectorRankInputs {ι : Type}
    (unitScore : Option e.ScheduledNode := none)
    (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
    (a : α) (waiting : List (nativeRankedWith unitScore).Frame) (moves : PairedRowMotion m K)
    (read : Node K → ℕ → ℕ → Dig) (s : ℕ × C)
    (W W' n fuel R rowFactor frameFactor digitCredit guardCharge motionBase coeff replyBudget : ℕ)
    (Inv : ℕ × ℕ × C → Prop) (keep : (ℕ × C) → ℕ → ℕ → Bool)
    (streams : (ℕ × C) → RetentionInputDigits ι)
    (positions : (ℕ × C) → ℕ → Option ι) : Prop :=
  let terminal := nativeTerminalWith unitScore
  let protocol := scoredTerminalRankProtocol e K
  let ranked := nativeRankedWith unitScore
  let encReply := encWalkReply (ScoreStack.encReply K) K
  let request := encRoutedRequest (encWalkCall (ScoreStack.encRequest e K) K)
  let u := min rank.place (cap a)
  let entry : RoutedRequest (WalkCall (ScoreStack.StackRequest e K) K) :=
    .inr (.inl rank)
  let factor := 2 * Nat.card ranked.κ + 5
  let pass (previous : Bool) := routedPassFrame protocol terminal k cap hcap previous
  let passCharge := max (ranked.encFrame (pass false)).length
    (ranked.encFrame (pass true)).length
  let validReply (v : ScoredTerminalReply K) := (encReply v).length ≤ replyBudget
  factor * (W + 1) ≤ W' ∧
  passCharge ≤ W' ∧
  2 * (request entry).length + R + 1 ≤ W' ∧
  2 * (request entry).length + R + (passCharge + 1 + factor * n) ≤ fuel ∧
  (encMotionState ec (2 ^ u, s)).length ≤ W' ∧
  (∀ r dir port cursor, r.clock = 0 → moves.move r dir port cursor = none) ∧
  (terminal.encFrame (protocol.tally, none)).length ≤ W ∧ n ≤ W ∧
  (∀ bits, validReply (.inl (.inl (.inl (.inr bits))))) ∧
  (∀ v ≤ k, validReply (.inl (.inl (.inl (.inl (some (.inl v))))))) ∧
  (∀ live, Inv live → (encMotionState ec live).length ≤ W) ∧
  (∀ q ≤ 2 ^ u, Inv (q, s)) ∧
  (∀ r l, row.par ((r, l.map fun f => (f.1, none)), a) = row.par ((r, l), a)) ∧
  (∀ r l live, row.leaf (((r, l.map fun f => (f.1, none)), live), a) =
    row.leaf (((r, l), live), a)) ∧
  (∀ previous, NativeRetainedTallyChildren ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    rank previous a waiting moves read
    W n rowFactor frameFactor digitCredit guardCharge motionBase coeff
    Inv validReply keep streams positions)

open ScoreStack.BucketRank in
/-- Run both precision passes of an admitted detector rank using its retained
score tour. The caller supplies certificates for the lower row and motion calls
on the actual pass histories. The detector scope fixes the owner in both passes. -/
theorem nativeScoredRank_calls_of_detector_retained {ι : Type} (hθ : 0 ≤ θ)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => replayRow (row.par ((.inl (.inr (.inl none)), frames), a)))
      (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)))
    (replyBudget : α → ℕ) (unitScore : Option e.ScheduledNode := none) :
    let ranked := nativeRankedWith unitScore
    let encReply := encWalkReply (ScoreStack.encReply K) K
    ∃ R D rowFactor frameFactor digitCredit guardCharge motionBase minCoeff : ℕ,
    0 < rowFactor ∧ 0 < frameFactor ∧
    ∀ coeff : ℕ, minCoeff ≤ coeff →
    ∀ (rank : RankEntry (WalkCall (ScoreStack.StackRequest e K) K))
      (a : α) (waiting : List ranked.Frame)
      (scale roof : ℕ) (parent : Context m) (site : DetectorSite) (current : VectorPrefixContext)
      (lower : RankTallyParams m) (moves : PairedRowMotion m K)
      (read : Node K → ℕ → ℕ → Dig) (s : ℕ × C) (W W' n fuel : ℕ) (Inv : ℕ × ℕ × C → Prop)
      (keep : (ℕ × C) → ℕ → ℕ → Bool)
      (streams : (ℕ × C) → RetentionInputDigits ι)
      (positions : (ℕ × C) → ℕ → Option ι),
      let u := min rank.place (cap a)
      let entry : RoutedRequest (WalkCall (ScoreStack.StackRequest e K) K) :=
        .inr (.inl rank)
      let count := nativeSourceBucketCount F a p rounds N lower.owner moves.left moves.back
        read s.1
      replayRow (row.par ((.inl (.inr (.inl none)), (nativeRowsWith unitScore) waiting), a)) =
        parent →
      detectorRankEntry (sourceDetectorScopeRouting e K) p.A p.walk scale rounds
        roof parent site current =
        some rank →
      RankTallyParams.replayDetector p.walk scale rounds roof parent site current = some lower →
      NativeDetectorRankInputs ec e F row replayRow hcontext forward
        p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
        rank a waiting moves read s
        W W' n fuel R rowFactor frameFactor digitCredit guardCharge motionBase coeff (replyBudget a)
        Inv keep streams positions →
      Calls ranked.body ranked.encFrame (encMotionState ec) a W' waiting
        (((entry, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => min k (count v q)) k u), 0, s)
        (fun v => (encRoutedReply encReply k v).length ≤ replyBudget a + D) := by
  intro ranked encReply
  obtain ⟨R, D, runRank⟩ := nativeScoredRank_calls_of_detector_tallies ec e F row replayRow
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    replyBudget unitScore
  obtain ⟨rowFactor, frameFactor, digitCredit, guardCharge, motionBase, minCoeff,
    rowFactorPos, frameFactorPos, runTally⟩ :=
    nativeScoredRankPass_calls_of_retained (ι := ι) ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap hθ replay unitScore
  refine ⟨R, D, rowFactor, frameFactor, digitCredit, guardCharge, motionBase, minCoeff,
    rowFactorPos, frameFactorPos, ?_⟩
  intro coeff coeffFits rank a waiting scale roof parent site current lower moves read
    s W W' n fuel Inv keep streams positions u entry count owner found selected inputs
  obtain ⟨width, passRoom, entryRoom, cost, live, zeroMotion, entryFits, tallyFits,
    smallOk, countOk, stateFits, initial, hpar, hleaf, children⟩ := inputs
  let validReply (v : ScoredTerminalReply K) := (encReply v).length ≤ replyBudget a
  refine runRank rank a waiting scale roof parent site current lower
    (fun owner => nativeSourceBucketCount F a p rounds N owner moves.left moves.back read s.1)
    s W W' n fuel replay owner found selected width passRoom entryRoom cost live ?_
  intro previous q hq v params actual stable
  have fixed : params.owner = replayRoot rounds depth params.owner := by
    rw [actual]
    exact stable.symm
  have ownerRow (value : e.ScheduledNode) (_ : unitScore = some value) :
      ∃ r i, params.owner.row = some r ∧ r.task.kind = .score i := by
    rw [actual]
    obtain ⟨walked, rowEq, kind⟩ := RankTallyParams.replayDetector_score_row
      p.walk scale rounds roof (params := lower) selected
    exact ⟨walked, site.index, rowEq, kind⟩
  have child := runTally coeff coeffFits rank previous a waiting moves read
    q s.1 s.2 W n Inv validReply keep streams positions zeroMotion fixed entryFits tallyFits
    smallOk stateFits hpar hleaf ownerRow (children previous) (initial q hq)
    (countOk _ (Nat.min_le_left ..))
  have vFits : v ≤ cap a := by
    cases previous
    · exact Nat.min_le_right ..
    · exact (Nat.sub_le ..).trans (Nat.min_le_right ..)
  let passParams := nativeScoredRankPassParams ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore rank previous a
        waiting
  have passPlace : passParams.place = v :=
    (congrArg RankTallyParams.place actual).trans (Nat.min_eq_left vFits)
  have passOwner : replayRoot rounds depth passParams.owner = lower.owner :=
    (congrArg (fun args : RankTallyParams m => replayRoot rounds depth args.owner) actual).trans
      stable
  erw [passPlace, passOwner] at child
  exact child

end NativeRankTally

section ScoredOrdinalCalls

variable {α TPar OPar C : Type} {ea : α ↪ List Bool} {encTallyParams : TPar ↪ List Bool}
  {encOrdinalParams : OPar ↪ List Bool} (ec : C ↪ List Bool) (e : NumExpr RowOutputInput)
  {m K : ℕ} (F : PairedTimeLayerFamily ea)
  (tally : ProcSystem ea encTallyParams (ScoreStack.encTourCall K)
    (ScoreStack.encTourReply K) (encMotionState ec))
  (ordinal : ProcSystem ea encOrdinalParams (OrdinalStack.encRequest K)
    (OrdinalStack.encReply K) (encPair encNat ec))
  (ordinalContext : OPar → Context m)
  (ordinalContextSpace :
    ComputableInSpace ordinalContext encOrdinalParams encContext
      fun x => (encOrdinalParams x).length)
  (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)
  (place : TPar → ℕ) (placeSpace : ComputableInSpace place encTallyParams encNat
    fun t => (encTallyParams t).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K) (ScoreStack.encReply K)
    m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
      (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

local notation "ordinalRow" => RowOutputStack.system (e := e) ordinal numericCap numericCapSpace

local notation "rowOrdinalContext" => (ordinalContext ∘ Prod.snd)

/-- The row-output parameters store the ordinary ordinal parameters after the
numeric controller's registers. -/
theorem rowOrdinalContext_space (e : NumExpr RowOutputInput) (f : OPar → Context m)
    (hf : ComputableInSpace f encOrdinalParams encContext fun x => (encOrdinalParams x).length) :
    ComputableInSpace (f ∘ Prod.snd) (RowOutputStack.encParameters e encOrdinalParams)
      encContext fun x => ((RowOutputStack.encParameters e encOrdinalParams) x).length :=
  budget_comp_linear (g := f) hf (snd (encRowOutputRegisters e) encOrdinalParams)

local notation "ordinalRowSpace" => rowOrdinalContext_space e ordinalContext ordinalContextSpace

local notation "ordinalScore" =>
  ScoreStack.system tally ordinalRow p.walk capacity N classify θ b precision
    rowOrdinalContext place ordinalRowSpace placeSpace

local notation "ordinalScoreContext" => (rowOrdinalContext ∘ Prod.fst ∘ Prod.snd)

local notation "ordinalScoreSpace" =>
  scoredRowRoot_space (encTallyParams := encTallyParams) (K := K) rowOrdinalContext ordinalRowSpace

/-- Assemble the ordinal, row arithmetic, score, and terminal controllers on
the same evaluator. Each layer uses the same ordinary row context. -/
abbrev withScoredOrdinalEvaluator :=
  withScoredTerminalEvaluator ec e F ordinalScore ordinalScoreContext ordinalScoreSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

local notation "ordinalTerminal" =>
  withScoredOrdinalEvaluator ec e F tally ordinal ordinalContext ordinalContextSpace
    numericCap numericCapSpace place placeSpace forward p rounds capacity N depth hN hdepth
    classify θ b precision

local notation "terminalRows" =>
  scoredTerminalRowWaiting ec e F ordinalScore ordinalScoreContext ordinalScoreSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision

local notation "numericRows" =>
  ScoreStack.rowWaiting
      (tourScope := TourScope.keep _ _) tally ordinalRow p.walk capacity N classify θ b
    precision rowOrdinalContext place ordinalRowSpace placeSpace

/-- Project to the ordinal controller's waiting requests after replaying the
guard's scopes and dropping the numeric controller's private frames. -/
def scoredTerminalOrdinalWaiting (waiting : (List (ordinalTerminal).Frame)) :
    List ordinal.Frame :=
  RowOutputStack.baseWaiting ordinal numericCap numericCapSpace (numericRows (terminalRows waiting))

/-- The projected ordinal history is independent of every saved controller state. -/
theorem scoredTerminalOrdinalWaiting_erase (waiting : List (ordinalTerminal).Frame) :
    let replay := scoredTerminalOrdinalWaiting ec e F tally ordinal ordinalContext
      ordinalContextSpace numericCap numericCapSpace place placeSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision waiting
    replay.map (fun f => (f.1, none)) = replay := by
  exact RowOutputStack.baseWaiting_erase ordinal numericCap numericCapSpace
    (numericRows (terminalRows waiting))

/-- Execute a certified ordinal call on the scored terminal stack. The lifted
call sees the ordinal replay of the current guard scope, retains the live score
word, and preserves every admitted reply of the underlying computation. -/
theorem scoredTerminal_ordinal_calls :
    let sysHere := (ordinalTerminal).withRequestTrace
    ∃ B : ℕ, 0 < B ∧ ∀ (a : α),
      (∀ q waiting, ordinal.par ((q, waiting.map fun f => (f.1, none)), a) =
        ordinal.par ((q, waiting), a)) →
      (∀ q waiting s, ordinal.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
        ordinal.leaf (((q, waiting), s), a)) →
      ∀ {l : List ordinal.Frame} (waiting : List sysHere.Frame)
      (request : OrdinalStack.Request K) (word : ℕ)
      {s : ℕ × C} {out : OrdinalStack.Reply K × ℕ × C} {W W' n : ℕ}
      {Ok : OrdinalStack.Reply K → Prop}
      {AnswerOk : (StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K)) → Prop},
      (∀ answer, Ok answer → AnswerOk (.inl (.inl (.inr answer)))) →
      scoredTerminalOrdinalWaiting ec e F tally ordinal ordinalContext ordinalContextSpace
        numericCap numericCapSpace place placeSpace forward p rounds capacity N depth hN hdepth
        classify θ b precision waiting = l.map (fun f => (f.1, none)) →
      B * (W + 1) + 2 * (encNat word).length + 1 ≤ W' →
      Calls ordinal.body ordinal.encFrame (encPair encNat ec) a W l
        (((request, none), none), s) n out Ok →
      Calls sysHere.body sysHere.encFrame (encMotionState ec) a W' waiting
        (((.inl (.inl (scoredOrdinalCall request)), none), none), (word, s)) (B * n)
        (out.map (fun answer => .inl (.inl (.inr answer))) (word, ·)) AnswerOk := by
  intro sysHere
  obtain ⟨D, D_pos, lift⟩ := scoredTerminal_row_calls (tourScope := TourScope.keep _ _) ec e F
    tally ordinalRow
    rowOrdinalContext place ordinalRowSpace placeSpace forward p rounds capacity N depth hN hdepth
    classify θ b precision
  let _ := (ordinalRow).finite
  let R := 2 * Nat.card (ordinalRow).κ + 3
  refine ⟨D * (R + 1), Nat.mul_pos D_pos (Nat.succ_pos R), ?_⟩
  intro a hpar hleaf l waiting request word s out W W' n Ok AnswerOk hanswer hreplay hW run
  let rows := numericRows (terminalRows waiting)
  let Wmid := R * (W + 1)
  have size : D * (Wmid + 1) + 2 * (encNat word).length + 1 ≤ W' := by
    have paid : Wmid + 1 ≤ (R + 1) * (W + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [Wmid]
      omega
    exact (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left D paid) (2 * (encNat word).length)) 1).trans
      (by rwa [Nat.mul_assoc] at hW)
  have smaller := RowOutputStack.system_base_calls (e := e) ordinal numericCap numericCapSpace
    a hpar hleaf request rows hreplay (W' := Wmid)
    (show (2 * Nat.card (ordinalRow).κ + 3) * (W + 1) ≤ Wmid from le_rfl) run
  have erased : numericRows (terminalRows waiting) = rows.map (fun f => (f.1, none)) :=
    (ScoreStack.rowWaiting_erase
        (tourScope := TourScope.keep _ _) tally ordinalRow p.walk capacity N
      classify θ b precision
      rowOrdinalContext place ordinalRowSpace placeSpace (terminalRows waiting)).symm
  have lifted := lift a
    (fun q waiting => RowOutputStack.system_par_erase ordinal numericCap numericCapSpace
      q waiting a)
    (fun q waiting s => RowOutputStack.system_leaf_erase ordinal numericCap numericCapSpace
      q waiting a s)
    waiting (.inl request) word hanswer erased size smaller
  have need : D * (R * n) ≤ D * (R + 1) * n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left D (Nat.mul_le_mul_right n (Nat.le_succ R))
  exact lifted.weaken_budget need

private theorem scoredTerminalOrdinal_context (request : OrdinalStack.Request K)
    (waiting : List (ordinalTerminal).Frame) (a : α) :
    ordinalScoreContext
      ((ordinalScore).par ((scoredOrdinalCall request, terminalRows waiting), a)) =
      ordinalContext (ordinal.par ((request,
        scoredTerminalOrdinalWaiting ec e F tally ordinal ordinalContext ordinalContextSpace
          numericCap numericCapSpace place placeSpace forward p rounds capacity N depth hN hdepth
          classify θ b precision waiting), a)) := by
  have h := ScoreStack.system_row_parameters (tourScope := TourScope.keep _ _) tally ordinalRow
    p.walk capacity N classify θ b precision
    rowOrdinalContext place ordinalRowSpace placeSpace (.inl request) (terminalRows waiting) a
  change rowOrdinalContext (Prod.fst (Prod.snd
    ((ordinalScore).par ((scoredOrdinalCall request, terminalRows waiting), a)))) = _
  change Prod.fst (Prod.snd
    ((ordinalScore).par ((scoredOrdinalCall request, terminalRows waiting), a))) =
      (ordinalRow).par ((.inl request, numericRows (terminalRows waiting)), a) at h
  rw [h]
  exact congrArg ordinalContext (RowOutputStack.system_base_context ordinal numericCap
    numericCapSpace request (numericRows (terminalRows waiting)) a)

/-- Project the selected trail through the numeric and score wrappers to the ordinal owner. -/
private theorem scoredTerminalOrdinal_selector_owner (request : WalkRequest K) (k : State K)
    (selector : (ordinalTerminal).Frame) (waiting : List (ordinalTerminal).Frame) (a : α)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => ordinalContext (ordinal.par ((.inr (.inl none), frames), a)))
      (fun r => (.inr (.inr (.inl (.inl r))), none)))
    (tag : selector.1 = .inr (.inl request)) (selected : walkSelectionState request = some k)
    {owner : Context m}
    (recovered : TerminalFrame.replay p rounds N
      ((ordinalTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1
      (k.records.map SourceRecord.terminal) = some owner) :
    ordinalContext (ordinal.par ((.inr (.inl none),
      scoredTerminalOrdinalWaiting ec e F tally ordinal ordinalContext ordinalContextSpace
        numericCap numericCapSpace place placeSpace forward p rounds capacity N depth hN hdepth
        classify θ b precision (selector :: waiting)), a)) = owner := by
  have rowReplay := RowOutputStack.system_scopeReplay (e := e) ordinal numericCap
    numericCapSpace p rounds N ordinalContext replay
  have scoreReplay := ScoreStack.system_scopeReplay (tourScope := TourScope.keep _ _) tally
    ordinalRow p.walk capacity N classify θ b
    precision rowOrdinalContext place ordinalRowSpace placeSpace p rounds rowReplay
  have scope := scoredTerminal_selector_owner ec e F ordinalScore ordinalScoreContext
    ordinalScoreSpace forward p rounds capacity N depth hN hdepth classify θ b precision request k
    selector waiting a scoreReplay tag selected recovered
  exact (scoredTerminalOrdinal_context ec e F tally ordinal ordinalContext ordinalContextSpace
    numericCap numericCapSpace place placeSpace forward p rounds capacity N depth hN hdepth
    classify θ b precision (.inr (.inl none)) (selector :: waiting) a).symm.trans scope

/-- The ordinary ordinal controller sees the enclosing row for exposure and
the replayed child owner for an inner source check. -/
private theorem scoredTerminalOrdinal_guard_owner (q : Query K) (outer : Bool)
    (caller source : (ordinalTerminal).Frame) (waiting : List (ordinalTerminal).Frame) (a : α)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => ordinalContext (ordinal.par ((.inr (.inl none), frames), a)))
      (fun r => (.inr (.inr (.inl (.inl r))), none)))
    (guardTag : caller.1 = .inl (.inr (.inr (if outer then .exposure else .guard))))
    (sourceTag : source.1 = .inl (.inr (.inl q))) {owner : Context m}
    (checked :
      let root := ((ordinalTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1
      if outer then root = owner else
        ∃ node f, guardedSource q = some node ∧
          childOrdinalCheck p rounds N root node = .inr (f, owner)) :
    ordinalContext (ordinal.par ((.inr (.inl none),
      scoredTerminalOrdinalWaiting ec e F tally ordinal ordinalContext ordinalContextSpace
        numericCap numericCapSpace place placeSpace forward p rounds capacity N depth hN hdepth
        classify θ b precision (caller :: source :: waiting)), a)) = owner := by
  have selected :
      ordinalScoreContext
        ((ordinalScore).par ((scoredOrdinalCall (.inr (.inl none)),
          terminalRows (caller :: source :: waiting)), a)) = owner := by
    cases outer with
    | false =>
      obtain ⟨node, f, picked, check⟩ := checked
      have rowReplay := RowOutputStack.system_scopeReplay (e := e) ordinal numericCap
        numericCapSpace p rounds N ordinalContext replay
      have scoreReplay := ScoreStack.system_scopeReplay (tourScope := TourScope.keep _ _) tally
        ordinalRow p.walk capacity N classify θ b
        precision rowOrdinalContext place ordinalRowSpace placeSpace p rounds rowReplay
      exact scoredTerminal_childGuard_owner ec e F ordinalScore ordinalScoreContext
        ordinalScoreSpace forward p rounds capacity N depth hN hdepth classify θ b precision
        q caller source waiting a scoreReplay guardTag sourceTag picked check
    | true =>
      have history := scoredTerminalRowWaiting_callback ec e F ordinalScore ordinalScoreContext
        ordinalScoreSpace forward p rounds capacity N depth hN hdepth classify θ b precision
        q true caller source waiting guardTag sourceTag
      simp only [↓reduceIte, List.nil_append] at history
      have rootEq := scoreTerminal_root_context ec e F ordinalScore ordinalScoreContext
        ordinalScoreSpace forward p rounds capacity N depth hN hdepth classify θ b precision
            waiting a
      rw [history, ← rootEq]
      exact checked
  exact (scoredTerminalOrdinal_context ec e F tally ordinal ordinalContext ordinalContextSpace
    numericCap numericCapSpace place placeSpace forward p rounds capacity N depth hN hdepth
    classify θ b precision (.inr (.inl none)) (caller :: source :: waiting) a).symm.trans selected

end ScoredOrdinalCalls

section ScoredSharedOrdinalCalls

open Cslib.Catalytic

variable {α TPar APar : Type} {ea : α ↪ List Bool} {encTallyParams : TPar ↪ List Bool}
  {encArithmeticParams : APar ↪ List Bool} (e : NumExpr RowOutputInput)
  {m K : ℕ} (F : PairedTimeLayerFamily ea)
  (tally : ProcSystem ea encTallyParams (ScoreStack.encTourCall K) (ScoreStack.encTourReply K)
    (encMotionState encVertexMemory))
  (arithmetic : ProcSystem ea encArithmeticParams (encRoute K)
    (ForwardTerminal.encReply K) ContributionStack.encState)
  (arithmeticContext : APar → Context m)
  (arithmeticContextSpace :
    ComputableInSpace arithmeticContext encArithmeticParams encContext
      fun x => (encArithmeticParams x).length)
  (init : α → Bool ⊕ TerminalFrame × Context m)
  (initSpace : ComputableInSpace init ea (encChildOrdinalCheck m) fun a => (ea a).length.log2)
  (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)
  (place : TPar → ℕ) (placeSpace : ComputableInSpace place encTallyParams encNat
    fun t => (encTallyParams t).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K) (ScoreStack.encReply K)
    m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
      (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

/-- The ordinal controller stores the ordinary row parameters after its check
site and group input. -/
theorem sharedOrdinalContext_space (f : APar → Context m)
    (h : ComputableInSpace f encArithmeticParams encContext
      fun x => (encArithmeticParams x).length) :
    let input := OrdinalStack.encSharedParameters m (encPar := encArithmeticParams)
    ComputableInSpace (f ∘ Prod.snd) input encContext fun x => (input x).length :=
  budget_comp_linear (g := f) h (snd (OrdinalStack.encParameters m) encArithmeticParams)

local notation "sharedOrdinal" =>
  OrdinalStack.sharedSystem m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace

local notation "sharedOrdinalContext" => (arithmeticContext ∘ Prod.snd)
local notation "sharedOrdinalSpace" =>
  sharedOrdinalContext_space arithmeticContext arithmeticContextSpace

local notation "sharedTerminal" =>
  withScoredOrdinalEvaluator encVertexMemory e F tally sharedOrdinal
    sharedOrdinalContext sharedOrdinalSpace numericCap numericCapSpace place placeSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision

local notation "sharedReplay" =>
  scoredTerminalOrdinalWaiting encVertexMemory e F tally sharedOrdinal
    sharedOrdinalContext sharedOrdinalSpace numericCap numericCapSpace place placeSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision

/-- Forward and inverse selector subcalls reconstruct the selected row on the
arithmetic stack before applying the active ordinal-group request. -/
theorem scoredTerminalShared_selector_owner (request : WalkRequest K) (k : State K)
    (selector : (sharedTerminal).Frame) (waiting : List (sharedTerminal).Frame) (a : α)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))
      (fun r => (.inl (.inl r), none)))
    (tag : selector.1 = .inr (.inl request)) (selected : walkSelectionState request = some k)
    {owner : Context m}
    (recovered : TerminalFrame.replay p rounds N
      ((sharedTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1
      (k.records.map SourceRecord.terminal) = some owner) :
    let lower := sharedReplay (selector :: waiting)
    arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)),
      OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic arithmeticContext
        arithmeticContextSpace lower), a)) = owner := by
  intro lower
  have ordinalReplay := OrdinalStack.sharedSystem_scopeReplay m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace p rounds replay
  have entered := scoredTerminalOrdinal_selector_owner encVertexMemory e F tally
    sharedOrdinal sharedOrdinalContext sharedOrdinalSpace numericCap numericCapSpace place
    placeSpace forward p rounds capacity N depth hN hdepth classify θ b precision request k
    selector waiting a ordinalReplay tag selected recovered
  have idle := OrdinalStack.sharedSystem_idle_parameters m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace a lower
  change arithmeticContext ((sharedOrdinal).par ((.inr (.inl none), lower), a)).2 =
    owner at entered
  rw [idle] at entered
  exact entered

/-- Exposure replays the enclosing row. An inner ordinal check replays the
checked child owner. Both recover the ordinary context before the active group request. -/
theorem scoredTerminalShared_guard_owner (q : Query K) (outer : Bool)
    (caller source : (sharedTerminal).Frame) (waiting : List (sharedTerminal).Frame) (a : α)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))
      (fun r => (.inl (.inl r), none)))
    (guardTag : caller.1 = .inl (.inr (.inr (if outer then .exposure else .guard))))
    (sourceTag : source.1 = .inl (.inr (.inl q))) {owner : Context m}
    (checked :
      let root := ((sharedTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1
      if outer then root = owner else
        ∃ node f, guardedSource q = some node ∧
          childOrdinalCheck p rounds N root node = .inr (f, owner)) :
    let lower := sharedReplay (caller :: source :: waiting)
    arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)),
      OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic arithmeticContext
        arithmeticContextSpace lower), a)) = owner := by
  intro lower
  have ordinalReplay := OrdinalStack.sharedSystem_scopeReplay m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace p rounds replay
  have selected := scoredTerminalOrdinal_guard_owner encVertexMemory e F tally
    sharedOrdinal sharedOrdinalContext sharedOrdinalSpace numericCap numericCapSpace place
    placeSpace forward p rounds capacity N depth hN hdepth classify θ b precision q outer caller
        source
    waiting a ordinalReplay guardTag sourceTag checked
  have idle := OrdinalStack.sharedSystem_idle_parameters m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace a lower
  change arithmeticContext ((sharedOrdinal).par ((.inr (.inl none), lower), a)).2 =
    owner at selected
  rw [idle] at selected
  exact selected

/-- Lift an ordinal or ordinary row reply through the common scored evaluator
and retain the live score word. -/
private theorem scoredTerminalShared_liftOrdinal :
    let sysHere := (sharedTerminal).withRequestTrace
    ∃ B : ℕ, 0 < B ∧ ∀ (a : α) (trail : List sysHere.Frame)
      (request : OrdinalStack.Request K) (word : ℕ)
      {s : ℕ × VertexMemory} {out : OrdinalStack.Reply K × ℕ × VertexMemory}
      {W W' n : ℕ}
      {AnswerOk : (StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K)) → Prop},
      B * (W + 1) + 2 * (encNat word).length + 1 ≤ W' →
      Calls (sharedOrdinal).body (sharedOrdinal).encFrame ContributionStack.encState a W
        (sharedReplay trail) (((request, none), none), s) n out
        (fun answer => AnswerOk (.inl (.inl (.inr answer)))) →
      Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W' trail
        (((.inl (.inl (scoredOrdinalCall request)), none), none), (word, s)) (B * n)
        (out.map (fun answer => .inl (.inl (.inr answer))) (word, ·)) AnswerOk := by
  intro sysHere
  obtain ⟨B, positive, lift⟩ := scoredTerminal_ordinal_calls encVertexMemory e F tally
    sharedOrdinal sharedOrdinalContext sharedOrdinalSpace numericCap numericCapSpace
    place placeSpace forward p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨B, positive, ?_⟩
  intro a trail request word s out W W' n AnswerOk fits run
  have erased := scoredTerminalOrdinalWaiting_erase encVertexMemory e F tally sharedOrdinal
    sharedOrdinalContext sharedOrdinalSpace numericCap numericCapSpace place placeSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision trail
  exact lift a
    (fun q waiting => OrdinalStack.sharedSystem_par_erase m p.walk capacity K N
      init initSpace arithmetic arithmeticContext arithmeticContextSpace q waiting a)
    (fun q waiting s => OrdinalStack.sharedSystem_leaf_erase m p.walk capacity K N
      init initSpace arithmetic arithmeticContext arithmeticContextSpace q waiting s a)
    trail request word (fun _ ok => ok) erased.symm fits run

/-- An arithmetic request under exposure uses the ordinary row meaning
on the projected history. The reply returns on the ordinal route with the
score word retained and with the ordinary state transition. -/
theorem scoredTerminalShared_arithmetic_calls :
    let sysHere := (sharedTerminal).withRequestTrace
    ∃ D B : ℕ, 0 < D ∧ 0 < B ∧ ∀ (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ k, X.kind r = some k → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc k).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc k).start r, none) s t) →
      ∀ {AnswerOk : (StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K)) → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (.inl (.inl (.inr (.inr (.inr (X.value r s).1)))))) →
      ∀ (trail : List sysHere.Frame) (route : ContributionStack.Route K)
        (word : ℕ) (s : ℕ × VertexMemory) (W : ℕ),
      let history := OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace
        arithmetic arithmeticContext arithmeticContextSpace (sharedReplay trail)
      let par := arithmetic.par ((route, history), a)
      let request : OrdinalStack.Request K := .inr (.inr route)
      let result := X.value par s
      X.Legal par → X.Inv s →
      B * (D * (X.W + 1) + 1) + 2 * (encNat word).length + 1 ≤ W →
      Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W trail
        (((.inl (.inl (scoredOrdinalCall request)), none), none), (word, s)) (B * (D * X.need par))
        (.inl (.inl (.inr (.inr (.inr result.1)))), word, result.2) AnswerOk := by
  intro sysHere
  obtain ⟨D, D_pos, baseRun⟩ := OrdinalStack.sharedSystem_calls_of_base m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace
  obtain ⟨B, B_pos, lift⟩ := scoredTerminalShared_liftOrdinal e F tally arithmetic
    arithmeticContext arithmeticContextSpace init initSpace numericCap numericCapSpace
    place placeSpace forward p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨D, B, D_pos, B_pos, ?_⟩
  intro a X hX AnswerOk admit trail route word s W history par request result legal live fits
  let Ok : OrdinalStack.Reply K → Prop := fun r => AnswerOk (.inl (.inl (.inr r)))
  have run := baseRun a X hX (AnswerOk := Ok) admit route (sharedReplay trail) s legal live
  have lifted := lift a trail request word fits run
  simpa only [Prod.map, id_eq] using lifted

/-- Supply an ordinal reply for exposure or an inner guard. A selected group
counts retained candidates on the replayed row. Both an empty and a selected
request preserve the word, cursor, and catalytic memory. -/
theorem scoredTerminalOrdinal_group_calls :
    let sysHere := (sharedTerminal).withRequestTrace
    ∃ G D B : ℕ, 0 < D ∧ 0 < B ∧ ∀ (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ k, X.kind r = some k → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc k).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc k).start r, none) s t) →
      ∀ {AnswerOk : (StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K)) → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (.inl (.inl (.inr (.inr (.inr (X.value r s).1)))))) →
      (∀ address : TerminalFrame.OrdinalRequest, ∀ frames : List arithmetic.Frame,
        arithmeticContext (arithmetic.par ((.inl (.inl (.ordinalGroup address)), frames), a)) =
          address.groupContext
            (arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))) →
      ∀ (trail : List sysHere.Frame) (address : Option TerminalFrame.OrdinalRequest)
        {owner : Context m} {row : Row m}
        (keep : ℕ → ℕ → Bool) (word cursor : ℕ) (memory : VertexMemory)
        (budget W W₀ : ℕ),
      let lower := sharedReplay trail
      let arithmeticHistory := OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace
        arithmetic arithmeticContext arithmeticContextSpace lower
      let request : OrdinalStack.Request K := .inr (.inl address)
      let state := (cursor, memory)
      let answer := TerminalFrame.ordinalRetentionReply m p.walk capacity N row.query
        (fun req i live => (i.elim false (keep (row.query.producingGroup - req.lag)), live))
        address state
      let result : OrdinalStack.Reply K := .inr (.inl answer.1)
      let charge := address.elim 0 fun addr =>
        2 * (OrdinalStack.encRequest K request).length +
          G * (addr.replay row.query).slack + D * budget
      let innerSpace := address.elim W₀ fun _ => D * (X.W + 1)
      arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), arithmeticHistory), a)) =
        owner →
      owner.row = some row →
      (address = none →
        ((sharedOrdinal).encFrame (.inr (.inl none), none)).length ≤ W₀ ∧
        (ContributionStack.encState state).length ≤ W₀) →
      (∀ addr, address = some addr →
        let group := addr.replay row.query
        let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) :: arithmeticHistory
        addr.lag ≤ row.query.producingGroup ∧
        group.validCandidate m p.walk capacity N = true ∧
        charge + 1 ≤ D * (X.W + 1) ∧ X.Inv state ∧
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk capacity N (groups group.budget)
              group.producingGroup) →
          let par := arithmetic.par ((keepProbe i, probeHistory), a)
          X.Legal par ∧ X.need par ≤ budget ∧
            X.value par state = (.inl (.inr (.inr (i.elim false (keep group.producingGroup)))),
              state)) →
      B * (innerSpace + 1) + 2 * (encNat word).length + 1 ≤ W →
      AnswerOk (.inl (.inl (.inr result))) →
      answer.2 = state ∧ Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory)
        a W trail (((.inl (.inl (scoredOrdinalCall request)), none), none), (word, state))
        (B * charge) (.inl (.inl (.inr result)), word, state) AnswerOk := by
  intro sysHere
  obtain ⟨G, D, D_pos, scan⟩ := OrdinalStack.sharedSystem_group_calls m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace
  obtain ⟨B, B_pos, lift⟩ := scoredTerminalShared_liftOrdinal e F tally arithmetic
    arithmeticContext arithmeticContextSpace init initSpace numericCap numericCapSpace
    place placeSpace forward p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨G, D, B, D_pos, B_pos, ?_⟩
  intro a X hX AnswerOk admit activeGroup trail address owner row keep word cursor memory
    budget W W₀ lower arithmeticHistory request state answer result charge innerSpace
    ownerReplay hrow empty selected fits accepted
  let Ok : OrdinalStack.Reply K → Prop := fun r => AnswerOk (.inl (.inl (.inr r)))
  have run : answer.2 = state ∧
      Calls (sharedOrdinal).body (sharedOrdinal).encFrame ContributionStack.encState a
        innerSpace lower (((request, none), none), state) charge (result, state) Ok := by
    cases address with
    | none =>
      obtain ⟨entry, live⟩ := empty rfl
      exact ⟨rfl, OrdinalStack.sharedSystem_idle_calls m p.walk capacity K N
        init initSpace arithmetic arithmeticContext arithmeticContextSpace a lower state
        W₀ (AnswerOk := Ok) entry live accepted⟩
    | some addr =>
      obtain ⟨lag, valid, room, live, answers⟩ := selected addr rfl
      let group := addr.replay row.query
      let count := Proc.trueOrdinal (keep group.producingGroup) group.ordinal
      change group.validCandidate m p.walk capacity N = true at valid
      have read : answer = (count, state) := by
        dsimp only [answer]
        rw [TerminalFrame.run_ordinalRetentionReply_some m p.walk capacity N row.query addr
          state keep _ rfl (fun _ _ => rfl)]
        exact congrArg (·, state) (ite_eq_left valid)
      have reply : result = .inr (.inl count) :=
        congrArg (fun x : Option ℕ × (ℕ × VertexMemory) =>
          (.inr (.inl x.1) : OrdinalStack.Reply K)) read
      have query :
          ((sharedOrdinal).par ((request, lower), a)).1.2 = some group := by
        refine (OrdinalStack.sharedSystem_group_query m p.walk capacity K N init initSpace
          arithmetic arithmeticContext arithmeticContextSpace a addr lower).trans ?_
        change (arithmeticContext (arithmetic.par
          ((.inl (.inl (.ordinalGroup addr)), arithmeticHistory), a))).query = some group
        rw [activeGroup, ownerReplay]
        exact Context.query_of_row (TerminalFrame.OrdinalRequest.groupContext_row hrow lag)
      have acceptedOrdinal : Ok (.inr (.inl
          (if group.validCandidate m p.walk capacity N then count else none))) := by
        rw [ite_eq_left valid]
        rw [reply] at accepted
        exact accepted
      refine ⟨congrArg Prod.snd read, ?_⟩
      rw [reply]
      have h := scan a X hX (AnswerOk := Ok) admit addr group lower
        (keep group.producingGroup) state budget query room live acceptedOrdinal answers
      rw [ite_eq_left valid] at h
      exact h
  exact ⟨run.1, lift a trail request word fits run.2⟩

/-- A forward or inverse selector's group subcall counts retained candidates
in the recovered row. Selecting a root port only changes the lookup ordinal.
The native scan sees the candidate from its own request and preserves the
word, cursor, and catalytic memory. -/
theorem scoredTerminalShared_selector_ordinal_calls :
    let sysHere := (sharedTerminal).withRequestTrace
    ∃ G D B : ℕ, 0 < D ∧ 0 < B ∧ ∀ (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ k, X.kind r = some k → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc k).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc k).start r, none) s t) →
      ∀ {AnswerOk : (StackReply ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply K) K ⊕ Option (ℕ ⊕ WalkState K)) → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (.inl (.inl (.inr (.inr (.inr (X.value r s).1)))))) →
      (∀ address : TerminalFrame.OrdinalRequest, ∀ frames : List arithmetic.Frame,
        arithmeticContext (arithmetic.par ((.inl (.inl (.ordinalGroup address)), frames), a)) =
          address.groupContext
            (arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))) →
      Context.ScopeReplay p rounds N
        (fun frames a =>
          arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))
        (fun r => (.inl (.inl r), none)) →
      ∀ (req : WalkRequest K) (k : State K)
        (selector : sysHere.Frame) (waiting : List sysHere.Frame)
        (address : Option TerminalFrame.OrdinalRequest)
        {owner : Context m} {row : KeptVisitInput}
        (keep : ℕ → ℕ → Bool) (word cursor : ℕ) (memory : VertexMemory)
        (budget W W₀ : ℕ),
      let trail := selector :: waiting
      let root := ((sharedTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1
      let lower := sharedReplay trail
      let arithmeticHistory := OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace
        arithmetic arithmeticContext arithmeticContextSpace lower
      let request : OrdinalStack.Request K := .inr (.inl address)
      let state := (cursor, memory)
      let answer := TerminalFrame.ordinalRetentionReply m p.walk capacity N row
        (fun req i live => (i.elim false (keep (row.producingGroup - req.lag)), live))
        address state
      let result : OrdinalStack.Reply K := .inr (.inl answer.1)
      let charge := address.elim 0 fun addr =>
        2 * (OrdinalStack.encRequest K request).length +
          G * (addr.replay row).slack + D * budget
      let innerSpace := address.elim W₀ fun _ => D * (X.W + 1)
      selector.1 = .inr (.inl req) → walkSelectionState req = some k →
      TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
      (k.selectionContext owner).query = some row →
      (address = none →
        ((sharedOrdinal).encFrame (.inr (.inl none), none)).length ≤ W₀ ∧
        (ContributionStack.encState state).length ≤ W₀) →
      (∀ addr, address = some addr →
        let group := addr.replay row
        let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) :: arithmeticHistory
        addr.lag ≤ row.producingGroup ∧
        group.validCandidate m p.walk capacity N = true ∧
        charge + 1 ≤ D * (X.W + 1) ∧ X.Inv state ∧
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk capacity N (groups group.budget)
              group.producingGroup) →
          let par := arithmetic.par ((keepProbe i, probeHistory), a)
          X.Legal par ∧ X.need par ≤ budget ∧
            X.value par state = (.inl (.inr (.inr (i.elim false (keep group.producingGroup)))),
              state)) →
      B * (innerSpace + 1) + 2 * (encNat word).length + 1 ≤ W →
      AnswerOk (.inl (.inl (.inr result))) →
      answer.2 = state ∧ Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory)
        a W trail (((.inl (.inl (scoredOrdinalCall request)), none), none), (word, state))
        (B * charge) (.inl (.inl (.inr result)), word, state) AnswerOk := by
  intro sysHere
  obtain ⟨G, D, B, D_pos, B_pos, groupRun⟩ :=
    scoredTerminalOrdinal_group_calls e F tally arithmetic arithmeticContext
      arithmeticContextSpace init initSpace numericCap numericCapSpace place placeSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨G, D, B, D_pos, B_pos, ?_⟩
  intro a X hX AnswerOk admit activeGroup replay req k selector waiting address owner row keep
    word cursor memory budget W W₀ trail root lower arithmeticHistory request state answer
    result charge innerSpace tag selected recovered query empty fitsSelected fits accepted
  obtain ⟨inputRow, ownerRow, budgetEq, groupEq⟩ := k.selectionContext_query query
  have scope := scoredTerminalShared_selector_owner e F tally arithmetic arithmeticContext
    arithmeticContextSpace init initSpace numericCap numericCapSpace place placeSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision req k selector waiting a
    replay tag selected recovered
  have replayEq (r : TerminalFrame.OrdinalRequest) : r.replay row = r.replay inputRow.query :=
    TerminalFrame.OrdinalRequest.replay_congr _ budgetEq groupEq
  have resultEq :
      answer = TerminalFrame.ordinalRetentionReply m p.walk capacity N inputRow.query
        (fun req i live => (i.elim false (keep (inputRow.query.producingGroup - req.lag)), live))
        address state := by
    cases address with
    | none => rfl
    | some r =>
      dsimp only [answer, TerminalFrame.ordinalRetentionReply, Option.elim_some]
      rw [replayEq, groupEq]
  have admitResult := accepted
  dsimp only [result] at admitResult
  rw [resultEq] at admitResult
  obtain ⟨restores, run⟩ := groupRun a X hX admit activeGroup trail address keep word cursor memory
    budget W W₀ scope ownerRow empty
    (fun addr chosen => by
      obtain ⟨lag, valid, room, live, answers⟩ := fitsSelected addr chosen
      rw [groupEq] at lag
      rw [replayEq] at valid
      refine ⟨lag, valid, ?_, live, ?_⟩
      · rw [chosen, Option.elim_some, ← replayEq]
        dsimp only [charge, request] at room
        rw [chosen, Option.elim_some] at room
        exact room
      · rw [← replayEq]
        exact answers)
    fits admitResult
  refine ⟨(congrArg Prod.snd resultEq).trans restores, ?_⟩
  have chargeEq : address.elim 0 (fun addr =>
      2 * (OrdinalStack.encRequest K request).length +
        G * (addr.replay inputRow.query).slack + D * budget) = charge := by
    cases address with
    | none => rfl
    | some r =>
      dsimp only [charge, Option.elim_some]
      rw [replayEq]
  rw [chargeEq] at run
  dsimp only [result]
  rw [resultEq]
  exact run

local notation "sharedRow" =>
  RowOutputStack.system (e := e) sharedOrdinal numericCap numericCapSpace

local notation "sharedRowContext" => (sharedOrdinalContext ∘ Prod.snd)
local notation "sharedRowSpace" => rowOrdinalContext_space e sharedOrdinalContext sharedOrdinalSpace

local notation "sharedScore" =>
  ScoreStack.system tally sharedRow p.walk capacity N classify θ b precision
    sharedRowContext place sharedRowSpace placeSpace

local notation "sharedScoreContext" => (sharedRowContext ∘ Prod.fst ∘ Prod.snd)

local notation "sharedScoreSpace" =>
  scoredRowRoot_space (encTallyParams := encTallyParams) (K := K) sharedRowContext sharedRowSpace

private theorem ordinalProbeCharge_le_clock {frame overhead groupFactor lift rate slack clock : ℕ}
    (hframe : frame ≤ overhead * slack) (hslack : slack ≤ clock) :
    frame + groupFactor * slack + lift * (rate * clock) ≤
      (overhead + groupFactor + lift * rate) * clock := by
  simp only [Nat.add_mul, Nat.mul_assoc]
  exact Nat.add_le_add_right
    (Nat.add_le_add (hframe.trans (Nat.mul_le_mul_left overhead hslack))
      (Nat.mul_le_mul_left groupFactor hslack)) _

local notation "SharedGraphCall" => WalkCall (ScoreStack.StackRequest e K) K
local notation "sharedGraphEnc" => encWalkCall (ScoreStack.encRequest e K) K
local notation "SharedBaseReply" =>
  ((ScoreTerminalTour.Answer (Node K) ⊕ (Bool ⊕ Dig)) ⊕ OrdinalStack.Reply K)
local notation "SharedGraphReply" =>
  StackReply SharedBaseReply K ⊕ Option (ℕ ⊕ WalkState K)

/-- Lift the row operand routes through the score and terminal request tags. -/
def scoredOperandLayout :
    RowOutputStack.ValueOperand.Layout sharedGraphEnc
      (encWalkReply (ScoreStack.encReply K) K) K := by
  let row := RowOutputStack.ValueOperand.rowLayout e K
  let encRow := RowOutputStack.encRequest e K
  let tag (q : RowOutputStack.Request e K) : SharedGraphCall :=
    .inl (.inl (.inr (.inr q)))
  have tagSpace : ComputableInSpace tag encRow sharedGraphEnc fun q => (encRow q).length :=
    budget_sumInl (budget_sumInl (budget_sumInr (budget_sumInr (budget_id (.refl _)))))
  let rowRequest : SharedGraphCall → Option (RowOutputStack.Request e K)
    | .inl (.inl (.inr (.inr q))) => some q
    | _ => none
  have requestSpace : ComputableInSpace rowRequest sharedGraphEnc (encOption encRow)
      fun q => (sharedGraphEnc q).length := by
    refine (sumElim (sumElim (sumElim (budget_const none)
      (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _)))))
      (budget_const none)) (budget_const none)).of_enc_eq ?_
    rintro ((((tour | (probe | q)) | (motion | cb))) | (terminal | contour)) <;> rfl
  have interceptSpace : ComputableInSpace (fun q => (rowRequest q).any row.intercept)
      sharedGraphEnc encBool fun q => (sharedGraphEnc q).length := by
    refine (budget_comp_linear (optionElim false row.intercept_space) requestSpace).of_enc_eq ?_
    intro q
    cases rowRequest q <;> rfl
  have replaySpace : ComputableInSpace (fun q => (rowRequest q).bind row.digitReplay)
      sharedGraphEnc (encOption (encSum encNat encIndexedDigitOffset))
      fun q => (sharedGraphEnc q).length := by
    refine (budget_comp_linear (optionElim none row.digitReplay_space) requestSpace).of_enc_eq ?_
    intro q
    cases rowRequest q <;> rfl
  exact {
    intercept := fun q => (rowRequest q).any row.intercept
    digitReplay := fun q => (rowRequest q).bind row.digitReplay
    entry := tag ∘ row.entry
    detectorEntry := tag ∘ row.detectorEntry
    scope := tag ∘ row.scope
    idle := tag row.idle
    zero := .inl (.inl (.inr row.zero))
    intercept_space := interceptSpace
    digitReplay_space := replaySpace
    entry_space := budget_comp_linear (g := tag) tagSpace row.entry_space
    detectorEntry_space := budget_comp_linear (g := tag) tagSpace row.detectorEntry_space
    scope_space := budget_comp_linear (g := tag) tagSpace row.scope_space }

/-- A scoped operand selects the scored evaluator's actual numeric controller. -/
theorem scoredTerminalShared_operand_entry_kind (child : SinglePortOperand) :
    let layout := scoredOperandLayout (e := e) (K := K)
    ((sharedTerminal).kind (layout.entry child)).isSome = true := by
  dsimp only [scoredOperandLayout, Function.comp_apply,
    withScoredOrdinalEvaluator, withScoredTerminalEvaluator, withWalkEvaluator,
    walkEvaluatorKind, productMoveToken, Option.elim_none, withScoredEvaluator, system, kind,
    scoredBackend, scoreBaseQuery]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_map,
    ScoreStack.system_row_hasKind (tourScope := TourScope.keep _ _)]
  rw [RowOutputStack.ValueOperand.rowLayout_entry, RowOutputStack.system_entry_kind]
  rfl

section ScoredValueOperands

variable (l rate : ℕ) (readArithmetic : APar → Parameters m K)
  (readArithmeticSpace :
    ComputableInSpace readArithmetic encArithmeticParams
      (ContributionStack.encParameters m K) fun x => (encArithmeticParams x).length)

local notation "ordinalPar" => OrdinalStack.encSharedParameters m (encPar := encArithmeticParams)
local notation "rowPar" => RowOutputStack.encParameters e ordinalPar
local notation "scorePar" => ScoreStack.encParameters K encTallyParams rowPar
local notation "ordinaryPar" => encParameters scorePar m K

include readArithmeticSpace in
/-- Only the terminal evaluator's ordinary row branch supplies operand parameters.
The score and motion registers stay in the shared machine state. -/
private theorem scoredOperandArithmetic_space :
    ComputableInSpace (readArithmetic ∘ Prod.snd ∘ Prod.snd ∘ Prod.fst ∘ Prod.snd ∘
      Prod.fst ∘ WalkParameters.ordinary)
      (encWalkParameters (m := m) (K := K) ordinaryPar)
      (ContributionStack.encParameters m K)
      fun args => (encWalkParameters (m := m) (K := K) ordinaryPar args).length := by
  let extra := encPair (encQuery K) (encOption (encMotionSite m K))
  let taggedScore := encOption (RowOutputStack.encScoreInput K)
  have ordinary := encWalkParameters_ordinary_budget ordinaryPar (m := m) (K := K)
    (budget_id (.refl _))
  have score := budget_comp_linear (fst scorePar extra) ordinary
  have row := budget_comp_linear (snd encTallyParams (encPair rowPar taggedScore)).fst' score
  have ordinal := budget_comp_linear (snd (encRowOutputRegisters e) ordinalPar) row
  have arithmetic := budget_comp_linear (snd (OrdinalStack.encParameters m) encArithmeticParams)
    ordinal
  exact budget_comp_linear (g := readArithmetic) readArithmeticSpace arithmetic

/-- A copy motion changes the source cursor inside the scored evaluator.
The rounded word and catalytic memory remain live across both moves. -/
def scoredCopyMotion {Memory : Type} (encMemory : Memory ↪ List Bool) :
    RowOutputStack.ValueOperand.CopyMotion (encMotionState encMemory)
      (encWalkReply (ScoreStack.encReply K) K) where
  cursor := fun (_, x, _) => x
  reply := fun ((word, _, memory), moved) =>
    (.inl (.inr (.inl moved.1)), word, moved.2, memory)
  cursor_space := (snd encNat (encPair encNat encMemory)).fst'
  reply_space := by
    let live := fst (encMotionState encMemory) encCopyMove
    let moved := snd (encMotionState encMemory) encCopyMove
    exact budget_prod (budget_sumInl (budget_sumInr (budget_sumInl moved.fst')))
      (budget_prod live.fst' (budget_prod moved.snd' live.snd'.snd'))

/-- The scored terminal reply encoding used by the copy evaluator. -/
abbrev scoredCopyReplyEnc := encWalkReply (ScoreStack.encReply K) K

/-- Decode the ordinary copy movement flag or copied value digit. -/
def scoredCopyAnswer : SharedGraphReply → CopyParentRead.Answer Dig
  | .inl (.inr (.inl b)) => .inl b
  | .inl (.inl (.inr (.inr (.inr (.inr d))))) => .inr d
  | _ => .inl false

/-- Decode the copy result within its reply register budget. -/
theorem scoredCopyAnswer_space :
    ComputableInSpace (scoredCopyAnswer (K := K))
      scoredCopyReplyEnc (encFinite (CopyParentRead.Answer Dig))
      fun x => (scoredCopyReplyEnc x).length := by
  let out := encFinite (CopyParentRead.Answer Dig)
  let fallback : CopyParentRead.Answer Dig := .inl false
  let digit := of_finite (encIn := encDig) (encB := out)
    (Sum.inr : Dig → CopyParentRead.Answer Dig)
  let guard := of_finite (encIn := encBool) (encB := out)
    (Sum.inl : Bool → CopyParentRead.Answer Dig)
  let forward := sumElim
    (budget_const fallback (encIn := encFinite (DescriptorTerminal.Reply K))) digit
  let ordinal := sumElim (budget_const fallback (encIn := encBool))
    (sumElim (budget_const fallback (encIn := encOption encNat)) forward)
  let score := sumElim (budget_const fallback (encIn := ScoreStack.encTourReply K)) ordinal
  let motion := sumElim guard (budget_const fallback (encIn := encMotionPayload K))
  refine (sumElim (sumElim score motion)
    (budget_const fallback (encIn := encWalkAnswer K))).of_enc_eq ?_
  rintro (((tour | (selected | ordinal | (terminal | digit))) | (guard | motion)) | contour)
    <;> rfl

/-- Encode a completed copy as an ordinary scored value operand reply. -/
def scoredCopyDigit (d : Dig) : SharedGraphReply :=
  .inl (.inl (.inr (.inr (.inr (.inr d)))))

/-- The scored copy digit tag decodes as a numeric answer. -/
theorem scoredCopyAnswer_digit (d : Dig) :
    scoredCopyAnswer (K := K) (scoredCopyDigit d) = .inr d := by
  unfold scoredCopyDigit scoredCopyAnswer
  rfl

/-- The scored copy movement tag decodes as the original guard. -/
theorem scoredCopyAnswer_flag (b : Bool) :
    scoredCopyAnswer (K := K) (.inl (.inr (.inl b))) = .inl b := by
  unfold scoredCopyAnswer
  rfl

/-- Construct the ordinary value reply within the digit register budget. -/
theorem scoredCopyDigit_space :
    ComputableInSpace (scoredCopyDigit (K := K)) encDig
      scoredCopyReplyEnc fun x => (encDig x).length :=
  budget_sumInl (budget_sumInl (budget_sumInr (budget_sumInr (budget_sumInr
    (budget_sumInr (budget_id (.refl _)))))))

/-- Enter single-port numeric children on the same evaluator as the score tours
and paired motion. Every nested child replays the selected descriptor's row. -/
noncomputable def scoredTerminalSharedWithOperands :=
  RowOutputStack.ValueOperand.dispatchSystem sharedTerminal
    (scoredOperandLayout (e := e) (K := K)) p rounds l capacity N rate
    (readArithmetic ∘ Prod.snd ∘ Prod.snd ∘ Prod.fst ∘ Prod.snd ∘ Prod.fst ∘
      WalkParameters.ordinary)
    (scoredOperandArithmetic_space e readArithmetic readArithmeticSpace)
    (motion := some (scoredCopyMotion (K := K) encVertexMemory))

end ScoredValueOperands

local notation "sharedRoot" =>
  scoredTerminalRoot encVertexMemory e F sharedScore sharedScoreContext sharedScoreSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision

open NormalizedMoments in
/-- Run a selector using native ordinal scans on its selected row. The
arithmetic meaning supplies retention tests. Administrative no-ops run
locally, and each movement uses the budget left after saving the selector. The port
exposure check runs its arithmetic requests on the shared evaluator; their replies `arith`
make it compute `retainedPortExposure`. -/
theorem scoredTerminalShared_selector_graph_calls (hθ : 0 ≤ θ) :
    let P := sharedTerminal
    let sysHere := P.withRequestTrace
    ∃ G D B A L H DA BA : ℕ, 0 < D ∧ 0 < B ∧
    ∀ {ι : Type} (rate : ℕ) (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ k, X.kind r = some k → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc k).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc k).start r, none) s t) →
      ∀ {AnswerOk : SharedGraphReply → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (.inl (.inl (.inr (.inr (.inr (X.value r s).1)))))) →
      (∀ address : TerminalFrame.OrdinalRequest, ∀ frames : List arithmetic.Frame,
        arithmeticContext (arithmetic.par ((.inl (.inl (.ordinalGroup address)), frames), a)) =
          address.groupContext
            (arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))) →
      Context.ScopeReplay p rounds N
        (fun frames a =>
          arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))
        (fun r => (.inl (.inl r), none)) →
      ∀ (req : WalkRequest K) (direction : Bool) (waiting : List sysHere.Frame)
        (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
        (moves : PairedRowMotion m K) (arith : ContributionStack.Route K → ℕ × VertexMemory → Dig)
        (stream : ℕ × VertexMemory → RetentionInputDigits ι)
        (positions : ℕ × VertexMemory → ℕ → Option ι)
        (word cursor : ℕ) (memory : VertexMemory) (budget W : ℕ),
      let root := sharedRoot waiting a
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let entry : SharedGraphCall := .inr (.inl req)
      let kind := scoredTerminalControlKind encVertexMemory e F sharedScore sharedScoreContext
        sharedScoreSpace forward p rounds capacity N depth hN hdepth classify θ b precision
        (.selector direction)
      let params := sysHere.par ((entry, waiting), a)
      let proc := sysHere.proc kind
      let frame z : sysHere.Frame := (entry, some ⟨kind, z⟩)
      let chosen := (walkSelectionState req).bind fun k =>
        (TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal)).map
          (k.selectionContext)
      let answer (addr : Option TerminalFrame.OrdinalRequest) (s : ℕ × VertexMemory) :=
        chosen.elim (none, s) fun scope => scope.query.elim (none, s) fun row =>
          TerminalFrame.ordinalRetentionReply m p.walk capacity N row
            (fun r i live => (i.elim false (keep scope s.1 (row.producingGroup - r.lag)), live))
            addr s
      let graph := SourceTour.graph p rounds N root moves.left moves.back F a
      let move := transitionReply graph
      let reply (q : Call (ScoreStack.StackRequest e K) K)
          (s : ℕ × ℕ × VertexMemory) : StackReply SharedBaseReply K × ℕ × ℕ × VertexMemory :=
        match q with
        | .inl (.inr (.inr (.inl (.inr (.inl addr))))) =>
          let value := answer addr s.2
          (.inl (.inr (.inr (.inl value.1))), s.1, value.2)
        | .inl (.inr (.inr (.inl (.inr (.inr route))))) =>
          (.inl (.inr (.inr (.inr (.inr (arith route s.2))))), s)
        | q => sourceStackOracle move q s
      let Inv (s : ℕ × ℕ × VertexMemory) := s.1 = word ∧ X.Inv s.2
      let out := walkGraphReply p rounds N root capacity keep exposed moves F a req cursor
      let frameBudget := max ((sharedOrdinal).encFrame (.inr (.inl none), none)).length
        (D * (X.W + 1))
      let groupCharge (row : KeptVisitInput) (addr : TerminalFrame.OrdinalRequest) :=
        let group := addr.replay row
        2 * (OrdinalStack.encRequest K (.inr (.inl (some addr)))).length +
          G * group.slack + D * (rate * (row.budget + 1))
      let arithBudget := rate * (clock + 1)
      sysHere.kind entry = some kind →
      (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root →
      (sysHere.encFrame (entry, none)).length ≤ W → budget ≤ W →
      X.Inv (cursor, memory) →
      B * (frameBudget + 1) + 2 * (encNat word).length + 1 ≤ W →
      2 * (sharedGraphEnc entry).length +
        (A + B * (L + G + D * rate) + BA * (DA * rate)) * (clock + 1) ≤ budget →
      (∀ z (q : Query K),
        let next : SharedGraphCall := .inl (.inr (.inl q))
        proc.Saves params z next →
        let savedSize := (sysHere.encFrame (frame z)).length + 1
        savedSize ≤ budget ∧
          (q = .nop → savedSize + (2 * (sharedGraphEnc next).length + H) ≤ budget) ∧
          (q ≠ .nop → ∀ s, Inv s → Inv (reply (.inr (.inl q)) s).2 ∧
            Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W
              (frame z :: waiting) (((next, none), none), s) (budget - savedSize)
              ((reply (.inr (.inl q)) s).map Sum.inl id) AnswerOk)) →
      AnswerOk (.inl (motionReply none)) →
      (∀ (caller : sysHere.Frame) k owner row (addr : TerminalFrame.OrdinalRequest)
        (s : ℕ × VertexMemory), caller.1 = entry → walkSelectionState req = some k →
        TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row →
        let group := addr.replay row
        let history := (.inl (.inl (.ordinalGroup addr)), none) ::
          OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
            arithmeticContext arithmeticContextSpace (sharedReplay (caller :: waiting))
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk capacity N = true →
        X.Inv s → groupCharge row addr + 1 ≤ D * (X.W + 1) ∧
          ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk capacity N (groups group.budget)
              group.producingGroup) →
          let par := arithmetic.par ((keepProbe i, history), a)
          X.Legal par ∧ X.need par ≤ rate * (row.budget + 1) ∧
            X.value par s = (.inl (.inr (.inr
              (i.elim false (keep (k.selectionContext owner) s.1 group.producingGroup)))), s)) →
      (∀ addr s, X.Inv s → AnswerOk (.inl (.inl (.inr (.inr (.inl (answer addr s).1)))))) →
      (∀ k port q x, walkSelectionState req = some k → k = .start port →
        k.selectionQuery p rounds N root = some q →
        exposed x port = retainedPortExposure capacity q.ordinal classify θ b precision
          (stream (x, memory)) (positions (x, memory))) →
      (∀ s, arith (.inl (.inr none)) s = zeroDig) →
      (∀ s, ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
        arith (clampedReadRoute (some i) ⟨0, j⟩ true) s =
          (stream s).firstRankOperand (positions s) i j) →
      (∀ s, ∀ j ≤ precision, arith (finalRankRoute false j) s =
        (stream s).finalRankDigits (positions s) capacity (compatibleCapacity capacity 1 0) j) →
      BA * (DA * (X.W + 1) + 1) + 2 * (encNat word).length + 1 ≤ W →
      (∀ (caller : sysHere.Frame) (route : ContributionStack.Route K) (s : ℕ × VertexMemory),
        caller.1 = entry → (∃ k, walkSelectionState req = some k ∧ k.records = []) →
        (route = .inl (.inr none) ∨ (∃ i < compatibleCapacity capacity 1 0, ∃ j ≤ precision,
          route = clampedReadRoute (some i) ⟨0, j⟩ true) ∨
          ∃ j ≤ precision, route = finalRankRoute false j) → X.Inv s →
        let history := OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
          arithmeticContext arithmeticContextSpace (sharedReplay (caller :: waiting))
        let par := arithmetic.par ((route, history), a)
        X.Legal par ∧ X.need par ≤ arithBudget ∧ X.value par s = (.inr (arith route s), s)) →
      AnswerOk (.inr out.1) →
      Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W
        waiting (((entry, none), none), (word, cursor, memory)) budget
        (.inr out.1, word, out.2, memory) AnswerOk := by
  intro P sysHere
  obtain ⟨A, runSelector⟩ := scoredTerminal_selector_graph_calls encVertexMemory e F sharedScore
    sharedScoreContext sharedScoreSpace forward p rounds capacity N depth hN hdepth classify θ b
        precision
  obtain ⟨G, D, B, D_pos, B_pos, runOrdinal⟩ :=
    scoredTerminalShared_selector_ordinal_calls e F tally arithmetic arithmeticContext
      arithmeticContextSpace init initSpace numericCap numericCapSpace place placeSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision
  obtain ⟨L, wire⟩ := OrdinalStack.groupRequest_charge m p.walk capacity N
  obtain ⟨H, runNop⟩ := scoredTerminal_nop_calls encVertexMemory e F sharedScore
    sharedScoreContext sharedScoreSpace forward p rounds capacity N depth hN hdepth classify θ b
        precision
  obtain ⟨DA, BA, _, _, runArithmetic⟩ :=
    scoredTerminalShared_arithmetic_calls e F tally arithmetic arithmeticContext
      arithmeticContextSpace init initSpace numericCap numericCapSpace place placeSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision
  refine ⟨G, D, B, A, L, H, DA, BA, D_pos, B_pos, ?_⟩
  intro ι rate a X hX AnswerOk admit activeGroup replay req direction waiting keep exposed moves
    arith stream positions word cursor memory budget W root clock entry kind params proc frame
    chosen answer graph move reply Inv out frameBudget groupCharge arithBudget dispatch rootEq
    initial room live fits enoughAll motion noopOk probes ordinalOk hexposed hidle hentry
    hrank arithFits arithOk ok
  have enough : 2 * (sharedGraphEnc entry).length + (A + B * (L + G + D * rate)) * (clock + 1) ≤
      budget :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _).trans enoughAll
  have rootReady : root.ValidGroup := (replayRoot_valid rounds depth _).2.1
  have legal (k : State K) (owner : Context m) (row : KeptVisitInput)
      (_ : walkSelectionState req = some k)
      (recovered : TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) =
        some owner) (query : (k.selectionContext owner).query = some row) :
      row.producingGroup < groups row.budget ∧ row.budget ≤ clock :=
    k.selectionContext_budget p rounds N rootReady recovered query
  have scopeEq {k owner} (selected : walkSelectionState req = some k)
      (recovered : TerminalFrame.replay p rounds N root
        (k.records.map SourceRecord.terminal) = some owner) :
      chosen = some (k.selectionContext owner) := by
    dsimp only [chosen]
    rw [selected, Option.bind_some, recovered, Option.map_some]
  have stateBound (s : ℕ × ℕ × VertexMemory) (good : Inv s) :
      ((encMotionState encVertexMemory) s).length ≤ W := by
    obtain ⟨wordEq, arithmetic⟩ := good
    have size := X.state_le s.2 arithmetic
    have cover : X.W ≤ frameBudget :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ D_pos).trans (Nat.le_max_right ..))
    have coverOuter : frameBudget ≤ B * (frameBudget + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ B_pos)
    change (encPair encNat ContributionStack.encState s).length ≤ W
    rw [length_encPair, wordEq]
    omega
  refine runSelector req direction waiting a keep exposed moves reply word cursor memory
    budget W Inv AnswerOk dispatch (by intros; rfl) ?_ ?_ initial room stateBound ⟨rfl, live⟩ ok
    (fun k owner row selected recovered hrow =>
      (legal k owner row selected recovered hrow).1) ?_ ?_ ?_
  · intro k selected lag x
    apply WalkLookup.of_ordinalRetentionReply p rounds N root capacity keep
      (scoredOrdinalCall (e := e) (K := K)) scoredOrdinalReply rootReady reply k lag word x memory
    intro owner row recovered rowEq address
    have choice := scopeEq selected recovered
    dsimp only [reply, scoredOrdinalCall, answer]
    rw [choice, Option.elim_some, rowEq, Option.elim_some]
    exact ⟨rfl, rfl⟩
  · intro k selected x port kEq q query
    rw [hexposed k port q x selected kEq query]
    let state := (x, memory)
    exact routedRetainedPortExposureProc_runsTo capacity q q.ordinal classify hθ b precision
      (word, x, memory) (stream state) (positions state) _
      (by
        change ((.inr (.inr (.inr (arith (.inl (.inr none)) state))) : OrdinalStack.Reply K),
          (word, x, memory)) = _
        rw [hidle])
      (fun hi j hj => by
        change ((.inr (.inr (.inr (arith (clampedReadRoute (some q.ordinal) ⟨0, j⟩ true)
          state))) : OrdinalStack.Reply K), (word, x, memory)) = _
        rw [hentry state _ hi j hj])
      (fun j hj => by
        change ((.inr (.inr (.inr (arith (finalRankRoute false j) state))) :
          OrdinalStack.Reply K), (word, x, memory)) = _
        rw [hrank state j hj])
  · intro z q next hSave
    obtain ⟨fits, paid, exec⟩ := motion z q hSave
    refine ⟨_, (Nat.add_sub_of_le fits).le, ?_⟩
    by_cases idle : q = .nop
    · subst q
      let savedSize := (sysHere.encFrame (frame z)).length + 1
      have enough : savedSize + (2 * (sharedGraphEnc next).length + H) ≤ budget := paid rfl
      have childBound : (sysHere.encFrame (next, none)).length ≤ W := by
        change (encPair sharedGraphEnc (encOption sysHere.encZ) (next, none)).length ≤ W
        rw [length_encPair, encOption_none, List.length_nil]
        change 2 * (sharedGraphEnc next).length + 1 + 0 ≤ W
        dsimp only [savedSize] at enough
        omega
      intro s good
      have answer : ((reply (.inr (.inl .nop)) s).map
          (Sum.inl : StackReply SharedBaseReply K → SharedGraphReply) id) =
          (.inl (motionReply none), s) := by
        change ((sourceStackOracle (Q := ScoreStack.StackRequest e K) move
          (.inr (.inl .nop)) s).map
            (Sum.inl : StackReply SharedBaseReply K → SharedGraphReply) id) = _
        rcases s with ⟨w, x, mem⟩
        simp [sourceStackOracle, cursorOracle, move, transitionReply_def]
      have restore := congrArg Prod.snd answer
      constructor
      · change Inv (((reply (.inr (.inl .nop)) s).map
          (Sum.inl : StackReply SharedBaseReply K → SharedGraphReply) id).2)
        rwa [restore]
      · change Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W
          (frame z :: waiting) (((next, none), none), s) (budget - savedSize)
          ((reply (.inr (.inl .nop)) s).map Sum.inl id) AnswerOk
        rw [answer]
        exact runNop (frame z :: waiting) a s (budget - savedSize) W AnswerOk
          (Nat.le_sub_of_add_le ((Nat.add_comm _ savedSize).trans_le enough))
          ((Nat.sub_le ..).trans room) childBound (stateBound s good) noopOk
    · exact exec idle
  · intro z k owner row addr lag outReq overhead selectorSaved selected recovered hrow horizon shape
    let scope := k.selectionContext owner
    have choice : chosen = some scope := scopeEq selected recovered
    let slack := Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)
    have rowBounds := legal k owner row selected recovered hrow
    have slackBound : slack ≤ clock + 1 :=
      (dyadicSlack_groups_le row.budget (row.producingGroup - lag)).trans
        (Nat.succ_le_succ rowBounds.2)
    have enoughHere : overhead + B * (L + G + D * rate) * (clock + 1) ≤ budget := by
      change 2 * (sharedGraphEnc entry).length + A * slack + _ ≤ budget
      refine (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left A slackBound) _) _).trans ?_
      rw [Nat.add_assoc, ← Nat.add_mul]
      exact enough
    refine ⟨(Nat.le_add_right _ _).trans enoughHere, ?_⟩
    rintro ⟨w, s⟩ ⟨hw, good⟩
    change w = word at hw
    subst w
    change X.Inv s at good
    have valid (r : TerminalFrame.OrdinalRequest) (hr : addr = some r) :
        r.lag = lag ∧ (r.replay row).validCandidate m p.walk capacity N = true := by
      rcases shape with empty | ⟨i, same, checked⟩
      · rw [empty] at hr
        cases hr
      · have eq := Option.some.inj (hr.symm.trans same)
        subst r
        exact ⟨rfl, checked⟩
    have liveFit : (ContributionStack.encState s).length ≤ frameBudget :=
      (X.state_le s good).trans ((Nat.le_succ _).trans
        ((Nat.le_mul_of_pos_left _ D_pos).trans (Nat.le_max_right ..)))
    have callFit :
        B * (addr.elim frameBudget (fun _ => D * (X.W + 1)) + 1) +
          2 * (encNat word).length + 1 ≤ W := by
      cases addr with
      | none => exact fits
      | some r =>
        exact (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_left B (Nat.succ_le_succ (Nat.le_max_right ..))) _) _).trans fits
    let payment := addr.elim 0 fun _ => rate * (row.budget + 1)
    have recovered' : TerminalFrame.replay p rounds N
        (P.par ((.inr (.inl .idle), waiting), a)).contour.1
        (k.records.map SourceRecord.terminal) = some owner := by
      rw [rootEq]
      exact recovered
    have admitted' := ordinalOk addr s good
    dsimp only [answer] at admitted'
    rw [choice, Option.elim_some, hrow, Option.elim_some] at admitted'
    obtain ⟨restores, run⟩ := runOrdinal a X hX admit activeGroup replay req k
      (frame z) waiting addr (keep scope s.1) word s.1 s.2 payment W frameBudget
      rfl selected recovered' hrow (fun _ => ⟨Nat.le_max_left .., liveFit⟩)
      (fun r hr => by
        obtain ⟨lagEq, checked⟩ := valid r hr
        have lagOk : r.lag ≤ row.producingGroup := lagEq ▸ horizon
        obtain ⟨space, values⟩ := probes (frame z) k owner row r s
          rfl selected recovered hrow lagOk checked good
        refine ⟨lagOk, checked, ?_, good, ?_⟩
        · simpa only [hr, Option.elim_some, groupCharge, payment] using space
        · cases s
          simpa only [hr, Option.elim_some, payment, scope] using! values)
      callFit admitted'
    have restoreAnswer : (answer addr s).2 = s := by
      dsimp only [answer]
      rw [choice, Option.elim_some, hrow, Option.elim_some, restores]
    refine ⟨?_, ?_⟩
    · change Inv (word, (answer addr s).2)
      rw [restoreAnswer]
      exact ⟨rfl, good⟩
    have paid : B * (addr.elim 0 fun r =>
        2 * (OrdinalStack.encRequest K (.inr (.inl addr))).length +
          G * (r.replay row).slack + D * payment) ≤
          B * (L + G + D * rate) * (clock + 1) := by
      cases hr : addr with
      | none => exact Nat.zero_le _
      | some r =>
        obtain ⟨lagEq, checked⟩ := valid r hr
        have lagOk : r.lag ≤ row.producingGroup := lagEq ▸ horizon
        have lengthBound := wire rowBounds.1 lagOk checked
        have rateEq : payment = rate * (row.budget + 1) := by
          simp only [payment, hr, Option.elim_some]
        rw [Option.elim_some, Nat.mul_assoc, rateEq]
        apply Nat.mul_le_mul_left
        have hslack : (r.replay row).slack ≤ row.budget + 1 := by
          rw [TerminalFrame.OrdinalRequest.replay_slack]
          exact dyadicSlack_groups_le _ _
        exact (ordinalProbeCharge_le_clock (lift := D) (rate := rate) lengthBound hslack).trans
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ rowBounds.2))
    have enoughChild := paid.trans (Nat.le_sub_of_add_le
      ((Nat.add_comm _ _).le.trans enoughHere))
    change Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W
      (frame z :: waiting) (((outReq, none), none), (word, s))
      (2 * (sharedGraphEnc outReq).length + (budget - overhead))
      (.inl (.inl (.inr (.inr (.inl (answer addr s).1)))), word, (answer addr s).2) AnswerOk
    rw [restoreAnswer]
    dsimp only [answer]
    rw [choice, Option.elim_some, hrow, Option.elim_some]
    exact run.weaken_budget (enoughChild.trans (Nat.le_add_left _ _))
  · intro z source lag next query overhead cost hSave horizon start bound
    have rowsFit : ∀ row ∈ query, row.budget ≤ clock := by
      intro row mem
      obtain ⟨k, selected, hrow⟩ := Option.bind_eq_some_iff.mp (Option.mem_def.mp mem)
      obtain ⟨owner, recovered, read⟩ := Option.bind_eq_some_iff.mp hrow
      exact (legal k owner row selected recovered read).2
    have slackFit : query.elim 1 (fun row =>
        Cslib.RowCompression.dyadicSlack (groups row.budget) (row.producingGroup - lag)) ≤
          clock + 1 := by
      have any (o : Option KeptVisitInput) (fit : ∀ row ∈ o, row.budget ≤ clock) :
          o.elim 1 (fun row => Cslib.RowCompression.dyadicSlack (groups row.budget)
            (row.producingGroup - lag)) ≤ clock + 1 := by
        cases o with
        | none => exact Nat.succ_le_succ (Nat.zero_le _)
        | some row =>
          exact (dyadicSlack_groups_le row.budget _).trans (Nat.succ_le_succ (fit row rfl))
      exact any query rowsFit
    have overheadFit : overhead + BA * (DA * arithBudget) ≤ budget := by
      have scaled := Nat.mul_le_mul_left A slackFit
      have arithShape : BA * (DA * arithBudget) = BA * (DA * rate) * (clock + 1) := by
        simp only [arithBudget, Nat.mul_assoc]
      have expand : (A + B * (L + G + D * rate) + BA * (DA * rate)) * (clock + 1) =
          A * (clock + 1) + B * (L + G + D * rate) * (clock + 1) +
            BA * (DA * rate) * (clock + 1) := by
        rw [Nat.add_mul, Nat.add_mul]
      change 2 * (sharedGraphEnc entry).length + A * _ + _ ≤ budget
      rw [arithShape]
      rw [expand] at enoughAll
      omega
    obtain ⟨route, allowed, requestEq⟩ : ∃ route : ContributionStack.Route K,
        (route = .inl (.inr none) ∨ (∃ i < compatibleCapacity capacity 1 0, ∃ j ≤ precision,
          route = clampedReadRoute (some i) ⟨0, j⟩ true) ∨
          ∃ j ≤ precision, route = finalRankRoute false j) ∧
        exposureRequest (retainedScoreRoute (K := K) source) = .inr (.inr route) := by
      cases source with
      | retention r => exact bound.elim
      | digit j => exact bound.elim
      | idle => exact ⟨_, .inl rfl, rfl⟩
      | exposure j operand =>
        obtain ⟨rfl, hi, valid, _⟩ := bound
        rcases valid with rfl | ⟨rank, j', hj, rfl⟩
        · exact ⟨_, .inl rfl, rfl⟩
        · cases rank
          · exact ⟨_, .inr (.inl ⟨_, hi, j', hj, rfl⟩), rfl⟩
          · exact ⟨_, .inr (.inr ⟨j', hj, rfl⟩), rfl⟩
    refine ⟨(Nat.le_add_right _ _).trans overheadFit, ?_⟩
    rintro ⟨w, s⟩ ⟨hw, good⟩
    change w = word at hw
    subst w
    change X.Inv s at good
    obtain ⟨legalPar, pays, value⟩ := arithOk (frame z) route s rfl start allowed good
    have run := runArithmetic a X hX admit (frame z :: waiting) route word s W legalPar good
      arithFits
    erw [value] at run
    have nextEq : next = .inl (.inl (scoredOrdinalCall (.inr (.inr route)))) := by
      change (.inl (.inl (scoredOrdinalCall (exposureRequest (retainedScoreRoute (K := K)
        source)))) : SharedGraphCall) = _
      rw [requestEq]
    have paid : BA * (DA * X.need (arithmetic.par ((route,
        OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
          arithmeticContext arithmeticContextSpace (sharedReplay (frame z :: waiting))), a))) ≤
          budget - overhead :=
      (Nat.mul_le_mul_left BA (Nat.mul_le_mul_left DA pays)).trans
        (Nat.le_sub_of_add_le ((Nat.add_comm _ _).le.trans overheadFit))
    rw [nextEq]
    exact ⟨⟨rfl, good⟩, run.weaken_budget (paid.trans (Nat.le_add_left _ _))⟩

local notation "sharedTrace" => ProcSystem.withRequestTrace sharedTerminal

open NormalizedMoments in
/-- Execute a positive-clock contour on the shared stack by induction on its
replayed row clock. The arithmetic contracts hold on an admissible set of calls.
A checked product child inherits the field and roof, moves on the lower row of a paired
replay `replayPaired` from the root, and extends the waiting stack. The local
arithmetic contracts remain required on that extended stack, and may use that the
root has a positive clock and the given field and roof. A selector's port exposure is
`retainedPortExposure` at its query ordinal, and its arithmetic requests obey the same
contracts. The frame factor `D` of the probe charges is positive. -/
theorem scoredTerminalShared_contour_graph_calls (hθ : 0 ≤ θ)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a =>
        arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))
      (fun r => (.inl (.inl r), none))) :
    ∃ G D B Ue Ve : ℕ, 0 < D ∧
    ∀ (rate : ℕ), ∃ coeff : ℕ,
    ∀ {ι : Type} (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ k, X.kind r = some k → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc k).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc k).start r, none) s t) →
      ∀ {AnswerOk : SharedGraphReply → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (.inl (.inl (.inr (.inr (.inr (X.value r s).1)))))) →
      (∀ address : TerminalFrame.OrdinalRequest, ∀ frames : List arithmetic.Frame,
        arithmeticContext (arithmetic.par ((.inl (.inl (.ordinalGroup address)), frames), a)) =
          address.groupContext
            (arithmeticContext (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))) →
      ∀ (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : Context m → ℕ → Fin K → Bool)
        (arith : Context m → ContributionStack.Route K → ℕ × VertexMemory → Dig)
        (stream : Context m → ℕ × VertexMemory → RetentionInputDigits ι)
        (positions : Context m → ℕ × VertexMemory → ℕ → Option ι)
        (modulus roof word W : ℕ)
        (Ready : ContourCommand K → List (sharedTrace).Frame → ℕ → VertexMemory → Prop),
      let initialRow (row : RowCallData m) : Context m :=
        ⟨modulus, roof, some (Row.ofCall row)⟩
      let moves := walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
        hN hdepth initialRow
      let raw := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
      let input (cmd : ContourCommand K) (waiting : List (sharedTrace).Frame) :=
        ((sharedTrace).par (((.inr (.inr cmd) : SharedGraphCall), waiting), a)).1.contour
      let reply (waiting : List (sharedTrace).Frame) :=
        let root := sharedRoot waiting a
        walkGraphReply p rounds N root capacity keep (exposed root) moves F a
      (∀ (cmd : ContourCommand K) (waiting : List (sharedTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ WalkState K) × ℕ),
      Ready cmd waiting cursor memory →
      raw.RunsTo (input cmd waiting) (reply waiting)
        (raw.start (input cmd waiting), none) cursor out →
      0 < ((sharedRoot waiting a).query.getD ⟨0, 0, 0⟩).budget →
      (sharedRoot waiting a).modulus = modulus → (sharedRoot waiting a).roof = roof →
      let root := sharedRoot waiting a
      let entry : SharedGraphCall := .inr (.inr cmd)
      let control := scoredTerminalControlKind encVertexMemory e F sharedScore sharedScoreContext
        sharedScoreSpace forward p rounds capacity N depth hN hdepth classify θ b precision
      let proc := (sharedTrace).proc (control .contour)
      let params := (sharedTrace).par ((entry, waiting), a)
      let frame z : (sharedTrace).Frame := (entry, some ⟨control .contour, z⟩)
      let graphReply := reply waiting
      let graph := SourceTour.graph p rounds N root moves.left moves.back F a
      let move := transitionReply graph
      let Inv (s : ℕ × ℕ × VertexMemory) := s.1 = word ∧ X.Inv s.2
      let frameBudget := max ((sharedOrdinal).encFrame (.inr (.inl none), none)).length
        (D * (X.W + 1))
      let ordReply (req : WalkRequest K) (addr : Option TerminalFrame.OrdinalRequest)
          (s : ℕ × VertexMemory) :=
        let owner := (walkSelectionState req).bind fun k =>
          (TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal)).map
            (k.selectionContext)
        owner.elim (none, s) fun scope => scope.query.elim (none, s) fun row =>
          TerminalFrame.ordinalRetentionReply m p.walk capacity N row
            (fun r i live => (i.elim false (keep scope s.1 (row.producingGroup - r.lag)), live))
            addr s
      let groupCharge (row : KeptVisitInput) (addr : TerminalFrame.OrdinalRequest) :=
        let group := addr.replay row
        2 * (OrdinalStack.encRequest K (.inr (.inl (some addr)))).length +
          G * group.slack + D * (rate * (row.budget + 1))
      X.Inv (cursor, memory) ∧ B * (frameBudget + 1) + 2 * (encNat word).length + 1 ≤ W ∧
      (∀ req x mem, X.Inv (x, mem) →
        X.Inv ((graphReply req x).2, mem) ∧ AnswerOk (.inr (graphReply req x).1)) ∧
      AnswerOk (.inr out.1) ∧ AnswerOk (.inl (motionReply none)) ∧
      (∀ req addr s, X.Inv s →
        AnswerOk (.inl (.inl (.inr (.inr (.inl (ordReply req addr s).1)))))) ∧
      (∀ (z : proc.Z) (req : WalkRequest K) (direction : Bool),
        let ask : SharedGraphCall := .inr (.inl req)
        let selector := (sharedTrace).proc (control (.selector direction))
        let fc := frame z
        proc.Saves params z ask →
        ∀ (f : selector.Z) (q : Query K),
          let next : SharedGraphCall := .inl (.inr (.inl q))
          selector.Saves ((sharedTrace).par ((ask, fc :: waiting), a)) f next → q ≠ .nop →
          ∀ x mem, X.Inv (x, mem) →
          let result := move q x
          let model : GuardedMotion.Request → (ℕ × ℕ × VertexMemory) →
              (Bool ⊕ Answer K) × ℕ × ℕ × VertexMemory :=
            fun r (w, y, memory) =>
              (GuardedMotion.oracle graph (fun _ => true) q r y).map id (w, ·, memory)
          let tagged r (s : ℕ × ℕ × VertexMemory) :=
            (guardedOracle (Q := ScoreStack.StackRequest e K) model
              (.inr (.inr (routeCallback q r))) s).map
              (Sum.inl : StackReply SharedBaseReply K → SharedGraphReply) id
          X.Inv (result.2, mem) ∧ AnswerOk (.inl (motionReply result.1)) ∧
          (∀ r s, Inv s → Inv (tagged r s).2 ∧ AnswerOk (tagged r s).1) ∧
          (∀ (r : GuardedMotion.Request) request tag w x mem, motionQuery q r = some request →
            Inv (w, x, mem) →
            let product := pairedReply p rounds N moves
              (pairedRequest p rounds N root request) tag x
            Inv (w, product.2, mem) ∧ AnswerOk (.inl (productReply product.1)))) ∧
      (∀ req k port q x mem, walkSelectionState req = some k → k = .start port →
        k.selectionQuery p rounds N root = some q →
        exposed root x port = retainedPortExposure capacity q.ordinal classify θ b precision
          (stream root (x, mem)) (positions root (x, mem))) ∧
      (∀ s, arith root (.inl (.inr none)) s = zeroDig) ∧
      (∀ s, ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
        arith root (clampedReadRoute (some i) ⟨0, j⟩ true) s =
          (stream root s).firstRankOperand (positions root s) i j) ∧
      (∀ s, ∀ j ≤ precision, arith root (finalRankRoute false j) s =
        (stream root s).finalRankDigits (positions root s) capacity
          (compatibleCapacity capacity 1 0) j) ∧
      Ve * (Ue * (X.W + 1) + 1) + 2 * (encNat word).length + 1 ≤ W ∧
      (∀ (contour selector : (sharedTrace).Frame) (req : WalkRequest K)
        (route : ContributionStack.Route K) (s : ℕ × VertexMemory),
        contour.1 = entry → selector.1 = .inr (.inl req) →
        (∃ k, walkSelectionState req = some k ∧ k.records = []) →
        (route = .inl (.inr none) ∨ (∃ i < compatibleCapacity capacity 1 0, ∃ j ≤ precision,
          route = clampedReadRoute (some i) ⟨0, j⟩ true) ∨
          ∃ j ≤ precision, route = finalRankRoute false j) → X.Inv s →
        let history := OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
          arithmeticContext arithmeticContextSpace (sharedReplay (selector :: contour :: waiting))
        let par := arithmetic.par ((route, history), a)
        X.Legal par ∧ X.need par ≤ rate * ((root.query.getD ⟨0, 0, 0⟩).budget + 1) ∧
          X.value par s = (.inr (arith root route s), s)) ∧
      (∀ (contour selector : (sharedTrace).Frame) (req : WalkRequest K)
        k owner row (addr : TerminalFrame.OrdinalRequest) (s : ℕ × VertexMemory),
        contour.1 = entry → selector.1 = .inr (.inl req) → walkSelectionState req = some k →
        TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row →
        let group := addr.replay row
        let history := (.inl (.inl (.ordinalGroup addr)), none) ::
          OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
            arithmeticContext arithmeticContextSpace (sharedReplay (selector :: contour :: waiting))
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk capacity N = true →
        X.Inv s → groupCharge row addr + 1 ≤ D * (X.W + 1) ∧
          ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk capacity N (groups group.budget)
              group.producingGroup) →
          let par := arithmetic.par ((keepProbe i, history), a)
          X.Legal par ∧ X.need par ≤ rate * (row.budget + 1) ∧
            X.value par s = (.inl (.inr (.inr
              (i.elim false (keep (k.selectionContext owner) s.1 group.producingGroup)))), s))) →
      (∀ cmd waiting cursor memory (child : PairedChild m K)
        (trail : List (sharedTrace).Frame) x mem,
        Ready cmd waiting cursor memory →
        trail.drop 5 = waiting →
        input (childContourCommand child) trail = (child.context, childContourCommand child) →
        replayRoot rounds depth child.context = child.context →
        (child.context.modulus = (sharedRoot waiting a).modulus ∧
          child.context.roof = (sharedRoot waiting a).roof) →
        (∃ o d u, replayPaired p rounds N (sharedRoot waiting a) o d = some u ∧
          u.row = child.row) →
        0 < child.row.clock →
        child.row.clock < ((sharedRoot waiting a).query.getD ⟨0, 0, 0⟩).budget →
        X.Inv (x, mem) →
        Ready (childContourCommand child) trail x mem) →
      ∀ (n : ℕ) (cmd : ContourCommand K) (waiting : List (sharedTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ WalkState K) × ℕ)
        (budget : ℕ),
      let root := sharedRoot waiting a
      let clock := (root.query.getD ⟨0, 0, 0⟩).budget
      let entry : SharedGraphCall := .inr (.inr cmd)
      Ready cmd waiting cursor memory →
      raw.RunsTo (input cmd waiting) (reply waiting)
        (raw.start (input cmd waiting), none) cursor out →
      ((sharedTrace).encFrame (entry, none)).length ≤ W → budget ≤ W →
      0 < n → clock = n → root.modulus = modulus → root.roof = roof →
      2 * (sharedGraphEnc entry).length + coeff * n ≤ budget →
      Calls (sharedTrace).body (sharedTrace).encFrame (encMotionState encVertexMemory) a W waiting
        (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) AnswerOk := by
  let P := sharedTerminal
  let sysHere := P.withRequestTrace
  have ordinalReplay := OrdinalStack.sharedSystem_scopeReplay m p.walk capacity K N
    init initSpace arithmetic arithmeticContext arithmeticContextSpace p rounds replay
  have rowReplay := RowOutputStack.system_scopeReplay (e := e) sharedOrdinal numericCap
    numericCapSpace p rounds N sharedOrdinalContext ordinalReplay
  have scoreReplay := ScoreStack.system_scopeReplay (tourScope := TourScope.keep _ _) tally
    sharedRow p.walk capacity N classify θ b
    precision sharedRowContext place sharedRowSpace placeSpace p rounds rowReplay
  obtain ⟨Dm, Bm, Gm, runGuarded⟩ :=
    scoredTerminal_contour_guarded_graph_calls encVertexMemory e F sharedScore
      sharedScoreContext sharedScoreSpace forward p rounds capacity N depth hN hdepth classify θ b
      precision scoreReplay
  obtain ⟨G, D, B, A, L, H, Ue, Ve, D_pos, B_pos, runSelector⟩ :=
    scoredTerminalShared_selector_graph_calls e F tally arithmetic arithmeticContext
      arithmeticContextSpace init initSpace numericCap numericCapSpace place placeSpace forward
      p rounds capacity N depth hN hdepth classify θ b precision hθ
  obtain ⟨U, chargeMotion⟩ := scoredTerminal_contour_selector_charge encVertexMemory e F
    sharedScore sharedScoreContext sharedScoreSpace forward p rounds capacity N depth hN hdepth
        classify θ b
    precision
  obtain ⟨E, runContour⟩ := scoredTerminal_contour_graph_calls encVertexMemory e F sharedScore
    sharedScoreContext sharedScoreSpace forward p rounds capacity N depth hN hdepth classify θ b
        precision
  refine ⟨G, D, B, Ue, Ve, D_pos, ?_⟩
  intro rate
  let selectorRate := A + B * (L + G + D * rate) + Ve * (Ue * rate)
  let contourRate := max (E + selectorRate) (U + Gm + Bm)
  let coeff := max Dm (2 * contourRate + H)
  refine ⟨coeff, ?_⟩
  intro ι a X hX AnswerOk admit activeGroup keep exposed arith stream positions modulus roof word
    W Ready initialRow moves raw input reply ready childReady n
  induction n using Nat.strongRecOn
  rename_i n earlier
  intro cmd waiting cursor memory out budget root clock entry
    allowed traversal initial room pos clockEq field exponentRoof paid
  have positive : 0 < clock := clockEq.symm ▸ pos
  have enough : 2 * (sharedGraphEnc entry).length + coeff * clock ≤ budget := clockEq.symm ▸ paid
  let control := scoredTerminalControlKind encVertexMemory e F sharedScore sharedScoreContext
    sharedScoreSpace forward p rounds capacity N depth hN hdepth classify θ b precision
  let frame (z : (sysHere.proc (control .contour)).Z) : sysHere.Frame :=
    (entry, some ⟨control .contour, z⟩)
  let graphReply := reply waiting
  let graph := SourceTour.graph p rounds N root moves.left moves.back F a
  let move := transitionReply graph
  let Inv (s : ℕ × ℕ × VertexMemory) := s.1 = word ∧ X.Inv s.2
  let frameBudget := max ((sharedOrdinal).encFrame (.inr (.inl none), none)).length
    (D * (X.W + 1))
  have rootEq : (P.par ((.inr (.inl .idle), waiting), a)).contour.1 = root :=
    (replayRoot_eq_of_pos rounds depth positive).symm
  obtain ⟨live, fits, preserves, ok, noopOk, ordinalOk, motionContracts, hexposed, hidle, hentry,
    hrank, arithFits, arithOk, probes⟩ :=
    ready cmd waiting cursor memory out allowed traversal positive field exponentRoof
  change B * (frameBudget + 1) + 2 * (encNat word).length + 1 ≤ W at fits
  have hzero (row : RowCallData m) dir port x (zero : row.clock = 0) :
      moves.move row dir port x = none := by
    exact congrFun (congrFun (congrFun
      (walkRecursivePairedRowMotion_zero p rounds N depth F a capacity keep exposed
        hN hdepth initialRow row zero) dir) port) x
  have doubleClock : clock + 1 ≤ 2 * clock := by omega
  have charge : contourRate * (clock + 1) + H ≤ coeff * clock := calc
    _ ≤ contourRate * (2 * clock) + H * clock :=
      Nat.add_le_add (Nat.mul_le_mul_left _ doubleClock) (Nat.le_mul_of_pos_right _ positive)
    _ = (2 * contourRate + H) * clock := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_max_right ..)
  have reserve : 2 * (sharedGraphEnc entry).length + contourRate * (clock + 1) + H ≤ budget := by
    exact (by omega : _ ≤ 2 * (sharedGraphEnc entry).length + coeff * clock).trans enough
  have stateBound (s : ℕ × ℕ × VertexMemory) (good : Inv s) :
      ((encMotionState encVertexMemory) s).length ≤ W := by
    obtain ⟨same, arithmetic⟩ := good
    have bound := X.state_le s.2 arithmetic
    have extent : X.W ≤ frameBudget :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ D_pos).trans (Nat.le_max_right ..))
    have cover : frameBudget ≤ B * (frameBudget + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ B_pos)
    change (encPair encNat ContributionStack.encState s).length ≤ W
    rw [length_encPair, same]
    omega
  have admissible : 2 * (sharedGraphEnc entry).length + E * (clock + 1) +
      selectorRate * (clock + 1) ≤ budget := by
    rw [Nat.add_assoc, ← Nat.add_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_max_left ..)) _).trans
      ((Nat.le_add_right _ _).trans reserve)
  refine runContour cmd waiting a keep (exposed root) moves word cursor memory out budget W
    (selectorRate * (clock + 1)) Inv AnswerOk traversal initial room admissible stateBound
    ⟨rfl, live⟩ ok ?_ ?_
  · rintro q ⟨w, x, mem⟩ ⟨same, good⟩
    obtain ⟨restores, hOk⟩ := preserves q x mem good
    exact ⟨⟨same, restores⟩, hOk⟩
  · intro z req s ask remaining hSave selecting good askBound remainingBound selectionRoom
    let fc := frame z
    let direction := walkForwardRoute req
    have dispatch : sysHere.kind ask = some (control (.selector direction)) := by
      change (if walkNeedsSelection req then
        some (Sum.inr (TerminalCallbackKind.selector direction)) else none) = _
      rw [selecting]
      rfl
    obtain ⟨w, x, mem⟩ := s
    obtain ⟨same, seated⟩ := good
    change w = word at same
    subst w
    have subroot : (P.par ((.inr (.inl .idle), fc :: waiting), a)).contour.1 =
        sharedRoot (fc :: waiting) a := rootEq
    have nextOk : AnswerOk (.inr (graphReply req x).1) := (preserves req x mem seated).2
    refine runSelector rate a X hX admit activeGroup replay req direction (fc :: waiting)
      keep (exposed root) moves (arith root) (stream root) (positions root) word x mem remaining W
      dispatch subroot askBound remainingBound seated fits selectionRoom ?_ noopOk ?_
      (ordinalOk req) (fun k port q y selected kEq query =>
        hexposed req k port q y mem selected kEq query) hidle hentry hrank arithFits ?_ nextOk
    · intro f q next hs savedSize
      obtain ⟨bound, ⟨normalized, noExact⟩, motionShape⟩ := chargeMotion (q := q) dispatch hSave hs
      have paid : (sysHere.encFrame fc).length + savedSize + 1 +
          2 * (sharedGraphEnc next).length ≤
            2 * (sharedGraphEnc entry).length + U * (clock + 1) := by
        let fs : sysHere.Frame := (ask, some ⟨control (.selector direction), f⟩)
        change (sysHere.encFrame fc).length + (sysHere.encFrame fs).length + 2 +
          2 * (sharedGraphEnc next).length ≤
            2 * (sharedGraphEnc entry).length + U * (clock + 1) at bound
        change (sysHere.encFrame fc).length + ((sysHere.encFrame fs).length + 1) + 1 +
          2 * (sharedGraphEnc next).length ≤ _
        omega
      have roomHere : (sysHere.encFrame fc).length + 1 +
          (savedSize + (2 * (sharedGraphEnc next).length + H)) ≤ budget := by
        have scale : U * (clock + 1) ≤ contourRate * (clock + 1) :=
          Nat.mul_le_mul_right (clock + 1)
            (((Nat.le_add_right U Gm).trans (Nat.le_add_right (U + Gm) Bm)).trans
              (Nat.le_max_right (E + selectorRate) (U + Gm + Bm)))
        omega
      have head : savedSize + (2 * (sharedGraphEnc next).length + H) ≤ remaining := by
        apply Nat.le_sub_of_add_le
        change _ + ((sysHere.encFrame fc).length + 1) ≤ budget
        omega
      refine ⟨(Nat.le_add_right _ _).trans head, fun _ => head, ?_⟩
      intro moving state tracked
      obtain ⟨w, y, movingMemory⟩ := state
      obtain ⟨sameWord, seated⟩ := tracked
      change w = word at sameWord
      subst w
      let fs : sysHere.Frame := (ask, some ⟨control (.selector direction), f⟩)
      let history := fs :: fc :: waiting
      let spent := (sysHere.encFrame fc).length + (sysHere.encFrame fs).length + 2
      let allowance := 2 * (sharedGraphEnc next).length + Gm
      obtain ⟨stays, answerOk, replyFits, productFits⟩ :=
        motionContracts z req direction hSave f q hs moving y movingMemory seated
      have entryFit : (sysHere.encFrame (next, none)).length ≤ W := by
        change (encPair sharedGraphEnc (encOption sysHere.encZ) (next, none)).length ≤ W
        rw [length_encPair, encOption_none, List.length_nil]
        change 2 * (sharedGraphEnc next).length + 1 + 0 ≤ W
        dsimp only [savedSize] at head
        omega
      refine ⟨⟨rfl, stays⟩, ?_⟩
      change Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W
        history (((next, none), none), word, y, movingMemory)
        (budget - ((sysHere.encFrame fc).length + 1) - ((sysHere.encFrame fs).length + 1))
        ((move q y).map (Sum.inl ∘ motionReply) (word, ·, movingMemory)) AnswerOk
      rw [Nat.sub_sub]
      have addFrames (x y : ℕ) : x + 1 + (y + 1) = x + y + 2 := by omega
      rw [addFrames]
      change Calls sysHere.body sysHere.encFrame (encMotionState encVertexMemory) a W
        history (((next, none), none), word, y, movingMemory) (budget - spent)
        ((move q y).map (Sum.inl ∘ motionReply) (word, ·, movingMemory)) AnswerOk
      have paid : spent + 2 * (sharedGraphEnc next).length ≤
          2 * (sharedGraphEnc entry).length + U * (clock + 1) := bound
      have pairedRoom : spent + allowance + Bm ≤ budget := by
        have fixedCharge : Gm ≤ Gm * (clock + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have branchCharge : Bm ≤ Bm * (clock + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have credit := Nat.mul_le_mul_right (clock + 1)
          (Nat.le_max_right (E + selectorRate) (U + Gm + Bm))
        simp only [Nat.add_mul] at credit
        change U * (clock + 1) + Gm * (clock + 1) + Bm * (clock + 1) ≤
          contourRate * (clock + 1) at credit
        change spent + (2 * (sharedGraphEnc next).length + Gm) + Bm ≤ budget
        omega
      refine runGuarded coeff (Nat.le_max_left ..) moves hzero (q := q)
        word y movingMemory budget W Inv AnswerOk
        (motionShape moving) hSave hs
        normalized (fun k i eq => (noExact k i eq).elim) rootEq enough pairedRoom room
        entryFit stateBound ⟨rfl, seated⟩ answerOk replyFits productFits ?_
      · intro child trail w x mem childCmd childReq childOut good context
          childFixed constants origin trailSuffix childSize childBudget pos drop
        obtain ⟨same, invariant⟩ := good
        change w = word at same
        subst w
        have rawContext : input childCmd trail = (child.context, childCmd) := context
        have readyChild := childReady cmd waiting cursor memory child trail x mem
          allowed trailSuffix rawContext childFixed constants origin pos drop invariant
        have childField := constants.1.trans field
        have childRoof := constants.2.trans exponentRoof
        have initEq : initialRow child.row = child.context := by
          change (⟨modulus, roof, some (Row.ofCall child.row)⟩ : Context m) =
            ⟨child.modulus, child.roof, some (Row.ofCall child.row)⟩
          change child.modulus = modulus at childField
          change child.roof = roof at childRoof
          rw [childField, childRoof]
        have idleContext : (P.par ((.inr (.inl .idle), trail), a)).contour.1 = child.context :=
          congrArg Prod.fst context
        have childRoot : sharedRoot trail a = child.context := by
          change replayRoot rounds depth ((P.par ((.inr (.inl .idle), trail), a)).contour.1) = _
          rw [idleContext, childFixed]
        have childClock :
            ((sharedRoot trail a).query.getD ⟨0, 0, 0⟩).budget = child.row.clock := by
          rw [childRoot, ← TerminalFrame.stackClock_nil p rounds N, PairedChild.context_clock]
        have clockBound : TerminalFrame.stackClock p rounds N
            (replayRoot rounds depth (initialRow child.row)) [] ≤ child.row.clock := by
          rw [initEq, childFixed, PairedChild.context_clock]
        have childRun := walkRecursivePairedRowMotion_runsTo p rounds N depth F a capacity
          keep exposed hN hdepth initialRow child.row pos clockBound child.forward child.port x
        have traverses : raw.RunsTo (input childCmd trail) (reply trail)
            (raw.start (input childCmd trail), none) x childOut := by
          change raw.RunsTo (input childCmd trail)
            (walkGraphReply p rounds N (sharedRoot trail a) capacity keep
              (exposed (sharedRoot trail a)) moves F a)
            (raw.start (input childCmd trail), none) x childOut
          rw [rawContext, childRoot]
          change raw.RunsTo (initialRow child.row, childCmd)
            (walkGraphReply p rounds N (replayRoot rounds depth (initialRow child.row)) capacity
              keep (exposed (replayRoot rounds depth (initialRow child.row))) moves F a)
            (raw.start (initialRow child.row, childCmd), none) x childOut at childRun
          rwa [initEq, childFixed] at childRun
        exact earlier child.row.clock (drop.trans_eq clockEq) childCmd trail x mem childOut
          _ readyChild traverses childSize childBudget pos childClock
          ((congrArg Context.modulus childRoot).trans childField)
          ((congrArg Context.roof childRoot).trans childRoof) le_rfl
    · intro caller k owner row addr state callerTag selected replayed query group history
        slack valid good
      exact probes fc caller req k owner row addr state rfl callerTag selected replayed query
        slack valid good
    · intro caller route s callerTag start allowed good
      exact arithOk fc caller req route s rfl callerTag start allowed good


end ScoredSharedOrdinalCalls

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
