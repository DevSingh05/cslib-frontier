/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTallyEntry
import CslibFrontier.Computability.StreamArithmetic.ScopedSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight

/-!
# Port address replay at a suspended rank pass

`replayWalkPortRegisters` recovers the port ordinal, scheduled node and binary digit places
from the physical request stack. A pass anchor associates the originating precision with
its own tally. The nearest numeric scope then replays its operands from the waiting probe's
port position. The reconstruction carries no unary arithmetic cap.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace ActiveTrail

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.StreamArithmetic
open ContributionStack ScoreStack.BucketRank
open RowOutputStack

variable {K : ℕ} (e : NumExpr RowOutputInput)

local notation "Host" => WalkCall (WalkTallyRequest e K) K
local notation "he" => encWalkTallyTopCall e K
local notation "Event" => Host ⊕ RankScopeAnchor
local notation "ev" => encRankScopeEvent he

local notation "readTag" =>
  (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ScoreTerminalTour.ProbeRequest.digit)))) : Host)

private def portScoreSource :
    Event → Option (ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
  | .inl (.inl (.inl q)) => walkTallyScored q
  | _ => none

private theorem portScoreSource_space :
    ComputableInSpace (portScoreSource e (K := K)) ev (encOption (encScoredWalkQuery K))
      fun x => (ev x).length := by
  refine (sumElim (sumElim (sumElim (walkTallyScored_space (e := e) (K := K))
    (budget_const none)) (budget_const none)) (budget_const none)).of_enc_eq ?_
  rintro (((_ | _) | _) | _) <;> rfl

/-- Read the original numeric position from the pending score probe and the rank
pass anchor below its tally. The position is independent of the row context. -/
private def archivedPortOrigin (roof : ℕ) (events : List Event) : Option Entry := by
  classical
  let reader := events.headD (.inl (walkTallyEntry e))
  let probe := events.tail.headD (.inl (walkTallyEntry e))
  let tally := events.tail.tail.headD (.inl readTag)
  let phase := events.tail.tail.tail.headD (.inl (walkTallyEntry e))
  exact if reader = .inl readTag ∧ tally = .inl (walkTallyEntry e) then do
    let q ← portScoreSource e probe
    let anchor ← phase.elim (fun _ => none) some
    let t := min anchor.place roof
    replayedPortScorePosition (if anchor.previous then t - 1 else t) q
  else none

/-- Reading the archived rank and the waiting probe takes linear space. -/
private theorem archivedPortOrigin_space :
    ComputableInSpace (fun x => archivedPortOrigin e (K := K) x.1 x.2)
      (encPair encNat (encList ev)) (encOption encEntry)
      fun x => (encPair encNat (encList ev) x).length := by
  classical
  let el := encList ev
  let fallback : Event := .inl (walkTallyEntry e)
  let history := snd encNat el
  let reader := budget_headD fallback history
  let probe := budget_headD fallback (budget_tail history)
  let tally := budget_headD (.inl readTag : Event) (budget_tail (budget_tail history))
  let phase := budget_headD fallback (budget_tail (budget_tail (budget_tail history)))
  have asks := budget_comp_linear (portScoreSource_space e) probe
  have passed := budget_comp_linear (sumElim (budget_const (encIn := he) none)
    (budget_optionSome (budget_id (enc := encRankScopeAnchor) (.refl _)))) phase
  let e1 := encPair encNat (encRankScopeAnchor)
  let e2 := encScoredWalkQuery K
  let args := fst e1 e2
  let t := budget_natMin (encRankScopeAnchor_place_budget args.snd') args.fst'
  let clock := budget_ite (encRankScopeAnchor_previous_budget args.snd') (budget_natPred t) t
  let go := budget_comp_linear (replayedPortScorePosition_space K) (budget_prod clock (snd e1 e2))
  let query := optionElimSnd (budget_const (encIn := e1) none) go
  let run := optionElimSnd (budget_const (encIn := encPair encNat (encOption e2)) none)
    (budget_comp_linear query (budget_prod
      (budget_prod (fst (encPair encNat (encOption e2)) encRankScopeAnchor).fst'
        (snd (encPair encNat (encOption e2)) encRankScopeAnchor))
      (fst (encPair encNat (encOption e2)) encRankScopeAnchor).snd'))
  let compute := budget_comp_linear run (budget_prod (budget_prod (fst encNat el) asks) passed)
  let active := budget_boolAnd (budget_decideEq reader (budget_const (.inl readTag : Event)))
    (budget_decideEq tally (budget_const fallback))
  refine (budget_ite active compute (budget_const none)).of_enc_eq ?_
  rintro ⟨roof, waiting⟩
  unfold archivedPortOrigin
  dsimp only [fallback, reader, probe, tally, phase, history]
  split
  · rename_i h
    simp only [h]
    cases waiting.tail.tail.tail.headD (.inl (walkTallyEntry e) : Event) <;>
      cases portScoreSource e (waiting.tail.headD (.inl (walkTallyEntry e) : Event)) <;> rfl
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte]

/-- Reassociate the numeric case before splitting off the ordinary rank history. -/
private def archivedNumericEvent :
    ((Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) ⊕ RankScopeAnchor) →
      Event ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)
  | .inl (.inl q) => .inl (.inl q)
  | .inl (.inr r) => .inr r
  | .inr rank => .inl (.inr rank)

local notation "operand" => NumExpr.ScopedSchedule.encRootedOperand e
local notation "incoming" => encRankScopeEvent (encPortScheduleRequest he e)
local notation "event" => NumExpr.ScopedSchedule.encRequest ev operand
local notation "Registers" => RowOutputRegisters e

private theorem archivedNumericEvent_space :
    ComputableInSpace (archivedNumericEvent e (K := K)) incoming event
      fun x => (incoming x).length := by
  have host := budget_sumInl (encC := operand) (budget_sumInl
    (encC := encRankScopeAnchor) (budget_id (enc := he) (.refl _)))
  have num := budget_sumInr (encB := ev) (budget_id (enc := operand) (.refl _))
  have rank := budget_sumInl (encC := operand) (budget_sumInr
    (encB := he) (budget_id (enc := encRankScopeAnchor) (.refl _)))
  exact (sumElim (sumElim host num) rank).of_enc_eq (by rintro ((_ | _) | _) <;> rfl)

private def archivedReadEvent (q : Event) : Bool := by
  classical
  exact decide (q = .inl readTag)

/-- Reconstruct the binary registers of the nearest port arithmetic scope from
its original rank pass, its waiting probe and the numeric operand tags. -/
private def archivedRegisters (roof : ℕ)
    (events : List ((Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) ⊕ RankScopeAnchor)) :
    Option Registers :=
  let parsed := events.map (archivedNumericEvent e)
  let frames := parsed.map (·, ())
  let scope := NumExpr.ScopedSchedule.numericPrefix (archivedReadEvent e) frames
  if scope.1 then do
    let place ← archivedPortOrigin e roof (parsed.filterMap (Sum.elim some (fun _ => none)))
    let decoded ← NumExpr.ScopedSchedule.rootedTrace scope.2
    let n ← decoded.start
    let initial : e.ScheduleContext := ⟨0, some n, place.place, 0⟩
    return ⟨initial.replayResolved decoded.operands, place.ordinal⟩
  else none

private theorem archivedNumericRegisters_space :
    let et := NumExpr.ScopedSchedule.encRootedTrace e
    let enc := encPair encEntry et
    ComputableInSpace (fun x : Entry × NumExpr.ScopedSchedule.RootedTrace e =>
      x.2.start.map fun n =>
        let root : e.ScheduleContext := ⟨0, some n, x.1.place, 0⟩
        (⟨root.replayResolved x.2.operands, x.1.ordinal⟩ : Registers))
      enc (encOption (encRowOutputRegisters e)) fun x => (enc x).length := by
  intro et enc
  let records := encRowOutputRegisters e
  let en := encFinite e.ScheduledNode
  let ep := encPair encEntry (encList (NumExpr.encRelativeScheduledRequest e))
  let data := fst ep en
  let root := NumExpr.encScheduleContext_mk_budget e (budget_const 0)
    (budget_optionSome (snd ep en)) (encEntry_place_budget data.fst') (budget_const 0)
  let schedule := budget_comp_linear (NumExpr.ScheduleContext.replayResolved_space e)
    (budget_prod root data.snd')
  let answer := budget_optionSome
    (encRowOutputRegisters_mk_budget e schedule (encEntry_ordinal_budget data.fst'))
  let maybe := optionElimSnd (budget_const (encIn := ep) (encB := encOption records) none) answer
  refine (budget_comp_linear maybe (budget_prod
    (budget_prod (fst encEntry et) (NumExpr.ScopedSchedule.encRootedTrace_operands_budget e
      (snd encEntry et)))
    (NumExpr.ScopedSchedule.encRootedTrace_start_budget e (snd encEntry et)))).of_enc_eq ?_
  rintro ⟨p, ⟨_ | n, path⟩⟩ <;> rfl

/-- The compact rank and operand trail suffices to reconstruct the port address
in linear workspace. The arithmetic cap is not stored in these registers. -/
private theorem archivedRegisters_space :
    let enc := encPair encNat (encList incoming)
    ComputableInSpace (fun x => archivedRegisters e (K := K) x.1 x.2)
      enc (encOption (encRowOutputRegisters e)) fun x => (enc x).length := by
  classical
  intro enc
  let es := encList incoming
  let re := encOption (encRowOutputRegisters e)
  let et := NumExpr.ScopedSchedule.encRootedTrace e
  let fallback : Event := .inl (walkTallyEntry e)
  let parsed := budget_listMap (archivedNumericEvent_space e) (snd encNat es)
  let frames := budget_listMap (budget_prod (budget_id (enc := event) (.refl _))
    (budget_const (encB := encUnit) ())) parsed
  have entry : ComputableInSpace (archivedReadEvent e) ev encBool fun x => (ev x).length :=
    budget_decideEq (budget_id (.refl _)) (budget_const (.inl readTag : Event))
  have prefixDecoded := budget_comp_linear (NumExpr.ScopedSchedule.numericPrefix_space operand
    (archivedReadEvent e) entry encUnit) frames
  have project := ProcSystem.projectRequests_space (encReq := event) (encReq' := ev)
    (encZ := encUnit) (encZ' := encUnit)
    (Sum.elim some (fun _ => none)) fallback () (NumExpr.ScopedSchedule.hostRequest_space operand)
  let host := budget_comp_linear project.snd'
    (budget_prod (budget_const (encB := event) (Sum.inl fallback)) frames)
  let original := budget_comp_linear (archivedPortOrigin_space e)
    (budget_prod (fst encNat es) (budget_listMap (fst ev encUnit) host))
  let trail := budget_comp_linear (NumExpr.ScopedSchedule.rootedTrace_space e) prefixDecoded.snd'
  let decode := optionElimSnd (budget_const (encIn := encEntry) (encB := re) none)
    (archivedNumericRegisters_space e)
  let ready := optionElimSnd (budget_const (encIn := encOption et) (encB := re) none)
    (budget_comp_linear decode (budget_prod (snd (encOption et) encEntry)
      (fst (encOption et) encEntry)))
  have equivalent (requests : List (Event ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall))) :
      ((requests.map (·, ())).filterMap
        (fun f => (Sum.elim some (fun _ => none) f.1).map (fun q => (q, ())))).map Prod.fst =
        requests.filterMap (Sum.elim some (fun _ => none)) := by
    induction requests with
    | nil => rfl
    | cons q qs ih => cases q <;> simp only [List.map_cons, List.filterMap_cons,
        Sum.elim_inl, Sum.elim_inr, Option.map_some, Option.map_none, ih]
  refine (budget_ite prefixDecoded.fst' (budget_comp_linear ready (budget_prod trail original))
    (budget_const (encB := re) none)).of_enc_eq ?_
  rintro ⟨roof, requests⟩
  unfold archivedRegisters
  dsimp only
  rw [← equivalent]
  split
  · let history := ((requests.map (archivedNumericEvent e)).map (·, ())).filterMap
      fun f => (Sum.elim some (fun _ => none) f.1).map (fun q => (q, ()))
    cases archivedPortOrigin e roof (history.map Prod.fst) <;>
      cases NumExpr.ScopedSchedule.rootedTrace
        (NumExpr.ScopedSchedule.numericPrefix (archivedReadEvent e)
          ((requests.map (archivedNumericEvent e)).map (·, ()))).2
    all_goals first | rfl | (rename_i decoded; rcases decoded with ⟨_ | n, path⟩ <;> rfl)
  · rfl

/-- The selected pass supplies the start position. The explicit numeric start and
its relative operands recover the same address above any older rank events. -/
private theorem archivedRegisters_of_scope (roof : ℕ) (anchor : RankScopeAnchor)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (older : List ((Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) ⊕ RankScopeAnchor))
    (requests : List (e.ScheduledNode ⊕ Option e.RelativeOperandCall))
    (n : e.ScheduledNode) (path : List (Option e.RelativeOperandCall)) (position : Entry)
    (found : NumExpr.ScopedSchedule.rootedTrace requests = some ⟨some n, path⟩)
    (located : replayedPortScorePosition
      (if anchor.previous then min anchor.place roof - 1 else min anchor.place roof) q =
        some position) :
    let waiting := requests.map (Sum.inl ∘ Sum.inr) ++
      [.inl (.inl readTag), .inl (.inl (walkTallyRequest e q)), .inl (.inl (walkTallyEntry e)),
        .inr anchor] ++ older
    archivedRegisters e roof waiting =
      some ⟨(⟨0, some n, position.place, 0⟩ : e.ScheduleContext).replayResolved path,
        position.ordinal⟩ := by
  intro waiting
  let rest := [.inl (.inl readTag), .inl (.inl (walkTallyRequest e q)),
    .inl (.inl (walkTallyEntry e)), .inr anchor] ++ older
  let input (r : List (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) :=
    (r.map (Sum.inl ∘ Sum.inr) ++ rest).map (archivedNumericEvent e)
  have splitTrace (r : List (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) :
      NumExpr.ScopedSchedule.numericPrefix (archivedReadEvent e) ((input r).map (·, ())) =
        (true, r) := by
    induction r with
    | nil =>
      change (archivedReadEvent e (.inl readTag), []) = _
      simp only [archivedReadEvent, decide_true]
    | cons h t ih =>
      let prior := NumExpr.ScopedSchedule.numericPrefix (archivedReadEvent e)
        ((input t).map (·, ()))
      change (prior.1, h :: prior.2) = _
      have ready : prior = (true, t) := ih
      rw [ready]
  have host (r : List (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) :
      (input r).filterMap (Sum.elim some (fun _ => none)) =
        [.inl readTag, .inl (walkTallyRequest e q), .inl (walkTallyEntry e), .inr anchor] ++
          ((input []).drop 4).filterMap (Sum.elim some (fun _ => none)) := by
    induction r with
    | nil => rfl
    | cons h t ih => exact ih
  have origin : archivedPortOrigin e roof
      ((input requests).filterMap (Sum.elim some (fun _ => none))) = some position := by
    rw [host]
    unfold archivedPortOrigin
    simp only [List.cons_append, List.nil_append, List.headD_cons, List.tail_cons, and_self,
      ↓reduceIte, portScoreSource, walkTallyRequest, walkTallyScored, Sum.elim_inr]
    exact located
  have view : waiting.map (archivedNumericEvent e) = input requests := by
    dsimp only [waiting, input, rest]
    rw [List.append_assoc]
  unfold archivedRegisters
  rw [view]
  dsimp only
  rw [splitTrace requests]
  simp only [↓reduceIte, origin, found]
  rfl

/-- The scored walk rank's physical requests have an ordinary port schedule branch, a
binary rank entry, and the two pass callbacks. -/
abbrev encWalkPortRankRequest (K : ℕ) :=
  encRoutedRequest (encPortScheduleRequest (encWalkTallyTopCall e K) e)

/-- Frame the binary precision roof before the waiting rank requests. -/
abbrev encWalkPortRankTrace (K : ℕ) := encPair encNat (encList (encWalkPortRankRequest e K))

local notation "PortCall" => Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)

/-- Recover the active port's arithmetic address from the physical rank history.
The zero cap in the result leaves the checked unary cap to the active controller. -/
def replayWalkPortRegisters (roof : ℕ) (waiting : List (RoutedRequest PortCall)) :
    Option Registers :=
  archivedRegisters e roof (rankScopeTrace waiting)

/-- Port address replay uses space linear in the encoded requests and roof. -/
theorem replayWalkPortRegisters_space :
    let enc := encWalkPortRankTrace e K
    ComputableInSpace (fun x => replayWalkPortRegisters e (K := K) x.1 x.2)
      enc (encOption (encRowOutputRegisters e)) fun x => (enc x).length := by
  intro enc
  let eq := encPortScheduleRequest he e
  let et := encList (encWalkPortRankRequest e K)
  exact budget_comp_linear (archivedRegisters_space e)
    (budget_prod (fst encNat et)
      (budget_comp_linear (rankScopeTrace_space eq) (snd encNat et)))

/-- A waiting reader without a numeric start supplies no active arithmetic address. -/
theorem replayWalkPortRegisters_at_reader (roof : ℕ) (waiting : List (RoutedRequest PortCall)) :
    replayWalkPortRegisters e roof (.inl (.inl readTag) :: waiting) = none := by
  let rest := rankScopeTrace waiting
  let all := (archivedNumericEvent e (.inl (.inl readTag))) :: rest.map (archivedNumericEvent e)
  change archivedRegisters e roof (.inl (.inl readTag) :: rest) = _
  unfold archivedRegisters
  change (if archivedReadEvent e (.inl readTag) then
    (archivedPortOrigin e roof (all.filterMap (Sum.elim some (fun _ => none)))).bind
      (fun _ => none) else none) = _
  simp only [archivedReadEvent, decide_true, ↓reduceIte]
  cases archivedPortOrigin e roof (all.filterMap (Sum.elim some (fun _ => none))) <;> rfl

/-- The arithmetic context for a suspended port digit is recovered from the
physical waiting requests of its rank pass, including the enclosing rank entry. -/
theorem replayWalkPortRegisters_of_pass (roof : ℕ)
    (entry : RankEntry PortCall)
    (previous : Bool)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (older : List (RoutedRequest PortCall))
    (requests : List (e.ScheduledNode ⊕ Option e.RelativeOperandCall))
    (n : e.ScheduledNode) (path : List (Option e.RelativeOperandCall)) (position : Entry)
    (found : NumExpr.ScopedSchedule.rootedTrace requests = some ⟨some n, path⟩)
    (located : replayedPortScorePosition
      (if previous then min entry.place roof - 1 else min entry.place roof) q = some position) :
    let waiting := requests.map (Sum.inl ∘ Sum.inr) ++
      [.inl (.inl readTag), .inl (.inl (walkTallyRequest e q)),
        .inl (.inl (walkTallyEntry e)), .inr (.inr (previous, .inr (.inl (walkTallyEntry e)))),
        .inr (.inl entry)] ++ older
    replayWalkPortRegisters e roof waiting =
      some ⟨(⟨0, some n, position.place, 0⟩ : e.ScheduleContext).replayResolved path,
        position.ordinal⟩ := by
  intro waiting
  let rest := [.inl (.inl readTag), .inl (.inl (walkTallyRequest e q)),
    .inl (.inl (walkTallyEntry e)), .inr (.inr (previous, .inr (.inl (walkTallyEntry e)))),
    .inr (.inl entry)] ++ older
  have project (l : List (e.ScheduledNode ⊕ Option e.RelativeOperandCall)) :
      rankScopeTrace (l.map (Sum.inl ∘ Sum.inr) ++ rest) =
        l.map (Sum.inl ∘ Sum.inr) ++
          [.inl (.inl readTag), .inl (.inl (walkTallyRequest e q)),
            .inl (.inl (walkTallyEntry e)), .inr ⟨entry.place, previous⟩] ++
          ((entry.scope.map Sum.inl).toList ++ rankScopeTrace older) := by
    induction l with
    | nil =>
      simp only [rest, List.map_nil, List.nil_append, List.cons_append]
      change .inl (.inl readTag) :: .inl (.inl (walkTallyRequest e q)) ::
        .inl (.inl (walkTallyEntry e)) :: rankScopeTrace
          (.inr (.inr (previous, .inr (.inl (walkTallyEntry e)))) :: .inr (.inl entry) :: older) = _
      rw [rankScopeTrace_pass]
    | cons h t ih =>
      change .inl (.inr h) :: rankScopeTrace (t.map (Sum.inl ∘ Sum.inr) ++ rest) = _
      rw [ih]
      rfl
  have trace : waiting = requests.map (Sum.inl ∘ Sum.inr) ++ rest := by
    simp only [waiting, rest, List.append_assoc]
  rw [replayWalkPortRegisters, trace, project requests]
  exact archivedRegisters_of_scope e roof ⟨entry.place, previous⟩ q _
    requests n path position found located

/-- The rank pass and score probe that start a relative port schedule. -/
structure PortScheduleScope (e : NumExpr RowOutputInput) (K : ℕ) where
  /-- The enclosing rank entry, which supplies the precision roof. -/
  rank : RankEntry (WalkCall (WalkTallyRequest e K) K ⊕
    (e.ScheduledNode ⊕ Option e.RelativeOperandCall))
  /-- The selected pass of the rank controller. -/
  previous : Bool
  /-- The saved score request that identifies the port and its displacement. -/
  query : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)
  /-- The finite start node selected by the port reader. -/
  root : e.ScheduledNode
  /-- The reconstructed ordinal and binary starting place. -/
  position : Entry

/-- The waiting requests through the currently active arithmetic node, in
newest-first order. The active node appears first because it is about to suspend. -/
@[expose] def PortScheduleScope.requests (scope : PortScheduleScope e K)
    (path : List (Option e.RelativeOperandCall)) : List (RoutedRequest PortCall) :=
  let trail : List (e.ScheduledNode ⊕ Option e.RelativeOperandCall) :=
    path.map Sum.inr ++ [.inl scope.root]
  trail.map (Sum.inl ∘ Sum.inr) ++
    [.inl (.inl readTag), .inl (.inl (walkTallyRequest e scope.query)),
      .inl (.inl (walkTallyEntry e)), .inr (.inr (scope.previous, .inr (.inl (walkTallyEntry e)))),
      .inr (.inl scope.rank)]

/-- The physical operand trail and the live numeric registers have the same
node and binary address. The unary cap is supplied by the active controller. -/
def PortScheduleScope.Replayed (scope : PortScheduleScope e K)
    (older active : List (RoutedRequest PortCall)) (ctx : e.ScheduleContext) : Prop :=
  ∃ path, active = scope.requests e path ++ older ∧
    { ctx with cap := 0 } =
      (⟨0, some scope.root, scope.position.place, 0⟩ : e.ScheduleContext).replayResolved path

/-- The reader's finite start agrees with the reconstructed origin. -/
theorem PortScheduleScope.replayed_start (scope : PortScheduleScope e K)
    (older : List (RoutedRequest PortCall)) (cap : ℕ) :
    scope.Replayed e older (scope.requests e [] ++ older)
      ⟨cap, some scope.root, scope.position.place, 0⟩ :=
  ⟨[], rfl, rfl⟩

/-- Suspending a numeric caller and switching to its relative operand keeps
the physical replay in sync with the live numeric registers. -/
theorem PortScheduleScope.Replayed.operand {scope : PortScheduleScope e K}
    {older active : List (RoutedRequest PortCall)} {ctx : e.ScheduleContext}
    (same : scope.Replayed e older active ctx) (child : Option e.RelativeOperandCall) :
    scope.Replayed e older (.inl (.inr (.inr child)) :: active)
      (ctx.step (ctx.resolveTagged child)) := by
  obtain ⟨path, trace, registers⟩ := same
  refine ⟨child :: path, ?_, ?_⟩
  · rw [trace]
    rfl
  · have step := NumExpr.ScheduleContext.stepResolved_setCap ctx 0 child
    change ({ ctx with cap := 0 } : e.ScheduleContext).stepResolved child = _ at step
    change { ctx.stepResolved child with cap := 0 } = _
    rw [← step, registers]
    rfl

/-- At a compact arithmetic leaf, the stack replay recovers the active node
and address certified by the relative schedule's trail. -/
theorem PortScheduleScope.Replayed.registers {scope : PortScheduleScope e K}
    {older active : List (RoutedRequest PortCall)} {ctx : e.ScheduleContext} (roof : ℕ)
    (same : scope.Replayed e older active ctx)
    (located : replayedPortScorePosition
      (if scope.previous then min scope.rank.place roof - 1 else min scope.rank.place roof)
        scope.query = some scope.position) :
    replayWalkPortRegisters e roof active =
      some ⟨{ ctx with cap := 0 }, scope.position.ordinal⟩ := by
  obtain ⟨path, trace, registers⟩ := same
  have found (path : List (Option e.RelativeOperandCall)) :
      NumExpr.ScopedSchedule.rootedTrace (path.map Sum.inr ++ [.inl scope.root]) =
        some ⟨some scope.root, path⟩ := by
    induction path with
    | nil => rfl
    | cons child rest ih =>
      change NumExpr.ScopedSchedule.rootedStep
        (NumExpr.ScopedSchedule.rootedTrace (rest.map Sum.inr ++ [.inl scope.root]))
        (.inr child) = _
      rw [ih]
      rfl
  rw [trace, registers]
  simpa only [PortScheduleScope.requests, List.append_assoc] using
    replayWalkPortRegisters_of_pass e roof scope.rank scope.previous scope.query older
      (path.map Sum.inr ++ [.inl scope.root]) scope.root path scope.position (found path) located

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
