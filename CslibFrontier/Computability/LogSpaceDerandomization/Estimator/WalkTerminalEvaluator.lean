/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkEvaluator
-- The walk evaluator reuses the private replay, product and command helpers of the terminal
-- evaluator.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TerminalEvaluator
-- The selection routes read the private forward and inverse sites of the walk contour.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour
-- The walk evaluator unfolds the private walk contour command spaces.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkEvaluator
-- The selector routes and the local leaf unfold the walk-contour replies.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkCharge
-- The evaluator reuses the private stack frames, scope requests and saved charges of the stack.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The product routes read the private paired-site checks of the forward terminal.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
-- Route bounds of a walk scan use the private candidate-route length bound.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CandidateScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard

/-!
# The walk evaluator on the common stack

The walk evaluator runs walk-contour commands beside an ordinary row evaluator on one stack.
Contour commands run the walk contour (`walkContourProc`); its elementary moves are answered by
the local leaf (`walkLocalReply`) or, at a selection, a walk state or a walk guess, by the walk
selectors `walkForwardOnStack` and `walkBackwardOnStack`. A selector's ordinal subcalls run in
the row of the ready state they read (`walkSelectionState`); a moving product callback starts
the contour of its checked child row.

## Main results

* `withWalkEvaluator`: the combined procedure system.
* `walkEvaluator_selector_graph_runsTo`: a selector realizes the walk-contour edge of its
  request from the retention answers of the scanned group.
* `walkEvaluator_tally_runsTo`, `walkEvaluator_product_child_runsTo`: tallies and recursive
  product traversals on the walk contour.
* `walkEvaluator_contour_charge`, `walkEvaluator_product_replay_charge`: frame charges of the
  suspended contour and product callbacks.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma)
open ContributionStack

variable {m K : ℕ}

namespace ActiveTrail

/-- An ordinary evaluator request, a walk-contour move, or a contour command. -/
abbrev WalkCall (Q : Type) (K : ℕ) := Call Q K ⊕ (WalkRequest K ⊕ ContourCommand K)

/-- Tag the ordinary and walk routes, then the move and command routes. -/
abbrev encWalkCall {Q : Type} (eq : Q ↪ List Bool) (K : ℕ) :=
  encSum (encCall eq K) (encSum (encWalkRequest K) (encFinite (ContourCommand K)))

/-- Tag an ordinary reply or the walk contour's answer. -/
abbrev encWalkReply {B : Type} (eb : B ↪ List Bool) (K : ℕ) :=
  encSum (encStackReply eb K) (encWalkAnswer K)

/-- A scored motion callback issues one elementary walk request. A returned state is tagged
as a scored node, and an ordinary reply is rejected. -/
def scoredWalkMotionProc {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool) (K : ℕ) :
    Proc (encWalkRequest K) (encWalkCall eq K) (encWalkReply eb K) (encScoredWalkAnswer K) :=
  let reply := sumElim
    (budget_const (encIn := encStackReply eb K) (encB := encScoredWalkAnswer K) none)
    (scoredWalkAnswer_inSpace K)
  Proc.ask (fun q => .inr (.inl q)) (fun x => x.2.elim (fun _ => none) scoredWalkAnswer)
    (budget_sumInr (budget_sumInl (budget_id (.refl _))))
    (budget_comp_linear reply (snd (encWalkRequest K) (encWalkReply eb K)))

/-- The scored motion adapter sends the request to the walk evaluator's ordinary walk route
and returns with the registers supplied by that move. -/
theorem scoredWalkMotionProc_runsTo {Q B S : Type} (eq : Q ↪ List Bool)
    (eb : B ↪ List Bool) (q : WalkRequest K)
    (oracle : WalkCall Q K → S → (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × S)
    (s t : S) (answer : Option (ℕ ⊕ WalkState K))
    (move : oracle (.inr (.inl q)) s = (.inr answer, t)) :
    let k := scoredWalkMotionProc eq eb K
    k.raw.RunsTo q oracle (k.start q, none) s (scoredWalkAnswer answer, t) := by
  intro k
  have run := k.runsTo_raw q oracle s
  simpa only [k, scoredWalkMotionProc, Proc.run_ask, move, Sum.elim_inr] using run

/-- The scored motion adapter saves an empty frame and issues its walk request with the
walk route tags. -/
theorem scoredWalkMotionProc_saves {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool)
    {q : WalkRequest K} {z : (scoredWalkMotionProc eq eb K).Z} {req : WalkCall Q K}
    (saved : (scoredWalkMotionProc eq eb K).Saves q z req) :
    req = .inr (.inl q) ∧ ((scoredWalkMotionProc eq eb K).enc z).length = 0 :=
  ⟨saved, rfl⟩

/-- The ready state whose selected row a walk selector reads: the walked state of a forward
request, or the proposed ready state of a backward probe. Its entered records determine the
scope of the selector's ordinal subcalls. -/
def walkSelectionState (q : WalkRequest K) : Option (State K) :=
  ((forwardSite q).map Prod.fst).or ((walkInverseSite q).map Prod.fst)

/-- A backward probe reads the row of its proposed ready state. -/
theorem walkSelectionState_of_inverse (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    {q : WalkRequest K} {a : WalkInverse K} (h : walkInverseAt p rounds N root q = some a) :
    walkSelectionState q = some a.ready := by
  obtain ⟨site, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hf : forwardSite q = none := by
    cases q with
    | back => rfl
    | _ => cases hs
  simp [walkSelectionState, hf, hs]

private theorem walkSelectionState_space (K : ℕ) :
    ComputableInSpace walkSelectionState (encWalkRequest K) (encOption (encState K))
      fun q => (encWalkRequest K q).length := by
  let es := encState K
  have left := budget_comp_linear
    (optionElim none (budget_optionSome (fst es (encOption (encPair encNat encNat)))))
    (forwardSite_space K)
  have right := budget_comp_linear
    (optionElim none (budget_optionSome (fst es (encPair encNat (encPair encNat
      (encPair encKeptRoute (encOption (encSourceRecord (K := K)))))))))
    (walkInverseSite_space K)
  refine (budget_ite (budget_optionIsSome left) left right).of_enc_eq ?_
  intro q
  unfold walkSelectionState
  cases forwardSite q <;> cases walkInverseSite q <;> rfl



section WalkReplay

variable {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool}
  (ordinary : ProcSystem ea ep (encCall eq K) (encStackReply eb K) es)
  (ordinalCall : OrdinalStack.Request K → Q)
  (hrowCall : ComputableInSpace ordinalCall (OrdinalStack.encRequest K) eq
    fun q => (OrdinalStack.encRequest K q).length)

private def walkSelectorScope (q : WalkRequest K) : List ordinary.Frame :=
  let records := (walkSelectionState q).elim [] State.records
  (TerminalFrame.scopeRequests K m (records.map SourceRecord.terminal)).map
    fun r => (.inl (ordinalCall (scopeRequest r)), none)

include hrowCall in
private theorem walkSelectorScope_space :
    let en := encWalkRequest K
    ComputableInSpace (walkSelectorScope (m := m) ordinary ordinalCall) en
      (encList ordinary.encFrame)
      fun q => (en q).length := by
  intro en
  have records := budget_comp_linear (optionElim [] (stateRecords_inSpace K))
    (walkSelectionState_space K)
  have terminals := budget_listMap (encSourceRecord_terminal_budget (budget_id (.refl _))) records
  have requests := budget_comp_linear (TerminalFrame.scopeRequests_inSpace K m) terminals
  have tagged := scopeRequest_space K
  have request := budget_comp_linear hrowCall tagged
  have encoded := budget_sumInl (encC := encSum (encQuery K) (encFinite (Callback K)))
    request
  refine (budget_comp_linear (mapRequestFrames_space ordinary _ encoded) requests).of_enc_eq ?_
  intro q
  unfold walkSelectorScope
  cases walkSelectionState q <;> rfl

variable (m) in
private def walkReplayStep (q : WalkCall Q K)
    (waiting : List ordinary.Frame × List ordinary.Frame) :
    List ordinary.Frame × List ordinary.Frame :=
  match q with
  | .inl (.inl q) => ([], (.inl q, none) :: (waiting.1 ++ waiting.2))
  | .inl (.inr q) => ([], (.inr q, none) :: waiting.2)
  | .inr (.inl q) => (walkSelectorScope (m := m) ordinary ordinalCall q, waiting.2)
  | .inr (.inr _) => ([], waiting.2)

include hrowCall in
private theorem walkReplayStep_space :
    let e := encPair (encTerminalReplay ordinary) (encWalkCall eq K)
    ComputableInSpace (fun x => walkReplayStep m ordinary ordinalCall x.2 x.1)
      e (encTerminalReplay ordinary) fun x => (e x).length := by
  intro e
  let en := encTerminalReplay ordinary
  let ef := encList ordinary.encFrame
  have append := budget_comp_linear (appendReplay_space ordinary) (fst en eq)
  let eg := encSum (encQuery K) (encFinite (Callback K))
  let regular := budget_cons
    (budget_prod (budget_sumInl (encC := eg) (snd en eq))
      (budget_const (encB := encOption ordinary.encZ) none))
    append
  let motion := budget_cons
    (budget_prod (budget_sumInr (encB := eq) (snd en eg))
      (budget_const (encB := encOption ordinary.encZ) none)) (fst en eg).snd'
  let terminal := budget_comp_linear
    (walkSelectorScope_space (m := m) ordinary ordinalCall hrowCall)
    (snd en (encWalkRequest K))
  refine (sumElimSnd
    (sumElimSnd (budget_prod (budget_const (encB := ef) []) regular)
      (budget_prod (budget_const (encB := ef) []) motion))
    (sumElimSnd (budget_prod terminal (fst en (encWalkRequest K)).snd')
      (budget_prod (budget_const (encB := ef) []) (fst en (encFinite (ContourCommand K))).snd')))
    |>.of_enc_eq ?_
  rintro ⟨waiting, (q | q) | (q | cmd)⟩ <;> rfl

include hrowCall in
private theorem walkReplay_space :
    let e := encList (encWalkCall eq K)
    ComputableInSpace (fun l => l.foldr (walkReplayStep m ordinary ordinalCall) ([], []))
      e (encTerminalReplay ordinary) fun l => (e l).length := by
  intro e
  obtain ⟨C, hC⟩ := (walkSelectorScope_space (m := m) ordinary ordinalCall hrowCall).length_le
  refine budget_foldr (walkReplayStep_space (m := m) ordinary ordinalCall hrowCall)
    (C := 2 * C + 8) ?_ (budget_id (.refl _)) (budget_const ([], []))
  intro q waiting
  rcases q with (q | q) | (q | cmd)
  · simp only [walkReplayStep, encTerminalReplay, length_encPair, encList_cons, length_frame,
      encList_append, List.length_append, ProcSystem.encFrame, encOption_none, encList_nil,
      List.length_nil, length_encSum, Sum.elim_inl, Nat.add_mul]
    omega
  · simp only [walkReplayStep, encTerminalReplay, length_encPair, encList_cons, length_frame,
      List.length_append, ProcSystem.encFrame, encOption_none, encList_nil,
      List.length_nil, length_encSum,
      Sum.elim_inl, Sum.elim_inr, Nat.add_mul]
    omega
  · have h := Nat.mul_le_mul_left 2 (hC q)
    simp only [walkReplayStep, encTerminalReplay, length_encPair, length_encSum, Sum.elim_inr,
      Sum.elim_inl, Nat.mul_add, Nat.add_mul, Nat.mul_one, ← Nat.mul_assoc] at h ⊢
    omega
  · simp only [walkReplayStep, encTerminalReplay, length_encPair, encList_nil,
      List.length_nil]
    omega

private abbrev encWalkProjection := encPair (encCall eq K) (encList ordinary.encFrame)

/-- Project a walk call trace onto the ordinary evaluator. An ordinal child
installs the selected row's scope at the site of the call. A motion child uses the
enclosing row, because its query already contains the trail. -/
def walkProjection (q : WalkCall Q K) (waiting : List (WalkCall Q K)) :
    Call Q K × List ordinary.Frame :=
  let replayed := waiting.foldr (walkReplayStep m ordinary ordinalCall) ([], [])
  match q with
  | .inl (.inl q) => (.inl q, replayed.1 ++ replayed.2)
  | .inl (.inr q) => (.inr q, replayed.2)
  | .inr _ => (.inr (.inl .nop), replayed.2)

private theorem walkProjection_avoids (blocked : Q)
    (synthetic : ∀ r, ordinalCall r ≠ blocked)
    (q : WalkCall Q K) (waiting : List (WalkCall Q K))
    (noMarker : ∀ r ∈ waiting, r ≠ .inl (.inl blocked)) :
    ∀ f ∈ (walkProjection (m := m) ordinary ordinalCall q waiting).2,
      f.1 ≠ .inl blocked := by
  let clean (l : List ordinary.Frame) := ∀ f ∈ l, f.1 ≠ Sum.inl blocked
  have empty : clean [] := List.forall_mem_nil _
  have append {x y : List ordinary.Frame} (hx : clean x) (hy : clean y) : clean (x ++ y) :=
    List.forall_mem_append.mpr ⟨hx, hy⟩
  have scope (r : WalkRequest K) : clean (walkSelectorScope (m := m) ordinary ordinalCall r) := by
    intro f hf
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    exact fun h => synthetic _ (Sum.inl.inj h)
  let step := walkReplayStep m ordinary ordinalCall
  have fold (l : List (WalkCall Q K)) (hl : ∀ r ∈ l, r ≠ .inl (.inl blocked)) :
      let history := l.foldr step ([], [])
      clean history.1 ∧ clean history.2 := by
    induction l with
    | nil => exact ⟨empty, empty⟩
    | cons r l ih =>
      obtain ⟨hr, hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨front, older⟩ := ih hl
      rcases r with (r | request) | (request | command)
      · refine ⟨empty, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | h
        · exact fun h => hr (congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj h))
        · exact append front older f h
      · refine ⟨empty, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | h
        · exact Sum.inr_ne_inl
        · exact older f h
      · exact ⟨scope request, older⟩
      · exact ⟨empty, older⟩
  obtain ⟨front, older⟩ := fold waiting noMarker
  rcases q with (r | request) | (request | command)
  · exact append front older
  all_goals exact older

include hrowCall in
private theorem walkProjection_space :
    let e := encPair (encWalkCall eq K) (encList (encWalkCall eq K))
    ComputableInSpace (fun x => walkProjection (m := m) ordinary ordinalCall x.1 x.2)
      e (encWalkProjection ordinary) fun x => (e x).length := by
  intro e
  let et := encWalkCall eq K
  let en := encTerminalReplay ordinary
  let ordinaryRequest := encCall eq K
  let eg := encSum (encQuery K) (encFinite (Callback K))
  let waiting := budget_comp_linear (walkReplay_space (m := m) ordinary ordinalCall hrowCall)
    (snd et (encList et))
  let routeInput := budget_prod waiting (fst et (encList et))
  let withScope := budget_comp_linear (appendReplay_space ordinary) (fst en eq)
  let ordinaryRead := sumElimSnd (budget_prod (budget_sumInl (encC := eg) (snd en eq)) withScope)
    (budget_prod (budget_sumInr (encB := eq) (snd en eg)) (fst en eg).snd')
  let terminalInput := encSum (encWalkRequest K) (encFinite (ContourCommand K))
  let terminalRead : ComputableInSpace (fun x => ((.inr (.inl .nop) : Call Q K), x.1.2))
      (encPair en terminalInput) (encWalkProjection ordinary)
      (fun x => (encPair en terminalInput x).length) :=
    budget_prod (budget_const (encB := ordinaryRequest) (.inr (.inl .nop)))
      (fst en terminalInput).snd'
  exact (budget_comp_linear (sumElimSnd ordinaryRead terminalRead) routeInput).of_enc_eq fun x => by
    obtain ⟨(q | q) | q, waiting⟩ := x <;> unfold walkProjection <;> rfl

/-- An older ordinary caller remains at the tail of the projected walk history. -/
theorem walkProjection_append_ordinary (q : WalkCall Q K)
    (waiting : List (WalkCall Q K)) (request : Q) :
    walkProjection (m := m) ordinary ordinalCall q (waiting ++ [.inl (.inl request)]) =
      (walkProjection (m := m) ordinary ordinalCall q waiting).map id
        (· ++ [(.inl request, none)]) := by
  let step := walkReplayStep m ordinary ordinalCall
  let append (acc : List ordinary.Frame × List ordinary.Frame) :=
    (acc.1, acc.2 ++ [(.inl request, none)])
  have distribute (frames : List (WalkCall Q K)) :
      frames.foldr step ([], [(.inl request, none)]) =
        append (frames.foldr step ([], [])) := by
    apply List.foldr_hom append (g₁ := step) (g₂ := step) (init := ([], []))
    intro f acc
    rcases f with (r | r) | (r | r)
    · simp [step, walkReplayStep, append, List.append_assoc]
    · rfl
    · rfl
    · rfl
  let oldest : WalkCall Q K := .inl (.inl request)
  have split : (waiting ++ [oldest]).foldr step ([], []) =
      append (waiting.foldr step ([], [])) := by
    rw [List.foldr_append]
    exact distribute waiting
  unfold walkProjection
  rw [split]
  rcases q with (r | r) | r
  · simp [step, append, List.append_assoc]
  · rfl
  · rfl

/-- A selector's ordinary child replays the scope of the ready state whose row it reads, at the
site of the call. -/
theorem walkProjection_selection (request : WalkRequest K) (state : State K)
    (q : Q) (waiting : List (WalkCall Q K)) (scope : walkSelectionState request = some state) :
    let requests := TerminalFrame.scopeRequests K m (state.records.map SourceRecord.terminal)
    let frames := requests.map (fun r => ((Sum.inl (ordinalCall (.inr (.inr (.inl (.inl r))))),
      none) : ordinary.Frame))
    walkProjection (m := m) ordinary ordinalCall (.inl (.inl q))
      (Sum.inr (Sum.inl request) :: waiting) =
        ((Sum.inl q : Call Q K), frames ++
          (walkProjection (m := m) ordinary ordinalCall (.inr (.inl .idle)) waiting).2) := by
  simp only [walkProjection, List.foldr_cons, walkReplayStep, walkSelectorScope,
    scope, Option.elim_some, scopeRequest]

/-- Move and return queries already replay their trails. A waiting selector
leaves their ordinary motion requests at the enclosing row. -/
theorem walkProjection_motion (owner : WalkRequest K)
    (q : Query K ⊕ Callback K) (waiting : List (WalkCall Q K)) :
    walkProjection (m := m) ordinary ordinalCall (.inl (.inr q))
      (Sum.inr (Sum.inl owner) :: waiting) =
      ((Sum.inr q : Call Q K),
        (walkProjection (m := m) ordinary ordinalCall (.inr (.inl .idle)) waiting).2) := by
  rfl

end WalkReplay

private def walkReplyPort : Option (ℕ ⊕ WalkState K) → Option (Fin K)
  | some (.inl n) => if h : n < K then some ⟨n, h⟩ else none
  | some (.inr (.node (.select (.start port)))) => some port
  | _ => none

private theorem walkReplyPort_space (K : ℕ) :
    let e := encWalkAnswer K
    ComputableInSpace walkReplyPort e (encOption (encFinite (Fin K)))
      fun r => (e r).length := by
  intro e
  let ep := encOption (encFinite (Fin K))
  have fromIndex : ComputableInSpace (fun n => walkReplyPort (some (.inl n))) encNat ep
      fun n => (encNat n).length := by
    by_cases hK : 0 < K
    · have value := budget_id (enc := encNat) (.refl _)
      have port := budget_finite (encC := encFinite (Fin K)) id (budget_finMod hK value)
      refine (budget_ite (budget_natLt value (budget_const K))
        (budget_optionSome port) (budget_const none)).of_enc_eq ?_
      intro n
      by_cases hn : n < K
      · simp [walkReplyPort, hn, ep, Nat.mod_eq_of_lt hn]
      · simp [walkReplyPort, hn, ep]
    · refine (budget_const (encB := ep) none).of_enc_eq ?_
      intro n
      have hn : ¬ n < K := by omega
      simp [walkReplyPort, hn]
  have fromNode := budget_comp_linear (optionElim none (budget_comp_linear
    (optionElim none (encState_start_field0?_inSpace K))
    (encTerminalState_select_field0?_inSpace K))) (encWalkState_node_field0?_inSpace K)
  refine (optionElim none (sumElim fromIndex fromNode)).of_enc_eq ?_
  rintro (_ | (n | k))
  · rfl
  · rfl
  · cases k with
    | node k =>
      cases k with
      | select k => cases k <;> rfl
      | exact | arrived | complete => rfl
    | walk => rfl

/-- Return the contour's opposite motion port on the first move, or the
acknowledgement used by a restoring undo. -/
def walkProductReply {B : Type} (undo : Option (Fin K))
    (reply : StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) :
    StackReply B K ⊕ Option (ℕ ⊕ WalkState K) :=
  .inl (productReply
    (if undo.isSome then .inr (.inl false)
      else (reply.elim (fun _ => none) walkReplyPort).elim (.inr (.inl false)) Sum.inl))

private theorem walkProductReply_walkMotionAnswer {B S : Type} {K : ℕ}
    (undo : Option (Fin K)) (dir : Bool) (x : ℕ) (move : Option (Fin K × ℕ))
    (keep : ℕ → S) :
    ((walkMotionAnswer dir x move).map Sum.inr keep).map (walkProductReply (B := B) undo) id =
      (if undo.isSome then (.inr (.inl false), (move.map Prod.snd).getD x)
       else move.elim (.inr (.inl false), x) fun (port, cursor) => (.inl port, cursor)).map
        (Sum.inl ∘ productReply) keep := by
  rcases move with _ | ⟨port, target⟩
  · cases undo <;> rfl
  · cases undo with
    | some i => rfl
    | none =>
      cases dir
      · rfl
      · let reply : ProductVisit.Answer K Bool :=
          (if h : port.val < K then some ⟨port.val, h⟩ else none).elim
            (.inr (.inl false)) Sum.inl
        change ((Sum.inl (productReply reply) :
          StackReply B K ⊕ Option (ℕ ⊕ WalkState K)), keep target) = _
        dsimp only [reply]
        rw [dite_eq_left port.isLt]
        rfl

private theorem walkProductReply_space {B : Type} (eb : B ↪ List Bool) (K : ℕ)
    (undo : Option (Fin K)) :
    let e := encWalkReply eb K
    ComputableInSpace (walkProductReply undo) e e fun r => (e r).length := by
  intro e
  cases undo with
  | some i => exact budget_const (encB := e) (.inl (productReply (.inr (.inl false))))
  | none =>
    have port := sumElim (budget_const (encIn := encStackReply eb K) none)
      (walkReplyPort_space K)
    let ep := encFinite (ProductVisit.Answer K Bool)
    have answer := budget_comp_linear
      (optionElim (encE := ep) (.inr (.inl false)) (of_finite Sum.inl)) port
    exact (budget_sumInl (budget_comp_linear (productReply_space eb K) answer)).of_enc_eq
      fun r => by
        cases r with
        | inl => rfl
        | inr reply => cases walkReplyPort reply <;> rfl

private def walkProductProc {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    (p : EstimatorParams) (rounds N depth : ℕ)
    (undo : Option (Fin K)) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    Proc (encOption (encMotionSite m K)) (encWalkCall eq K)
      (encWalkReply eb K) (encWalkReply eb K) :=
  let hc := productContourAt_space (m := m) p rounds N depth undo hN hdepth
  let k := Proc.ask (fun site => .inr (.inr ((productContourAt p rounds N depth undo site).getD
    .tally))) (fun x => walkProductReply undo x.2)
    (budget_sumInr (budget_sumInr (budget_optionGetD .tally hc)))
    (budget_comp_linear (walkProductReply_space eb K undo) (snd _ _))
  k.guard (.inl (productReply (.inr (.inl false)))) (budget_optionIsSome hc)

variable {Par : Type}

/-- Reconstructed parameters of the walk evaluator. -/
structure WalkParameters (Par : Type) (m K : ℕ) where
  /-- The ordinary evaluator's parameters. -/
  ordinary : Par
  /-- The forward walk selection of a forward request, with its replayed row query. -/
  forwardSelector : Option (WalkForward K)
  /-- The inverse walk probe of a backward request. -/
  inverseSelector : Option (WalkInverse K)
  /-- The enclosing row and finite entry command for a traversal. -/
  contour : Context m × ContourCommand K
  /-- The owner of a guarded product callback, when its waiting requests match. -/
  motionSite : Option (Context m × Query K)

/-- Frame the ordinary parameters, selectors, and contour before the optional motion site. -/
enc_structure encWalkParameters (ep : Par ↪ List Bool) : WalkParameters Par m K where
  ordinary : ep, forwardSelector : (encOption (encWalkForward (K := K))),
  inverseSelector : (encOption (encWalkInverse (K := K))),
  contour : (encContourParameters m K), motionSite : (encOption (encMotionSite m K))

section SelectorSaves

open Cslib.RowCompression

variable {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
  (p : EstimatorParams) (N capacity : ℕ)
  (rowCall : OrdinalStack.Request K → Q)
  (hcall : ComputableInSpace rowCall (OrdinalStack.encRequest K) eq
    fun r => (OrdinalStack.encRequest K r).length)
  (rowReply : B → Option (OrdinalStack.Reply K))
  (hreply : ComputableInSpace rowReply eb (encOption (OrdinalStack.encReply K))
    fun r => (eb r).length)
  (expose : Proc encRetainedPortInput (OrdinalStack.encRequest K) (OrdinalStack.encReply K)
    encBool)

private theorem walkScanProc_saves_query {a : Option KeptVisitInput × ℕ × ℕ}
    {z : (walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N).Z}
    {next : Call Q K}
    (h : (walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N).Saves a z next) :
    ∃ q, a.1 = some q := by
  rcases a with ⟨_ | q, lag, o⟩
  · dsimp only [walkScanProc, Proc.guard] at h
    simp [walkScanEnabled] at h
  · exact ⟨q, rfl⟩

/-- A forward walk selector suspended at a call other than source motion is in its scan, or in
the start exposure of a root port before entering the selected descriptor: the saved frame is a
scan frame behind two tags, or a frame of the exposure check behind the selected route. -/
private theorem walkForward_ordinal_save {par : Option (WalkForward K)}
    {z : (walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply expose).Z}
    {next : Call Q K} (other : ∀ q, next ≠ sourceCall q)
    (saved : (walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply
      hreply expose).Saves par z next) :
    let scan := walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N
    let size := ((walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose).enc z).length
    (∃ a q lag o frame, par = some a ∧ a.query = some q ∧ a.position = some (lag, o) ∧
      scan.Saves (some q, lag, o) frame next ∧ size = (scan.enc frame).length + 2) ∨
    ∃ a lag o route frame r, par = some a ∧ a.position = some (lag, o) ∧
      scan.Res (a.query, lag, o) route ∧ needsExposure a.ready.records route = true ∧
      expose.Saves (readyPort a.query) frame r ∧ next = .inl (rowCall r) ∧
      size = 2 * (encKeptRoute route).length + (expose.enc frame).length + 5 := by
  intro scan size
  rcases par with _ | a
  · exact saved.elim
  dsimp only [walkForwardOnStack, walkForwardProc, Proc.raw, Proc.guard, Proc.comap,
    Proc.cond] at saved
  simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at saved
  rcases z with z | z
  · obtain ⟨hpos, step⟩ := saved
    obtain ⟨⟨lag, o⟩, hp⟩ := Option.isSome_iff_exists.mp hpos
    rcases Proc.saves_seq step with ⟨frame, hs, len⟩ | ⟨route, res, idle | ⟨e, entry, len⟩⟩
    · change scan.Saves a.scan frame next at hs
      obtain ⟨q, hq⟩ := walkScanProc_saves_query p N capacity rowCall hcall rowReply hreply hs
      refine .inl ⟨a, q, lag, o, frame, rfl, hq, hp, ?_, ?_⟩
      · simpa [WalkForward.scan, hp, ← hq] using hs
      · change (encSum _ _ (Sum.inl z)).length = _
        rw [encSum_inl, List.length_cons]
        exact congrArg (· + 1) len
    · exact (other .nop idle.1).elim
    · have hres : scan.Res (a.query, lag, o) route := by
        change scan.Res a.scan route at res
        simpa [WalkForward.scan, hp] using res
      rcases Proc.saves_seq entry with ⟨e', hx, lenx⟩ | ⟨b, _, idle' | ⟨g, gated, _⟩⟩
      · dsimp only [walkExposeProc, Proc.guard, Proc.comap, exposeOnStack, Proc.mapAns,
          Proc.mapAsk] at hx
        split at hx
        · rename_i needs
          obtain ⟨r, hr, tag⟩ := hx
          refine .inr ⟨a, lag, o, route, e', r, rfl, hp, hres, needs, hr, tag, ?_⟩
          change (encSum _ _ (Sum.inl z)).length = _
          rw [encSum_inl, List.length_cons]
          have total : _ = 2 * (encKeptRoute route).length + ((expose.enc e').length + 1) + 3 :=
            len.trans (congrArg (fun t => 2 * (encKeptRoute route).length + t + 3) lenx)
          refine (congrArg (· + 1) total).trans ?_
          omega
        · exact hx.elim
      · exact (other .nop idle'.1).elim
      · dsimp only [walkGatedEnterProc, Proc.guard, Proc.comap] at gated
        split at gated
        · dsimp only [walkEnterProc, Proc.map, Proc.mapAns, Proc.mapAsk, Proc.comap] at gated
          obtain ⟨raw, _, tag⟩ := gated
          exact (other raw tag).elim
        · exact gated.elim
  · obtain ⟨_, pure⟩ := saved
    exact pure.elim

/-- A backward walk selector suspended at a call other than source motion is in the scan of its
check, or in the start exposure of a root port after a passed check: the saved frame is a scan
frame or a frame of the exposure check, behind flags and tags. -/
private theorem walkBackward_ordinal_save {par : Option (WalkInverse K)}
    {z : (walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose).Z}
    {next : Call Q K} (other : ∀ q, next ≠ sourceCall q)
    (saved : (walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply
      hreply expose).Saves par z next) :
    let scan := walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N
    let size := ((walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose).enc z).length
    (∃ a q frame, par = some a ∧ a.query = some q ∧
      scan.Saves (some q, a.lag, a.ordinal) frame next ∧ size ≤ (scan.enc frame).length + 8) ∨
    ∃ a ok frame r, par = some a ∧ inverseNeedsExposure a ok = true ∧
      expose.Saves (readyPort a.query) frame r ∧ next = .inl (rowCall r) ∧
      size ≤ (expose.enc frame).length + 12 := by
  intro scan size
  rcases par with _ | a
  · exact saved.elim
  dsimp only [walkBackwardOnStack, walkBackwardProc, Proc.raw, Proc.guard, Proc.comap,
    Proc.cond] at saved
  simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at saved
  have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  rcases z with z | z
  · obtain ⟨_, checked⟩ := saved
    rcases Proc.saves_seq checked with
      ⟨frame, recover, _⟩ | ⟨ok, _, idle | ⟨e, branch, len⟩⟩
    · dsimp only [walkRecoverProc, Proc.guard, Proc.ask] at recover
      split at recover
      · exact (other _ recover).elim
      · exact recover.elim
    · exact (other .nop idle.1).elim
    · dsimp only [Proc.guard, Proc.comap] at branch
      split at branch
      · dsimp only [walkVerifyProc] at branch
        rcases Proc.saves_seq branch with
          ⟨frame, hs, len'⟩ | ⟨chk, _, idle | ⟨f, fin, len'⟩⟩
        · change scan.Saves (a.query, a.lag, a.ordinal) frame next at hs
          obtain ⟨q, hq⟩ :=
            walkScanProc_saves_query p N capacity rowCall hcall rowReply hreply hs
          refine .inl ⟨a, q, frame, rfl, hq, by simpa [← hq] using hs, ?_⟩
          change (encSum _ _ (Sum.inl z)).length ≤ _
          rw [encSum_inl, List.length_cons]
          refine (Nat.add_le_add_right (le_of_eq len) 1).trans ?_
          rw [hb]
          replace len' : _ = (scan.enc frame).length + 1 := len'
          refine (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_left (le_of_eq len') _) 3) 1).trans ?_
          omega
        · exact (other .nop idle.1).elim
        · rcases Proc.saves_seq fin with
            ⟨g, hx, lenx⟩ | ⟨tested, _, idle' | ⟨g, fin', _⟩⟩
          · dsimp only [walkExposeInverseProc, Proc.map, Proc.guard, Proc.comap, exposeOnStack,
              Proc.mapAns, Proc.mapAsk] at hx
            split at hx
            · rename_i needs
              obtain ⟨r, hr, tag⟩ := hx
              refine .inr ⟨a, chk, g, r, rfl, needs, hr, tag, ?_⟩
              change (encSum _ _ (Sum.inl z)).length ≤ _
              rw [encSum_inl, List.length_cons]
              have inner : _ = 2 * (encBool chk).length + ((expose.enc g).length + 1) + 3 :=
                len'.trans (congrArg (fun t => 2 * (encBool chk).length + t + 3) lenx)
              have outer := len.trans (congrArg (fun t => 2 * (encBool ok).length + t + 3) inner)
              rw [hb, hb] at outer
              refine (Nat.add_le_add_right (le_of_eq outer) 1).trans ?_
              omega
            · exact hx.elim
          · exact (other .nop idle'.1).elim
          · dsimp only [walkFinishInverseProc, Proc.map, Proc.guard, Proc.ask, Proc.comap] at fin'
            split at fin'
            · exact (other _ fin').elim
            · exact fin'.elim
      · exact branch.elim
  · obtain ⟨_, pure⟩ := saved
    exact pure.elim

/-- A scan that returns a route ran enabled, and its route is in range of the scanned group. -/
private theorem walkScanProc_res {a : Option KeptVisitInput × ℕ × ℕ} {r : ℕ ⊕ ℕ}
    (h : (walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N).Res a
      (some r)) :
    ∃ q, a.1 = some q ∧ a.2.1 ≤ q.producingGroup ∧
      (descriptorKeptRouteProc m p.walk capacity N).Res
        (TerminalFrame.walkGroup (q, a.2.1, a.2.2)) (some r) := by
  rcases a with ⟨_ | q, lag, o⟩
  · dsimp only [walkScanProc, Proc.guard] at h
    simp [walkScanEnabled] at h
  · dsimp only [walkScanProc, Proc.guard] at h
    by_cases en : walkScanEnabled (some q, lag, o) = true
    · simp only [en, ↓reduceIte] at h
      exact ⟨q, rfl, by simpa [walkScanEnabled] using en, h⟩
    · simp [en] at h

/-- A forward walk selector suspended at a source motion is past its scan, at a walk state: the
motion is one of the no-ops between the phases, or the guarded scoped entry of the selected
descriptor on the ready state's trail. -/
private theorem walkForward_motion_save {par : Option (WalkForward K)}
    {z : (walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply expose).Z}
    {q : Query K}
    (saved : (walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply
      hreply expose).Saves par z (sourceCall q)) :
    let scan := walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N
    let size := ((walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply
      hreply expose).enc z).length
    ∃ a lag o route, par = some a ∧ a.position = some (lag, o) ∧
      scan.Res (a.query, lag, o) route ∧
      ((q = .nop ∧ size ≤ 2 * (encKeptRoute route).length + 8) ∨
        ∃ i frame, route = some (.inr i) ∧
          (scopedSelectedEntryProc K).Saves
            (⟨lag, i⟩, a.ready.records.map SourceRecord.terminal) frame q ∧
          size = 2 * (encKeptRoute route).length + ((scopedSelectedEntryProc K).enc frame).length +
            9) := by
  intro scan size
  rcases par with _ | a
  · exact saved.elim
  dsimp only [walkForwardOnStack, walkForwardProc, Proc.raw, Proc.guard, Proc.comap,
    Proc.cond] at saved
  simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at saved
  have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  rcases z with z | z
  · obtain ⟨hpos, step⟩ := saved
    obtain ⟨⟨lag, o⟩, hp⟩ := Option.isSome_iff_exists.mp hpos
    rcases Proc.saves_seq step with
      ⟨frame, hs, len⟩ | ⟨route, res, idle | ⟨e, entry, len⟩⟩
    · change scan.Saves a.scan frame (sourceCall q) at hs
      dsimp only [scan, walkScanProc, Proc.guard] at hs
      split at hs
      · obtain ⟨r, _, h⟩ := hs
        cases h
      · exact hs.elim
    · have hres : scan.Res (a.query, lag, o) route := by
        change scan.Res a.scan route at res
        simpa [WalkForward.scan, hp] using res
      refine ⟨a, lag, o, route, rfl, hp, hres, .inl ⟨Sum.inl.inj (Sum.inr.inj idle.1), ?_⟩⟩
      change (encSum _ _ (Sum.inl z)).length ≤ _
      rw [encSum_inl, List.length_cons]
      refine (Nat.add_le_add_right (le_of_eq idle.2) 1).trans ?_
      omega
    · have hres : scan.Res (a.query, lag, o) route := by
        change scan.Res a.scan route at res
        simpa [WalkForward.scan, hp] using res
      rcases Proc.saves_seq entry with ⟨e', hx, _⟩ | ⟨b, _, idle' | ⟨g, gated, leng⟩⟩
      · dsimp only [walkExposeProc, Proc.guard, Proc.comap, exposeOnStack, Proc.mapAns,
          Proc.mapAsk] at hx
        split at hx
        · obtain ⟨r, _, tag⟩ := hx
          cases tag
        · exact hx.elim
      · refine ⟨a, lag, o, route, rfl, hp, hres, .inl ⟨Sum.inl.inj (Sum.inr.inj idle'.1), ?_⟩⟩
        have inner : _ = 2 * (encKeptRoute route).length + (2 * (encBool b).length + 2) + 3 :=
          len.trans (congrArg (fun t => 2 * (encKeptRoute route).length + t + 3) idle'.2)
        change (encSum _ _ (Sum.inl z)).length ≤ _
        rw [encSum_inl, List.length_cons]
        refine (Nat.add_le_add_right (le_of_eq inner) 1).trans ?_
        have := hb b
        omega
      refine ⟨a, lag, o, route, rfl, hp, hres, .inr ?_⟩
      dsimp only [walkGatedEnterProc, Proc.guard, Proc.comap] at gated
      split at gated
      swap
      · exact gated.elim
      dsimp only [walkEnterProc, Proc.map, Proc.mapAns, Proc.mapAsk, Proc.comap] at gated
      obtain ⟨raw, kept, tag⟩ := gated
      have hq : q = raw := Sum.inl.inj (Sum.inr.inj tag)
      subst raw
      have hlag : a.lag = lag := by simp [WalkForward.lag, hp]
      rcases route with _ | (c | i)
      iterate 2
        · dsimp only [prepareActiveSourceProc, prepareSelectedUsing, Proc.map, Proc.guard,
            Proc.comap] at kept
          simp [preparesChild, routeFrame] at kept
      · dsimp only [prepareActiveSourceProc, prepareSelectedUsing, Proc.map, Proc.guard,
          Proc.comap] at kept
        simp only [preparesChild, routeFrame, Option.any_some] at kept
        by_cases rec : (DescriptorTerminal.kindAt m i).isSome = true
        swap
        · simp [rec] at kept
        simp only [rec, ↓reduceIte] at kept
        have entered : (scopedSelectedEntryProc K).Saves
            (⟨lag, i⟩, a.ready.records.map SourceRecord.terminal) g q := hlag ▸ kept
        refine ⟨i, (g : (scopedSelectedEntryProc K).Z), rfl, entered, ?_⟩
        have leng' : _ = 2 * (encBool b).length +
            ((scopedSelectedEntryProc K).enc (g : (scopedSelectedEntryProc K).Z)).length + 3 :=
          leng
        have inner := len.trans
          (congrArg (fun t => 2 * (encKeptRoute (some (.inr i))).length + t + 3) leng')
        change (encSum _ _ (Sum.inl z)).length = _
        rw [encSum_inl, List.length_cons]
        refine (congrArg (· + 1) inner).trans ?_
        have := hb b
        omega
  · obtain ⟨_, pure⟩ := saved
    exact pure.elim

/-- A backward walk selector suspended at a source motion holds only flags: the motion is a no-op
between phases, or the return through or the rollback replay of the undone entered record. -/
private theorem walkBackward_motion_save {par : Option (WalkInverse K)}
    {z : (walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose).Z}
    {q : Query K}
    (saved : (walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply
      hreply expose).Saves par z (sourceCall q)) :
    ∃ a, par = some a ∧ (q = .nop ∨ ∃ r, a.record = some r ∧
        (q = a.returnQuery ∨ q = a.entryQuery)) ∧
      ((walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply expose).enc
        z).length ≤ 20 := by
  rcases par with _ | a
  · exact saved.elim
  dsimp only [walkBackwardOnStack, walkBackwardProc, Proc.raw, Proc.guard, Proc.comap,
    Proc.cond] at saved
  simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at saved
  refine ⟨a, rfl, ?_⟩
  rcases z with z | z
  · obtain ⟨_, checked⟩ := saved
    have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
    rcases Proc.saves_seq checked with
      ⟨frame, recover, len⟩ | ⟨ok, _, idle | ⟨e, branch, len⟩⟩
    · dsimp only [walkRecoverProc, Proc.guard, Proc.ask] at recover
      split at recover
      · rename_i hr
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
        refine ⟨.inr ⟨r, hr, .inl (Sum.inl.inj (Sum.inr.inj recover))⟩, ?_⟩
        change (encSum _ _ (Sum.inl z)).length ≤ _
        rw [encSum_inl, List.length_cons]
        refine (Nat.add_le_add_right (le_of_eq len) 1).trans ?_
        change (encUnit frame).length + 1 + 1 ≤ 20
        have : (encUnit frame).length = 0 := rfl
        omega
      · exact recover.elim
    · refine ⟨.inl (Sum.inl.inj (Sum.inr.inj idle.1)), ?_⟩
      change (encSum _ _ (Sum.inl z)).length ≤ _
      rw [encSum_inl, List.length_cons]
      refine (Nat.add_le_add_right (le_of_eq idle.2) 1).trans ?_
      change 2 * (encBool ok).length + 2 + 1 ≤ 20
      rw [hb]
      omega
    · dsimp only [Proc.guard, Proc.comap] at branch
      split at branch
      · dsimp only [walkVerifyProc] at branch
        rcases Proc.saves_seq branch with
          ⟨frame, hs, _⟩ | ⟨ok', _, idle' | ⟨f, fin, len'⟩⟩
        · dsimp only [Proc.map, Proc.comap, walkScanProc, Proc.guard] at hs
          split at hs
          · obtain ⟨r, _, h⟩ := hs
            cases h
          · exact hs.elim
        · refine ⟨.inl (Sum.inl.inj (Sum.inr.inj idle'.1)), ?_⟩
          change (encSum _ _ (Sum.inl z)).length ≤ _
          rw [encSum_inl, List.length_cons]
          refine (Nat.add_le_add_right (le_of_eq len) 1).trans ?_
          replace idle' : _ ∧ _ = 2 * (encBool ok').length + 2 := idle'
          refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
            (le_of_eq idle'.2) _) 3) 1).trans ?_
          change 2 * (encBool ok).length + (2 * (encBool ok').length + 2) + 3 + 1 ≤ 20
          rw [hb, hb]
          omega
        · rcases Proc.saves_seq fin with
            ⟨g, hx, _⟩ | ⟨tested, _, idle'' | ⟨g, fin', leng⟩⟩
          · dsimp only [walkExposeInverseProc, Proc.map, Proc.guard, Proc.comap, exposeOnStack,
              Proc.mapAns, Proc.mapAsk] at hx
            split at hx
            · obtain ⟨r, _, tag⟩ := hx
              cases tag
            · exact hx.elim
          · refine ⟨.inl (Sum.inl.inj (Sum.inr.inj idle''.1)), ?_⟩
            have inner : _ = 2 * (encBool ok').length + (2 * (encBool tested).length + 2) + 3 :=
              len'.trans (congrArg (fun t => 2 * (encBool ok').length + t + 3) idle''.2)
            have outer := len.trans (congrArg (fun t => 2 * (encBool ok).length + t + 3) inner)
            change (encSum _ _ (Sum.inl z)).length ≤ _
            rw [encSum_inl, List.length_cons]
            refine (Nat.add_le_add_right (le_of_eq outer) 1).trans ?_
            have := hb ok
            have := hb ok'
            have := hb tested
            omega
          · dsimp only [walkFinishInverseProc, Proc.map, Proc.guard, Proc.ask, Proc.comap] at fin'
            split at fin'
            · rename_i hr
              simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hr
              obtain ⟨⟨r, hr⟩, _⟩ := hr
              refine ⟨.inr ⟨r, hr, .inr (Sum.inl.inj (Sum.inr.inj fin'))⟩, ?_⟩
              have leng' : _ = 2 * (encBool tested).length + (encUnit (g : Unit)).length + 3 :=
                leng
              have inner := len'.trans
                (congrArg (fun t => 2 * (encBool ok').length + t + 3) leng')
              have outer := len.trans (congrArg (fun t => 2 * (encBool ok).length + t + 3) inner)
              change (encSum _ _ (Sum.inl z)).length ≤ _
              rw [encSum_inl, List.length_cons]
              refine (Nat.add_le_add_right (le_of_eq outer) 1).trans ?_
              have : (encUnit (g : Unit)).length = 0 := rfl
              have := hb ok
              have := hb ok'
              have := hb tested
              omega
            · exact fin'.elim
      · exact branch.elim
  · obtain ⟨_, pure⟩ := saved
    exact pure.elim

/-- The motion queries of an undone entered record fit the trail it heads. -/
private theorem walkInverseQuery_size (K : ℕ) :
    ∃ C : ℕ, ∀ (a : WalkInverse K) (r : SourceRecord K) (forward : Bool),
      a.record = some r →
      (encQuery K (if forward then a.entryQuery else a.returnQuery)).length ≤
        C * ((encList encTerminalFrame ((r :: a.ready.records).map
          SourceRecord.terminal)).length + 1) := by
  obtain ⟨A, hA⟩ := (returnStackQuery_inSpace K).length_le
  let e := encPair encScopedEntryInput (encOption (encFinite (Fin K)))
  have entrySpace : ComputableInSpace (fun ((f, fs), token) => scopedEntryQuery f fs token)
      e (encQuery K) fun x => (e x).length := scopedEntryQuery_inSpace K
  obtain ⟨B, hB⟩ := entrySpace.length_le
  let scale := K + 5
  refine ⟨A * (2 * K + 8) + B * scale, ?_⟩
  intro a r forward hr
  have entered : a.entered = r := by simp [WalkInverse.entered, hr]
  let older := a.ready.records
  let trail := (encList encTerminalFrame (r.terminal :: older.map SourceRecord.terminal)).length
  have framed (f : TerminalFrame) (fs : List TerminalFrame) :
      (encScopedEntryInput (f, fs)).length = (encList encTerminalFrame (f :: fs)).length := by
    simp only [encScopedEntryInput, length_encPair, encList_cons, List.length_append, length_frame]
  simp only [WalkInverse.returnQuery, WalkInverse.entryQuery, entered, List.map_cons]
  cases forward
  · have size := hA (r, older)
    change (encQuery K (returnStackQuery r older)).length ≤ A *
      ((encPair (encSourceRecord (K := K)) (encList encSourceRecord) (r, older)).length + 1) at size
    have pair : (encPair (encSourceRecord (K := K)) (encList encSourceRecord) (r, older)).length =
        (encList encSourceRecord (r :: older)).length := by
      simp only [length_encPair, encList_cons, List.length_append, length_frame]
    rw [pair] at size
    have fit := SourceRecord.list_length_le (r :: older)
    change _ ≤ (2 * K + 7) * trail at fit
    have pay : (encList encSourceRecord (r :: older)).length + 1 ≤ (2 * K + 8) * (trail + 1) := by
      simp only [Nat.mul_succ, Nat.add_mul] at fit ⊢
      omega
    refine size.trans ((Nat.mul_le_mul_left A pay).trans ?_)
    change A * ((2 * K + 8) * (trail + 1)) ≤ (A * (2 * K + 8) + B * scale) * (trail + 1)
    rw [← Nat.mul_assoc, Nat.add_mul]
    exact Nat.le_add_right _ _
  · let args := ((r.terminal, older.map SourceRecord.terminal), r.incoming)
    have size := hB args
    change (encQuery K (scopedEntryQuery r.terminal (older.map SourceRecord.terminal)
      r.incoming)).length ≤ B * ((e args).length + 1) at size
    have length : (e args).length =
        2 * trail + 1 + ((encOption (encFinite (Fin K))) r.incoming).length := by
      change (encPair encScopedEntryInput (encOption (encFinite (Fin K))) args).length = _
      rw [length_encPair, framed]
    rw [length] at size
    have bits : ((encOption (encFinite (Fin K))) r.incoming).length ≤ K + 1 :=
      length_terminalToken_le r.incoming
    have pay : 2 * trail + 1 + ((encOption (encFinite (Fin K))) r.incoming).length + 1 ≤
        scale * (trail + 1) := by
      dsimp only [scale]
      simp only [Nat.mul_succ, Nat.add_mul]
      omega
    refine size.trans ((Nat.mul_le_mul_left B pay).trans ?_)
    change B * (scale * (trail + 1)) ≤ (A * (2 * K + 8) + B * scale) * (trail + 1)
    rw [← Nat.mul_assoc, Nat.add_mul]
    exact Nat.le_add_left _ _

/-- The motion queries of an undone entered record address exactly the trail it heads, and are
normalized queries that are not callback motions. -/
private theorem walkInverseQuery_shape (a : WalkInverse K) (r : SourceRecord K) (forward : Bool)
    (hr : a.record = some r) :
    let q := if forward then a.entryQuery else a.returnQuery
    (∀ {addr : PairedAddress K}, pairedAddress q = some addr →
      addr.origin.stack.drop addr.offset = (r :: a.ready.records).map SourceRecord.terminal) ∧
      q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i)) := by
  intro q
  have entered : a.entered = r := by simp [WalkInverse.entered, hr]
  refine ⟨fun {addr} address => ?_, ?_⟩
  · have chosen : r.incoming.map (fun i =>
        (⟨⟨(r :: a.ready.records).map SourceRecord.terminal, ⟨0, 0⟩⟩, 0, forward, i⟩ :
          PairedAddress K)) = some addr := by
      cases forward
      · simpa only [q, WalkInverse.returnQuery, entered, Bool.false_eq_true, ↓reduceIte,
          returnStackQuery_pairedAddress] using address
      · simpa only [q, WalkInverse.entryQuery, entered, ↓reduceIte,
          scopedEntryQuery_pairedAddress, List.map_cons] using address
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp chosen
    rfl
  · cases forward <;> simp [q, WalkInverse.returnQuery, WalkInverse.entryQuery, entered,
      Query.Normalized, scopedEntryQuery_eq, returnStackQuery_eq]

/-- A route returned by a scan of a group fits that group's slack. -/
private theorem walkScanRoute_charge (m walk capacity N : ℕ) :
    ∃ R : ℕ, ∀ {qk : KeptVisitInput} {lag o : ℕ} {r : ℕ ⊕ ℕ},
      qk.producingGroup < groups qk.budget →
      (descriptorKeptRouteProc m walk capacity N).Res (TerminalFrame.walkGroup (qk, lag, o))
        (some r) →
      (encKeptRoute (some r)).length ≤
        R * dyadicSlack (groups qk.budget) (qk.producingGroup - lag) := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m walk capacity N
  refine ⟨C + 2, fun {qk lag o r} hg hr => ?_⟩
  have res := descriptorKeptRouteProc_res hr
  have route := candidateRoute_length_le (m := m) (l := walk) (K := capacity) (N := N)
    (M := qk.budget) (j := qk.producingGroup - lag) res
  have count := hC (g := groups qk.budget) (j := qk.producingGroup - lag)
    ((Nat.sub_le _ _).trans_lt hg) le_rfl
  have pos := dyadicSlack_pos (groups qk.budget) (qk.producingGroup - lag)
  change (encSum encNat encNat r).length ≤ _ at route
  change (encSum encNat encNat r).length + 1 ≤ _
  rw [Nat.add_mul]
  have : 2 ≤ 2 * dyadicSlack (groups qk.budget) (qk.producingGroup - lag) := by omega
  exact (Nat.add_le_add_right route 1).trans (by
    change _ ≤ C * dyadicSlack (groups qk.budget) (qk.producingGroup - lag) + _
    omega)

/-- A forward walk selector suspended at a source motion fits its selected descriptor, the ready
trail and the scanned group's slack. A motion with a paired address enters the selected
descriptor on that trail. -/
private theorem walkForward_motion_charge :
    let k := walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply expose
    ∃ C : ℕ, ∀ {a : WalkForward K} {z : k.Z} {q : Query K},
      (∀ qk ∈ a.query, qk.producingGroup < groups qk.budget) →
      k.Saves (some a) z (sourceCall q) →
      ∃ lag o, a.position = some (lag, o) ∧ ∃ selected : Option TerminalFrame,
        (∀ f ∈ selected, ∃ qk, a.query = some qk ∧ f.groupLag = lag ∧
          f ∈ TerminalFrame.candidates m p.walk N qk) ∧
        (k.enc z).length + 2 * (encQuery K q).length + 1 ≤
          C * ((encList encTerminalFrame
            (selected.toList ++ a.ready.records.map SourceRecord.terminal)).length +
            a.query.elim 0 (fun qk => dyadicSlack (groups qk.budget) (qk.producingGroup - lag)) +
            1) ∧
        (∀ {addr : PairedAddress K}, pairedAddress q = some addr →
          ∃ f, selected = some f ∧
            addr.origin.stack.drop addr.offset = f :: a.ready.records.map SourceRecord.terminal) ∧
        q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i)) := by
  intro k
  obtain ⟨E, entry⟩ := scopedSelectedEntryProc_saves K
  obtain ⟨R, route⟩ := walkScanRoute_charge m p.walk capacity N
  let overhead := 13 + 2 * (encQuery K (Query.nop : Query K)).length
  refine ⟨E + 2 * R + overhead, ?_⟩
  intro a z q valid saved
  obtain ⟨a', lag, o, r, ha, hp, res, idle | ⟨i, frame, rfl, entered, size⟩⟩ :=
    walkForward_motion_save p N capacity rowCall hcall rowReply hreply expose saved
  all_goals obtain rfl := Option.some.inj ha
  · -- The route fits the slack of the scanned group, if any.
    have routeBits : (encKeptRoute r).length ≤
        R * a.query.elim 0 (fun qk => dyadicSlack (groups qk.budget) (qk.producingGroup - lag)) +
          1 := by
      rcases r with _ | r
      · have : (encKeptRoute (none : Option (ℕ ⊕ ℕ))).length ≤ 1 := by
          simp [encKeptRoute]
        omega
      · obtain ⟨qk, hq, _, hres⟩ :=
          walkScanProc_res p N capacity rowCall hcall rowReply hreply res
        change a.query = some qk at hq
        rw [hq]
        exact (route (valid qk hq) hres).trans (Nat.le_succ _)
    obtain ⟨rfl, size⟩ := idle
    refine ⟨lag, o, hp, none, by simp, ?_, by simp [pairedAddress_nop], trivial, by simp⟩
    change (k.enc z).length ≤ 2 * (encKeptRoute r).length + 8 at size
    refine Nat.le_trans (by omega) (?_ : 2 * (encKeptRoute r).length + 8 +
      2 * (encQuery K (Query.nop : Query K)).length + 1 ≤ _)
    simp only [Option.toList_none, List.nil_append]
    generalize (encList encTerminalFrame (a.ready.records.map SourceRecord.terminal)).length = b
      at *
    generalize a.query.elim 0 (fun qk => dyadicSlack (groups qk.budget) (qk.producingGroup - lag))
      = S at *
    have : overhead ≤ overhead * (b + S + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have : 2 * R * S ≤ 2 * R * (b + S + 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.add_mul]
    dsimp only [overhead] at *
    nlinarith
  · obtain ⟨qk, hq, hl, hres⟩ :=
      walkScanProc_res p N capacity rowCall hcall rowReply hreply res
    change a.query = some qk at hq
    change lag ≤ qk.producingGroup at hl
    have bound := descriptorKeptRouteProc_res hres
    have member : (⟨lag, i⟩ : TerminalFrame) ∈ TerminalFrame.candidates m p.walk N qk :=
      TerminalFrame.mem_candidates.mpr ⟨hl, bound⟩
    obtain ⟨shape, charge⟩ := entry entered
    refine ⟨lag, o, hp, some ⟨lag, i⟩, ?_, ?_, ?_, ?_⟩
    · intro f hf
      obtain rfl := Option.some.inj (Option.mem_def.mp hf)
      exact ⟨qk, hq, rfl, member⟩
    · have framed : (encScopedEntryInput ((⟨lag, i⟩ : TerminalFrame),
          a.ready.records.map SourceRecord.terminal)).length =
          (encList encTerminalFrame ((some (⟨lag, i⟩ : TerminalFrame)).toList ++
            a.ready.records.map SourceRecord.terminal)).length := by
        simp only [encScopedEntryInput, length_encPair, Option.toList_some, List.singleton_append,
          encList_cons, List.length_append, length_frame]
      rw [framed] at charge
      change _ = 2 * (encKeptRoute (some (.inr i))).length +
        ((scopedSelectedEntryProc K).enc frame).length + 9 at size
      rw [size]
      have rb := route (valid qk hq) hres
      rw [hq, Option.elim_some]
      generalize (encList encTerminalFrame ((some (⟨lag, i⟩ : TerminalFrame)).toList ++
        a.ready.records.map SourceRecord.terminal)).length = b at *
      generalize dyadicSlack (groups qk.budget) (qk.producingGroup - lag) = S at *
      have : overhead ≤ overhead * (b + S + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have : 2 * R * S ≤ 2 * R * (b + S + 1) := Nat.mul_le_mul_left _ (by omega)
      have : E * (b + 1) ≤ E * (b + S + 1) := Nat.mul_le_mul_left _ (by omega)
      simp only [Nat.add_mul]
      dsimp only [overhead] at *
      nlinarith
    · intro addr address
      refine ⟨_, rfl, ?_⟩
      rcases shape with rfl | ⟨token, rfl⟩
      · rw [pairedAddress_nop] at address
        cases address
      · rw [scopedEntryQuery_pairedAddress] at address
        cases token with
        | none => cases address
        | some token =>
          cases address
          rfl
    · rcases shape with rfl | ⟨token, rfl⟩
      · exact ⟨trivial, by simp⟩
      · simp [scopedEntryQuery_eq, Query.Normalized]

/-- A backward walk selector suspended at a source motion fits the trail headed by its undone
record. A motion with a paired address returns through or replays that record. -/
private theorem walkBackward_motion_charge :
    let k := walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply expose
    ∃ C : ℕ, ∀ {a : WalkInverse K} {z : k.Z} {q : Query K},
      k.Saves (some a) z (sourceCall q) →
      (k.enc z).length + 2 * (encQuery K q).length + 1 ≤
          C * (a.record.elim 0 (fun r => (encList encTerminalFrame
            ((r :: a.ready.records).map SourceRecord.terminal)).length) + 1) ∧
        (∀ {addr : PairedAddress K}, pairedAddress q = some addr → ∃ r, a.record = some r ∧
          addr.origin.stack.drop addr.offset = (r :: a.ready.records).map SourceRecord.terminal) ∧
        q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i)) := by
  intro k
  obtain ⟨A, hA⟩ := walkInverseQuery_size K
  let overhead := 21 + 2 * (encQuery K (Query.nop : Query K)).length
  refine ⟨2 * A + overhead, ?_⟩
  intro a z q saved
  obtain ⟨a', ha, idle | ⟨r, hr, motion⟩, size⟩ :=
    walkBackward_motion_save p N capacity rowCall hcall rowReply hreply expose saved
  all_goals obtain rfl := Option.some.inj ha
  all_goals replace size : (k.enc z).length ≤ 20 := size
  · subst q
    refine ⟨?_, by simp [pairedAddress_nop], trivial, by simp⟩
    generalize a.record.elim 0 _ = b
    have : overhead ≤ overhead * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [Nat.add_mul]
    dsimp only [overhead] at *
    omega
  · obtain ⟨forward, hq⟩ :
        ∃ forward : Bool, q = if forward then a.entryQuery else a.returnQuery := by
      rcases motion with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    subst q
    obtain ⟨address, shape⟩ := walkInverseQuery_shape a r forward hr
    refine ⟨?_, fun {addr} h => ⟨r, hr, address h⟩, shape⟩
    have bits := hA a r forward hr
    rw [hr, Option.elim_some]
    generalize (encList encTerminalFrame
      ((r :: a.ready.records).map SourceRecord.terminal)).length = b at *
    have : overhead ≤ overhead * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [Nat.add_mul]
    dsimp only [overhead] at *
    nlinarith

end SelectorSaves

/-- A paired call pays for its focused descriptor, all enclosing replay records and the slack of
the focused descriptor's group in the row enclosing it. The slack is paid by the drop from that
row's budget to the paired call's clock. -/
theorem pairedSite_child_slack_charge (p : EstimatorParams) (rounds N depth K : ℕ) :
    ∃ C : ℕ, ∀ {root : Context m} {q : Query K} {tag : ProductVisit.Request K}
      {child : PairedChild m K}, root.ValidGroup →
      pairedChild (pairedSite p rounds N depth (some (root, q))) tag = some child →
      ∃ addr f older owner row, pairedAddress q = some addr ∧
        addr.origin.stack.drop addr.offset = f :: older ∧
        TerminalFrame.replay p rounds N root older = some owner ∧ owner.row = some row ∧
        (encList encTerminalFrame (f :: older)).length + f.slack row.query + 1 +
          C * child.row.clock ≤ C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  obtain ⟨C, hC⟩ := SourceRecord.firstReturn_charge (m := m) p rounds N 0
  obtain ⟨T, hT⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  let wrap (f : TerminalFrame) : SourceRecord 0 := ⟨f, none⟩
  have length_le (fs : List TerminalFrame) :
      (encList encTerminalFrame fs).length ≤ (encList encSourceRecord (fs.map wrap)).length := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have h := length_le_encPair_left encTerminalFrame (encOption (encFinite (Fin 0)))
        (f, none)
      change (encTerminalFrame f).length ≤ (encSourceRecord (wrap f)).length at h
      simp only [List.map_cons, encList_cons, List.length_append, length_frame]
      omega
  refine ⟨C + 1, ?_⟩
  intro root q tag child valid h
  by_cases ready : replayReady rounds depth root = true
  · have hc : pairedChild (pairedParameters (pairedRequest p rounds N root q)) tag = some child :=
      by simpa only [pairedSite, ready, ↓reduceIte] using h
    obtain ⟨addr, replay, hrequest, hrow, _, _⟩ := pairedChild_spec hc
    obtain ⟨ha, hp, _⟩ := pairedRequest_spec p rounds N root hrequest
    obtain ⟨hf, hparent, hfirst⟩ := replayPaired_spec p rounds N root hp
    cases hpar : replay.parent.row with
    | none =>
      simp [TerminalFrame.sourceFirstRead, TerminalFrame.sourceOwner, TerminalFrame.read,
        TerminalFrame.owner, hpar] at hfirst
    | some row =>
      let older := addr.origin.stack.drop (addr.offset + 1)
      have projection : (older.map wrap).map SourceRecord.terminal = older := by
        rw [List.map_map]
        exact List.map_id older
      have parent : TerminalFrame.replay p rounds N root ((older.map wrap).map
          SourceRecord.terminal) = some replay.parent := by
        rwa [projection]
      have pay := hC (r := wrap replay.record) (older := older.map wrap) valid parent
        hpar hfirst
      have drop : addr.origin.stack.drop addr.offset = replay.record :: older := by
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hf
        rw [List.drop_eq_getElem_cons hlt, he]
      have parent' : TerminalFrame.replay p rounds N root older = some replay.parent := by
        rwa [projection] at parent
      have slack := TerminalFrame.sourceFirstRead_drop p rounds N hpar hfirst
      have below := (hT valid parent').2.1
      rw [Context.query_of_row hpar, Option.getD_some] at below
      refine ⟨addr, replay.record, older, replay.parent, row, ha, drop, parent', hpar, ?_⟩
      rw [hrow]
      have hlen := length_le (replay.record :: older)
      rw [List.map_cons] at hlen
      change (encList encSourceRecord (wrap replay.record :: older.map wrap)).length + 1 +
        C * _ ≤ C * _ at pay
      rw [Nat.add_mul, Nat.add_mul, one_mul, one_mul]
      omega
  · have none : pairedChild (none : Option (PairedParameters m K)) tag = none := rfl
    simp [pairedSite, ready, none] at h


section WalkMotionCharge

open Cslib.RowCompression

variable (p : EstimatorParams) (rounds N capacity : ℕ)

/-- The dyadic slack shrinks as the group index grows. -/
private theorem dyadicSlack_antitone {g i j : ℕ} (h : i ≤ j) :
    dyadicSlack g j ≤ dyadicSlack g i :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- An ordinal within the walk bound of a group at least as old as `lag` fits the slack of group
`lag` of the trail's owner row. -/
private theorem walkBound_slack_bits : ∃ C : ℕ, ∀ {root : Context m}
    {records : List (SourceRecord K)} {owner : Context m} {row : Row m} {j lag o : ℕ},
    root.ValidGroup →
    TerminalFrame.replay p rounds N root (records.map SourceRecord.terminal) = some owner →
    owner.row = some row → j ≤ lag → o ≤ walkBound p rounds N root capacity records j →
    (encNat o).length ≤
      C * dyadicSlack (groups row.query.budget) (row.query.producingGroup - lag) := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m p.walk capacity N
  obtain ⟨R, hR⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  refine ⟨C, fun {root records owner row j lag o} hg howner hrow hj ho => ?_⟩
  unfold walkBound trailOwner at ho
  rw [howner, Option.bind_some, Context.query_of_row hrow, Option.elim_some] at ho
  have hgroup := (Context.validGroup_iff_of_row hrow).mp (hR hg howner).1
  have bits := hC ((Nat.sub_le _ _).trans_lt hgroup) ho
  exact bits.trans (Nat.mul_le_mul_left C (dyadicSlack_antitone (by omega)))

/-- A saved walk-contour frame and its request fit linearly in a common bound on its node and
its candidates. -/
private theorem walkSaved_length {root : Context m} {ports cap W : ℕ}
    {f : Tour.Frame (WalkState K) (WalkIndex K)} {q : WalkRequest K}
    (h : (walkControl p rounds N root capacity ports).Saves
      (WalkLegal p rounds N root capacity ports) cap f q)
    (hn : (encWalkState K f.node).length ≤ W)
    (hi : ∀ i ∈ (walkControl p rounds N root capacity ports).cands f.node,
      (encWalkIndex K i).length ≤ W) :
    (encWalkContour K f).length + 2 * (encWalkRequest K q).length ≤
      36 + 4 * (encNat (cap + 1)).length + 15 * W := by
  have hf := h.1.length_encFrame_le (encWalkState K) (encWalkIndex K) W W hn hi
  change (encWalkContour K f).length ≤ _ at hf
  have hq := walkRequest_saved_length p rounds N root capacity h hn hi
  omega

/-- A walk-contour frame saved at a forward step of a walk state fits the ready trail and the
slack of the walked group: the lag and the walk ordinal are bounded by that slack. -/
private theorem walkForwardSaved_charge (ports : ℕ) (hN : 0 < N) :
    ∃ C : ℕ, ∀ {root : Context m} {cap : ℕ} {f : Tour.Frame (WalkState K) (WalkIndex K)}
      {k : State K} {lag o : ℕ} {owner : Context m} {row : Row m},
      root.ValidGroup →
      (walkControl p rounds N root capacity ports).Saves
        (WalkLegal p rounds N root capacity ports) cap f (.step (.walk k lag o)) →
      TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
      owner.row = some row → lag ≤ row.query.producingGroup →
      (encWalkContour K f).length + 2 * (encWalkRequest K (.step (.walk k lag o))).length ≤
        36 + 4 * (encNat (cap + 1)).length +
          C * ((encList encTerminalFrame (k.records.map SourceRecord.terminal)).length +
            dyadicSlack (groups row.query.budget) (row.query.producingGroup - lag) + 1) := by
  obtain ⟨B, hB⟩ := walkBound_slack_bits (K := K) p rounds N capacity
  obtain ⟨R, hR⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  let a := 4 * (2 * K + 5)
  let c := 4 * (encNat (max K N)).length + 16 * K + 60
  refine ⟨15 * (4 * a + 4 * B + 4 + c), ?_⟩
  intro root cap f k lag o owner row hg h howner hrow hl
  set trail := (encList encTerminalFrame (k.records.map SourceRecord.terminal)).length
  set S := dyadicSlack (groups row.query.budget) (row.query.producingGroup - lag)
  have node : f.node = .walk k lag o := by
    rcases h.2 with idle | ⟨i, _, back⟩ | ⟨_, up⟩
    · cases idle
    · cases back
    · exact (WalkRequest.step.inj up).symm
  have hgroup := (Context.validGroup_iff_of_row hrow).mp (hR hg howner).1
  have lagBits : (encNat lag).length ≤ S :=
    (length_encNat_le_self lag).trans (TerminalFrame.lag_le_groupSlack (q := row.query) hl hgroup)
  have legal := h.1.node
  rw [node] at legal
  obtain ⟨_, _, hord⟩ := legal
  have ordBits : (encNat o).length ≤ B * S + (encNat (max K N)).length := by
    rcases hord with hs | hlt | ⟨l, rfl, hlt⟩
    · have := Turing.MultiTapeTM.length_encNat_mono (startOrdinal_le p rounds N root hN hs)
      omega
    · have : (encNat o).length ≤ B * S := hB hg howner hrow le_rfl hlt.le
      omega
    · have : (encNat o).length ≤ B * S := hB hg howner hrow (Nat.le_succ l) hlt.le
      omega
  let W := 4 * (a * trail) + 4 * (B * S) + 4 * S + c
  have hstate : (encState K k).length ≤ (encTerminalState K (.select k)).length := by
    simp only [encTerminalState_length, encTerminalState_tokens,
      encTerminalStateTokenEncoding, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, length_encSum, Sum.elim_inl]
    omega
  have hsel : (encTerminalState K (.select k)).length ≤ a * trail + 4 * K + 12 :=
    length_selectTerminalState k
  have hn : (encWalkState K f.node).length ≤ W := by
    rw [node]
    simp only [encWalkState_length, encWalkState_tokens, encWalkStateTokenEncoding,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
      Sum.elim_inl, length_encPair]
    dsimp only [W, c]
    omega
  have hi : ∀ i ∈ (walkControl p rounds N root capacity ports).cands f.node,
      (encWalkIndex K i).length ≤ W := by
    intro i hm
    rw [node] at hm
    rcases lag with _ | l
    · obtain rfl := List.mem_singleton.mp hm
      have hb := length_terminalIndex_select (index k)
      simp only [encWalkIndex_length, encWalkIndex_tokens, encWalkIndexTokenEncoding,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
        Sum.elim_inr]
      dsimp only [W, c]
      omega
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      have bits : (encNat d).length ≤ B * S :=
        hB hg howner hrow (Nat.le_succ l) (List.mem_range.mp hd).le
      have ht := length_terminalToken_le (index k)
      simp only [encWalkIndex_length, encWalkIndex_tokens, encWalkIndexTokenEncoding,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
        Sum.elim_inl, length_encPair]
      dsimp only [W, c]
      omega
  have total := walkSaved_length p rounds N capacity h hn hi
  refine total.trans (Nat.add_le_add_left ?_ _)
  have hc : c ≤ c * (trail + S + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h1 : a * trail ≤ a * (trail + S + 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : 0 ≤ a := Nat.zero_le _
  have h2 : B * S ≤ B * (trail + S + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : S ≤ trail + S + 1 := by omega
  dsimp only [W]
  nlinarith

/-- A walk-contour frame saved at a backward request from a selected entered record fits the
trail the record heads and the record's group slack in the row enclosing it: the walk guesses
are positions of that group's list. -/
private theorem walkBackwardSaved_charge (ports : ℕ) :
    ∃ C : ℕ, ∀ {root : Context m} {cap : ℕ} {f : Tour.Frame (WalkState K) (WalkIndex K)}
      {r : SourceRecord K} {older : List (SourceRecord K)} {i : WalkIndex K}
      {owner : Context m} {row : Row m},
      root.ValidGroup →
      (walkControl p rounds N root capacity ports).Saves
        (WalkLegal p rounds N root capacity ports) cap f
        (.back (.node (.select (.entered r older))) i) →
      TerminalFrame.replay p rounds N root (older.map SourceRecord.terminal) = some owner →
      owner.row = some row →
      (encWalkContour K f).length +
          2 * (encWalkRequest K (.back (.node (.select (.entered r older))) i)).length ≤
        36 + 4 * (encNat (cap + 1)).length +
          C * ((encList encTerminalFrame ((r :: older).map SourceRecord.terminal)).length +
            r.terminal.slack row.query + 1) := by
  obtain ⟨B, hB⟩ := walkBound_slack_bits (K := K) p rounds N capacity
  let a := 4 * (2 * K + 5)
  let c := 16 * K + 60
  refine ⟨15 * (2 * a + 2 * B + c), ?_⟩
  intro root cap f r older i owner row hg h howner hrow
  set trail := (encList encTerminalFrame ((r :: older).map SourceRecord.terminal)).length
  set S := r.terminal.slack row.query
  have node : f.node = .node (.select (.entered r older)) := by
    rcases h.2 with idle | ⟨j, _, back⟩ | ⟨_, up⟩
    · cases idle
    · exact ((WalkRequest.back.inj back).1).symm
    · cases up
  let W := 2 * (a * trail) + 2 * (B * S) + c
  have hsel : (encTerminalState K (.select (.entered r older))).length ≤ a * trail + 4 * K + 12 :=
    length_selectTerminalState (.entered r older)
  have hn : (encWalkState K f.node).length ≤ W := by
    rw [node]
    simp only [encWalkState_length, encWalkState_tokens, encWalkStateTokenEncoding,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
      Sum.elim_inr]
    dsimp only [W, c]
    omega
  have hi : ∀ j ∈ (walkControl p rounds N root capacity ports).cands f.node,
      (encWalkIndex K j).length ≤ W := by
    intro j hm
    rw [node] at hm
    change j ∈ walkTokens p rounds N root capacity older r.terminal.groupLag at hm
    obtain ⟨tok, o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hm
    have bound := ((mem_walkTokens p rounds N root capacity).mp hm).2.le
    have bits : (encNat o).length ≤ B * S := hB hg howner hrow le_rfl bound
    have ht := length_terminalToken_le tok
    simp only [encWalkIndex_length, encWalkIndex_tokens, encWalkIndexTokenEncoding,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
      Sum.elim_inl, length_encPair]
    dsimp only [W, c]
    omega
  have total := walkSaved_length p rounds N capacity h hn hi
  refine total.trans (Nat.add_le_add_left ?_ _)
  have hc : c ≤ c * (trail + S + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h1 : a * trail ≤ a * (trail + S + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : B * S ≤ B * (trail + S + 1) := Nat.mul_le_mul_left _ (by omega)
  dsimp only [W]
  nlinarith

/-- A forward walk selection at a walk position comes from a forward step of that walk state. -/
private theorem walkForwardAt_walk {root : Context m} {q : WalkRequest K} {a : WalkForward K}
    {lag o : ℕ} (h : walkForwardAt p rounds N root q = some a)
    (hp : a.position = some (lag, o)) :
    q = .step (.walk a.ready lag o) ∧ a.query = a.ready.selectionQuery p rounds N root := by
  unfold walkForwardAt at h
  split at h
  · obtain rfl := Option.some.inj h
    cases hp
  · obtain rfl := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
    exact ⟨rfl, rfl⟩
  · cases h

/-- An inverse walk probe that undoes a record comes from a backward request at that selected
entered record, and proposes a ready state on the record's older trail. -/
private theorem walkInverseAt_record {root : Context m} {q : WalkRequest K} {a : WalkInverse K}
    {r : SourceRecord K} (h : walkInverseAt p rounds N root q = some a)
    (hr : a.record = some r) :
    ∃ older t o, q = .back (.node (.select (.entered r older))) (.walk t o) ∧
      a.ready.records = older := by
  obtain ⟨⟨k, lag, o, e, r'⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  change r' = some r at hr
  subst r'
  unfold walkInverseSite at hs
  split at hs
  · split at hs <;> cases hs
  · split at hs <;> cases hs
  · obtain ⟨⟨older, f, r0⟩, trial, hk⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨k', hk', he⟩ := Option.map_eq_some_iff.mp hk
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -, -, -, rfl⟩ := he
    unfold inverseTrialOf at trial
    split at trial
    · simp only [Option.some.injEq, Prod.mk.injEq] at trial
      obtain ⟨rfl, -, rfl⟩ := trial
      exact ⟨_, _, _, rfl, (predecessor_eq_some_iff.mp hk').1.symm⟩
    · cases trial
    · cases trial
  · cases hs

/-- A selection query of a replayed ready state is the query of the trail's owner row; its group
is valid, its budget is below the root clock, and the trail fits the clock drop. -/
private theorem selectionQuery_charge : ∃ T : ℕ, ∀ {root : Context m} {k : State K}
    {qk : KeptVisitInput}, root.ValidGroup → k.selectionQuery p rounds N root = some qk →
    ∃ owner row, TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) =
        some owner ∧ owner.row = some row ∧ qk.budget = row.query.budget ∧
      qk.producingGroup = row.query.producingGroup ∧
      row.query.producingGroup < groups row.query.budget ∧
      row.query.budget ≤ (root.query.getD ⟨0, 0, 0⟩).budget ∧
      (encList encTerminalFrame (k.records.map SourceRecord.terminal)).length +
        T * row.query.budget ≤ T * (root.query.getD ⟨0, 0, 0⟩).budget := by
  obtain ⟨T, hT⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  refine ⟨T, fun {root k qk} hg h => ?_⟩
  obtain ⟨owner, howner, hq⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨row, hrow, hb, hp⟩ := k.selectionContext_query hq
  obtain ⟨hgroup, hle, hbits⟩ := hT hg howner
  rw [Context.query_of_row hrow, Option.getD_some] at hle hbits
  exact ⟨owner, row, howner, hrow, hb, hp, (Context.validGroup_iff_of_row hrow).mp hgroup, hle,
    hbits⟩

end WalkMotionCharge

section SelectorRoot

open Cslib.RowCompression

variable {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
  (p : EstimatorParams) (rounds N capacity : ℕ)
  (rowCall : OrdinalStack.Request K → Q)
  (hcall : ComputableInSpace rowCall (OrdinalStack.encRequest K) eq
    fun r => (OrdinalStack.encRequest K r).length)
  (rowReply : B → Option (OrdinalStack.Reply K))
  (hreply : ComputableInSpace rowReply eb (encOption (OrdinalStack.encReply K))
    fun r => (eb r).length)
  (expose : Proc encRetainedPortInput (OrdinalStack.encRequest K) (OrdinalStack.encReply K)
    encBool)

/-- The node of a walk-contour frame saved at a request is the request's state. -/
private theorem walkSaved_node {root : Context m} {ports cap : ℕ}
    {f : Tour.Frame (WalkState K) (WalkIndex K)} {q : WalkRequest K}
    (h : (walkControl p rounds N root capacity ports).Saves
      (WalkLegal p rounds N root capacity ports) cap f q) :
    q = .idle ∨ (∃ i, q = .back f.node i) ∨ q = .step f.node := by
  rcases h.2 with idle | ⟨i, _, back⟩ | ⟨_, up⟩
  · exact .inl idle
  · exact .inr (.inl ⟨i, back⟩)
  · exact .inr (.inr up)

/-- A forward walk selector suspended at a source motion fits the root clock. It runs at a
forward step of a walk state. -/
private theorem walkForward_root_charge (ports : ℕ) :
    let k := walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply expose
    ∃ C : ℕ, ∀ {root : Context m} {req : WalkRequest K} {cap : ℕ}
      {f : Tour.Frame (WalkState K) (WalkIndex K)} {z : k.Z} {q : Query K},
      root.ValidGroup →
      (walkControl p rounds N root capacity ports).Saves
        (WalkLegal p rounds N root capacity ports) cap f req →
      k.Saves (walkForwardAt p rounds N root req) z (sourceCall q) →
      (k.enc z).length + 2 * (encQuery K q).length + 1 ≤
          C * ((root.query.getD ⟨0, 0, 0⟩).budget + 1) ∧
        (q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i))) ∧
        ∃ ready lag o, req = .step (.walk ready lag o) := by
  intro k
  obtain ⟨F, hF⟩ := walkForward_motion_charge (m := m) (K := K) p N capacity rowCall hcall
    rowReply hreply expose
  obtain ⟨T, hT⟩ := selectionQuery_charge (m := m) (K := K) p rounds N
  obtain ⟨D, hD⟩ := TerminalFrame.candidate_charge m p.walk N
  obtain ⟨R, hR⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  refine ⟨F * (R + 2 * D + 4), ?_⟩
  intro root req cap f z q hg hc hs
  let clock := (root.query.getD ⟨0, 0, 0⟩).budget
  cases hpar : walkForwardAt p rounds N root req with
  | none =>
    rw [hpar] at hs
    exact hs.elim
  | some a =>
    rw [hpar] at hs
    have hquery : a.query = a.ready.selectionQuery p rounds N root := by
      unfold walkForwardAt at hpar
      split at hpar <;> first | (obtain rfl := Option.some.inj hpar; rfl) | cases hpar
    have valid : ∀ qk ∈ a.query, qk.producingGroup < groups qk.budget := by
      intro qk hqk
      obtain ⟨_, _, _, _, hb, hp, hgroup, _⟩ := hT hg (hquery ▸ Option.mem_def.mp hqk)
      rw [hb, hp]
      exact hgroup
    obtain ⟨lag, o, hp, selected, found, size, _, shape⟩ := hF valid hs
    obtain ⟨hreq, _⟩ := walkForwardAt_walk p rounds N hpar hp
    refine ⟨?_, shape, _, _, _, hreq⟩
    -- The ready trail replays: the contour frame is at the walk state.
    have node : f.node = .walk a.ready lag o := by
      rcases walkSaved_node p rounds N capacity hc with idle | ⟨_, back⟩ | up
      · rw [hreq] at idle
        cases idle
      · rw [hreq] at back
        cases back
      · rw [hreq] at up
        exact (WalkRequest.step.inj up).symm
    have legal := hc.1.node
    rw [node] at legal
    obtain ⟨⟨owner, hown⟩, _, _⟩ := legal
    have recs := (hR hg hown).2.2
    -- The selected descriptor and the walked group fit the root clock.
    have extra : (encList encTerminalFrame (selected.toList)).length +
        a.query.elim 0 (fun qk => dyadicSlack (groups qk.budget) (qk.producingGroup - lag)) ≤
        (2 * D + 2) * (clock + 1) := by
      cases hqk : a.query with
      | none =>
        cases selected with
        | none => simp
        | some f =>
          obtain ⟨qk, hq, _⟩ := found f rfl
          rw [hqk] at hq
          cases hq
      | some qk =>
        obtain ⟨_, _, _, _, hb, hpg, hgroup, hle, _⟩ := hT hg (hquery ▸ hqk)
        have slack : dyadicSlack (groups qk.budget) (qk.producingGroup - lag) ≤ clock + 1 :=
          (dyadicSlack_groups_le _ _).trans (by omega)
        cases selected with
        | none =>
          simp only [Option.toList_none, Option.elim_some]
          change 0 + _ ≤ _
          nlinarith
        | some f =>
          obtain ⟨qk', hq', hl, member⟩ := found f rfl
          rw [hqk, Option.some.injEq] at hq'
          subst hq'
          have pg : qk.producingGroup < groups qk.budget := by
            rw [hb, hpg]
            exact hgroup
          have bits := hD pg member
          have fslack : f.slack qk ≤ clock + 1 := by
            unfold TerminalFrame.slack
            rw [hl]
            exact slack
          simp only [Option.toList_some, encList_cons, List.length_append, length_frame,
            Option.elim_some]
          change 2 * (encTerminalFrame f).length + 1 + 0 + _ ≤ _
          have := Nat.mul_le_mul_left D fslack
          nlinarith
    have split : (encList encTerminalFrame
        (selected.toList ++ a.ready.records.map SourceRecord.terminal)).length =
        (encList encTerminalFrame selected.toList).length +
          (encList encTerminalFrame (a.ready.records.map SourceRecord.terminal)).length := by
      simp only [encList_append, List.length_append]
    rw [split] at size
    change _ + R * _ ≤ R * clock at recs
    have key : (encList encTerminalFrame selected.toList).length +
        (encList encTerminalFrame (a.ready.records.map SourceRecord.terminal)).length +
        a.query.elim 0 (fun qk => dyadicSlack (groups qk.budget) (qk.producingGroup - lag)) +
        1 ≤ (R + 2 * D + 4) * (clock + 1) := by
      have e1 : (R + 2 * D + 4) * (clock + 1) =
          R * clock + R + (2 * D + 2) * (clock + 1) + 2 * clock + 2 := by ring
      rw [e1]
      omega
    exact size.trans ((Nat.mul_le_mul_left F key).trans (le_of_eq (Nat.mul_assoc _ _ _).symm))

/-- A backward walk selector suspended at a source motion fits the root clock. A motion other
than the no-op undoes a selected entered record. -/
private theorem walkBackward_root_charge (ports : ℕ) :
    let k := walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply expose
    ∃ C : ℕ, ∀ {root : Context m} {req : WalkRequest K} {cap : ℕ}
      {f : Tour.Frame (WalkState K) (WalkIndex K)} {z : k.Z} {q : Query K},
      root.ValidGroup →
      (walkControl p rounds N root capacity ports).Saves
        (WalkLegal p rounds N root capacity ports) cap f req →
      k.Saves (walkInverseAt p rounds N root req) z (sourceCall q) →
      (k.enc z).length + 2 * (encQuery K q).length + 1 ≤
          C * ((root.query.getD ⟨0, 0, 0⟩).budget + 1) ∧
        (q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i))) ∧
        (q ≠ .nop → ∃ r older t o,
          req = .back (.node (.select (.entered r older))) (.walk t o)) := by
  intro k
  obtain ⟨B, hB⟩ := walkBackward_motion_charge (m := m) (K := K) p N capacity rowCall hcall
    rowReply hreply expose
  obtain ⟨R, hR⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  refine ⟨B * (R + 1), ?_⟩
  intro root req cap f z q hg hc hs
  let clock := (root.query.getD ⟨0, 0, 0⟩).budget
  cases hpar : walkInverseAt p rounds N root req with
  | none =>
    rw [hpar] at hs
    exact hs.elim
  | some a =>
    rw [hpar] at hs
    obtain ⟨size, _, shape⟩ := hB hs
    obtain ⟨a', ha, motion, _⟩ :=
      walkBackward_motion_save p N capacity rowCall hcall rowReply hreply expose hs
    obtain rfl := Option.some.inj ha
    have unit : B ≤ B * (R + 1) * (clock + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    cases hr : a.record with
    | none =>
      rw [hr, Option.elim_none, Nat.zero_add, Nat.mul_one] at size
      refine ⟨size.trans unit, shape, fun moving => ?_⟩
      rcases motion with rfl | ⟨r, hr', _⟩
      · exact (moving rfl).elim
      · rw [hr] at hr'
        cases hr'
    | some r =>
      obtain ⟨older, t, o, hreq, hrecs⟩ := walkInverseAt_record p rounds N hpar hr
      refine ⟨?_, shape, fun _ => ⟨r, older, t, o, hreq⟩⟩
      have node : f.node = .node (.select (.entered r older)) := by
        rcases walkSaved_node p rounds N capacity hc with idle | ⟨_, back⟩ | up
        · rw [hreq] at idle
          cases idle
        · rw [hreq] at back
          exact ((WalkRequest.back.inj back).1).symm
        · rw [hreq] at up
          cases up
      have legal := hc.1.node
      rw [node] at legal
      obtain ⟨owner, hown⟩ := legal
      have bits := (hR hg hown).2.2
      rw [hr, Option.elim_some, hrecs] at size
      change (encList encTerminalFrame ((r :: older).map SourceRecord.terminal)).length +
        R * _ ≤ R * clock at bits
      change _ ≤ B * ((encList encTerminalFrame ((r :: older).map SourceRecord.terminal)).length
        + 1) at size
      have pay : (encList encTerminalFrame ((r :: older).map SourceRecord.terminal)).length + 1 ≤
          (R + 1) * (clock + 1) := by
        have e1 : (R + 1) * (clock + 1) = R * clock + R + clock + 1 := by ring
        rw [e1]
        omega
      exact size.trans ((Nat.mul_le_mul_left B pay).trans (le_of_eq (Nat.mul_assoc _ _ _).symm))

end SelectorRoot

section WalkEvaluator

variable {α Par Q B C : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {em : C ↪ List Bool}
  (ordinary : ProcSystem ea ep (encCall eq K) (encStackReply eb K) (encMotionState em))
  (replayContext : Par → Context m)
  (hreplayContext : ComputableInSpace replayContext ep encContext fun x => (ep x).length)
  (motionSite : Par → Option (Context m × Query K))
  (hmotionSite : ComputableInSpace motionSite ep (encOption (encMotionSite m K))
    fun x => (ep x).length)
  (ordinalCall : OrdinalStack.Request K → Q)
  (hrowCall : ComputableInSpace ordinalCall (OrdinalStack.encRequest K) eq
    fun q => (OrdinalStack.encRequest K q).length)
  (ordinalReply : B → Option (OrdinalStack.Reply K))
  (hrowReply : ComputableInSpace ordinalReply eb (encOption (OrdinalStack.encReply K))
    fun r => (eb r).length)
  (expose : Proc encRetainedPortInput (OrdinalStack.encRequest K) (OrdinalStack.encReply K)
    encBool)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (F : PairedTimeLayerFamily ea)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)

local notation "er" => encCall eq K
local notation "etq" => encWalkCall eq K
local notation "etb" => encWalkReply eb K
local notation "etp" => encWalkParameters (m := m) (K := K) ep

private def walkEvaluatorKind : WalkCall Q K → Option (ordinary.κ ⊕ TerminalCallbackKind K)
  | .inl q => (productMoveToken q).elim ((ordinary.kind q).map .inl)
      fun i => some (.inr (.product i))
  | .inr (.inl q) =>
    if walkNeedsSelection q then some (.inr (.selector (walkForwardRoute q))) else none
  | .inr (.inr _) => some (.inr .contour)

private theorem walkEvaluatorKind_space :
    let _ := ordinary.finite
    ComputableInSpace (walkEvaluatorKind ordinary) etq (encOption (encFinite _))
      fun q => (etq q).length := by
  let _ := ordinary.finite
  let out := encOption (encFinite (ordinary.κ ⊕ TerminalCallbackKind K))
  let lift := budget_comp_linear (optionElim (encE := out) none (of_finite (some ∘ Sum.inl)))
    ordinary.kind_space
  let product := productMoveToken_space eq K
  let intercept := budget_comp_linear
    (optionElim (encE := out) none (of_finite (fun i => some (.inr (.product i)))))
    product
  let ordinaryKind := budget_ite (budget_optionIsSome product) intercept lift
  let mode := walkForwardRoute_inSpace K
  let tag : ComputableInSpace (fun x : Bool => some (Sum.inr (TerminalCallbackKind.selector x)))
      encBool out fun x => (encBool x).length := of_finite _
  let branch := budget_ite (walkNeedsSelection_inSpace K)
    (budget_comp_linear tag mode) (budget_const none)
  refine (sumElim ordinaryKind
    (sumElim branch (budget_const (some (.inr .contour))))).of_enc_eq ?_
  rintro (q | (q | cmd))
  · cases hmove : productMoveToken q <;> cases hk : ordinary.kind q <;>
      simp [walkEvaluatorKind, hmove, hk, out]
  · by_cases h : walkNeedsSelection q = true <;> simp [walkEvaluatorKind, h, out]
  · rfl

private def liftWalkSelector {X : Type} {eX : X ↪ List Bool}
    (controller : RawProc eX (encCall eq K) (encStackReply eb K) (encWalkAnswer K))
    (parameters : WalkParameters Par m K → X)
    (space : ComputableInSpace parameters etp eX fun z => (etp z).length) :
    RawProc etp etq etb etb :=
  let k := (controller.comap parameters space).mapAnswers
    (Sum.elim some (fun _ => none)) Sum.inr
    (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (budget_sumInr (budget_id (.refl _)))
  k.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))

/-- Lift an ordinary controller to the walk stack. -/
private def ordinaryWalkController (k : ordinary.κ) : RawProc etp etq etb etb :=
  let k := ((ordinary.proc k).comap WalkParameters.ordinary
    (encWalkParameters_ordinary_budget ep (budget_id (.refl _)))).mapAnswers
    (Sum.elim some (fun _ => none)) Sum.inl
    (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (budget_sumInl (budget_id (.refl _)))
  k.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))

/-- The walk-specific controllers, independent of the ordinary system. -/
private def walkCallbackController : TerminalCallbackKind K → RawProc etp etq etb etb
  | .selector true => liftWalkSelector (ep := ep)
    (walkForwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall ordinalReply hrowReply
      expose)
    WalkParameters.forwardSelector
    (encWalkParameters_forwardSelector_budget ep (budget_id (.refl _)))
  | .selector false => liftWalkSelector (ep := ep)
    (walkBackwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall ordinalReply
      hrowReply expose)
    WalkParameters.inverseSelector
    (encWalkParameters_inverseSelector_budget ep (budget_id (.refl _)))
  | .contour =>
    let k := (walkContourProc p rounds N m K capacity F.dIn depth hN hdepth).comap
      WalkParameters.contour (encWalkParameters_contour_budget ep (budget_id (.refl _)))
    let tagged := k.mapAnswers (Sum.elim (fun _ => none) some) Sum.inr
      (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))
      (budget_sumInr (budget_id (.refl _)))
    tagged.mapAsk (fun x => .inr (.inl x.2)) (budget_sumInr (budget_sumInl (snd _ _)))
  | .product undo =>
    (walkProductProc (m := m) p rounds N depth undo hN hdepth).raw.comap
      WalkParameters.motionSite
      (encWalkParameters_motionSite_budget ep (budget_id (.refl _)))

/-- The walk stack's controllers. `Sum.elim` keeps the controllers of an ordinary
system with a replaced leaf definitionally equal to the original ones. -/
private def walkController : ordinary.κ ⊕ TerminalCallbackKind K → RawProc etp etq etb etb :=
  Sum.elim (ordinaryWalkController ordinary) (walkCallbackController (m := m) ordinalCall
    hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth)

local notation "tctrl" =>
  walkController (m := m) ordinary ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth

private abbrev encWalkEvaluatorSaved :=
  let _ := ordinary.finite
  encOption (encSigma (encFinite (ordinary.κ ⊕ TerminalCallbackKind K)) fun k => (tctrl k).enc)

local notation "etz" =>
  encWalkEvaluatorSaved (m := m) ordinary ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth
private abbrev WalkEvaluatorTrace :=
  WalkCall Q K × List (WalkCall Q K × Option (Σ k, (tctrl k).Z))

local notation "ttrace" =>
  WalkEvaluatorTrace (m := m) ordinary ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth
local notation "etr" => ProcSystem.encRequestStack etq etz

private def walkLiftedProjection {Z : Type} (x : WalkCall Q K × List (WalkCall Q K × Z)) :
    Call Q K × List ordinary.Frame :=
  walkProjection (m := m) ordinary ordinalCall x.1 (x.2.map Prod.fst)

private theorem walkLiftedProjection_erase {Z : Type} (q : WalkCall Q K)
    (waiting : List (WalkCall Q K × Option Z)) :
    walkLiftedProjection (m := m) ordinary ordinalCall
        (q, waiting.map fun f => (f.1, (none : Option Z))) =
      walkLiftedProjection (m := m) ordinary ordinalCall (q, waiting) :=
  congrArg (walkProjection (m := m) ordinary ordinalCall q) List.map_map

include hrowCall in
private theorem walkLiftedProjection_space {Z : Type} (eZ : Z ↪ List Bool) :
    let routeInput := ProcSystem.encRequestStack etq eZ
    ComputableInSpace (walkLiftedProjection (m := m) ordinary ordinalCall) routeInput
      (encWalkProjection ordinary) fun x => (routeInput x).length := by
  intro routeInput
  let stack := encList (encPair etq eZ)
  have waiting := budget_listMap (fst etq eZ) (snd etq stack)
  have projected := budget_comp_linear
    (walkProjection_space (m := m) ordinary ordinalCall hrowCall)
    (budget_prod (fst etq stack) waiting)
  exact projected.of_enc_eq fun _ => rfl

private def activeWalk : WalkCall Q K → Option (WalkRequest K)
  | .inr (.inl q) => some q
  | _ => none

private def activeWalkContour : WalkCall Q K → ContourCommand K
  | .inr (.inr cmd) => cmd
  | _ => .tally

private theorem activeWalk_space :
    ComputableInSpace activeWalk etq (encOption (encWalkRequest K))
      fun q => (etq q).length :=
  (sumElim (budget_const (encIn := encCall eq K) none)
    (sumElim (budget_optionSome (budget_id (enc := encWalkRequest K) (.refl _)))
      (budget_const none))).of_enc_eq fun q => by rcases q with _ | (_ | _) <;> rfl

private theorem activeWalkContour_space :
    ComputableInSpace activeWalkContour etq (encFinite (ContourCommand K))
      fun q => (etq q).length :=
  (sumElim (budget_const (encIn := encCall eq K) .tally)
    (sumElim (budget_const (encIn := encWalkRequest K) .tally)
      (budget_id (.refl _)))).of_enc_eq fun q => by rcases q with _ | (_ | _) <;> rfl

private def walkEvaluatorParametersAt (projection : Call Q K × List ordinary.Frame)
    (request : WalkCall Q K) (a : α) :=
  let ordinaryPar := ordinary.par (projection, a)
  let req := (activeWalk request).getD .idle
  let raw := replayContext ordinaryPar
  let root := replayRoot rounds depth raw
  (⟨ordinaryPar, walkForwardAt p rounds N root req, walkInverseAt p rounds N root req,
    (raw, activeWalkContour request), motionSite ordinaryPar⟩ : WalkParameters Par m K)

private def walkEvaluatorParameters (x : ttrace × α) :=
  walkEvaluatorParametersAt ordinary replayContext motionSite p rounds N depth
    (walkLiftedProjection (m := m) ordinary ordinalCall x.1) x.1.1 x.2

include hreplayContext hmotionSite hN hdepth in
private theorem walkEvaluatorParameters_space :
    ComputableInSpace (walkEvaluatorParameters ordinary replayContext motionSite ordinalCall
      hrowCall
      ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth) (encPair etr ea) etp
      (fun x => (etr x.1).length + (ea x.2).length.log2) := by
  let cover : CoversContext etr ea _ := .refl _
  have input : (fun x : _ × α => (ea x.2).length.log2) ≼
      (fun x => (etr x.1).length + (ea x.2).length.log2) :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers cover
  have proj := budget_comp_linear
    (walkLiftedProjection_space (m := m) ordinary ordinalCall hrowCall etz) regs
  have par := budget_let (S := fun a => (ea a).length.log2) proj ordinary.par_space cover input
  have raw := budget_comp_linear hreplayContext par
  have root := budget_comp_linear (replayRoot_inSpace m rounds depth) raw
  have active := budget_comp_linear activeWalk_space regs.fst'
  have req := budget_optionGetD .idle active
  have cmd := budget_comp_linear activeWalkContour_space regs.fst'
  have fwd := budget_walkForwardAt p rounds N depth root req hN hdepth
    (fun x => (replayRoot_valid rounds depth _).1)
    (fun x => (replayRoot_valid rounds depth _).2.1)
    (fun x => (replayRoot_valid rounds depth _).2.2)
  have rev := budget_walkInverseAt p rounds N depth root req hN hdepth
    (fun x => (replayRoot_valid rounds depth _).1)
    (fun x => (replayRoot_valid rounds depth _).2.1)
    (fun x => (replayRoot_valid rounds depth _).2.2)
  exact encWalkParameters_mk_budget ep par fwd rev (budget_prod raw cmd)
    (budget_comp_linear hmotionSite par)

private def walkEvaluatorLeafAt (projection : Call Q K × List ordinary.Frame)
    (request : WalkCall Q K) (live : ℕ × ℕ × C) (a : α) :
    (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C :=
  match request with
  | .inl _ => (ordinary.leaf ((projection, live), a)).map Sum.inl id
  | .inr (.inl q) =>
    let root := replayRoot rounds depth (replayContext (ordinary.par (projection, a)))
    let (word, cursor, memory) := live
    let (reply, target) := walkLocalReply p rounds N root F a q cursor
    (.inr reply, word, target, memory)
  | .inr (.inr _) => (.inr none, live)

private def walkEvaluatorLeaf (x : (ttrace × (ℕ × ℕ × C)) × α) :=
  walkEvaluatorLeafAt ordinary replayContext p rounds N depth F
    (walkLiftedProjection (m := m) ordinary ordinalCall x.1.1) x.1.1.1 x.1.2 x.2

include hreplayContext hN hdepth in
private theorem walkEvaluatorLeaf_space : ordinary.Spaced →
    let input := encPair etr (encMotionState em)
    ComputableInSpace (walkEvaluatorLeaf ordinary replayContext ordinalCall hrowCall
      ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth) (encPair input ea)
      (encPair etb (encMotionState em))
      (fun x => (input x.1).length + (ea x.2).length.log2) := by
  intro spaced input
  let cover : CoversContext input ea _ := .refl _
  have logarithm : (fun x : _ × α => (ea x.2).length.log2) ≼
      (fun x => (input x.1).length + (ea x.2).length.log2) :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers cover
  have proj := budget_comp_linear
    (walkLiftedProjection_space (m := m) ordinary ordinalCall hrowCall etz) regs.fst'
  have par := budget_let (S := fun a => (ea a).length.log2) proj ordinary.par_space cover logarithm
  have root := budget_comp_linear (replayRoot_inSpace m rounds depth)
    (budget_comp_linear hreplayContext par)
  have base := budget_let (S := fun a => (ea a).length.log2) (budget_prod proj regs.snd')
    (ordinary.leaf_space spaced) cover logarithm
  have active := budget_comp_linear activeWalk_space regs.fst'.fst'
  have req := budget_optionGetD .idle active
  have cursor := regs.snd'.snd'.fst'
  have leaf := budget_walkLocalReply p rounds N F depth root req cursor cover logarithm hN
    hdepth (fun x => (replayRoot_valid rounds depth _).1)
    (fun x => (replayRoot_valid rounds depth _).2.1)
    (fun x => (replayRoot_valid rounds depth _).2.2)
  have localReply := budget_prod (budget_sumInr (encB := encStackReply eb K) leaf.fst')
    (budget_prod regs.snd'.fst' (budget_prod leaf.snd' regs.snd'.snd'.snd'))
  have isOrdinary := budget_comp_linear
    (sumElim (budget_const (encB := encBool) true) (budget_const false)) regs.fst'.fst'
  have unused := budget_prod (budget_const (encB := etb) (.inr none)) regs.snd'
  exact (budget_ite isOrdinary (budget_prod (budget_sumInl base.fst') base.snd')
    (budget_ite (budget_optionIsSome active) localReply unused)).of_enc_eq
      fun ⟨⟨⟨q, waiting⟩, s⟩, a⟩ => by rcases q with _ | (_ | _) <;> rfl

/-- Run walk-contour traversals and their elementary moves beside an ordinary evaluator on one
stack. Selections, walk states and walk guesses go to the walk selectors, which scan one group's
retention tests and call guarded source motion. Exact moves and completions read the cursor at a
leaf. A moving product callback starts another traversal after checking its child row and motion
port. -/
def withWalkEvaluator : ProcSystem ea etp etq etb (encMotionState em) where
  κ := ordinary.κ ⊕ TerminalCallbackKind K
  finite := let _ := ordinary.finite; inferInstance
  kind := walkEvaluatorKind ordinary
  proc := tctrl
  par := walkEvaluatorParameters ordinary replayContext motionSite ordinalCall hrowCall ordinalReply
    hrowReply expose p rounds capacity N depth F hN hdepth
  leaf := walkEvaluatorLeaf ordinary replayContext ordinalCall hrowCall
    ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
  kind_space := walkEvaluatorKind_space ordinary
  par_space := walkEvaluatorParameters_space ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall
    hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
  Spaced := ordinary.Spaced
  leaf_space := walkEvaluatorLeaf_space ordinary replayContext hreplayContext ordinalCall
    hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

/-- Replacing the leaves of the ordinary system replaces only the leaves of the walk
evaluator. -/
theorem withWalkEvaluator_leafVariant
    {ordinary₁ ordinary₀ :
      ProcSystem ea ep (encCall eq K) (encStackReply eb K) (encMotionState em)}
    (hordinary : ordinary₁.LeafVariant ordinary₀) :
    (withWalkEvaluator ordinary₁ replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN
      hdepth).LeafVariant
    (withWalkEvaluator ordinary₀ replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth) :=
        by
  obtain ⟨_, _, _, rfl⟩ := hordinary
  exact ⟨_, _, _, rfl⟩

local notation "terminalSystem" =>
  withWalkEvaluator ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

/-- The kind used when the walk evaluator delegates to an ordinary controller. -/
def walkLiftedKind (k : ordinary.κ) : (terminalSystem).κ := by
  exact Sum.inl k

local notation "liftedKind" =>
  walkLiftedKind ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

/-- Lifting an ordinary controller to the walk stack adds the request's
outer tag and the common kind code, with the controller state unchanged. -/
private theorem walkEvaluator_lifted_frame_charge :
    let P := terminalSystem
    let _ := P.finite
    ∀ (k : ordinary.κ) (entry : Call Q K) (z : (ordinary.proc k).Z),
      (P.encFrame (.inl entry, some ⟨liftedKind k, z⟩)).length ≤
        (ordinary.encFrame (entry, some ⟨k, z⟩)).length + 2 * Nat.card P.κ + 2 := by
  intro P inst k entry z
  let _ := ordinary.finite
  have kind : (encFinite P.κ (liftedKind k)).length ≤ Nat.card P.κ :=
    (length_encFinite_lt (α := P.κ) (liftedKind k)).le
  have tag : (etq (.inl entry)).length = ((encCall eq K) entry).length + 1 := rfl
  have state : ((P.proc (liftedKind k)).enc z).length = ((ordinary.proc k).enc z).length := rfl
  have lifted := P.length_encFrame_some (.inl entry) (liftedKind k) z
  have original := ordinary.length_encFrame_some entry k z
  rw [tag, state] at lifted
  exact lifted.trans_le (by omega)

private def walkOrdinaryFrame (f : ordinary.Frame) : (terminalSystem).Frame :=
  (.inl f.1, f.2.map fun ⟨k, z⟩ => ⟨liftedKind k, z⟩)

private theorem walkOrdinaryFrame_charge (f : ordinary.Frame) :
    let P := terminalSystem
    let _ := P.finite
    (P.encFrame (walkOrdinaryFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        f)).length
          + 1 ≤
      (2 * Nat.card P.κ + 3) * ((ordinary.encFrame f).length + 1) := by
  intro P inst
  let lift := walkOrdinaryFrame ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
  let D := 2 * Nat.card P.κ + 2
  have overhead : (P.encFrame (lift f)).length ≤ (ordinary.encFrame f).length + D := by
    rcases f with ⟨q, _ | ⟨k, z⟩⟩
    · simp only [lift, walkOrdinaryFrame, Option.map_none, ProcSystem.encFrame,
        length_encPair, encOption_none, List.length_nil]
      have htag : (etq (.inl q)).length = ((encCall eq K) q).length + 1 := rfl
      rw [htag]
      dsimp only [D]
      omega
    · exact walkEvaluator_lifted_frame_charge ordinary replayContext hreplayContext
        motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose
        p rounds capacity N depth F hN hdepth k q z
  change (P.encFrame (lift f)).length + 1 ≤ (D + 1) * _
  have paid : D ≤ D * ((ordinary.encFrame f).length + 1) :=
    Nat.le_mul_of_pos_right D (Nat.succ_pos (ordinary.encFrame f).length)
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem walkEvaluator_ordinary_body (a : α) (request : Call Q K)
    (safe : productMoveToken request = none)
    (waiting : List (terminalSystem).Frame) (l : List ordinary.Frame)
    (projected : walkProjection (m := m) ordinary ordinalCall (.inl request)
      (waiting.map Prod.fst) = (request, l))
    (stored : Option (Σ k, (ordinary.proc k).Z)) (answer : Option (StackReply B K))
    (s : ℕ × ℕ × C) :
    let P := terminalSystem
    let lift := walkOrdinaryFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
    P.body ((((lift (request, stored), answer.map Sum.inl), waiting), s), a) =
      (ordinary.body (((((request, stored), answer), l), s), a)).map
        (Sum.map (Prod.map lift lift) Sum.inl) id := by
  intro P lift
  let tag : ordinary.κ ↪ P.κ := ⟨liftedKind, fun _ _ h => Sum.inl.inj h⟩
  let save : (Σ k, (ordinary.proc k).Z) → Σ j, (P.proc j).Z :=
    fun ⟨k, z⟩ => ⟨tag k, z⟩
  have kind : P.kind (.inl request) = (ordinary.kind request).map tag := by
    change (productMoveToken request).elim ((ordinary.kind request).map Sum.inl) _ = _
    rw [safe]
    rfl
  change P.body (((((.inl request, stored.map save), answer.map Sum.inl), waiting), s), a) = _
  cases hk : ordinary.kind request with
  | none =>
    rw [hk, Option.map_none] at kind
    rw [P.body_leaf_of_kind kind, ordinary.body_leaf_of_kind hk]
    change ((ordinary.leaf
      (((walkProjection (m := m) ordinary ordinalCall (.inl request)
        (waiting.map Prod.fst)), s), a)).map Sum.inl id).map Sum.inr id = _
    rw [projected]
    cases ordinary.leaf (((request, l), s), a)
    rfl
  | some k =>
    rw [hk, Option.map_some] at kind
    rw [P.body_proc_of_kind kind, ordinary.body_proc_of_kind hk]
    let outer := P.par ((.inl request, waiting), a)
    let inner := ordinary.par ((request, l), a)
    have hparams : outer.ordinary = inner := by
      change ordinary.par ((walkProjection (m := m) ordinary ordinalCall
        (.inl request) (waiting.map Prod.fst)), a) = _
      rw [projected]
    have untagged : (stored.map save).bind (untag (Z := fun t => (P.proc t).Z) (tag k)) =
        stored.bind (untag k) := by
      have h := untag_map (Z' := fun t => (P.proc t).Z) tag (fun _ z => z) k stored
      rw [Option.map_id_fun'] at h
      exact h
    let replyTag : StackReply B K → StackReply B K ⊕ Option (ℕ ⊕ WalkState K) := Sum.inl
    have decode : (answer.map replyTag).bind (Sum.elim some (fun _ => none)) = answer := by
      cases answer <;> rfl
    have step : (P.proc (tag k)).again outer (stored.bind (untag k)) (answer.map replyTag) =
        ((ordinary.proc k).again inner (stored.bind (untag k)) answer).map
          (Prod.map id Sum.inl) Sum.inl := by
      change (tctrl (.inl k)).again _ _ _ = _
      refine (RawProc.again_routed (ordinary.proc k)
        (encWalkParameters_ordinary_budget ep (budget_id (.refl _)))
        (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
        (budget_sumInl (budget_id (.refl _))) (budget_sumInl (snd _ _)) outer _ _).trans ?_
      rw [hparams, decode]
      rfl
    rw [untagged]
    erw [step]
    cases (ordinary.proc k).again inner (stored.bind (untag k)) answer <;> rfl

private theorem walkEvaluator_lifted_saves :
    let P := terminalSystem
    ∀ (k : ordinary.κ) (params : WalkParameters Par m K)
      (z : (ordinary.proc k).Z) (child : WalkCall Q K),
      (P.proc (liftedKind k)).Saves params z child ↔
        ∃ request, (ordinary.proc k).Saves params.ordinary z request ∧
          child = .inl request := by
  intro P k params z child
  rfl

/-- The walk stack's controllers reconstruct their next parameters from
the active and waiting requests. A caller's local saved state is immaterial
to this replay. -/
theorem walkEvaluator_replay_cons (a : α) (q : WalkCall Q K)
    (caller : (terminalSystem).Frame) (waiting : List (terminalSystem).Frame) :
    let P := terminalSystem
    P.withRequestTrace.par ((q, caller :: waiting), a) =
      P.replayRequest a (P.withRequestTrace.par ((caller.1, waiting), a)) q := by
  intro P
  apply P.withRequestTrace_par_cons a
  intro request frames
  change walkEvaluatorParameters ordinary replayContext motionSite ordinalCall hrowCall
      ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth ((request, frames.map _),
        a) =
    walkEvaluatorParameters ordinary replayContext motionSite ordinalCall hrowCall
      ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth ((request, frames), a)
  have projected := walkLiftedProjection_erase (m := m) ordinary ordinalCall request frames
  exact congrArg (fun pstack =>
    walkEvaluatorParametersAt ordinary replayContext motionSite p rounds N depth pstack request a)
    projected

/-- Terminal leaves have the same reply and shared-state update when replayed
from the request trace with empty saved controller states. -/
theorem walkEvaluator_replay_leaf (a : α) (q : WalkCall Q K)
    (waiting : List (terminalSystem).Frame) (s : ℕ × ℕ × C) :
    let P := terminalSystem
    let (_, active, callers) := P.withRequestTrace.par ((q, waiting), a)
    P.withRequestTrace.leaf (((q, waiting), s), a) =
      P.leaf (((active, callers.map fun req => (req, none)), s), a) := by
  intro P
  apply P.withRequestTrace_leaf a
  intro request frames live
  change walkEvaluatorLeaf ordinary replayContext ordinalCall hrowCall ordinalReply hrowReply expose
      p rounds capacity N depth F hN hdepth (((request, frames.map _), live), a) =
    walkEvaluatorLeaf ordinary replayContext ordinalCall hrowCall ordinalReply hrowReply expose
      p rounds capacity N depth F hN hdepth (((request, frames), live), a)
  have projected := walkLiftedProjection_erase (m := m) ordinary ordinalCall request frames
  exact congrArg (fun pstack =>
    walkEvaluatorLeafAt ordinary replayContext p rounds N depth F pstack request live a) projected

/-- Select the forward or inverse procedure kind in the combined evaluator. -/
def walkSelectorKind (forward : Bool) : (terminalSystem).κ := by
  exact Sum.inr (.selector forward)

local notation "selectorKind" =>
  walkSelectorKind ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

/-- A walk request that needs the ordinal evaluator dispatches to the forward walk selector
exactly when it is a forward request at a selection or a walk state. -/
theorem walkEvaluator_selector_kind (q : WalkRequest K) (h : walkNeedsSelection q = true) :
    (terminalSystem).kind (.inr (.inl q)) = some (selectorKind (walkForwardRoute q)) := by
  change (if walkNeedsSelection q then
      some (Sum.inr (TerminalCallbackKind.selector (walkForwardRoute q))) else none) = _
  rw [h]
  rfl

/-- Build the walk root by replaying the enclosing evaluator requests at
a no-op motion query. The terminal request itself supplies its local trail. -/
def walkEvaluatorRoot (waiting : List (terminalSystem).Frame) (a : α) : Context m :=
  replayRoot rounds depth (replayContext (ordinary.par (walkProjection (m := m)
    ordinary ordinalCall (.inr (.inl .idle)) (waiting.map Prod.fst), a)))

local notation "terminalRoot" =>
  walkEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

/-- The actual evaluator leaf implements the local graph transition.
It leaves the word and catalytic state unchanged, including on rejection. -/
theorem walkEvaluator_local (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K)
    (q : WalkRequest K) (waiting : List (terminalSystem).Frame) (a : α)
    (word x : ℕ) (memory : C) (h : walkNeedsSelection q = false) :
    let root := terminalRoot waiting a
    let answer := walkGraphReply p rounds N root capacity keep exposed motion F a q x
    (terminalSystem).kind (.inr (.inl q)) = none ∧
      (terminalSystem).leaf ((((.inr (.inl q), waiting), (word, x, memory)), a)) =
        (.inr answer.1, word, answer.2, memory) := by
  intro root answer
  constructor
  · change (if walkNeedsSelection q then
      some (Sum.inr (TerminalCallbackKind.selector (walkForwardRoute q))) else none) = _
    rw [h]
    rfl
  · change (let result := walkLocalReply p rounds N root F a q x
            (Sum.inr result.1, word, result.2, memory)) = _
    rw [walkLocalReply_eq p rounds N root capacity keep exposed motion F a q x h]
    cases q <;> rfl

private theorem walkEvaluator_lifted_runsTo (k : ordinary.κ)
    (params : WalkParameters Par m K)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (s : ℕ × ℕ × C) (out : StackReply B K × ℕ × ℕ × C)
    (run : (ordinary.proc k).RunsTo params.ordinary reply
      ((ordinary.proc k).start params.ordinary, none) s out)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) :
    let routed := (terminalSystem).proc (liftedKind k)
    routed.RunsTo params oracle (routed.start params, none) s (out.map Sum.inl id) := by
  intro routed
  let hparams := encWalkParameters_ordinary_budget ep (m := m) (K := K)
    (budget_id (.refl _))
  let prepared := (ordinary.proc k).comap WalkParameters.ordinary hparams
  have computed := RawProc.RunsTo.mapAnswers (encB' := etb) (encR' := etb) (p := prepared)
    (c := (prepared.start params, none))
    (oracle' := fun q => oracle (.inl q))
    (decode := Sum.elim some (fun _ => none)) (encode := Sum.inl)
    (hdecode := sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (hencode := budget_sumInl (budget_id (.refl _)))
    (run.comap hparams) (by intro q live; rw [hanswer]; exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInl (snd _ _)) computed

private theorem liftWalkSelector_runsTo {X : Type} {eX : X ↪ List Bool}
    (controller : RawProc eX (encCall eq K) (encStackReply eb K) (encWalkAnswer K))
    (params : WalkParameters Par m K → X)
    (hparams : ComputableInSpace params etp eX fun z => (etp z).length)
    {z : WalkParameters Par m K}
    {reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C}
    {oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C}
    {s : ℕ × ℕ × C} {out : Option (ℕ ⊕ WalkState K) × ℕ × ℕ × C}
    (run : controller.RunsTo (params z) reply (controller.start (params z), none) s out)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) :
    let lifted := liftWalkSelector (ep := ep) controller params hparams
    lifted.RunsTo z oracle (lifted.start z, none) s (.inr out.1, out.2) := by
  intro lifted
  let k := controller.comap params hparams
  have computed := RawProc.RunsTo.mapAnswers (encB' := etb) (encR' := etb) (p := k)
    (c := (k.start z, none))
    (oracle' := fun q => oracle (.inl q))
    (decode := Sum.elim some (fun _ => none)) (encode := Sum.inr)
    (hdecode := sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (hencode := budget_sumInr (budget_id (.refl _)))
    (run.comap hparams) (by intro q live; rw [hanswer]; exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInl (snd _ _)) computed

/-- A verified forward walk-selector run with the reconstructed row is a run on the actual
common evaluator. The ordinary subcalls retain their reply tags. -/
theorem walkEvaluator_forward_runsTo (q : WalkRequest K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id)
    (live : ℕ × ℕ × C) (out : Option (ℕ ⊕ WalkState K) × ℕ × ℕ × C) :
    let selector := walkForwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall
      ordinalReply hrowReply expose
    let par := walkForwardAt p rounds N (terminalRoot waiting a) q
    let proc := (terminalSystem).proc (selectorKind true)
    let actual := (terminalSystem).par ((.inr (.inl q), waiting), a)
    selector.RunsTo par reply (selector.start par, none) live out →
      proc.RunsTo actual oracle (proc.start actual, none) live (.inr out.1, out.2) := by
  intro selector par proc actual run
  exact liftWalkSelector_runsTo selector WalkParameters.forwardSelector
    (encWalkParameters_forwardSelector_budget ep (budget_id (.refl _))) run hanswer

/-- A verified backward walk-selector run uses the common evaluator and keeps its cursor
rollback semantics under the reply tag. -/
theorem walkEvaluator_inverse_runsTo (q : WalkRequest K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id)
    (live : ℕ × ℕ × C) (out : Option (ℕ ⊕ WalkState K) × ℕ × ℕ × C) :
    let selector := walkBackwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall
      ordinalReply hrowReply expose
    let par := walkInverseAt p rounds N (terminalRoot waiting a) q
    let proc := (terminalSystem).proc (selectorKind false)
    let actual := (terminalSystem).par ((.inr (.inl q), waiting), a)
    selector.RunsTo par reply (selector.start par, none) live out →
      proc.RunsTo actual oracle (proc.start actual, none) live (.inr out.1, out.2) := by
  intro selector par proc actual run
  exact liftWalkSelector_runsTo selector WalkParameters.inverseSelector
    (encWalkParameters_inverseSelector_budget ep (budget_id (.refl _))) run hanswer

/-- A walk selector computes the corresponding walk-contour transition from the retention
tests of the scanned group and source motion. Only the ready state of the request needs
restoring retention answers. -/
theorem walkEvaluator_selector_graph_runsTo (req : WalkRequest K) (direction : Bool)
    (waiting : List (terminalSystem).Frame) (a : α)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (word x : ℕ) (memory : C) :
    let root := terminalRoot waiting a
    let entry : WalkCall Q K := .inr (.inl req)
    let proc := (terminalSystem).proc (selectorKind direction)
    let params := (terminalSystem).par ((entry, waiting), a)
    let out := walkGraphReply p rounds N root capacity keep exposed motion F a req x
    (terminalSystem).kind entry = some (selectorKind direction) →
    (∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) →
    (∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := Q) (B := B)
        (transitionReply (SourceTour.graph p rounds N root motion.left motion.back F a))
        (.inr (.inl q)) live) →
    (∀ k, walkSelectionState req = some k → ∀ lag cursor,
      WalkLookup p rounds N root capacity keep ordinalCall ordinalReply reply k lag word cursor
        memory) →
    (∀ k, walkSelectionState req = some k → ∀ cursor,
      WalkExposure p rounds N root exposed ordinalCall ordinalReply expose reply k word cursor
        memory) →
    proc.RunsTo params oracle (proc.start params, none) (word, x, memory)
      (.inr out.1, word, out.2, memory) := by
  intro root entry proc params out dispatched hanswer hmotion hlookup hexpose
  have route : walkNeedsSelection req = true ∧ walkForwardRoute req = direction := by
    change (if walkNeedsSelection req then
      some (Sum.inr (TerminalCallbackKind.selector (walkForwardRoute req))) else none) =
        some (Sum.inr (TerminalCallbackKind.selector direction)) at dispatched
    by_cases h : walkNeedsSelection req = true
    · simp only [h, ↓reduceIte] at dispatched
      exact ⟨h, TerminalCallbackKind.selector.inj (Sum.inr.inj (Option.some.inj dispatched))⟩
    · simp [h] at dispatched
  obtain ⟨needed, rfl⟩ := route
  have inverseLookup (a' : WalkInverse K)
      (found : walkInverseAt p rounds N root req = some a') (cursor : ℕ) :
      WalkLookup p rounds N root capacity keep ordinalCall ordinalReply reply a'.ready a'.lag word
        cursor memory :=
    hlookup a'.ready (walkSelectionState_of_inverse p rounds N root found) a'.lag cursor
  have inverseExpose (a' : WalkInverse K)
      (found : walkInverseAt p rounds N root req = some a') (cursor : ℕ) :
      WalkExposure p rounds N root exposed ordinalCall ordinalReply expose reply a'.ready word
        cursor memory :=
    hexpose a'.ready (walkSelectionState_of_inverse p rounds N root found) cursor
  have reject : ∀ {q : WalkRequest K}, walkNeedsSelection q = false →
      walkNeedsSelection q = true → False := fun h h' => by simp [h] at h'
  cases req with
  | idle =>
    exact (reject (by simp [walkNeedsSelection, walkForwardRoute, walkBackwardRoute, forwardSite,
      walkInverseSite]) needed).elim
  | step s =>
    cases s with
    | walk k lag o =>
      exact walkEvaluator_forward_runsTo ordinary replayContext hreplayContext motionSite
        hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F
          hN
        hdepth _ waiting a reply oracle hanswer (word, x, memory) _
        (walkForwardOnStack_walk_runsTo p rounds N root capacity keep exposed motion F a
          ordinalCall hrowCall ordinalReply hrowReply expose k lag o reply word x memory
          (hlookup k rfl lag x) (hexpose k rfl x) hmotion)
    | node s =>
      cases s with
      | select k =>
        exact walkEvaluator_forward_runsTo ordinary replayContext hreplayContext motionSite
          hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth
            F hN
          hdepth _ waiting a reply oracle hanswer (word, x, memory) _
          (walkForwardOnStack_select_runsTo p rounds N root capacity keep exposed motion F a
            ordinalCall hrowCall ordinalReply hrowReply expose k reply word x memory)
      | exact | arrived | complete =>
        exact (reject (by simp [walkNeedsSelection, walkForwardRoute, walkBackwardRoute,
          forwardSite, walkInverseSite]) needed).elim
  | back s i =>
    apply walkEvaluator_inverse_runsTo ordinary replayContext hreplayContext motionSite
      hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN
      hdepth _ waiting a reply oracle hanswer (word, x, memory) (out.1, word, out.2, memory)
    cases s with
    | walk k lag o =>
      exact walkBackwardOnStack_walk_runsTo p rounds N root capacity keep exposed motion F a
        ordinalCall hrowCall ordinalReply hrowReply expose reply word memory hmotion k lag o i x
        fun a' found => inverseLookup a' found x
    | node s =>
      cases s with
      | select s =>
        exact walkBackwardOnStack_select_runsTo p rounds N root capacity keep exposed motion F a
          ordinalCall hrowCall ordinalReply hrowReply expose reply word memory hmotion s i x
          inverseLookup inverseExpose
      | exact records leaf =>
        exact walkBackwardOnStack_exact_runsTo p rounds N root capacity keep exposed motion F a
          ordinalCall hrowCall ordinalReply hrowReply expose reply word memory hmotion records leaf
            i x (fun a' found => inverseLookup a' found x) fun a' found => inverseExpose a' found x
      | arrived | complete =>
        cases i <;> exact (reject (by simp [walkNeedsSelection, walkForwardRoute,
          walkBackwardRoute, forwardSite, walkInverseSite, inverseTrialOf]) needed).elim

/-- A walk selector suspended at a base row call pays its saved frame and the call. A call of
the walk scan is an ordinal row call paid by the dyadic slack of the scanned group. A call of the
start exposure check comes from a suspended exposure frame at the replayed row query and its
ordinal; it is paid by that frame, its request, and the slack of the scanned group. Unlike the
old selectors, the scanned walk ordinal travels in the incoming request, so no bound on it is
assumed. -/
theorem walkEvaluator_selector_ordinal_charge :
    let P := terminalSystem
    ∃ C : ℕ, ∀ (forward : Bool) {par : WalkParameters Par m K}
      {entry : WalkCall Q K} {z : (P.proc (selectorKind forward)).Z} {next : WalkCall Q K},
      let query := if forward then par.forwardSelector.bind WalkForward.query
        else par.inverseSelector.bind WalkInverse.query
      (P.proc (selectorKind forward)).Saves par z next →
      (∀ q : Query K, next ≠ .inl (.inr (.inl q))) →
      (∀ q ∈ query, q.producingGroup < groups q.budget) →
      (∃ q r lag, query = some q ∧ next = .inl (.inl (ordinalCall (.inr (.inl r)))) ∧
        lag ≤ q.producingGroup ∧
        (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
          ((⟨lag, i⟩ : TerminalFrame.OrdinalRequest).replay q).validCandidate
            m p.walk capacity N = true) ∧
        (P.encFrame (entry, some ⟨selectorKind forward, z⟩)).length + 1 +
          2 * (etq next).length ≤
          2 * (etq entry).length +
            C * Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag)) ∨
      ∃ lag frame r, expose.Saves (readyPort query) frame r ∧
        next = .inl (.inl (ordinalCall r)) ∧ (∀ q ∈ query, lag ≤ q.producingGroup) ∧
        (∃ ready, (if forward then par.forwardSelector.map WalkForward.ready
          else par.inverseSelector.map WalkInverse.ready) = some ready ∧ ready.records = []) ∧
        (P.encFrame (entry, some ⟨selectorKind forward, z⟩)).length + 1 +
          2 * (etq next).length ≤
          2 * (etq entry).length + C * ((expose.enc frame).length +
            2 * (OrdinalStack.encRequest K r).length + 1) +
            C * query.elim 1 (fun q => Cslib.RowCompression.dyadicSlack (groups q.budget)
              (q.producingGroup - lag)) := by
  intro P
  let _ := P.finite
  obtain ⟨A, scanBound⟩ := walkScanProc_saves (m := m) ordinalCall hrowCall ordinalReply
    hrowReply p.walk capacity N
  obtain ⟨B, wireBound⟩ := (childGuardRequest_space (K := K) ordinalCall hrowCall).length_le
  obtain ⟨E, callBound⟩ := hrowCall.length_le
  obtain ⟨R, routeBound⟩ := walkScanRoute_charge m p.walk capacity N
  let D := 2 * Nat.card P.κ + 15
  refine ⟨(2 * B + 1) * A + D + 2 * E + 2 * R + 8, ?_⟩
  intro forward par entry z next query hSave other valid
  let scan := walkScanProc (m := m) ordinalCall hrowCall ordinalReply hrowReply p.walk capacity N
  have kind : (encFinite P.κ (selectorKind forward)).length ≤ Nat.card P.κ :=
    (length_encFinite_lt (α := P.κ) (selectorKind forward)).le
  -- Either the scan or the exposure check of the selector is suspended.
  have lookup : (∃ q lag o frame, query = some q ∧ ∃ next', next = .inl next' ∧
      scan.Saves (some q, lag, o) frame next' ∧ ((P.proc (selectorKind forward)).enc z).length ≤
        (scan.enc frame).length + 8) ∨
      ∃ lag frame r, expose.Saves (readyPort query) frame r ∧
        next = .inl (.inl (ordinalCall r)) ∧ (∀ q ∈ query, lag ≤ q.producingGroup) ∧
        (∃ ready, (if forward then par.forwardSelector.map WalkForward.ready
          else par.inverseSelector.map WalkInverse.ready) = some ready ∧ ready.records = []) ∧
        ((P.proc (selectorKind forward)).enc z).length ≤ (expose.enc frame).length + 12 +
          2 * (R * query.elim 1 (fun q => Cslib.RowCompression.dyadicSlack (groups q.budget)
            (q.producingGroup - lag))) := by
    cases forward <;> rcases hSave with ⟨ordinaryRequest, step, tag⟩
    all_goals
      change next = .inl ordinaryRequest at tag
      subst next
      have noMotion (q : Query K) : ordinaryRequest ≠ sourceCall q :=
        fun h => other q (congrArg Sum.inl h)
    · rcases walkBackward_ordinal_save p N capacity ordinalCall hrowCall ordinalReply hrowReply
          expose noMotion step with ⟨a, q, frame, ha, hq, step, size⟩ |
          ⟨a, ok, frame, r, ha, needs, hx, rfl, size⟩
      · refine .inl ⟨q, a.lag, a.ordinal, frame, ?_, _, rfl, step, size⟩
        simp only [query, Bool.false_eq_true, ↓reduceIte, ha, Option.bind_some, hq]
      · have hquery : query = a.query := by
          simp only [query, Bool.false_eq_true, ↓reduceIte, ha, Option.bind_some]
        have empty : a.ready.records = [] := by
          simp only [inverseNeedsExposure, Bool.and_eq_true, List.isEmpty_iff] at needs
          exact needs.2.2
        refine .inr ⟨0, frame, r, by rw [hquery]; exact hx, rfl, fun _ _ => Nat.zero_le _,
          ⟨a.ready, by simp only [Bool.false_eq_true, ↓reduceIte, ha, Option.map_some], empty⟩,
          ?_⟩
        exact size.trans (Nat.le_add_right _ _)
    · rcases walkForward_ordinal_save p N capacity ordinalCall hrowCall ordinalReply hrowReply
          expose noMotion step with ⟨a, q, lag, o, frame, ha, hq, _, step, size⟩ |
          ⟨a, lag, o, route, frame, r, ha, _, res, needs, hx, rfl, size⟩
      · refine .inl ⟨q, lag, o, frame, ?_, _, rfl, step,
          (Nat.le_of_eq size).trans (Nat.add_le_add_left (by decide) _)⟩
        simp only [query, ↓reduceIte, ha, Option.bind_some, hq]
      · have hquery : query = a.query := by
          simp only [query, ↓reduceIte, ha, Option.bind_some]
        have empty : a.ready.records = [] := by
          simp only [needsExposure, Bool.and_eq_true, List.isEmpty_iff] at needs
          exact needs.1
        obtain ⟨i, rfl⟩ : ∃ i, route = some (.inr i) := by
          simp only [needsExposure, Bool.and_eq_true, Option.isSome_iff_exists] at needs
          obtain ⟨_, d, hd⟩ := needs
          rcases route with _ | (_ | i)
          · cases hd
          · cases hd
          · exact ⟨i, rfl⟩
        obtain ⟨qk, hqk, hl, hres⟩ :=
          walkScanProc_res p N capacity ordinalCall hrowCall ordinalReply hrowReply res
        change a.query = some qk at hqk
        change lag ≤ qk.producingGroup at hl
        have rb : _ ≤ R * Cslib.RowCompression.dyadicSlack (groups qk.budget)
            (qk.producingGroup - lag) := routeBound (valid qk (by rw [hquery, hqk]; rfl)) hres
        refine .inr ⟨lag, frame, r, by rw [hquery]; exact hx, rfl, ?_,
          ⟨a.ready, by simp only [↓reduceIte, ha, Option.map_some], empty⟩, ?_⟩
        · rw [hquery, hqk]
          intro q' hq'
          obtain rfl := Option.some.inj (Option.mem_def.mp hq')
          exact hl
        · change ((P.proc (selectorKind true)).enc z).length =
            2 * (encKeptRoute (some (.inr i))).length + (expose.enc frame).length + 5 at size
          rw [hquery, hqk, Option.elim_some]
          omega
  rcases lookup with
    ⟨q, lag0, o, frame, hq, next', rfl, hs, size⟩ | ⟨lag, frame, r, hx, rfl, hlag, ready, size⟩
  swap
  · refine .inr ⟨lag, frame, r, hx, rfl, hlag, ready, ?_⟩
    have call : (eq (ordinalCall r)).length ≤ E * ((OrdinalStack.encRequest K r).length + 1) :=
      callBound r
    have askLen : (etq (.inl (.inl (ordinalCall r)))).length = (eq (ordinalCall r)).length + 2 :=
      rfl
    generalize query.elim 1 (fun q => Cslib.RowCompression.dyadicSlack (groups q.budget)
      (q.producingGroup - lag)) = S at size ⊢
    generalize (OrdinalStack.encRequest K r).length = t at call ⊢
    rw [P.length_encFrame_some]
    erw [askLen]
    have hD : 2 * (encFinite P.κ (selectorKind forward)).length + 15 ≤ D := by
      dsimp only [D]
      omega
    generalize (expose.enc frame).length = f at size ⊢
    generalize (eq (ordinalCall r)).length = w at call ⊢
    generalize ((P.proc (selectorKind forward)).enc z).length = y at size ⊢
    generalize (encFinite P.κ (selectorKind forward)).length = c at hD ⊢
    generalize (2 * B + 1) * A = BA
    have e2 : E * (t + 1) ≤ E * (f + 2 * t + 1) := Nat.mul_le_mul_left _ (by omega)
    have e3 : (D + 8) * (f + 2 * t + 1) + 2 * (E * (f + 2 * t + 1)) ≤
        (BA + D + 2 * E + 2 * R + 8) * (f + 2 * t + 1) := by
      have : (D + 8) * (f + 2 * t + 1) + 2 * (E * (f + 2 * t + 1)) =
          (D + 8 + 2 * E) * (f + 2 * t + 1) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    have e4 : 2 * (R * S) ≤ (BA + D + 2 * E + 2 * R + 8) * S := by
      have : 2 * (R * S) = (2 * R) * S := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    have e1 : D + 8 + f ≤ (D + 8) * (f + 2 * t + 1) := by
      have : f + 2 * t ≤ (D + 8) * (f + 2 * t) := Nat.le_mul_of_pos_left _ (by omega)
      have : (D + 8) * (f + 2 * t + 1) = (D + 8) * (f + 2 * t) + (D + 8) := by ring
      omega
    omega
  have group := valid q (Option.mem_def.mpr hq)
  refine .inl ?_
  obtain ⟨hl, r, rfl, route, bound⟩ := scanBound group hs
  refine ⟨q, r, lag0, hq, rfl, hl, route, ?_⟩
  let bits := (encOption TerminalFrame.encOrdinalRequest r).length
  let slack := Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag0)
  change (scan.enc frame).length + bits + 1 ≤ A * slack at bound
  have wire : ((encCall eq K) (childGuardRequest ordinalCall r)).length ≤ B * (bits + 1) :=
    wireBound r
  have askLen : (etq (.inl (childGuardRequest ordinalCall r))).length =
      ((encCall eq K) (childGuardRequest ordinalCall r)).length + 1 := rfl
  have overhead : 2 * (encFinite P.κ (selectorKind forward)).length + 15 ≤ D := by
    dsimp only [D]
    omega
  have fixed : D ≤ D * slack :=
    Nat.le_mul_of_pos_right _ (Cslib.RowCompression.dyadicSlack_pos _ _)
  have paid : ((encCall eq K) (childGuardRequest ordinalCall r)).length ≤ B * (A * slack) :=
    wire.trans (Nat.mul_le_mul_left B (by omega))
  rw [P.length_encFrame_some]
  erw [askLen]
  calc
    _ ≤ 2 * (etq entry).length + (2 * (B * (A * slack)) + A * slack + D * slack) := by omega
    _ = 2 * (etq entry).length + ((2 * B + 1) * A + D) * slack := by ring
    _ ≤ _ := by
      change _ ≤ 2 * (etq entry).length + ((2 * B + 1) * A + D + 2 * E + 2 * R + 8) * slack
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- The traversal entry runs the indexed contour controller. -/
def walkContourKind : (terminalSystem).κ := by
  exact Sum.inr .contour

local notation "contourKind" =>
  walkContourKind ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

/-- Calls from a traversal use the same validated row as their caller.
The suspended traversal contributes no ordinary row requests. -/
theorem walkEvaluatorRoot_under_contour (command : ContourCommand K)
    (z : Option (Σ k, ((terminalSystem).proc k).Z))
    (waiting : List (terminalSystem).Frame) (a : α) :
    terminalRoot ((.inr (.inr command), z) :: waiting) a = terminalRoot waiting a := by
  rfl

/-- Each traversal command enters the same contour controller. -/
theorem walkEvaluator_contour_kind (cmd : ContourCommand K) :
    (terminalSystem).kind (.inr (.inr cmd)) = some contourKind := by
  rfl

/-- Lift a verified traversal to the shared evaluator, with its elementary
moves tagged separately and its cursor stored beside the catalytic registers. -/
theorem walkEvaluator_contour_runsTo (cmd : ContourCommand K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (reply : WalkRequest K → ℕ → Option (ℕ ⊕ WalkState K) × ℕ)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (hanswer : ∀ q word x memory, oracle (.inr (.inl q)) (word, x, memory) =
      (reply q x).map Sum.inr (fun y => (word, y, memory)))
    (word x : ℕ) (memory : C) (out : Option (ℕ ⊕ WalkState K) × ℕ) :
    let actual := (terminalSystem).par ((.inr (.inr cmd), waiting), a)
    let contourParams := actual.contour
    let contour := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let proc := (terminalSystem).proc contourKind
    contour.RunsTo contourParams reply (contour.start contourParams, none) x out →
    proc.RunsTo actual oracle (proc.start actual, none)
      (word, x, memory) (.inr out.1, word, out.2, memory) := by
  intro actual contourParams contour proc run
  let contourInput := encWalkParameters_contour_budget ep
    (budget_id (enc := etp) (.refl _))
  let core := contour.comap WalkParameters.contour contourInput
  have registers := run.mapState (mapped := fun q (s : ℕ × ℕ × C) =>
    (reply q s.2.1).map id (s.1, ·, s.2.2)) (fun y => (word, y, memory)) (fun _ _ => rfl)
  have mapped := RawProc.RunsTo.mapAnswers (encB' := etb) (encR' := etb) (p := core)
    (c := (core.start actual, none)) (oracle' := fun q => oracle (.inr (.inl q)))
    (oracle := fun q (s : ℕ × ℕ × C) => (reply q s.2.1).map id (fun y => (s.1, y, s.2.2)))
    (decode := Sum.elim (fun _ => none) some) (encode := Sum.inr)
    (hdecode := sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))
    (hencode := budget_sumInr (budget_id (.refl _)))
    (registers.comap (x' := actual) contourInput) (by
      rintro q ⟨w, y, mem⟩
      rw [hanswer]
      exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInr (budget_sumInl (snd _ _))) mapped

/-- The tally returns a count saturated at one past the column capacity and
restores the target and catalytic registers. Its elementary replies are the
transitions of the walk contour for the reconstructed row. -/
theorem walkEvaluator_tally_runsTo (waiting : List (terminalSystem).Frame) (a : α)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (word target : ℕ) (memory : C) :
    let root := terminalRoot waiting a
    let graph := walkGraph p rounds N root capacity keep exposed motion F a
    let count := (graph.marks true (walkSinkHeight p rounds N root)
      (target, .node (.complete []))).length
    let params := (terminalSystem).par ((.inr (.inr .tally), waiting), a)
    let proc := (terminalSystem).proc contourKind
    (∀ q w x mem, oracle (.inr (.inl q)) (w, x, mem) =
      (walkGraphReply p rounds N root capacity keep exposed motion F a q x).map Sum.inr
        (fun y => (w, y, mem))) →
    proc.RunsTo params oracle (proc.start params, none)
      (word, target, memory) (.inr (some (.inl (min (K + 1) count))), word, target, memory) := by
  intro root graph count params proc reply
  have raw := walkContour_tally_runsTo p rounds N depth F a capacity keep exposed motion
    hN hdepth params.contour.1 target
  exact walkEvaluator_contour_runsTo ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall
    ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth .tally waiting a
    (walkGraphReply p rounds N root capacity keep exposed motion F a) oracle reply
    word target memory _ raw

/-- Charge the suspended contour and its tagged move request together,
including the incoming command, controller kind and stack delimiter. -/
theorem walkEvaluator_contour_charge :
    let systemHere := terminalSystem
    let proc := systemHere.proc contourKind
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List systemHere.Frame} {a : α}
      {f : proc.Z} {q : WalkRequest K},
      let req : WalkCall Q K := .inr (.inr cmd)
      let ask : WalkCall Q K := .inr (.inl q)
      let clock := TerminalFrame.stackClock p rounds N (terminalRoot waiting a) []
      proc.Saves (systemHere.par ((req, waiting), a)) f ask →
      (systemHere.encFrame (req, some ⟨contourKind, f⟩)).length + 1 +
          2 * (etq ask).length ≤
        2 * (etq req).length + 2 * Nat.card systemHere.κ + 66 +
          8 * (encNat (cmd.cap + 1)).length + C * (clock + 1) := by
  intro systemHere proc
  let _ := systemHere.finite
  obtain ⟨A, hA⟩ := walkSaved_charge (m := m) p rounds N capacity K F.dIn hN
  refine ⟨2 * A, ?_⟩
  intro cmd waiting a f q req ask clock hsave
  let root := terminalRoot waiting a
  change ∃ r, (walkControl p rounds N root capacity F.dIn).Saves
    (WalkLegal p rounds N root capacity F.dIn) cmd.cap f r ∧ ask = .inr (.inl r) at hsave
  obtain ⟨r, hr, tag⟩ := hsave
  have move : q = r := Sum.inl.inj (Sum.inr.inj tag)
  subst r
  have group : root.ValidGroup := (replayRoot_valid rounds depth _).2.1
  have bounds := hA group hr
  have frame := systemHere.length_encFrame_some req contourKind f
  have kind : ((encFinite systemHere.κ) contourKind).length ≤ Nat.card systemHere.κ :=
    (length_encFinite_lt (α := systemHere.κ) contourKind).le
  have fs : (proc.enc f).length = (encWalkContour K f).length := rfl
  have child : (etq ask).length = (encWalkRequest K q).length + 2 := rfl
  rw [fs] at frame
  rw [frame, child, Nat.mul_assoc]
  change (encWalkContour K f).length + (encWalkRequest K q).length ≤
    29 + 4 * (encNat (cmd.cap + 1)).length + A * (clock + 1) at bounds
  omega

/-- The wrapper calls a walk traversal from a checked moving product callback. -/
def walkProductKind (undo : Option (Fin K)) : (terminalSystem).κ := by
  exact Sum.inr (.product undo)

local notation "productKindHere" =>
  walkProductKind ordinary replayContext hreplayContext motionSite hmotionSite ordinalCall
    hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

/-- Both moving phases enter the wrapper. The return token distinguishes undo
from the first move and remains in the incoming request. -/
theorem walkEvaluator_product_kind (undo : Option (Fin K)) :
    (terminalSystem).kind (.inl (productCall (undo.elim .left .undo))) =
      some (productKindHere undo) := by
  cases undo <;> rfl

/-- Inspect the first shared-evaluator step of a moving callback. The result
exposes the child command but erases the bookkeeping frame of the caller. -/
theorem walkEvaluator_product_dispatch (undo : Option (Fin K))
    (waiting : List (terminalSystem).Frame) (a : α) (live : ℕ × ℕ × C) :
    let entry : WalkCall Q K := .inl (productCall (undo.elim .left .undo))
    let projected := walkProjection (m := m) ordinary ordinalCall
      (.inr (.inl .idle)) (waiting.map Prod.fst)
    let ordinaryPar := ordinary.par (((productCall (undo.elim .left .undo)), projected.2), a)
    let view := ((terminalSystem).body (((((entry, none), none), waiting), live), a)).1
    view.map (fun (_, req) => req.1) id =
      (productRowInput p rounds N depth (undo.elim .left .undo) (motionSite ordinaryPar)).elim
        (.inr (.inl (productReply (.inr (.inl false)))))
        (fun child => .inl (.inr (.inr (childContourCommand child)))) := by
  intro entry projected ordinaryPar view
  unfold view
  rw [(terminalSystem).body_proc_of_kind
    (walkEvaluator_product_kind ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        undo)]
  have replay : ((terminalSystem).par ((entry, waiting), a)).motionSite =
      motionSite ordinaryPar := by
    cases undo <;> rfl
  let rejected : StackReply B K ⊕ Option (ℕ ⊕ WalkState K) :=
    .inl (productReply (.inr (.inl false)))
  have next : ((terminalSystem).proc (productKindHere undo)).again
      ((terminalSystem).par ((entry, waiting), a)) none none =
      (if (productContourAt p rounds N depth undo ((terminalSystem).par
            ((entry, waiting), a)).motionSite).isSome then
        .inl ((), .inr (.inr ((productContourAt p rounds N depth undo ((terminalSystem).par
          ((entry, waiting), a)).motionSite).getD .tally)))
      else .inr rejected) := by rfl
  simp only [Option.bind_none]
  rw [next, replay]
  unfold productContourAt
  cases productRowInput p rounds N depth (undo.elim .left .undo) (motionSite ordinaryPar) <;> rfl

/-- A moving product callback issues exactly one traversal of the checked child.
It rejects absent or zero-clock children without changing the shared registers. -/
theorem walkEvaluator_product_runsTo (undo : Option (Fin K))
    (waiting : List (terminalSystem).Frame) (a : α)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (live : ℕ × ℕ × C) :
    let entry : WalkCall Q K := .inl (productCall (undo.elim .left .undo))
    let params := (terminalSystem).par ((entry, waiting), a)
    let proc := (terminalSystem).proc (productKindHere undo)
    let answer := (productRowInput p rounds N depth (undo.elim .left .undo) params.motionSite).elim
      (.inl (productReply (.inr (.inl false))), live) fun child =>
        (oracle (.inr (.inr (childContourCommand child))) live).map (walkProductReply undo) id
    proc.RunsTo params oracle (proc.start params, none) live answer := by
  intro entry params proc answer
  let body := walkProductProc (m := m) (eq := eq) (eb := eb) p rounds N depth undo hN hdepth
  let site := params.motionSite
  let reader := encWalkParameters_motionSite_budget ep (budget_id (enc := etp) (.refl _))
  have raw := (body.runsTo_raw site oracle live).comap (x' := params) reader
  suffices (body.script site).run oracle live = answer by rwa [this] at raw
  unfold body walkProductProc
  rw [Proc.run_guard]
  cases h : productRowInput p rounds N depth (undo.elim .left .undo) site with
  | none => simp [answer, site, productContourAt, h]
  | some child =>
    simp only [productContourAt, h, Option.map_some, Option.isSome_some, ↓reduceIte,
      Option.getD_some, Proc.run_ask]
    simp only [answer, ← show site = params.motionSite from rfl, h, Option.elim_some,
      Prod.map, id_eq]

/-- The actual traversal sees the checked child's row when ordinary replay
interprets the product's scope. Its unary clock is strictly smaller than the
owner's, in either motion direction. -/
theorem walkEvaluator_product_child_root (undo : Option (Fin K))
    (owner : Context m) (q : Query K) (child : PairedChild m K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (z : Option (Σ k, ((terminalSystem).proc k).Z))
    (checked : productRowInput p rounds N depth (undo.elim .left .undo)
      (some (owner, q)) = some child) :
    let call : Call Q K := productCall (undo.elim .left .undo)
    let projected := walkProjection (m := m) ordinary ordinalCall
      (.inr (.inl .idle)) (waiting.map Prod.fst)
    let par := (terminalSystem).par
      ((.inr (.inr (childContourCommand child)), (.inl call, z) :: waiting), a)
    replayContext (ordinary.par ((.inr (.inl .nop), (call, none) :: projected.2), a)) =
        (productScopeRequests K m q).foldr
          (fun request row => Context.step p rounds N row request) owner →
    par.contour = (child.context, childContourCommand child) ∧
      terminalRoot ((.inl call, z) :: waiting) a = child.context ∧
      0 < child.row.clock ∧ child.row.clock < TerminalFrame.stackClock p rounds N owner [] := by
  intro call projected par replay
  have hc := (Option.filter_eq_some_iff.mp (by simpa only [productRowInput,
    Option.isSome_some, ↓reduceIte] using checked)).1
  obtain ⟨env, group, kind⟩ := pairedSite_child_valid p rounds N depth hN hdepth hc
  have scope := replay.trans (pairedSite_child_scope K p rounds N depth owner q hc)
  have raw : par.contour = (child.context, childContourCommand child) := by
    change (replayContext (ordinary.par ((.inr (.inl .nop), (call, none) :: projected.2), a)),
      childContourCommand child) = _
    rw [scope]
  have clock := productRowInput_clock p rounds N depth (undo.elim .left .undo) owner q checked
  refine ⟨raw, ?_, clock⟩
  change replayRoot rounds depth
      (replayContext (ordinary.par ((.inr (.inl .nop), (call, none) :: projected.2), a))) = _
  rw [scope, replayRoot_of_valid rounds depth env group kind]

/-- The guarded product call's child traversal returns the result of the
clock-recursive row motion. The ordinal and elementary motion replies are
specified by the walk contour, and both catalytic registers are preserved. -/
theorem walkEvaluator_product_child_runsTo (undo : Option (Fin K))
    (owner : Context m) (q : Query K) (child : PairedChild m K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (z : Option (Σ k, ((terminalSystem).proc k).Z))
    (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : Context m → ℕ → Fin K → Bool) (initial : RowCallData m → Context m)
    (initialEq : initial child.row = child.context)
    (checked : productRowInput p rounds N depth (undo.elim .left .undo)
      (some (owner, q)) = some child)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (word x : ℕ) (memory : C) :
    let call : Call Q K := productCall (undo.elim .left .undo)
    let projected := walkProjection (m := m) ordinary ordinalCall
      (.inr (.inl .idle)) (waiting.map Prod.fst)
    let trail := (.inl call, z) :: waiting
    let cmd := childContourCommand child
    let replaySystem := (terminalSystem).withRequestTrace
    let par := replaySystem.par ((.inr (.inr cmd), trail), a)
    let proc := replaySystem.proc contourKind
    let paired := walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
      hN hdepth initial
    let reply := walkGraphReply p rounds N child.context capacity keep (exposed child.context)
      paired F a
    let result := walkMotionAnswer child.forward x
      (paired.move child.row child.forward child.port x)
    replayContext (ordinary.par ((.inr (.inl .nop), (call, none) :: projected.2), a)) =
        (productScopeRequests K m q).foldr
          (fun request row => Context.step p rounds N row request) owner →
    (∀ request w y mem, oracle (.inr (.inl request)) (w, y, mem) =
      (reply request y).map Sum.inr (fun target => (w, target, mem))) →
    proc.RunsTo par oracle (proc.start par, none)
      (word, x, memory) (.inr result.1, word, result.2, memory) := by
  intro call projected trail cmd replaySystem par proc paired reply result replay answers
  obtain ⟨raw, root, positive, _⟩ :=
    walkEvaluator_product_child_root ordinary replayContext hreplayContext motionSite
      hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN
        hdepth
      undo owner q child waiting a z checked replay
  have normalized : replayRoot rounds depth (initial child.row) = child.context := by
    change replayRoot rounds depth par.1.contour.1 = child.context at root
    have rawContext : par.1.contour.1 = child.context := congrArg Prod.fst raw
    exact (congrArg (replayRoot rounds depth) (initialEq.trans rawContext.symm)).trans root
  have bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial child.row))
      [] ≤ child.row.clock := by
    rw [normalized, PairedChild.context_clock]
  have run := walkRecursivePairedRowMotion_runsTo p rounds N depth F a capacity keep exposed
    hN hdepth initial child.row positive bound child.forward child.port x
  let controller := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
  let args : Context m × ContourCommand K := (initial child.row, cmd)
  change controller.RunsTo args
    (walkGraphReply p rounds N (replayRoot rounds depth (initial child.row)) capacity keep
      (exposed (replayRoot rounds depth (initial child.row))) paired F a)
      (controller.start args, none) x result at run
  rw [normalized, show args = par.1.contour from (congrArg (·, cmd) initialEq).trans raw.symm]
    at run
  have native := walkEvaluator_contour_runsTo ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN
      hdepth
    cmd trail a reply oracle answers word x memory result run
  exact (terminalSystem).withRequestTrace_runsTo native

/-- The product wrapper's suspended frame contains only finite tags. The caller
can charge it to the positive clock decrease at the verified lower-row call. -/
theorem walkEvaluator_product_charge :
    let evaluator := terminalSystem
    ∃ B : ℕ, ∀ {undo : Option (Fin K)} {params : WalkParameters Par m K}
      {z : (evaluator.proc (productKindHere undo)).Z} {q : WalkCall Q K},
      let entry : WalkCall Q K := .inl (productCall (undo.elim .left .undo))
      (evaluator.proc (productKindHere undo)).Saves params z q →
      ∃ child, productRowInput p rounds N depth (undo.elim .left .undo) params.motionSite =
          some child ∧ q = .inr (.inr (childContourCommand child)) ∧
        (evaluator.encFrame (entry, some ⟨productKindHere undo, z⟩)).length + 1 +
          2 * (etq q).length ≤ B := by
  intro evaluator
  let _ := evaluator.finite
  refine ⟨2 * Nat.card evaluator.κ + 2 * Nat.card (Callback K) +
    2 * Nat.card (ContourCommand K) + 14, ?_⟩
  intro undo params z q entry h
  change (if (productContourAt p rounds N depth undo params.motionSite).isSome then
    q = .inr (.inr ((productContourAt p rounds N depth undo params.motionSite).getD .tally))
    else False) at h
  cases hc : productRowInput p rounds N depth (undo.elim .left .undo) params.motionSite with
  | none => simp [productContourAt, hc] at h
  | some child =>
    simp only [productContourAt, hc, Option.map_some, Option.isSome_some, ↓reduceIte,
      Option.getD_some] at h
    refine ⟨child, rfl, h, ?_⟩
    let cmd := childContourCommand child
    let request := Callback.product (undo.elim .left .undo)
    let callbackKind := productKindHere undo
    have kind : ((encFinite evaluator.κ) callbackKind).length ≤ Nat.card evaluator.κ :=
      (length_encFinite_lt _).le
    have inLen : ((encFinite (Callback K)) request).length ≤ Nat.card (Callback K) :=
      (length_encFinite_lt _).le
    have outLen : ((encFinite (ContourCommand K)) cmd).length ≤ Nat.card (ContourCommand K) :=
      (length_encFinite_lt _).le
    rw [h, evaluator.length_encFrame_some]
    change 2 * (((encFinite (Callback K)) request).length + 3) +
      2 * ((encFinite evaluator.κ) callbackKind).length + 0 + 3 + 1 +
      2 * (((encFinite (ContourCommand K)) cmd).length + 2) ≤ _
    omega

/-- The guarded query, paired phase and recursive callback are on one stack.
Charge all three saved frames and the child request against the guarded request
and a constant depending on the ordinary controller's finite phase bounds. -/
theorem walkEvaluator_guarded_product_charge (guardKind pairedKind : ordinary.κ) (G D : ℕ)
    (guardCharge : ∀ {q : Query K} {traceFrames : List ordinary.Frame} {a : α}
      {z : (ordinary.proc guardKind).Z} {phase : Callback K},
      (ordinary.proc guardKind).Saves (ordinary.par ((.inr (.inl q), traceFrames), a))
        z (.inr (.inr phase)) →
      (ordinary.encFrame (.inr (.inl q), some ⟨guardKind, z⟩)).length + 1 +
          2 * (er (.inr (.inr phase))).length ≤ 2 * (er (.inr (.inl q))).length + G)
    (pairedCharge : ∀ {params : Par} {z : (ordinary.proc pairedKind).Z}
      (undo : Bool) {tag : ProductVisit.Request K},
      (ordinary.proc pairedKind).Saves params z (productCall tag) →
      (ordinary.encFrame (.inr (.inr (if undo then .undo else .move)),
        some ⟨pairedKind, z⟩)).length + 1 + 2 * (er (productCall tag)).length ≤ D) :
    let P := terminalSystem
    ∃ B : ℕ, ∀ {q : Query K} {undo : Option (Fin K)} {a : α}
      {waiting : List P.Frame} {zg : (P.proc (liftedKind guardKind)).Z}
      {zm : (P.proc (liftedKind pairedKind)).Z} {zp : (P.proc (productKindHere undo)).Z}
      {childReq : WalkCall Q K} (rollback : Bool),
      let entry : WalkCall Q K := .inl (.inr (.inl q))
      let phase : WalkCall Q K := .inl (.inr (.inr (if rollback then .undo else .move)))
      let product : WalkCall Q K := .inl (productCall (undo.elim .left .undo))
      let fg : P.Frame := (entry, some ⟨liftedKind guardKind, zg⟩)
      let fm : P.Frame := (phase, some ⟨liftedKind pairedKind, zm⟩)
      let fp : P.Frame := (product, some ⟨productKindHere undo, zp⟩)
      let productPar := P.par ((product, fm :: fg :: waiting), a)
      (P.proc (liftedKind guardKind)).Saves (P.par ((entry, waiting), a)) zg phase →
      (P.proc (liftedKind pairedKind)).Saves (P.par ((phase, fg :: waiting), a)) zm product →
      (P.proc (productKindHere undo)).Saves productPar zp childReq →
      ∃ child, productRowInput p rounds N depth (undo.elim .left .undo)
          productPar.motionSite = some child ∧
        childReq = .inr (.inr (childContourCommand child)) ∧
        (P.encFrame fg).length + (P.encFrame fm).length + (P.encFrame fp).length + 3 +
            2 * (etq childReq).length ≤ 2 * (etq entry).length + B := by
  intro P
  obtain ⟨B, charge⟩ := walkEvaluator_product_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
      depth F
        hN hdepth
  let frame := walkEvaluator_lifted_frame_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
      depth F
        hN hdepth
  let saves := walkEvaluator_lifted_saves ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
      depth F
        hN hdepth
  refine ⟨G + D + B + 4 * Nat.card P.κ + 4, ?_⟩
  intro q undo a waiting zg zm zp childReq rollback entry phase product fg fm fp productPar hg hm hp
  obtain ⟨nextG, gSaved, gTag⟩ := (saves guardKind _ zg phase).mp hg
  obtain ⟨nextM, mSaved, mTag⟩ := (saves pairedKind _ zm product).mp hm
  have gReq : nextG = .inr (.inr (if rollback then .undo else .move)) :=
    (Sum.inl.inj gTag).symm
  have mReq : nextM = productCall (undo.elim .left .undo) := (Sum.inl.inj mTag).symm
  subst nextG
  subst nextM
  let frames := (walkProjection (m := m) ordinary ordinalCall
    entry (waiting.map Prod.fst)).2
  have guarded := guardCharge (traceFrames := frames) gSaved
  have paired := pairedCharge rollback mSaved
  obtain ⟨child, checked, request, lower⟩ := charge (undo := undo) hp
  refine ⟨child, checked, request, ?_⟩
  have liftedG := frame guardKind (.inr (.inl q)) zg
  have liftedM := frame pairedKind (.inr (.inr (if rollback then .undo else .move))) zm
  change (P.encFrame fg).length ≤
    (ordinary.encFrame (.inr (.inl q), some ⟨guardKind, zg⟩)).length +
      2 * Nat.card P.κ + 2 at liftedG
  change (P.encFrame fm).length ≤
    (ordinary.encFrame (.inr (.inr (if rollback then .undo else .move)),
      some ⟨pairedKind, zm⟩)).length + 2 * Nat.card P.κ + 2 at liftedM
  change (P.encFrame fp).length + 1 + 2 * (etq childReq).length ≤ B at lower
  have entryLen : (etq entry).length = (er (.inr (.inl q))).length + 1 := rfl
  omega

/-- A suspended product call in the request-trace evaluator replays the
checked child context. The strict clock drop pays for its saved frame,
delimiter and the child's request credit. -/
theorem walkEvaluator_product_replay_charge :
    let P := terminalSystem
    let replay := P.withRequestTrace
    ∃ A : ℕ, ∀ (undo : Option (Fin K)) (a : α) (owner : Context m) (q : Query K)
      (waiting : List P.Frame)
      (z : (P.proc (productKindHere undo)).Z) (childReq : WalkCall Q K),
      let call : Call Q K := productCall (undo.elim .left .undo)
      let entry : WalkCall Q K := .inl call
      let parent := replay.par ((entry, waiting), a)
      let childPar := P.replayRequest a parent childReq
      let projected := walkProjection (m := m) ordinary ordinalCall
        (.inr (.inl .idle)) (waiting.map Prod.fst)
      parent.1.motionSite = some (owner, q) →
      (replay.proc (productKindHere undo)).Saves parent z childReq →
      replayContext (ordinary.par ((.inr (.inl .nop), (call, none) :: projected.2), a)) =
          (productScopeRequests K m q).foldr
            (fun request row => Context.step p rounds N row request) owner →
      ∃ child, childReq = .inr (.inr (childContourCommand child)) ∧
        childPar.1.contour = (child.context, childContourCommand child) ∧
        0 < child.row.clock ∧ child.row.clock < TerminalFrame.stackClock p rounds N owner [] ∧
        (replay.encFrame (entry, some ⟨productKindHere undo, z⟩)).length + 1 +
            (A * child.row.clock + 2 * (etq childReq).length) ≤
          A * TerminalFrame.stackClock p rounds N owner [] + 2 * (etq entry).length := by
  intro P replay
  obtain ⟨A, charge⟩ := walkEvaluator_product_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
      depth F
        hN hdepth
  refine ⟨A, ?_⟩
  intro undo a owner q waiting z childReq call entry parent childPar projected site saves scope
  have native : (P.proc (productKindHere undo)).Saves parent.1 z childReq := saves
  obtain ⟨child, checked, request, size⟩ := charge (undo := undo) native
  rw [site] at checked
  let frame : P.Frame := (entry, some ⟨productKindHere undo, z⟩)
  obtain ⟨raw, _, positive, drop⟩ :=
    walkEvaluator_product_child_root ordinary replayContext hreplayContext motionSite
      hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN
        hdepth
      undo owner q child waiting a frame.2 checked scope
  have parameters := walkEvaluator_replay_cons ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
      depth F
        hN hdepth
    a childReq frame waiting
  have selected : childPar.1.contour = (child.context, childContourCommand child) := by
    change replay.par ((childReq, frame :: waiting), a) = childPar at parameters
    rw [← parameters, request]
    exact raw
  refine ⟨child, request, selected, positive, drop, ?_⟩
  have released := Nat.mul_le_mul_left A (Nat.succ_le_iff.mpr drop)
  rw [Nat.mul_succ] at released
  change (P.encFrame frame).length + 1 + 2 * (etq childReq).length ≤ A at size
  change (P.encFrame frame).length + 1 + (A * child.row.clock + 2 * (etq childReq).length) ≤ _
  omega

/-- A contour suspended at a selector request and the selector suspended at a source motion,
including a no-op between selector phases, fit in one linear reserve at the root clock. A motion
other than the no-op is made at a forward step of a walk state, or at a backward request from a
selected entered record. -/
theorem walkEvaluator_selection_motion_charge :
    let P := terminalSystem
    let contour := P.proc contourKind
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {request : WalkRequest K} {direction : Bool} {f : contour.Z}
      {z : (P.proc (selectorKind direction)).Z} {q : Query K},
      let entry : WalkCall Q K := .inr (.inr cmd)
      let ask : WalkCall Q K := .inr (.inl request)
      let motion : WalkCall Q K := .inl (.inr (.inl q))
      let frame : P.Frame := (entry, some ⟨contourKind, f⟩)
      let fs : P.Frame := (ask, some ⟨selectorKind direction, z⟩)
      let root := terminalRoot waiting a
      P.kind ask = some (selectorKind direction) →
      contour.Saves (P.par ((entry, waiting), a)) f ask →
      (P.proc (selectorKind direction)).Saves (P.par ((ask, frame :: waiting), a)) z motion →
      ((P.encFrame frame).length + (P.encFrame fs).length + 2 + 2 * (etq motion).length ≤
        2 * (etq entry).length + C * ((root.query.getD ⟨0, 0, 0⟩).budget + 1)) ∧
      (q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i))) ∧
      (q ≠ .nop → (direction = true ∧ ∃ k lag o, request = .step (.walk k lag o)) ∨
        (direction = false ∧ ∃ r older t o,
          request = .back (.node (.select (.entered r older))) (.walk t o))) := by
  intro P contour
  let _ := P.finite
  obtain ⟨E, hE⟩ := walkEvaluator_contour_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
      depth F
    hN hdepth
  obtain ⟨Fw, hF⟩ := walkForward_root_charge (m := m) (K := K) p rounds N capacity ordinalCall
    hrowCall ordinalReply hrowReply expose F.dIn
  obtain ⟨Bw, hB⟩ := walkBackward_root_charge (m := m) (K := K) p rounds N capacity ordinalCall
    hrowCall ordinalReply hrowReply expose F.dIn
  let fixed := 4 * Nat.card P.κ + 80 + 8 * (encNat (K + 2)).length
  refine ⟨E + (Fw + Bw) + fixed, ?_⟩
  intro cmd waiting a req direction f z q entry ask motion frame fs root _ hc hs
  let clock := (root.query.getD ⟨0, 0, 0⟩).budget
  have group : root.ValidGroup := (replayRoot_valid rounds depth _).2.1
  have charged := hE hc
  change (P.encFrame frame).length + 1 + 2 * (etq ask).length ≤
    2 * (etq entry).length + 2 * Nat.card P.κ + 66 +
      8 * (encNat (cmd.cap + 1)).length + E * (TerminalFrame.stackClock p rounds N root [] + 1)
    at charged
  rw [TerminalFrame.stackClock_nil] at charged
  have cap : (encNat (cmd.cap + 1)).length ≤ (encNat (K + 2)).length := by
    apply Turing.MultiTapeTM.length_encNat_mono
    cases cmd <;> simp [ContourCommand.cap]
  change ∃ r, (walkControl p rounds N root capacity F.dIn).Saves
    (WalkLegal p rounds N root capacity F.dIn) cmd.cap f r ∧ ask = .inr (.inl r) at hc
  obtain ⟨r, hr, tag⟩ := hc
  obtain rfl : req = r := Sum.inl.inj (Sum.inr.inj tag)
  have selKind : (encFinite P.κ (selectorKind direction)).length ≤ Nat.card P.κ :=
    (length_encFinite_lt (α := P.κ) (selectorKind direction)).le
  -- The selector's size, query shape and route.
  obtain ⟨size, shape, route⟩ : ((P.proc (selectorKind direction)).enc z).length +
        2 * (encQuery K q).length + 1 ≤ (Fw + Bw) * (clock + 1) ∧
      (q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i))) ∧
      (q ≠ .nop → (direction = true ∧ ∃ k lag o, req = .step (.walk k lag o)) ∨
        (direction = false ∧ ∃ r older t o,
          req = .back (.node (.select (.entered r older))) (.walk t o))) := by
    cases direction
    · obtain ⟨call, step, tag⟩ := hs
      obtain rfl : call = sourceCall q := (Sum.inl.inj tag).symm
      change (walkBackwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall
        ordinalReply hrowReply expose).Saves (walkInverseAt p rounds N root req) z (sourceCall q)
        at step
      obtain ⟨bound, shape, route⟩ := hB group hr step
      refine ⟨bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), shape,
        fun moving => .inr ⟨rfl, route moving⟩⟩
    · obtain ⟨call, step, tag⟩ := hs
      obtain rfl : call = sourceCall q := (Sum.inl.inj tag).symm
      change (walkForwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall
        ordinalReply hrowReply expose).Saves (walkForwardAt p rounds N root req) z (sourceCall q)
        at step
      obtain ⟨bound, shape, route⟩ := hF group hr step
      exact ⟨bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), shape,
        fun _ => .inl ⟨rfl, route⟩⟩
  refine ⟨?_, shape, route⟩
  have selector : (P.encFrame fs).length + 1 + 2 * (etq motion).length ≤
      2 * (etq ask).length + 2 * Nat.card P.κ + 9 + (Fw + Bw) * (clock + 1) := by
    change (P.encFrame (ask, some ⟨selectorKind direction, z⟩)).length + 1 +
      2 * ((encQuery K q).length + 3) ≤ _
    rw [P.length_encFrame_some]
    omega
  have const : fixed ≤ fixed * (clock + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos clock)
  change _ ≤ 2 * (etq entry).length + (E + (Fw + Bw) + fixed) * (clock + 1)
  rw [Nat.add_mul, Nat.add_mul]
  change _ ≤ _ + E * (clock + 1) at charged
  have hfix : fixed = 4 * Nat.card P.κ + 80 + 8 * (encNat (K + 2)).length := rfl
  omega

/-- A contour at a forward step of a walk state and its suspended selector fit within the clock
released by the selected product child. The walked lag and ordinal are paid by the slack of the
entered descriptor's group, which the child's first read releases. -/
theorem walkEvaluator_forward_motion_charge :
    let P := terminalSystem
    let contour := P.proc contourKind
    let selector := P.proc (selectorKind true)
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {k : State K} {lag o : ℕ} {f : contour.Z} {z : selector.Z} {q : Query K}
      {tag : ProductVisit.Request K} {child : PairedChild m K},
      let entry : WalkCall Q K := .inr (.inr cmd)
      let ask : WalkCall Q K := .inr (.inl (.step (.walk k lag o)))
      let motion : WalkCall Q K := .inl (.inr (.inl q))
      let frame : P.Frame := (entry, some ⟨contourKind, f⟩)
      let root := terminalRoot waiting a
      contour.Saves (P.par ((entry, waiting), a)) f ask →
      selector.Saves (P.par ((ask, frame :: waiting), a)) z motion →
      productRowInput p rounds N depth tag (some (root, q)) = some child →
      (P.encFrame frame).length + 1 +
          ((P.encFrame (ask, some ⟨selectorKind true, z⟩)).length +
            1 + 2 * (etq motion).length) +
          C * child.row.clock ≤
        2 * (etq entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P contour selector
  let _ := P.finite
  obtain ⟨A, hA⟩ := walkForwardSaved_charge (m := m) (K := K) p rounds N capacity F.dIn hN
  obtain ⟨B, hB⟩ := walkForward_motion_charge (m := m) (K := K) p N capacity ordinalCall
    hrowCall ordinalReply hrowReply expose
  obtain ⟨D, hD⟩ := pairedSite_child_slack_charge (m := m) p rounds N depth K
  obtain ⟨T, hT⟩ := selectionQuery_charge (m := m) (K := K) p rounds N
  let G := 4 * Nat.card P.κ + 60 + 4 * (encNat (K + 2)).length
  refine ⟨(A + B + G) * D, ?_⟩
  intro cmd waiting a k lag o f z q tag child entry ask motion frame root hc hs lower
  have group : root.ValidGroup := (replayRoot_valid rounds depth _).2.1
  have lowered := (Option.filter_eq_some_iff.mp lower).1
  obtain ⟨addr, f0, older, owner, row, address, drop, howner, hrow, pays⟩ := hD group lowered
  -- The selector enters a selected descriptor of the walked group on the ready trail.
  obtain ⟨call, step, tagged⟩ := hs
  obtain rfl : call = sourceCall q := (Sum.inl.inj tagged).symm
  change (walkForwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall ordinalReply
    hrowReply expose).Saves (some ⟨k, k.selectionQuery p rounds N root, some (lag, o)⟩) z
    (sourceCall q) at step
  have valid : ∀ qk ∈ k.selectionQuery p rounds N root,
      qk.producingGroup < groups qk.budget := by
    intro qk hqk
    obtain ⟨_, _, _, _, hb, hp, hgroup, _⟩ := hT group (Option.mem_def.mp hqk)
    rw [hb, hp]
    exact hgroup
  obtain ⟨lag', o', hp, selected, found, size, addressed, _⟩ := hB valid step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
  dsimp only at size found addressed
  obtain ⟨fsel, rfl, trail⟩ := addressed address
  rw [drop] at trail
  obtain ⟨hf0, hold⟩ := List.cons.inj trail
  subst f0
  subst older
  obtain ⟨qk, hq, hl, member⟩ := found fsel rfl
  obtain ⟨owner', row', howner', hrow', hb, hpg, _⟩ := hT group hq
  rw [howner] at howner'
  obtain rfl := Option.some.inj howner'
  rw [hrow] at hrow'
  obtain rfl := Option.some.inj hrow'
  have slack : (k.selectionQuery p rounds N root).elim 0
      (fun qk => Cslib.RowCompression.dyadicSlack (groups qk.budget)
        (qk.producingGroup - lag)) = fsel.slack row.query := by
    rw [hq, Option.elim_some, hb, hpg, TerminalFrame.slack, hl]
  rw [slack] at size
  have below : lag ≤ row.query.producingGroup :=
    hl ▸ hpg ▸ (TerminalFrame.mem_candidates.mp member).1
  -- The contour frame fits the ready trail and the same slack.
  change ∃ r, (walkControl p rounds N root capacity F.dIn).Saves
    (WalkLegal p rounds N root capacity F.dIn) cmd.cap f r ∧ ask = .inr (.inl r) at hc
  obtain ⟨r, hr, tagr⟩ := hc
  obtain rfl : r = .step (.walk k lag o) := (Sum.inl.inj (Sum.inr.inj tagr)).symm
  have framed := hA group hr howner hrow below
  have hsl : fsel.slack row.query = Cslib.RowCompression.dyadicSlack (groups row.query.budget)
      (row.query.producingGroup - lag) := by
    rw [TerminalFrame.slack, hl]
  rw [← hsl] at framed
  have cap : (encNat (cmd.cap + 1)).length ≤ (encNat (K + 2)).length := by
    apply Turing.MultiTapeTM.length_encNat_mono
    cases cmd <;> simp [ContourCommand.cap]
  -- Collect both frames against the released clock.
  let bits := (encList encTerminalFrame (fsel :: k.records.map SourceRecord.terminal)).length
  have older : (encList encTerminalFrame (k.records.map SourceRecord.terminal)).length ≤ bits := by
    simp only [bits, encList_cons, List.length_append, length_frame]
    omega
  have selBits : (encList encTerminalFrame
      ((some fsel).toList ++ k.records.map SourceRecord.terminal)).length = bits := rfl
  rw [selBits] at size
  have kinds : (encFinite P.κ contourKind).length + (encFinite P.κ (selectorKind true)).length ≤
      2 * Nat.card P.κ := by
    have := (length_encFinite_lt (α := P.κ) contourKind).le
    have := (length_encFinite_lt (α := P.κ) (selectorKind true)).le
    omega
  let X := bits + fsel.slack row.query + 1
  have hX : X = bits + fsel.slack row.query + 1 := rfl
  have hbits : bits =
      (encList encTerminalFrame (fsel :: k.records.map SourceRecord.terminal)).length := rfl
  replace size : _ ≤ B * X := size
  replace pays : X + D * child.row.clock ≤ D * (root.query.getD ⟨0, 0, 0⟩).budget := pays
  clear slack hsl
  have head : (P.encFrame frame).length + 1 +
      ((P.encFrame (ask, some ⟨selectorKind true, z⟩)).length + 1 + 2 * (etq motion).length) ≤
      2 * (etq entry).length + (A + B + G) * X := by
    have fixed : G ≤ G * X := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have mono : A * ((encList encTerminalFrame (k.records.map SourceRecord.terminal)).length +
        fsel.slack row.query + 1) ≤ A * X :=
      Nat.mul_le_mul_left A (by omega)
    rw [P.length_encFrame_some, P.length_encFrame_some]
    change 2 * (etq entry).length + 2 * (encFinite P.κ contourKind).length +
        (encWalkContour K f).length + 3 + 1 +
        (2 * ((encWalkRequest K (.step (.walk k lag o))).length + 2) +
          2 * (encFinite P.κ (selectorKind true)).length +
          ((walkForwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall ordinalReply
            hrowReply expose).enc z).length + 3 + 1 + 2 * ((encQuery K q).length + 3)) ≤ _
    have hG : G = 4 * Nat.card P.κ + 60 + 4 * (encNat (K + 2)).length := rfl
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have paid := Nat.mul_le_mul_left (A + B + G) pays
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at paid
  omega

/-- A contour at a backward request from a selected entered record and its suspended selector
fit within the clock released by the checked product child. The walk guesses are paid by the
slack of the record's group, which the child's first read releases. -/
theorem walkEvaluator_backward_motion_charge :
    let P := terminalSystem
    let contour := P.proc contourKind
    let selector := P.proc (selectorKind false)
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {record : SourceRecord K} {older : List (SourceRecord K)} {token : Option (Fin K)}
      {o : ℕ} {f : contour.Z} {z : selector.Z} {q : Query K}
      {tag : ProductVisit.Request K} {child : PairedChild m K},
      let entry : WalkCall Q K := .inr (.inr cmd)
      let request : WalkRequest K :=
        .back (.node (.select (.entered record older))) (.walk token o)
      let ask : WalkCall Q K := .inr (.inl request)
      let motion : WalkCall Q K := .inl (.inr (.inl q))
      let frame : P.Frame := (entry, some ⟨contourKind, f⟩)
      let root := terminalRoot waiting a
      contour.Saves (P.par ((entry, waiting), a)) f ask →
      selector.Saves (P.par ((ask, frame :: waiting), a)) z motion →
      productRowInput p rounds N depth tag (some (root, q)) = some child →
      (P.encFrame frame).length + 1 +
          ((P.encFrame (ask, some ⟨selectorKind false, z⟩)).length +
            1 + 2 * (etq motion).length) +
          C * child.row.clock ≤
        2 * (etq entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P contour selector
  let _ := P.finite
  obtain ⟨A, hA⟩ := walkBackwardSaved_charge (m := m) (K := K) p rounds N capacity F.dIn
  obtain ⟨B, hB⟩ := walkBackward_motion_charge (m := m) (K := K) p N capacity ordinalCall
    hrowCall ordinalReply hrowReply expose
  obtain ⟨D, hD⟩ := pairedSite_child_slack_charge (m := m) p rounds N depth K
  let G := 4 * Nat.card P.κ + 60 + 4 * (encNat (K + 2)).length
  refine ⟨(A + B + G) * D, ?_⟩
  intro cmd waiting a record older token o f z q tag child entry request ask motion frame root
    hc hs lower
  have group : root.ValidGroup := (replayRoot_valid rounds depth _).2.1
  have lowered := (Option.filter_eq_some_iff.mp lower).1
  obtain ⟨addr, f0, older0, owner, row, address, drop, howner, hrow, pays⟩ := hD group lowered
  -- The selector returns through or replays the selected record.
  obtain ⟨call, step, tagged⟩ := hs
  obtain rfl : call = sourceCall q := (Sum.inl.inj tagged).symm
  change (walkBackwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall ordinalReply
    hrowReply expose).Saves (walkInverseAt p rounds N root request) z (sourceCall q) at step
  cases hpar : walkInverseAt p rounds N root request with
  | none =>
    rw [hpar] at step
    exact step.elim
  | some par =>
  rw [hpar] at step
  obtain ⟨size, addressed, _⟩ := hB step
  obtain ⟨r, hr, trail⟩ := addressed address
  obtain ⟨older', t', o', hreq, hrecs⟩ := walkInverseAt_record p rounds N hpar hr
  simp only [request, WalkRequest.back.injEq, WalkState.node.injEq,
    TerminalState.select.injEq, State.entered.injEq, WalkIndex.walk.injEq] at hreq
  obtain ⟨⟨h1, h2⟩, -⟩ := hreq
  subst h1 h2
  rw [hr, Option.elim_some, hrecs] at size
  rw [drop, hrecs, List.map_cons] at trail
  obtain ⟨hf0, hold⟩ := List.cons.inj trail
  subst f0
  subst older0
  -- The contour frame fits the record's trail and its group slack.
  change ∃ r, (walkControl p rounds N root capacity F.dIn).Saves
    (WalkLegal p rounds N root capacity F.dIn) cmd.cap f r ∧ ask = .inr (.inl r) at hc
  obtain ⟨r', hr', tagr⟩ := hc
  obtain rfl : r' = request := (Sum.inl.inj (Sum.inr.inj tagr)).symm
  have framed := hA group hr' howner hrow
  have cap : (encNat (cmd.cap + 1)).length ≤ (encNat (K + 2)).length := by
    apply Turing.MultiTapeTM.length_encNat_mono
    cases cmd <;> simp [ContourCommand.cap]
  let bits := (encList encTerminalFrame ((record :: older).map SourceRecord.terminal)).length
  have kinds : (encFinite P.κ contourKind).length + (encFinite P.κ (selectorKind false)).length ≤
      2 * Nat.card P.κ := by
    have := (length_encFinite_lt (α := P.κ) contourKind).le
    have := (length_encFinite_lt (α := P.κ) (selectorKind false)).le
    omega
  let X := bits + record.terminal.slack row.query + 1
  replace framed : (encWalkContour K f).length + 2 * (encWalkRequest K request).length ≤
      36 + 4 * (encNat (cmd.cap + 1)).length + A * X := framed
  replace pays : X + D * child.row.clock ≤ D * (root.query.getD ⟨0, 0, 0⟩).budget := pays
  have head : (P.encFrame frame).length + 1 +
      ((P.encFrame (ask, some ⟨selectorKind false, z⟩)).length + 1 + 2 * (etq motion).length) ≤
      2 * (etq entry).length + (A + B + G) * X := by
    have fixed : G ≤ G * X := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have mono : B * (bits + 1) ≤ B * X := Nat.mul_le_mul_left B (by dsimp only [X]; omega)
    change _ ≤ B * (bits + 1) at size
    rw [P.length_encFrame_some, P.length_encFrame_some]
    change 2 * (etq entry).length + 2 * (encFinite P.κ contourKind).length +
        (encWalkContour K f).length + 3 + 1 +
        (2 * ((encWalkRequest K request).length + 2) +
          2 * (encFinite P.κ (selectorKind false)).length +
          ((walkBackwardOnStack (m := m) (K := K) p N capacity ordinalCall hrowCall ordinalReply
            hrowReply expose).enc z).length + 3 + 1 + 2 * ((encQuery K q).length + 3)) ≤ _
    have hG : G = 4 * Nat.card P.κ + 60 + 4 * (encNat (K + 2)).length := rfl
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have paid := Nat.mul_le_mul_left (A + B + G) pays
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at paid
  omega

/-- The selected product's clock drop pays for the contour and selector, as
well as the fixed extra cost of the guarded callback chain. Inverse rollback
uses the forward edge of the same selected row. -/
private theorem walkEvaluator_selection_product_charge (B : ℕ) :
    let P := terminalSystem
    let contour := P.proc contourKind
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {request : WalkRequest K} {forward rollback : Bool} {f : contour.Z}
      {z : (P.proc (selectorKind forward)).Z} {q : Query K}
      {undo : Option (Fin K)} {child : PairedChild m K} {tailCost : ℕ},
      let entry : WalkCall Q K := .inr (.inr cmd)
      let ask : WalkCall Q K := .inr (.inl request)
      let motion : WalkCall Q K := .inl (.inr (.inl q))
      let frame : P.Frame := (entry, some ⟨contourKind, f⟩)
      let selector : P.Frame := (ask, some ⟨selectorKind forward, z⟩)
      let root := terminalRoot waiting a
      ((forward = true ∧ ∃ k lag o, request = .step (.walk k lag o)) ∨
        (forward = false ∧ ∃ record older token o,
          request = .back (.node (.select (.entered record older))) (.walk token o))) →
      contour.Saves (P.par ((entry, waiting), a)) f ask →
      (P.proc (selectorKind forward)).Saves (P.par ((ask, frame :: waiting), a)) z motion →
      productRowInput p rounds N depth (undo.elim .left .undo)
        ((motionQuery q (if rollback then .undo else .move)).map (root, ·)) = some child →
      tailCost ≤ 2 * (etq motion).length + B →
      (P.encFrame frame).length + (P.encFrame selector).length + 2 + tailCost +
          C * child.row.clock ≤
        2 * (etq entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P contour
  obtain ⟨A, payForward⟩ := walkEvaluator_forward_motion_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth
  obtain ⟨D, payBackward⟩ := walkEvaluator_backward_motion_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth
  refine ⟨A + D + B, ?_⟩
  intro cmd waiting a req forward rollback f z q undo child tailCost entry ask motion frame
    selector root route contourSaved selectorSaved checked tailPaid
  obtain ⟨tag, selected, hselected, row, _, drop⟩ :=
    productRowInput_guarded_row p rounds N depth root q undo rollback
      (replayRoot_valid rounds depth _).2.1 checked
  let rootClock := (root.query.getD ⟨0, 0, 0⟩).budget
  have pay (lower other : ℕ)
      (head : (P.encFrame frame).length + 1 +
          ((P.encFrame selector).length + 1 + 2 * (etq motion).length) +
            lower * selected.row.clock ≤ 2 * (etq entry).length + lower * rootClock) :
      (P.encFrame frame).length + (P.encFrame selector).length + 2 + tailCost +
          (lower + other + B) * child.row.clock ≤
        2 * (etq entry).length + (lower + other + B) * rootClock := by
    have slack := Nat.mul_le_mul_left (other + B) (Nat.succ_le_iff.mpr drop)
    rw [row] at head
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul] at slack
    change other * child.row.clock + B * child.row.clock + (other + B) ≤
      other * rootClock + B * rootClock at slack
    simp only [Nat.add_mul]
    omega
  rcases route with ⟨rfl, k, lag, o, rfl⟩ | ⟨rfl, record, older, token, o, rfl⟩
  · exact pay A D (payForward contourSaved selectorSaved hselected)
  · rw [Nat.add_comm A D]
    exact pay D A (payBackward contourSaved selectorSaved hselected)

/-- A checked moving product callback of a selected motion starts a walk traversal of its child.
The contour, the selector, the guarded callback chain and the child request fit in the clock
released by the child. -/
theorem walkEvaluator_contour_product_charge (guardKind pairedKind : ordinary.κ) (G D : ℕ)
    (guardCharge : ∀ {q : Query K} {traceFrames : List ordinary.Frame} {a : α}
      {z : (ordinary.proc guardKind).Z} {phase : Callback K},
      (ordinary.proc guardKind).Saves (ordinary.par ((.inr (.inl q), traceFrames), a))
        z (.inr (.inr phase)) →
      (ordinary.encFrame (.inr (.inl q), some ⟨guardKind, z⟩)).length + 1 +
          2 * (er (.inr (.inr phase))).length ≤ 2 * (er (.inr (.inl q))).length + G)
    (pairedCharge : ∀ {params : Par} {z : (ordinary.proc pairedKind).Z}
      (undo : Bool) {tag : ProductVisit.Request K},
      (ordinary.proc pairedKind).Saves params z (productCall tag) →
      (ordinary.encFrame (.inr (.inr (if undo then .undo else .move)),
        some ⟨pairedKind, z⟩)).length + 1 + 2 * (er (productCall tag)).length ≤ D) :
    let P := terminalSystem
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {request : WalkRequest K} {forward rollback : Bool} {q : Query K}
      {undo : Option (Fin K)} {childReq : WalkCall Q K}
      {f : (P.proc contourKind).Z} {z : (P.proc (selectorKind forward)).Z}
      {zg : (P.proc (liftedKind guardKind)).Z} {zm : (P.proc (liftedKind pairedKind)).Z}
      {zp : (P.proc (productKindHere undo)).Z},
      let entry : WalkCall Q K := .inr (.inr cmd)
      let ask : WalkCall Q K := .inr (.inl request)
      let motion : WalkCall Q K := .inl (.inr (.inl q))
      let phase : WalkCall Q K := .inl (.inr (.inr (if rollback then .undo else .move)))
      let product : WalkCall Q K := .inl (productCall (undo.elim .left .undo))
      let fc : P.Frame := (entry, some ⟨contourKind, f⟩)
      let fs : P.Frame := (ask, some ⟨selectorKind forward, z⟩)
      let fg : P.Frame := (motion, some ⟨liftedKind guardKind, zg⟩)
      let fm : P.Frame := (phase, some ⟨liftedKind pairedKind, zm⟩)
      let fp : P.Frame := (product, some ⟨productKindHere undo, zp⟩)
      let productPar := P.par ((product, fm :: fg :: fs :: fc :: waiting), a)
      let root := terminalRoot waiting a
      ((forward = true ∧ ∃ k lag o, request = .step (.walk k lag o)) ∨
        (forward = false ∧ ∃ r older token o,
          request = .back (.node (.select (.entered r older))) (.walk token o))) →
      (∀ child, productRowInput p rounds N depth (undo.elim .left .undo)
          productPar.motionSite = some child →
        productPar.motionSite = (motionQuery q (if rollback then .undo else .move)).map (root, ·)) →
      (P.proc contourKind).Saves (P.par ((entry, waiting), a)) f ask →
      (P.proc (selectorKind forward)).Saves (P.par ((ask, fc :: waiting), a)) z motion →
      (P.proc (liftedKind guardKind)).Saves (P.par ((motion, fs :: fc :: waiting), a)) zg phase →
      (P.proc (liftedKind pairedKind)).Saves (P.par ((phase, fg :: fs :: fc :: waiting), a))
        zm product →
      (P.proc (productKindHere undo)).Saves productPar zp childReq →
      ∃ child, productRowInput p rounds N depth (undo.elim .left .undo)
          productPar.motionSite = some child ∧
        childReq = .inr (.inr (childContourCommand child)) ∧
        (P.encFrame fc).length + (P.encFrame fs).length + (P.encFrame fg).length +
            (P.encFrame fm).length + (P.encFrame fp).length + 5 +
            2 * (etq childReq).length + C * child.row.clock ≤
          2 * (etq entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P
  obtain ⟨B, payTail⟩ := walkEvaluator_guarded_product_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth guardKind pairedKind G D guardCharge pairedCharge
  obtain ⟨C, payHead⟩ := walkEvaluator_selection_product_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth B
  refine ⟨C, ?_⟩
  intro cmd waiting a req forward rollback q undo childReq f z zg zm zp entry ask motion phase
    product fc fs fg fm fp productPar root route site hc hs hg hm hp
  obtain ⟨child, checked, request, tailPaid⟩ := payTail rollback hg hm hp
  have lower : productRowInput p rounds N depth (undo.elim .left .undo)
      ((motionQuery q (if rollback then .undo else .move)).map (root, ·)) = some child := by
    rw [← site child checked]
    exact checked
  have paid := payHead route hc hs lower tailPaid
  refine ⟨child, checked, request, ?_⟩
  change (P.encFrame fc).length + (P.encFrame fs).length + 2 +
      ((P.encFrame fg).length + (P.encFrame fm).length + (P.encFrame fp).length + 3 +
        2 * (etq childReq).length) + C * child.row.clock ≤
    2 * (etq entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget at paid
  omega

/-- The row query a dispatched walk selector scans is the selection query of the request's ready
state at the evaluator root. -/
theorem walkEvaluator_selector_query (request : WalkRequest K)
    (waiting : List (terminalSystem).Frame) (a : α) (direction : Bool)
    (kind : (terminalSystem).kind (.inr (.inl request)) = some (selectorKind direction)) :
    let root := terminalRoot waiting a
    let par := (terminalSystem).par ((.inr (.inl request), waiting), a)
    (if direction then par.forwardSelector.bind WalkForward.query
      else par.inverseSelector.bind WalkInverse.query) =
      (walkSelectionState request).bind (State.selectionQuery p rounds N root) := by
  intro root par
  change (if walkNeedsSelection request then
    some (Sum.inr (TerminalCallbackKind.selector (walkForwardRoute request))) else none) =
      some (Sum.inr (TerminalCallbackKind.selector direction)) at kind
  by_cases enabled : walkNeedsSelection request = true
  · simp only [enabled, ↓reduceIte, Option.some.injEq, Sum.inr.injEq,
      TerminalCallbackKind.selector.injEq] at kind
    subst direction
    change (if walkForwardRoute request then
      (walkForwardAt p rounds N root request).bind WalkForward.query
      else (walkInverseAt p rounds N root request).bind WalkInverse.query) = _
    have forward : walkForwardAt p rounds N root request = (forwardSite request).map
        fun s => ⟨s.1, s.1.selectionQuery p rounds N root, s.2⟩ := by
      cases request with
      | idle => rfl
      | step s =>
        cases s with
        | walk => rfl
        | node n => cases n <;> rfl
      | back => rfl
    unfold walkForwardRoute walkSelectionState
    cases hf : forwardSite request with
    | some s =>
      rw [forward, hf]
      rfl
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none,
        Option.none_or]
      unfold walkInverseAt
      cases walkInverseSite request <;> rfl
  · simp [enabled] at kind

/-- The ready state of a dispatched walk selector is the request's selection state. -/
theorem walkEvaluator_selector_ready (request : WalkRequest K)
    (waiting : List (terminalSystem).Frame) (a : α) (direction : Bool)
    (kind : (terminalSystem).kind (.inr (.inl request)) = some (selectorKind direction)) :
    let par := (terminalSystem).par ((.inr (.inl request), waiting), a)
    (if direction then par.forwardSelector.map WalkForward.ready
      else par.inverseSelector.map WalkInverse.ready) = walkSelectionState request := by
  intro par
  change (if walkNeedsSelection request then
    some (Sum.inr (TerminalCallbackKind.selector (walkForwardRoute request))) else none) =
      some (Sum.inr (TerminalCallbackKind.selector direction)) at kind
  by_cases enabled : walkNeedsSelection request = true
  · simp only [enabled, ↓reduceIte, Option.some.injEq, Sum.inr.injEq,
      TerminalCallbackKind.selector.injEq] at kind
    subst direction
    let root := terminalRoot waiting a
    change (if walkForwardRoute request then
      (walkForwardAt p rounds N root request).map WalkForward.ready
      else (walkInverseAt p rounds N root request).map WalkInverse.ready) = _
    have forward : walkForwardAt p rounds N root request = (forwardSite request).map
        fun s => ⟨s.1, s.1.selectionQuery p rounds N root, s.2⟩ := by
      cases request with
      | idle => rfl
      | step s =>
        cases s with
        | walk => rfl
        | node n => cases n <;> rfl
      | back => rfl
    unfold walkForwardRoute walkSelectionState
    cases hf : forwardSite request with
    | some s =>
      rw [forward, hf]
      rfl
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none,
        Option.none_or]
      unfold walkInverseAt
      cases walkInverseSite request <;> rfl
  · simp [enabled] at kind

end WalkEvaluator

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
