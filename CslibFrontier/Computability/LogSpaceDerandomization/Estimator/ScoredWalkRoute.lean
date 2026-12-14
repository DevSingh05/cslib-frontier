/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTerminalEvaluator
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Redirect
-- The neutrality of a waiting scored request unfolds the private replay step of the walk
-- projection.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTerminalEvaluator
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases

/-!
# Scored walk requests on the walk evaluator

A scored walk tally (`scoredWalkTallyProc`) poses its motion requests as scored requests over
walk states. This file answers such a request on the walk evaluator `withWalkEvaluator`: an
ordinary request that decodes (`scoredWalkCall`) to the motion branch of a scored walk request
is redirected to a one-call adapter. The adapter sends the decoded
elementary walk request with the walk evaluator's own walk tag, so the walk selectors and the
local leaf answer it unchanged, and it returns the translated reply through the ordinary reply
tag. Every other request keeps its kind in the walk evaluator. The ordinary requests that carry
scored walk requests (`scored`) and the ordinary reply that carries a scored reply (`embed`) are
parameters of the route.

## Main definitions

* `scoredWalkCall`: the walk request of an ordinary request in a scored motion branch.
* `withScoredWalkEvaluator`: the walk evaluator with scored walk requests redirected to the
  adapter.

## Main results

* `scoredWalkEvaluator_kind`: a decoded scored request dispatches to the adapter, and walk
  requests keep their kinds.
* `scoredWalkEvaluator_calls`: a scored request returns the translated reply of its one walk
  call, paying for the adapter's saved frame.
* `scoredWalkEvaluator_selector_calls`: a selector runs above the adapter, with its
  child calls certified on the redirected evaluator.
* `scoredWalkEvaluator_frame_charge`: the saved frame and the tagged walk request cost a
  constant multiple of the scored request.
* `scoredWalkEvaluator_root_neutral`: a waiting scored request does not change the walk root,
  when the ordinary row replay ignores it.
* `scoredWalkEvaluator_local_calls`: a scored request whose walk request is local returns the
  walk-graph reply at the root of its caller.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ContributionStack

variable {m K : ℕ}

namespace ActiveTrail

section ScoredWalkRoute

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
  (scored : Q → Option (ScoreTerminalTour.Request (WalkState K) (WalkIndex K)))
  (hscored : ComputableInSpace scored eq (encOption (encScoredWalkQuery K))
    fun q => (eq q).length)
  (embed : ScoreTerminalTour.Answer (WalkState K) → B)
  (hembed : ComputableInSpace embed (encScoredWalkAnswer K) eb
    fun x => (encScoredWalkAnswer K x).length)

local notation "etq" => encWalkCall eq K
local notation "etb" => encWalkReply eb K
local notation "etp" => encWalkParameters (m := m) (K := K) ep

/-- The walk request of an ordinary request that poses the motion branch of a scored walk
request. Other requests, including the walk evaluator's own walk requests, have none. -/
@[expose] def scoredWalkCall (q : WalkCall Q K) : Option (WalkRequest K) :=
  match q with
  | .inl (.inl q) => (scored q).bind scoredWalkQuery
  | _ => none

include hscored in
/-- Decoding the walk request of a scored request uses linear space. -/
theorem scoredWalkCall_space :
    ComputableInSpace (scoredWalkCall scored) etq (encOption (encWalkRequest K))
      fun q => (etq q).length := by
  have decode := budget_comp_linear (optionElim none (scoredWalkQuery_inSpace K)) hscored
  refine (sumElim (sumElim decode (budget_const none)) (budget_const none)).of_enc_eq ?_
  rintro ((q | q) | q)
  · change encOption (encWalkRequest K) ((scored q).bind scoredWalkQuery) =
      encOption (encWalkRequest K) ((scored q).elim none scoredWalkQuery)
    cases scored q <;> rfl
  all_goals rfl

include hscored hembed in
/-- Redirect the decoded scored requests to the one-call adapter. The adapter receives the
decoded walk request and returns the translated reply under the ordinary reply tag. -/
@[expose] def scoredWalkRedirect : ProcSystem.Redirect etp etq etb :=
  let decoded := scoredWalkCall_space scored hscored
  let pick := budget_optionGetD .idle (budget_comp_linear decoded (fst etq etp))
  let reply := sumElim
    (budget_const (encIn := encStackReply eb K) (encB := encScoredWalkAnswer K) none)
    (scoredWalkAnswer_inSpace K)
  let post := budget_sumInl (encC := encWalkAnswer K)
    (budget_sumInl (encC := encSum encBool (encMotionPayload K))
      (budget_comp_linear hembed
        (budget_comp_linear reply (snd (encPair etq etp) etb))))
  .ask (fun q => (scoredWalkCall scored q).isSome)
    (fun x => .inr (.inl ((scoredWalkCall scored x.1).getD .idle)))
    (fun x => .inl (.inl (embed (x.2.elim (fun _ => none) scoredWalkAnswer))))
    (budget_optionIsSome decoded) (budget_sumInr (budget_sumInl pick)) post

local notation "terminalSystem" =>
  withWalkEvaluator ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

local notation "redirection" => scoredWalkRedirect (ep := ep) (m := m) scored hscored embed hembed

/-- The walk evaluator with the motion branches of scored walk requests answered by the
one-call adapter. Every other request keeps its kind and leaf, and its parameters stand next to
the request. -/
abbrev withScoredWalkEvaluator :
    ProcSystem ea (encPair etq etp) etq etb (encMotionState em) :=
  (terminalSystem).redirect redirection

local notation "scoredSystem" =>
  withScoredWalkEvaluator ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
    scored hscored embed hembed

/-- The kind of the one-call adapter in the redirected walk evaluator. -/
@[expose] def scoredWalkKind : (scoredSystem).κ := by exact Sum.inr ()

local notation "adapterKind" =>
  scoredWalkKind ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
    scored hscored embed hembed

/-- The adapter frame of a scored request: its request, the adapter kind and the empty
adapter state. -/
abbrev scoredWalkFrame (q : WalkCall Q K) : (scoredSystem).Frame :=
  (q, some ⟨adapterKind, by exact ()⟩)

/-- A decoded scored request dispatches to the adapter, while walk requests keep their kinds in
the walk evaluator, so selections reach the walk selectors and local moves the leaf. -/
theorem scoredWalkEvaluator_kind :
    (∀ {q : WalkCall Q K} {r : WalkRequest K}, scoredWalkCall scored q = some r →
      (scoredSystem).kind q = some adapterKind) ∧
    ∀ r : WalkRequest K, (scoredSystem).kind (.inr (.inl r)) =
      ((terminalSystem).kind (.inr (.inl r))).map (by exact Sum.inl) := by
  refine ⟨fun h => ProcSystem.kind_redirect_of_sel (T := terminalSystem) (D := redirection) ?_,
    fun _ => ProcSystem.kind_redirect_of_not_sel (T := terminalSystem) (D := redirection) rfl⟩
  change (scoredWalkCall scored _).isSome = true
  rw [h]
  rfl

/-- The adapter frame stores the scored request and the adapter's kind; the adapter state is
empty. -/
theorem length_scoredWalkFrame (q : WalkCall Q K) :
    let _ := (scoredSystem).finite
    ((scoredSystem).encFrame (scoredWalkFrame ordinary replayContext hreplayContext motionSite
      hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F
      hN hdepth scored hscored embed hembed q)).length =
      2 * (etq q).length + 2 * (encFinite (scoredSystem).κ adapterKind).length + 3 :=
  (scoredSystem).length_encFrame_some q adapterKind _

/-- The adapter frame, its delimiter and the tagged walk request cost a constant multiple of
the scored request. -/
theorem scoredWalkEvaluator_frame_charge :
    ∃ D : ℕ, ∀ {q : WalkCall Q K} {r : WalkRequest K}, scoredWalkCall scored q = some r →
      ((scoredSystem).encFrame (scoredWalkFrame ordinary replayContext hreplayContext
        motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds
        capacity N depth F hN hdepth scored hscored embed hembed q)).length + 1 +
        2 * (etq (.inr (.inl r))).length ≤ D * ((etq q).length + 1) := by
  let P := scoredSystem
  let _ := P.finite
  obtain ⟨E, bound⟩ := (scoredWalkCall_space scored hscored).length_le
  refine ⟨2 * E + 2 * Nat.card P.κ + 10, ?_⟩
  intro q r decoded
  have frame := length_scoredWalkFrame ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F
    hN hdepth scored hscored embed hembed q
  have answer := bound q
  change (encOption (encWalkRequest K) (scoredWalkCall scored q)).length ≤
    E * ((etq q).length + 1) at answer
  rw [decoded, encOption_some, List.length_cons] at answer
  have tag := (length_encFinite_lt (α := P.κ) adapterKind).le
  have child : (etq (.inr (.inl r))).length = (encWalkRequest K r).length + 2 := rfl
  have scale : 2 * Nat.card P.κ ≤ 2 * Nat.card P.κ * ((etq q).length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ = 2 * (etq q).length + 2 * (encFinite P.κ adapterKind).length + 3 at frame
  change (P.encFrame _).length + 1 + 2 * (etq (.inr (.inl r))).length ≤ _
  rw [frame, child, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
  omega

/-- Realize a scored adapter on a forwarding layer. The decoded walk call
runs above the actual translated adapter frame. -/
theorem scoredWalkEvaluator_calls {RPar RReq : Type} {erp : RPar ↪ List Bool}
    {erq : RReq ↪ List Bool}
    {U : ProcSystem ea erp erq etb (encMotionState em)}
    (lift : (scoredSystem).Forwarding U) {q : WalkCall Q K} {r : WalkRequest K}
    (admitted : lift.admits q) (decoded : scoredWalkCall scored q = some r)
    (waiting : List U.Frame) (a : α) (s t : ℕ × ℕ × C)
    (answer : Option (ℕ ⊕ WalkState K)) (W fuel : ℕ)
    (AnswerOk : StackReply B K ⊕ Option (ℕ ⊕ WalkState K) → Prop) :
    let frame := scoredWalkFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      scored hscored embed hembed q
    let result : StackReply B K ⊕ Option (ℕ ⊕ WalkState K) :=
      .inl (.inl (embed (scoredWalkAnswer answer)))
    (U.encFrame (lift.frame (q, none))).length ≤ W →
    (U.encFrame (lift.frame frame)).length ≤ W →
    (encMotionState em s).length ≤ W → (encMotionState em t).length ≤ W → AnswerOk result →
    Calls U.body U.encFrame (encMotionState em) a W (lift.frame frame :: waiting)
      ((lift.frame (.inr (.inl r), none), none), s) fuel (.inr answer, t) AnswerOk →
    Calls U.body U.encFrame (encMotionState em) a W waiting ((lift.frame (q, none), none), s)
      ((U.encFrame (lift.frame frame)).length + 1 + fuel) (result, t) AnswerOk := by
  intro frame result hentry hframe hs ht hok hchild
  have selected : (redirection).sel q = true := by
    change (scoredWalkCall scored q).isSome = true
    rw [decoded]
    rfl
  have target : (scoredWalkCall scored q).getD .idle = r := by
    rw [decoded]
    rfl
  have run := lift.calls_redirect_ask (T := terminalSystem) (D := redirection)
    rfl a waiting q selected admitted none s (.inr answer, t) W fuel AnswerOk
  apply run hentry hframe hs ht hok
  change Calls U.body U.encFrame (encMotionState em) a W (lift.frame frame :: waiting)
    ((lift.frame (.inr (.inl ((scoredWalkCall scored q).getD .idle)), none), none), s)
    fuel (.inr answer, t) AnswerOk
  rw [target]
  exact hchild


/-- **A waiting scored request is neutral in the walk root.** Above an ordinary caller, the
scored request only adds its own ordinary request to the replayed history, so the walk root of
its walk call is that of its caller when the ordinary row replay ignores the request. -/
theorem scoredWalkEvaluator_root_neutral (q caller : Q)
    (zq zc : Option (Σ k, ((scoredSystem).proc k).Z)) (waiting : List (scoredSystem).Frame)
    (a : α)
    (ignore : ∀ frames : List ordinary.Frame,
      replayContext (ordinary.par ((.inr (.inl .nop), (.inl q, none) :: frames), a)) =
        replayContext (ordinary.par ((.inr (.inl .nop), frames), a))) :
    walkEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite ordinalCall
        hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        ((terminalSystem).eraseFrames ((.inl (.inl q), zq) :: (.inl (.inl caller), zc) ::
          waiting)) a =
      walkEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite ordinalCall
        hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        ((terminalSystem).eraseFrames ((.inl (.inl caller), zc) :: waiting)) a := by
  simp only [walkEvaluatorRoot, ProcSystem.eraseFrames, List.map_cons, List.map_map,
    walkProjection, List.foldr_cons, walkReplayStep, List.nil_append]
  exact congrArg (replayRoot rounds depth) (ignore _)

/-- A scored request whose walk move needs no selection executes the local
walk leaf on the forwarded stack and restores the word and catalytic state. -/
theorem scoredWalkEvaluator_local_calls {RPar RReq : Type} {erp : RPar ↪ List Bool}
    {erq : RReq ↪ List Bool}
    {U : ProcSystem ea erp erq etb (encMotionState em)}
    (lift : (scoredSystem).Forwarding U) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K) {q caller : Q}
    {r : WalkRequest K} (decoded : (scored q).bind scoredWalkQuery = some r)
    (isLocal : walkNeedsSelection r = false) (zc : Option (Σ k, ((scoredSystem).proc k).Z))
    (waiting : List U.Frame) (a : α) (word x : ℕ) (memory : C) (W : ℕ)
    (ignore : ∀ frames : List ordinary.Frame,
      replayContext (ordinary.par ((.inr (.inl .nop), (.inl q, none) :: frames), a)) =
        replayContext (ordinary.par ((.inr (.inl .nop), frames), a)))
    (AnswerOk : (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) → Prop) :
    let P := scoredSystem
    let entry : WalkCall Q K := .inl (.inl q)
    let target : WalkCall Q K := .inr (.inl r)
    let callerFrame : P.Frame := (.inl (.inl caller), zc)
    let frame := scoredWalkFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      scored hscored embed hembed entry
    let root := walkEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      ((terminalSystem).eraseFrames (callerFrame :: lift.waiting waiting)) a
    let reply := walkGraphReply p rounds N root capacity keep exposed motion F a r x
    lift.admits entry → lift.admits target →
    (U.encFrame (lift.frame (entry, none))).length ≤ W →
    (U.encFrame (lift.frame frame)).length ≤ W →
    (U.encFrame (lift.frame (target, none))).length ≤ W →
    (encMotionState em (word, x, memory)).length ≤ W →
    (encMotionState em (word, reply.2, memory)).length ≤ W →
    AnswerOk (.inr reply.1) → AnswerOk (.inl (.inl (embed (scoredWalkAnswer reply.1)))) →
    Calls U.body U.encFrame (encMotionState em) a W (lift.frame callerFrame :: waiting)
      ((lift.frame (entry, none), none), (word, x, memory))
      ((U.encFrame (lift.frame frame)).length + 1)
      (.inl (.inl (embed (scoredWalkAnswer reply.1))), (word, reply.2, memory)) AnswerOk := by
  intro P entry target callerFrame frame root reply admitted childAdmitted
    hentry hframe hchild hs ht childOk outOk
  let sourceAbove := frame :: callerFrame :: lift.waiting waiting
  let above := lift.frame frame :: lift.frame callerFrame :: waiting
  obtain ⟨leafKind, leaf⟩ := walkEvaluator_local ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
    depth F hN hdepth keep exposed motion r ((terminalSystem).eraseFrames sourceAbove) a
    word x memory isLocal
  have neutral := scoredWalkEvaluator_root_neutral ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
    depth F hN hdepth scored hscored embed hembed q caller frame.2 zc
    (lift.waiting waiting) a ignore
  rw [neutral] at leaf
  have closed : P.kind target = none := by
    rw [ProcSystem.kind_redirect_of_not_sel (q := target) (T := terminalSystem)
      (D := redirection) rfl, leafKind]
    rfl
  have projection : (terminalSystem).eraseFrames (lift.waiting above) =
      (terminalSystem).eraseFrames sourceAbove := by
    change (terminalSystem).eraseFrames (lift.waiting
      (lift.frame frame :: lift.frame callerFrame :: waiting)) = _
    rw [lift.push, lift.push]
    rfl
  have leafAt : P.leaf (((target, lift.waiting above), word, x, memory), a) =
      (.inr reply.1, word, reply.2, memory) := by
    change (terminalSystem).leaf (((target, (terminalSystem).eraseFrames
      (lift.waiting above)), word, x, memory), a) = _
    rw [projection]
    exact leaf
  have step := lift.step a above ((target, none), none) (word, x, memory) childAdmitted
  rw [P.body_leaf_of_kind closed, leafAt] at step
  have walkCall : Calls U.body U.encFrame (encMotionState em) a W above
      ((lift.frame (target, none), none), (word, x, memory)) 0
      (.inr reply.1, word, reply.2, memory) AnswerOk := .ret step hchild hs childOk
  have routed := scoredWalkEvaluator_calls ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
    depth F hN hdepth scored hscored embed hembed lift admitted
    (show scoredWalkCall scored entry = some r from decoded)
    (lift.frame callerFrame :: waiting) a _ _ reply.1 W 0 AnswerOk
    hentry hframe hs ht outOk walkCall
  rw [Nat.add_zero] at routed
  exact routed


/-- The scored selector's suspension and its product callback fit in the slack released
by the selected child. The bound also covers the encoded walk request so the tally can
charge its own frame and the adapter using the same clock drop. -/
theorem scoredWalkEvaluator_selector_motion_charge (cap : ℕ) :
    let P := scoredSystem
    let T := terminalSystem
    let lift := T.redirectForwarding redirection
    ∃ A D : ℕ, ∀ {q : WalkCall Q K} {r : WalkRequest K} {forward : Bool}
      {waiting : List P.Frame} {a : α} {f : Tour.Frame (WalkState K) (WalkIndex K)}
      {z : (T.proc (walkSelectorKind ordinary replayContext hreplayContext motionSite hmotionSite
        ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        forward)).Z} {source : Query K}
      {tag : ProductVisit.Request K} {child : PairedChild m K},
      let adapter := scoredWalkFrame ordinary replayContext hreplayContext motionSite hmotionSite
        ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        scored hscored embed hembed q
      let projected := lift.waiting (adapter :: waiting)
      let root := walkEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite
        ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        projected a
      let kind := walkSelectorKind ordinary replayContext hreplayContext motionSite hmotionSite
        ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
        forward
      let entry : WalkCall Q K := .inr (.inl r)
      let motion : WalkCall Q K := .inl (.inr (.inl source))
      let saved : T.Frame := (entry, some ⟨kind, z⟩)
      ((forward = true ∧ ∃ k lag o, r = .step (.walk k lag o)) ∨
        (forward = false ∧ ∃ record older token o,
          r = .back (.node (.select (.entered record older))) (.walk token o))) →
      (walkControl p rounds N root capacity F.dIn).Saves
        (WalkLegal p rounds N root capacity F.dIn) cap f r →
      (T.proc kind).Saves (T.par ((entry, projected), a)) z motion →
      productRowInput p rounds N depth tag (some (root, source)) = some child →
      ∃ released : ℕ, 0 < released ∧
        (P.encFrame (lift.frame saved)).length + 1 + (P.encFrame (motion, none)).length +
          2 * (encWalkRequest K r).length ≤ A * released ∧
        released + D * child.row.clock ≤ D * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P T lift
  let _ := T.finite
  obtain ⟨A, D, charge⟩ := walkEvaluator_selector_motion_slack ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose
    p rounds capacity N depth F hN hdepth
  let constant := 4 * (encNat (cap + 1)).length + 2
  let bound := A + constant
  refine ⟨(2 * lift.factor + 1) * bound, D, ?_⟩
  intro q r forward waiting a f z source tag child adapter projected root kind entry motion saved
    route control step lower
  obtain ⟨released, positive, cost, clock⟩ := charge route control step lower
  change (encWalkContour K f).length + (T.encFrame saved).length + 1 + 2 * (etq motion).length ≤
    4 * (encNat (cap + 1)).length + A * released at cost
  let budget := bound * released
  have fixed := Nat.le_mul_of_pos_right constant positive
  have room : (T.encFrame saved).length + 1 + 2 * (etq motion).length + 2 ≤ budget := by
    change 4 * (encNat (cap + 1)).length + 2 ≤ constant * released at fixed
    dsimp only [budget, bound]
    rw [Nat.add_mul]
    omega
  have savedRoom := (lift.charge saved).trans (Nat.mul_le_mul_left lift.factor
    (show (T.encFrame saved).length + 1 ≤ budget by omega))
  have length : (T.encFrame (motion, none)).length + 1 = 2 * (etq motion).length + 2 := by
    simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil, Nat.add_zero]
  have motionRoom := (lift.charge (motion, none)).trans (Nat.mul_le_mul_left lift.factor
    (show (T.encFrame (motion, none)).length + 1 ≤ budget by omega))
  rw [show lift.frame (motion, none) = (motion, none) from
    ProcSystem.redirectForwarding_frame_none (D := redirection) motion] at motionRoom
  have savedLength := T.length_encFrame_some entry kind z
  change (T.encFrame saved).length = 2 * ((encWalkRequest K r).length + 2) +
    2 * (encFinite T.κ kind).length + ((T.proc kind).enc z).length + 3 at savedLength
  change (P.encFrame (lift.frame saved)).length + 1 ≤ lift.factor * budget at savedRoom
  change (P.encFrame (motion, none)).length + 1 ≤ lift.factor * budget at motionRoom
  refine ⟨released, positive, ?_, clock⟩
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  change _ ≤ 2 * (lift.factor * budget) + budget
  omega

/-- A scored move that requires selection runs the walk selector above its suspended
adapter. The selector's row and motion requests are certified on the redirected stack. -/
theorem scoredWalkEvaluator_selector_calls {RPar RReq : Type} {erp : RPar ↪ List Bool}
    {erq : RReq ↪ List Bool} {U : ProcSystem ea erp erq etb (encMotionState em)}
    (lift : (scoredSystem).Forwarding U) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K)
    {q : WalkCall Q K} {r : WalkRequest K}
    (decoded : scoredWalkCall scored q = some r) (selected : walkNeedsSelection r = true)
    (waiting : List U.Frame) (a : α) (word x : ℕ) (memory : C) (W fuel : ℕ)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : WalkCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ WalkState K)) × ℕ × ℕ × C)
    (Inv : ℕ × ℕ × C → Prop)
    (AnswerOk : StackReply B K ⊕ Option (ℕ ⊕ WalkState K) → Prop) :
    let adapter := scoredWalkFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      scored hscored embed hembed q
    let above := lift.frame adapter :: waiting
    let redirect := lift.comp ((terminalSystem).redirectForwarding redirection)
    let projected := redirect.waiting above
    let root := walkEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      projected a
    let entry : WalkCall Q K := .inr (.inl r)
    let k := walkSelectorKind ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      (walkForwardRoute r)
    let proc := (terminalSystem).proc k
    let params := (terminalSystem).par ((entry, projected), a)
    let out := walkGraphReply p rounds N root capacity keep exposed motion F a r x
    (∀ q' live, oracle (.inl q') live = (reply q' live).map Sum.inl id) →
    (∀ q' live, reply (.inr (.inl q')) live =
      sourceStackOracle (Q := Q) (B := B)
        (transitionReply (SourceTour.graph p rounds N root motion.left motion.back F a))
        (.inr (.inl q')) live) →
    (∀ k', walkSelectionState r = some k' → ∀ lag cursor,
      WalkLookup p rounds N root capacity keep ordinalCall ordinalReply reply k' lag word
        cursor memory) →
    (∀ k', walkSelectionState r = some k' → ∀ cursor,
      WalkExposure p rounds N root exposed ordinalCall ordinalReply expose reply k' word
        cursor memory) →
    lift.admits q → redirect.admits entry →
    (U.encFrame (lift.frame (q, none))).length ≤ W →
    (U.encFrame (lift.frame adapter)).length ≤ W →
    (U.encFrame (redirect.frame (entry, none))).length ≤ W →
    (∀ s, Inv s → (encMotionState em s).length ≤ W) →
    Inv (word, x, memory) → Inv (word, out.2, memory) →
    AnswerOk (.inr out.1) → AnswerOk (.inl (.inl (embed (scoredWalkAnswer out.1)))) →
    (∀ z child live, proc.Saves params z child → Inv live →
      let saved := redirect.frame (entry, some ⟨k, z⟩)
      (U.encFrame saved).length ≤ W ∧ Inv (oracle child live).2 ∧
        ∃ remaining, (U.encFrame saved).length + 1 + remaining ≤ fuel ∧
          Calls U.body U.encFrame (encMotionState em) a W (saved :: above)
            ((redirect.frame (child, none), none), live) remaining (oracle child live) AnswerOk) →
    Calls U.body U.encFrame (encMotionState em) a W waiting
      ((lift.frame (q, none), none), (word, x, memory))
      ((U.encFrame (lift.frame adapter)).length + 1 + fuel)
      (.inl (.inl (embed (scoredWalkAnswer out.1))), word, out.2, memory) AnswerOk := by
  intro adapter above redirect projected root entry k proc params out answers moves lookup
    exposure admitted selectedAdmitted hentry hadapter hwalk room live restored answerOk scoredOk
    children
  have kind := walkEvaluator_selector_kind ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F
    hN hdepth r selected
  have run := walkEvaluator_selector_graph_runsTo ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F
    hN hdepth r (walkForwardRoute r) projected a keep exposed motion reply oracle word x memory
    kind answers moves lookup exposure
  have forwarded := redirect.calls_raw a above (q := entry) (k := k)
    (Inv := Inv) (AnswerOk := AnswerOk) selectedAdmitted kind run hwalk room children live answerOk
  apply scoredWalkEvaluator_calls ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
    scored hscored embed hembed lift admitted decoded waiting a _ _ out.1 W fuel AnswerOk
    hentry hadapter (room _ live) (room _ restored) scoredOk
  simpa only [redirect, ProcSystem.Forwarding.comp, Function.comp_apply,
    ProcSystem.redirectForwarding_frame_none] using forwarded

end ScoredWalkRoute

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
