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
is redirected to a one-call adapter (`scoredWalkMotionProc`). The adapter sends the decoded
elementary walk request with the walk evaluator's own walk tag, so the walk selectors and the
local leaf answer it unchanged, and it returns the translated reply through the ordinary reply
tag. Every other request keeps its kind in the walk evaluator. The ordinary requests that carry
scored walk requests (`scored`) and the ordinary reply that carries a scored reply (`embed`) are
parameters of the route.

## Main definitions

* `scoredWalkMotionProc`: the one-call adapter of a scored motion request.
* `scoredWalkCall`: the walk request of an ordinary request in a scored motion branch.
* `withScoredWalkEvaluator`: the walk evaluator with scored walk requests redirected to the
  adapter.

## Main results

* `scoredWalkEvaluator_kind`: a decoded scored request dispatches to the adapter, and walk
  requests keep their kinds.
* `scoredWalkEvaluator_calls`: a scored request returns the translated reply of its one walk
  call, paying for the adapter's saved frame.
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

/-- A scored motion callback issues one elementary walk request. A returned state is tagged
as a scored node, and an ordinary reply is rejected. -/
@[expose] def scoredWalkMotionProc {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool)
    (K : ℕ) :
    Proc (encWalkRequest K) (encWalkCall eq K) (encWalkReply eb K) (encScoredWalkAnswer K) :=
  let reply := sumElim
    (budget_const (encIn := encStackReply eb K) (encB := encScoredWalkAnswer K) none)
    (scoredWalkAnswer_inSpace K)
  Proc.ask (fun q => .inr (.inl q)) (fun x => x.2.elim (fun _ => none) scoredWalkAnswer)
    (budget_sumInr (budget_sumInl (budget_id (.refl _))))
    (budget_comp_linear reply (snd (encWalkRequest K) (encWalkReply eb K)))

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
@[expose] def scoredWalkRedirect : ProcSystem.Redirect etp etq etb where
  sel q := (scoredWalkCall scored q).isSome
  proc :=
    let post := budget_sumInl (encC := encWalkAnswer K)
      (budget_sumInl (encC := encSum encBool (encMotionPayload K))
        (budget_comp_linear hembed (snd (encWalkRequest K) (encScoredWalkAnswer K))))
    let pick := budget_optionGetD .idle
      (budget_comp_linear (scoredWalkCall_space scored hscored) (fst etq etp))
    (((scoredWalkMotionProc eq eb K).map (fun x => .inl (.inl (embed x.2))) post).comap
      (fun x => (scoredWalkCall scored x.1).getD .idle) pick).raw
  sel_space := budget_optionIsSome (scoredWalkCall_space scored hscored)

local notation "terminalSystem" =>
  withWalkEvaluator ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth

local notation "redirection" => scoredWalkRedirect scored hscored embed hembed (m := m)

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

/-- **A scored request returns the translated reply of its walk call.** The adapter suspends
above the waiting frames, sends the decoded walk request with the walk tag, and returns the
scored reply of the walk answer under the ordinary reply tag, in the final state of the walk
call. -/
theorem scoredWalkEvaluator_calls {q : WalkCall Q K} {r : WalkRequest K}
    (decoded : scoredWalkCall scored q = some r) (waiting : List (scoredSystem).Frame) (a : α)
    (s t : ℕ × ℕ × C) (answer : Option (ℕ ⊕ WalkState K)) (W fuel : ℕ)
    (AnswerOk : StackReply B K ⊕ Option (ℕ ⊕ WalkState K) → Prop) :
    let P := scoredSystem
    let frame := scoredWalkFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      scored hscored embed hembed q
    let result : StackReply B K ⊕ Option (ℕ ⊕ WalkState K) :=
      .inl (.inl (embed (scoredWalkAnswer answer)))
    (P.encFrame (q, none)).length ≤ W → (P.encFrame frame).length ≤ W →
    (encMotionState em s).length ≤ W → (encMotionState em t).length ≤ W → AnswerOk result →
    Calls P.body P.encFrame (encMotionState em) a W (frame :: waiting)
      (((.inr (.inl r), none), none), s) fuel (.inr answer, t) AnswerOk →
    Calls P.body P.encFrame (encMotionState em) a W waiting (((q, none), none), s)
      ((P.encFrame frame).length + 1 + fuel) (result, t) AnswerOk := by
  intro P frame result hentry hframe hs ht hok hchild
  have kind := (scoredWalkEvaluator_kind ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F
    hN hdepth scored hscored embed hembed).1 decoded
  have hstart : P.body (((((q, none), none), waiting), s), a) =
      (.inl (frame, (.inr (.inl r), none)), s) := by
    rw [P.body_proc_of_kind kind]
    rw [← show (scoredWalkCall scored q).getD .idle = r by rw [decoded]; rfl]
    rfl
  have hreturn : P.body ((((frame, some (.inr answer)), waiting), t), a) = (.inr result, t) := by
    have unit : untag (Z := fun k => (P.proc k).Z) adapterKind ⟨adapterKind, by exact ()⟩ =
        some (by exact ()) := untag_mk _ _
    rw [P.body_proc_of_kind kind, Option.bind_some, unit]
    rfl
  exact .call hstart hentry hs hchild (.ret hreturn hframe ht hok) le_rfl (Nat.zero_le _)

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

/-- **A local scored move on the walk evaluator.** A scored request above an ordinary caller
whose walk request needs no selection is answered by the walk evaluator's leaf at the walk root
of its caller: the adapter returns the scored reply of the walk-graph transition, and the word
and catalytic state are unchanged. -/
theorem scoredWalkEvaluator_local_calls (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K) {q caller : Q}
    {r : WalkRequest K} (decoded : (scored q).bind scoredWalkQuery = some r)
    (isLocal : walkNeedsSelection r = false) (zc : Option (Σ k, ((scoredSystem).proc k).Z))
    (waiting : List (scoredSystem).Frame) (a : α) (word x : ℕ) (memory : C) (W : ℕ)
    (ignore : ∀ frames : List ordinary.Frame,
      replayContext (ordinary.par ((.inr (.inl .nop), (.inl q, none) :: frames), a)) =
        replayContext (ordinary.par ((.inr (.inl .nop), frames), a))) :
    let P := scoredSystem
    let entry : WalkCall Q K := .inl (.inl q)
    let frame := scoredWalkFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      scored hscored embed hembed entry
    let root := walkEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
      ((terminalSystem).eraseFrames ((.inl (.inl caller), zc) :: waiting)) a
    let reply := walkGraphReply p rounds N root capacity keep exposed motion F a r x
    (P.encFrame (entry, none)).length ≤ W → (P.encFrame frame).length ≤ W →
    (P.encFrame (.inr (.inl r), none)).length ≤ W →
    (encMotionState em (word, x, memory)).length ≤ W →
    (encMotionState em (word, reply.2, memory)).length ≤ W →
    Calls P.body P.encFrame (encMotionState em) a W ((.inl (.inl caller), zc) :: waiting)
      (((entry, none), none), (word, x, memory)) ((P.encFrame frame).length + 1)
      (.inl (.inl (embed (scoredWalkAnswer reply.1))), (word, reply.2, memory)) := by
  intro P entry frame root reply hentry hframe hchild hs ht
  let above := frame :: (.inl (.inl caller), zc) :: waiting
  obtain ⟨leafKind, leaf⟩ := walkEvaluator_local ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
    depth F hN hdepth keep exposed motion r ((terminalSystem).eraseFrames above) a word x memory
    isLocal
  have neutral := scoredWalkEvaluator_root_neutral ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N
    depth F hN hdepth scored hscored embed hembed q caller frame.2 zc waiting a ignore
  rw [neutral] at leaf
  have walkCall : Calls P.body P.encFrame (encMotionState em) a W above
      (((.inr (.inl r), none), none), (word, x, memory)) 0 (.inr reply.1, word, reply.2, memory)
      (fun _ => True) := by
    have run := ProcSystem.calls_redirect_leaf (T := terminalSystem) (D := redirection)
      (l := above)
      (a := a) (n := 0) rfl leafKind hchild hs
    rwa [leaf] at run
  exact scoredWalkEvaluator_calls ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply expose p rounds capacity N depth F hN hdepth
    scored hscored embed hembed (show scoredWalkCall scored entry = some r from decoded)
    _ a _ _ reply.1 W 0 (fun _ => True) hentry hframe hs ht trivial walkCall

end ScoredWalkRoute

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
