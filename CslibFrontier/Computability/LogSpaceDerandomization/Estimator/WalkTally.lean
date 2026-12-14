/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkCharge
-- Uses the walk contour's private enumeration lemmas `walkSearch_eq` and `walkIndex_space`.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour

/-!
# The scored tally of the walk contour

The rank pass counts the sources of a score bucket by tallying the scored walk contour: each
marked start of the walk contour, a root port selection, is prefixed by the assembly of its
rounded score word (`ScoreTerminalTour.tour`). This file builds that tally as a raw procedure
whose motion requests are walk-contour requests, answered by the walk evaluator.

## Main definitions

* `scoredWalkQuery`, `scoredWalkAnswer`: the walk request posed by a scored request, and the
  scored reply of a walk answer.
* `scoredWalkTallyProc`: the scored tally of the walk contour, started at the empty completion.
* `nativeWalkBucketCount`: the number of scored marks of the walk contour with a given word.

## Main results

* `scoredWalkQuery_inSpace`, `scoredWalkAnswer_inSpace`: both translations run in linear space.
* `scoredWalkQuery_saved`: a saved scored request decodes to a walk request at a legal walk
  state, and a probe carries one of that state's candidates.
* `scoredWalk_reply`: the scored interpreter answers a decoded request by the walk reply.
* `scoredWalkTally_runsTo`: the tally returns the capped bucket count and restores the word and
  cursor.
* `scoredWalkTally_saved_bounds`: the saved frames, requests and replies of the tally fit the
  root clock and the score precision.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
namespace ActiveTrail

open Cslib.Complexity Cslib.RowCompression Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.StreamArithmetic ContributionStack

variable {m K : ℕ}

section Encoding

theorem walkControl_mark (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (capacity ports : ℕ) :
    (walkControl (K := K) p rounds N root capacity ports).mark = walkMark := by
  funext s
  rcases s with _ | ((_ | _) | _ | _ | _) <;> rfl

private theorem length_walkStart_le (i : Fin K) :
    (encWalkState K (.node (.select (.start i)))).length ≤ 8 * K + 30 := by
  have := length_encFinite_lt i
  simp only [encWalkState_length, encWalkState_tokens, encWalkStateTokenEncoding,
    encTerminalState_length, encTerminalState_tokens, encTerminalStateTokenEncoding,
    encState_length, encState_tokens, encStateTokenEncoding, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum, Sum.elim_inl, Sum.elim_inr]
  simp only [Nat.card_fin] at this
  omega

private theorem scoredWalkQuery_cases
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K}
    (hr : scoredWalkQuery q = some r) :
    (∃ k, q = .step (.motion k) ∧ r = .step k) ∨
      ∃ k i, q = .pre (.motion k) (.motion i) ∧ r = .back k i ∧ walkMark k = false := by
  cases q with
  | nop => cases hr
  | step k =>
    cases k with
    | score k z => cases z <;> cases hr
    | motion k => exact .inl ⟨k, rfl, Option.some.inj hr.symm⟩
  | pre k i =>
    cases k with
    | score k z => cases i <;> cases hr
    | motion k =>
      cases i with
      | attach => cases hr
      | score i => cases hr
      | motion i =>
        cases h : walkMark k
        · exact .inr ⟨k, i, rfl,
            (by simpa only [scoredWalkQuery, ScoreTerminalTour.route, h, Bool.false_eq_true,
              ↓reduceIte, Option.some.injEq] using hr.symm), h⟩
        · simp [scoredWalkQuery, ScoreTerminalTour.route, h] at hr

/-- The scored interpreter answers a decoded walk request by the walk reply, tagging the
returned state and keeping the rounded word. -/
theorem scoredWalk_reply {S : Type} (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (capacity ports : ℕ)
    (motion : Tour S (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K)))
    (hcontrol : motion.toControl = walkControl p rounds N root capacity ports)
    (t : ℕ) (read : WalkState K → S → ℕ → Dig)
    (move : WalkRequest K → S → Option (ℕ ⊕ WalkState K) × S)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (word : ℕ) (x : S)
    {r : WalkRequest K} (hr : scoredWalkQuery q = some r) :
    ScoreTerminalTour.reply motion t read move q (word, x) =
      let (reply, y) := move r x
      (scoredWalkAnswer reply, word, y) := by
  rcases scoredWalkQuery_cases hr with ⟨k, rfl, rfl⟩ | ⟨k, i, rfl, rfl, unmarked⟩
  · rw [ScoreTerminalTour.reply_motion_step]
    have ask : motion.askUp k = .step k := congrArg (fun c => c.askUp k) hcontrol
    have got : motion.gotUp k = Tour.answerNode := congrArg (fun c => c.gotUp k) hcontrol
    dsimp only
    rw [ask, got]
    rcases move (.step k) x with ⟨_, _⟩
    rfl
  · have hmark : motion.mark k = false := by
      rw [hcontrol, walkControl_mark]
      exact unmarked
    rw [ScoreTerminalTour.reply_motion_pre _ _ _ _ _ _ _ _ hmark]
    have ask : motion.ask k i = .back k i := congrArg (fun c => c.ask k i) hcontrol
    have got : motion.got k i = Tour.answerNode := congrArg (fun c => c.got k i) hcontrol
    dsimp only
    rw [ask, got]
    rcases move (.back k i) x with ⟨_, _⟩
    rfl

open ScoreTerminalTour in
private theorem scoredWalkQuery_length_le
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)}
    {r : WalkRequest K} (hr : scoredWalkQuery q = some r) :
    (encScoredWalkQuery K q).length ≤ 16 + 2 * (encWalkRequest K r).length := by
  rcases scoredWalkQuery_cases hr with ⟨k, rfl, rfl⟩ | ⟨k, i, rfl, rfl, _⟩ <;>
    simp only [encScoredWalkQuery, length_encRequest_pre, length_encRequest_step,
      encWalkRequest_length, encWalkRequest_tokens, encWalkRequestTokenEncoding,
      ScoreTerminalTour.encNode_length, ScoreTerminalTour.encNode_tokens,
      ScoreTerminalTour.encNodeTokenEncoding, ScoreTerminalTour.encCandidate_length,
      ScoreTerminalTour.encCandidate_tokens, ScoreTerminalTour.encCandidateTokenEncoding,
      List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum, Sum.elim_inl,
      Sum.elim_inr, length_encPair] <;> omega

open ScoreTerminalTour in
/-- At a motion callback the saved scored frame and its request are bounded by the
decoded walk request and the counter width. -/
theorem scoredWalkQuery_saved_charge {S φ β : Type}
    {m : Tour S (WalkState K) (WalkIndex K) φ β} {t cap : ℕ}
    {read : WalkState K → S → ℕ → Dig} {P : WalkState K → Prop}
    {f : Tour.Frame (ScoreTerminalTour.Node (WalkState K))
      (ScoreTerminalTour.Candidate (WalkIndex K))}
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K}
    (hs : (tour m t read).toControl.Saves (ScoreTerminalTour.Legal m t P) cap f q)
    (hr : scoredWalkQuery q = some r) :
    (ScoreTerminalTour.encFrame (encWalkState K) (encWalkIndex K) f).length +
      (encScoredWalkQuery K q).length + 1 ≤
        55 + 4 * (encNat (cap + 1)).length + 4 * (encWalkRequest K r).length := by
  have act : q ≠ .nop := by rintro rfl; cases hr
  have h := saved_frame_length_le_of_request m t read (encWalkState K) (encWalkIndex K) hs act
  have d := scoredWalkQuery_length_le hr
  unfold encScoredWalkQuery at *
  omega

/-- A saved scored request of the walk tour decodes to a walk request at a legal walk state;
a probe carries one of that state's candidates. -/
theorem scoredWalkQuery_saved (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (capacity : ℕ) (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K) {α : Type} {e : α ↪ List Bool}
    (F : PairedTimeLayerFamily e) (input : α) (t cap : ℕ) (read : WalkState K → ℕ → ℕ → Dig)
    {f : Tour.Frame (ScoreTerminalTour.Node (WalkState K))
      (ScoreTerminalTour.Candidate (WalkIndex K))}
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K} :
    let g := walkGraph p rounds N root capacity keep exposed motion F input
    let P := WalkLegal p rounds N root capacity F.dIn
    (ScoreTerminalTour.tour g t read).toControl.Saves (ScoreTerminalTour.Legal g t P) cap f q →
    scoredWalkQuery q = some r →
    ∃ k, P k ∧ (r = .step k ∨ ∃ i ∈ g.cands k, r = .back k i) := by
  intro g P saved decoded
  rcases scoredWalkQuery_cases decoded with ⟨k, rfl, rfl⟩ | ⟨k, i, rfl, rfl, unmarked⟩
  · have nodeEq : f.node = .motion k := by
      rcases saved.2 with eq | ⟨_, _, eq⟩ | ⟨_, eq⟩
      · cases eq
      · cases eq
      · exact (ScoreTerminalTour.Request.step.inj eq).symm
    have legal := saved.1.node
    rw [nodeEq] at legal
    exact ⟨k, legal, .inl rfl⟩
  · obtain ⟨got, nodeEq⟩ : f.sub = .got (.motion i) ∧ f.node = .motion k := by
      rcases saved.2 with eq | ⟨j, got, eq⟩ | ⟨_, eq⟩
      · cases eq
      · have actual : (ScoreTerminalTour.Request.pre (.motion k) (.motion i) :
            ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) = .pre f.node j := eq
        obtain ⟨nodeEq, indexEq⟩ := ScoreTerminalTour.Request.pre.inj actual
        exact ⟨indexEq.symm ▸ got, nodeEq.symm⟩
      · cases eq
    have legal := saved.1.node
    rw [nodeEq] at legal
    have member := saved.1.sub (.motion i) (.inr got)
    rw [nodeEq] at member
    have hmark : g.mark k = false := by
      change (walkControl p rounds N root capacity F.dIn).mark k = false
      rw [walkControl_mark]
      exact unmarked
    change ScoreTerminalTour.Candidate.motion i ∈
      (if g.mark k then [.attach] else (g.cands k).map ScoreTerminalTour.Candidate.motion)
      at member
    simp only [hmark, Bool.false_eq_true, ↓reduceIte] at member
    obtain ⟨candidate, belongs, eq⟩ := List.mem_map.mp member
    obtain rfl := ScoreTerminalTour.Candidate.motion.inj eq
    exact ⟨k, legal, .inr ⟨candidate, belongs, rfl⟩⟩

/-- A motion request from a scored walk admits a suspension of the plain walk
with the same bounded counters. This lets the selector's plain-walk charge
lemmas use the decoded request. -/
theorem scoredWalkQuery_walkSaved (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (capacity : ℕ) (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K) {α : Type} {e : α ↪ List Bool}
    (F : PairedTimeLayerFamily e) (input : α) (t cap : ℕ) (read : WalkState K → ℕ → ℕ → Dig)
    {f : Tour.Frame (ScoreTerminalTour.Node (WalkState K))
      (ScoreTerminalTour.Candidate (WalkIndex K))}
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K} :
    let g := walkGraph p rounds N root capacity keep exposed motion F input
    let P := WalkLegal p rounds N root capacity F.dIn
    (ScoreTerminalTour.tour g t read).toControl.Saves (ScoreTerminalTour.Legal g t P) cap f q →
    scoredWalkQuery q = some r →
    ∃ frame, (walkControl p rounds N root capacity F.dIn).Saves P cap frame r ∧
      frame.ctr = f.ctr ∧ frame.tok = f.tok := by
  intro g P saved decoded
  obtain ⟨k, legal, rfl | ⟨i, member, rfl⟩⟩ :=
    scoredWalkQuery_saved p rounds N root capacity keep exposed motion F input t cap read
      saved decoded
  · refine ⟨⟨f.ph, f.ctr, f.tok, k, .up⟩, ⟨⟨legal, saved.1.ctr, saved.1.tok, ?_⟩,
      .inr (.inr ⟨rfl, rfl⟩)⟩, rfl, rfl⟩
    rintro j (h | h) <;> cases h
  · refine ⟨⟨f.ph, f.ctr, f.tok, k, .got i⟩, ⟨⟨legal, saved.1.ctr, saved.1.tok, ?_⟩,
      .inr (.inl ⟨i, rfl, rfl⟩)⟩, rfl, rfl⟩
    rintro j (h | h)
    · cases h
    · cases h
      exact member

end Encoding

/-- The number of scored marks of the walk contour at the sink of `cursor` whose start reads
the rounded word `word` at place `place`. -/
@[expose] def nativeWalkBucketCount {α : Type} {ea : α ↪ List Bool} {m K : ℕ}
    (F : PairedTimeLayerFamily ea) (a : α) (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (capacity : ℕ) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K)
    (read : WalkState K → ℕ → ℕ → Dig) (cursor place word : ℕ) : ℕ :=
  let g := walkGraph p rounds N root capacity keep exposed motion F a
  let height := walkSinkHeight p rounds N root + (2 * (place + 5) + 2)
  ((ScoreTerminalTour.tour g place read).marks true height
    ((word, cursor), .motion (.node (.complete [])))).length

section View

variable (p : EstimatorParams) (rounds N capacity : ℕ)

-- The tally procedure reads only the walk control, so it is built before choosing an input,
-- the walk's retention and exposure tests, a motion or a digit reader.
private def scoredWalkMotion (ports : ℕ) (root : Context m) :
    Tour Unit (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K)) where
  toControl := walkControl p rounds N root capacity ports
  step _ := none
  pre _ _ := none

private theorem walkFinal_inSpace (K : ℕ) (root : Context m) (ports : ℕ) :
    ComputableInSpace (walkControl (K := K) p rounds N root capacity ports).final
      (encWalkState K) encBool fun x => (encWalkState K x).length := by
  have empty := budget_isEmpty (budget_id (enc := encPendingSource K) (.refl _))
  refine (budget_comp_linear (optionElim false (budget_comp_linear (optionElim false empty)
    (encTerminalState_complete_field0?_inSpace K))) (encWalkState_node_field0?_inSpace K)
    ).of_enc_eq ?_
  rintro (_ | (_ | _ | _ | records))
  · rfl
  all_goals try rfl
  cases records <;> rfl

private theorem scoredWalkView_inSpace {Par : Type} {encPar : Par ↪ List Bool}
    (ports K depth : ℕ) (init : Par → Context m) (place cap : Par → ℕ)
    (hinit : ComputableInSpace init encPar encContext fun x => (encPar x).length)
    (hscore : ComputableInSpace (fun x => ScoreWordTour.ControlParams.ofPlace (place x) (cap x))
      encPar ScoreWordTour.encControlParams fun x => (encPar x).length)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ t, (init t).ValidEnvironment) (hgroup : ∀ t, (init t).ValidGroup)
    (hkind : ∀ t, ∀ r ∈ (init t).row, r.task.kind.depth rounds ≤ depth) :
    let ef := ScoreTerminalTour.encFrame (encWalkState K) (encWalkIndex K)
    let eb := encScoredWalkAnswer K
    ComputableInSpace (fun (t, f, o) =>
      let motion := scoredWalkMotion p rounds N capacity (K := K) ports (init t)
      (ScoreTerminalTour.tour motion (place t) (fun _ _ _ => zeroDig)).act (cap t) f o)
      (Tour.encViewInput encPar ef eb) (Tour.encViewOutput ef (encScoredWalkQuery K) eb)
      fun x => (Tour.encViewInput encPar ef eb x).length := by
  let motion t := scoredWalkMotion p rounds N capacity (K := K) ports (init t)
  let ctl := walkControl (K := K) p rounds N (default : Context m) capacity ports
  let en := encWalkState K
  let ec := encWalkIndex K
  let ef := encPair encBool en
  let et := encPair encBool (encPair en ec)
  have first := budget_walkSearch p rounds N capacity ports depth
    (budget_comp_linear hinit (fst encPar ef)) (snd encPar ef).fst' (snd encPar ef).snd'
    (budget_const none) hN hdepth (fun x => henv x.1) (fun x => hgroup x.1)
    (fun x => hkind x.1)
  have next := budget_walkSearch p rounds N capacity ports depth
    (budget_comp_linear hinit (fst encPar et)) (snd encPar et).fst' (snd encPar et).snd'.fst'
    (budget_optionSome (snd encPar et).snd'.snd') hN hdepth
    (fun x => henv x.1) (fun x => hgroup x.1) (fun x => hkind x.1)
  have marked : ComputableInSpace ctl.mark en encBool fun x => (en x).length := by
    rw [walkControl_mark]
    exact walkMark_inSpace K
  exact ScoreTerminalTour.view_inSpace motion (fun _ _ _ _ => zeroDig) place cap ctl
    hscore marked (walkFinal_inSpace p rounds N capacity K default ports) (walkIndex_space K)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) first next
    (fun t b k => walkSearch_eq p rounds N (init t) capacity ports hN b k none)
    (fun t b k i => walkSearch_eq p rounds N (init t) capacity ports hN b k (some i))

variable {Par α : Type} {encPar : Par ↪ List Bool} {enc : α ↪ List Bool}
  (F : PairedTimeLayerFamily enc) (a : α) (K depth : ℕ)
  (init : Par → Context m) (read : Par → WalkState K → ℕ → ℕ → Dig) (place cap : Par → ℕ)
  (hinit : ComputableInSpace init encPar encContext fun x => (encPar x).length)
  (hplace : ComputableInSpace place encPar encNat fun x => (encPar x).length)
  (hplaceBound : place ≼ fun x => (encPar x).length)
  (hcap : ComputableInSpace cap encPar encNat fun x => (encPar x).length)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ t, (init t).ValidEnvironment) (hgroup : ∀ t, (init t).ValidGroup)
  (hkind : ∀ t, ∀ r ∈ (init t).row, r.task.kind.depth rounds ≤ depth)

local notation "sink" => WalkState.node (K := K) (TerminalState.complete [])

/-- Start a scored walk tally at the empty completion. Walk motion and digit reads are requests
to the evaluator. The view enumerates candidates using only the number of input ports and the
replayed row context, so the same procedure serves every input, every retention and exposure
test of the walk, every motion and every digit reader. -/
noncomputable def scoredWalkTallyProc (ports : ℕ) :
    RawProc encPar (encScoredWalkQuery K) (encScoredWalkAnswer K) (encScoredWalkAnswer K) :=
  ScoreTerminalTour.tallyProc (scoredWalkMotion p rounds N capacity ports (K := K) ∘ init)
    (fun _ _ _ _ => zeroDig) place cap
    (fun t => WalkLegal p rounds N (init t) capacity ports) (fun _ => sink)
    hcap (budget_const sink) (scoredWalkView_inSpace p rounds N capacity ports K depth init
      place cap hinit (ScoreWordTour.budget_controlParams hplace hplaceBound hcap)
      hN hdepth henv hgroup hkind)

/-- The scored walk tally returns the capped number of scored walk marks with the queried
word and restores the word and cursor. -/
theorem scoredWalkTally_runsTo (t : Par) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K) (word y : ℕ) :
    let k := scoredWalkTallyProc p rounds N capacity K depth init place cap
      hinit hplace hplaceBound hcap hN hdepth henv hgroup hkind F.dIn
    let g := walkGraph p rounds N (init t) capacity keep exposed motion F a
    k.RunsTo t (ScoreTerminalTour.reply g (place t) (read t)
        (walkGraphReply p rounds N (init t) capacity keep exposed motion F a))
      (k.start t, none) (word, y)
      (some (.inl (min (cap t) (nativeWalkBucketCount F a p rounds N (init t) capacity keep
        exposed motion (read t) y (place t) word))), (word, y)) := by
  intro k g
  let family (u : Par) := walkGraph p rounds N (init u) capacity keep exposed motion F a
  obtain ⟨C, hC⟩ := walkRegister_charge p rounds N capacity K F.dIn hN
  let B := C * (TerminalFrame.stackClock p rounds N (init t) [] + 1)
  have hn (s : WalkState K) (hs : WalkLegal p rounds N (init t) capacity F.dIn s) :
      (encWalkState K s).length ≤ B := (hC (hgroup t) hs).1
  have hi (s : WalkState K) (hs : WalkLegal p rounds N (init t) capacity F.dIn s) :
      ∀ i ∈ g.cands s, (encWalkIndex K i).length ≤ B := (hC (hgroup t) hs).2
  have hview := scoredWalkView_inSpace p rounds N capacity F.dIn K depth init place cap
    hinit (ScoreWordTour.budget_controlParams hplace hplaceBound hcap) hN hdepth henv hgroup
    hkind
  exact ScoreTerminalTour.tallyProc_runsTo (encK := encWalkState K) (encI := encWalkIndex K)
    family read place cap (fun t => WalkLegal p rounds N (init t) capacity F.dIn)
    (fun _ => sink) hcap (budget_const sink) hview
    (walkGraph_sound p rounds N (init t) capacity keep exposed motion F a)
    (walkGraphReply_oracle p rounds N (init t) capacity keep exposed motion F a)
    (walkLegal_complete_nil p rounds N (init t) capacity F.dIn) trivial
    (walkGraph_sink_below p rounds N (init t) capacity keep exposed motion F a y) rfl
    (fun _ hf => ScoreTerminalTour.frame_length_le g (place t) (read t)
      (encWalkState K) (encWalkIndex K) hf B B hn hi)

/-- The scored walk tally's saved raw frame, request and reply fit the root clock and score
precision, and the reply budget covers the final count. A decoded walk request is posed at a
legal walk state, with one of its candidates for a probe. A selected digit charges the saved
frame to the relative offset and identifies the originating root port. -/
theorem scoredWalkTally_saved_bounds :
    let k := scoredWalkTallyProc p rounds N capacity K depth init place cap
      hinit hplace hplaceBound hcap hN hdepth henv hgroup hkind F.dIn
    ∃ C : ℕ, ∀ (input : α) (t : Par),
      let B := C * (TerminalFrame.stackClock p rounds N (init t) [] + 1)
      let node := 5 + 4 * B + 2 * (20 * (place t + 6) + Nat.card Dig)
      let candidate := 5 + 2 * B + 2 * (place t + 11 + Nat.card Dig)
      let replyBudget := max (node + 2) ((encNat (cap t)).length + 2)
      (∀ n ≤ cap t, (encScoredWalkAnswer K (some (.inl n))).length ≤ replyBudget) ∧
      ∀ (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
        (motion : PairedRowMotion m K) (score : WalkState K → ℕ → ℕ → Dig) {z : k.Z} {q},
        k.Saves t z q → ∀ word cursor : ℕ,
        let g := walkGraph p rounds N (init t) capacity keep exposed motion F input
        (k.enc z).length + (encScoredWalkQuery K q).length + 1 ≤
          30 + 4 * (encNat (cap t + 1)).length + 6 * node + 3 * candidate ∧
        (encScoredWalkAnswer K
          (ScoreTerminalTour.reply g (place t) score
            (walkGraphReply p rounds N (init t) capacity keep exposed motion F input)
            q (word, cursor)).1).length ≤ replyBudget ∧
        (∀ {r}, scoredWalkQuery q = some r →
          (∃ s, WalkLegal p rounds N (init t) capacity F.dIn s ∧
            (r = .step s ∨ ∃ i ∈ g.cands s, r = .back s i)) ∧
          (∃ frame, (walkControl p rounds N (init t) capacity F.dIn).Saves
            (WalkLegal p rounds N (init t) capacity F.dIn) (cap t) frame r) ∧
          (k.enc z).length + (encScoredWalkQuery K q).length + 1 ≤
            55 + 4 * (encNat (cap t + 1)).length + 4 * (encWalkRequest K r).length) ∧
        ∀ {origin offset}, ScoreTerminalTour.digitOffset (place t) q word =
          some (origin, offset) →
          word = 0 ∧ (∃ i : Fin K, origin = .node (.select (.start i))) ∧
          offset ≤ place t + 4 ∧
          (k.enc z).length + (encScoredWalkQuery K q).length + 1 ≤
            330 * (offset + 1) + (24 * (8 * K + 30) + 18 * Nat.card Dig +
              4 * (encNat (cap t + 1)).length) := by
  intro k
  obtain ⟨C, hC⟩ := walkRegister_charge p rounds N capacity K F.dIn hN
  refine ⟨C, ?_⟩
  intro input t B node candidate replyBudget
  constructor
  · intro n hn
    refine le_trans ?_ (Nat.le_max_right ..)
    simp only [encScoredWalkAnswer, ScoreTerminalTour.encAnswer, encOption_some,
      List.length_cons, length_encSum, Sum.elim_inl]
    have length := Turing.MultiTapeTM.length_encNat_mono hn
    omega
  · intro keep exposed motion score z q hs word cursor g
    have sound := walkGraph_sound p rounds N (init t) capacity keep exposed motion F input
    have oracle := walkGraphReply_oracle p rounds N (init t) capacity keep exposed motion F input
    let legal := ScoreTerminalTour.Legal g (place t) (WalkLegal p rounds N (init t) capacity F.dIn)
    change (ScoreTerminalTour.tour g (place t) score).toControl.Saves legal (cap t) z q at hs
    have hn j hj : (encWalkState K j).length ≤ B := (hC (hgroup t) hj).1
    have hi j hj i (hm : i ∈ g.cands j) : (encWalkIndex K i).length ≤ B :=
      (hC (hgroup t) hj).2 i hm
    refine ⟨ScoreTerminalTour.saved_input_length_le g (place t) score
      (encWalkState K) (encWalkIndex K) hs B B hn hi, le_trans ?_ (Nat.le_max_left ..), ?_, ?_⟩
    · have length := ScoreTerminalTour.saved_reply_length_le g (place t) score
        (encWalkState K) sound oracle hs (live := (word, cursor)) trivial B hn
      dsimp only [node, encScoredWalkAnswer]
      omega
    · intro r hr
      obtain ⟨plain, hplain, _, _⟩ := scoredWalkQuery_walkSaved p rounds N (init t) capacity
        keep exposed motion F input (place t) (cap t) score hs hr
      exact ⟨scoredWalkQuery_saved p rounds N (init t) capacity keep exposed motion F input
        (place t) (cap t) score hs hr, ⟨plain, hplain⟩, scoredWalkQuery_saved_charge hs hr⟩
    · intro origin offset hd
      obtain ⟨clear, _, marked, hoffset, hframe⟩ := ScoreTerminalTour.digitOffset_saves
        g (place t) score (encWalkState K) (encWalkIndex K) hs hd
      change (k.enc z).length + (encScoredWalkQuery K q).length + 1 ≤ _ at hframe
      have port : ∃ i : Fin K, origin = .node (.select (.start i)) := by
        change (walkControl p rounds N (init t) capacity F.dIn).mark origin = true at marked
        rw [walkControl_mark] at marked
        rcases origin with _ | (k | _ | _ | _)
        · cases marked
        · cases k with
          | start i => exact ⟨i, rfl⟩
          | entered => cases marked
        all_goals cases marked
      obtain ⟨i, rfl⟩ := port
      have hlen := length_walkStart_le i
      exact ⟨clear, ⟨i, rfl⟩, hoffset, by omega⟩

end View

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
