/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The evaluator dispatches to the private selectors, frames and charges of the source stack.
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
# The terminal evaluator on the estimator stack

The active terminal contour checks the exact descriptor before it can suspend.
Its legality invariant replays every surviving trail from the root. The base terminal
bounds then pay for the encoded contour frame and its outgoing request, including the
extra inverse token on each entered record. The terminal evaluator dispatches
selector calls to the ordinal and guarded-motion procedures and runs exact moves
and completions at leaves. Ordinal calls replay the selected trail on the ordinary
stack. Motion calls reconstruct that trail from their own requests. A finite
traversal command starts the indexed controller above these same routes.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma)
open ContributionStack
open ScoreStack (TourScope)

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


/-- Start a capped terminal traversal at a source port or at the target. -/
inductive ContourCommand (K : ℕ) where
  /-- Follow the source port and return its reverse position at the target. -/
  | forward (port : Fin K)
  /-- Recover the source at the given reverse position. -/
  | backward (position : Fin (K + 1))
  /-- Count the sources and restore the target cursor. -/
  | tally
  deriving DecidableEq, Fintype

/-- A tally distinguishes a full column from an overflowing one. Moves use
the smaller cap and succeed only when the whole column fits. -/
def ContourCommand.cap : ContourCommand K → ℕ
  | .tally => K + 1
  | _ => K

/-- Initialize the existing tour controller, at a marked source for forward
motion and at the empty-trail sink for inverse motion and tallying. -/
def ContourCommand.start : ContourCommand K → Tour.Frame (TerminalState K) (TerminalIndex K)
  | .forward port => ⟨.out, K + 1, 0, .select (.start port), .exit⟩
  | .backward pos => ⟨.chk true, K + 1, pos.val, .complete [], .enter⟩
  | .tally => ⟨.tally, K + 2, 0, .complete [], .enter⟩

/-- Frame the enclosing row before the finite command. -/
abbrev encContourParameters (m K : ℕ) :=
  encPair (encContext (m := m)) (encFinite (ContourCommand K))

private theorem contourStart_space (m K : ℕ) :
    let e := encContourParameters m K
    ComputableInSpace (fun x => x.2.start) e (encTerminalContour K) fun x => (e x).length :=
  budget_comp_linear (of_finite ContourCommand.start) (snd encContext _)

private theorem contourCap_space (m K : ℕ) :
    let e := encContourParameters m K
    ComputableInSpace (fun x => x.2.cap) e encNat fun x => (e x).length :=
  budget_comp_linear (of_finite ContourCommand.cap) (snd encContext _)

/-- Run the indexed terminal traversal with a root checked by the existing
replay guard. The view requests one elementary terminal move at a time. -/
def terminalContourProc (p : EstimatorParams) (rounds N m K ports depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    RawProc (encContourParameters m K) (encTerminalRequest K)
      (encTerminalAnswer K) (encTerminalAnswer K) :=
  terminalRawProc p rounds N K ports depth (fun x => replayRoot rounds depth x.1)
    (fun x => x.2.cap) (fun x => TerminalLegal p rounds N (replayRoot rounds depth x.1) ports)
    (fun x => x.2.start)
    (budget_comp_linear (replayRoot_inSpace m rounds depth) (fst encContext _))
    (contourCap_space m K) (contourStart_space m K) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.1).1)
    (fun x => let ⟨_, group, _⟩ := replayRoot_valid rounds depth x.1; group)
    (fun x => let ⟨_, _, kind⟩ := replayRoot_valid rounds depth x.1; kind)

section TerminalContourSemantics

variable (p : EstimatorParams) (rounds N depth : ℕ)
  {α : Type} {ea : α ↪ List Bool} (F : PairedTimeLayerFamily ea) (a : α)
  (resolve : Context m → ℕ → Option TerminalFrame) (accept : ℕ × Node K → Bool)
  (motion : PairedRowMotion m K)

/-- A terminal callback follows the graph transition at the live cursor,
returning the original cursor when the candidate or step is rejected. -/
noncomputable def terminalGraphReply (root : Context m) (q : TerminalRequest K)
    (x : ℕ) : Option (ℕ ⊕ TerminalState K) × ℕ :=
  let g := terminalGraph p rounds N root resolve accept motion F a
  terminalResult x (match q with
    | .idle => none
    | .step k => g.step (x, k)
    | .back k i => g.pre (x, k) i)

private theorem terminalGraphReply_congr (root : Context m) (B : PairedRowMotion m K)
    (agree : ∀ row, row.clock < TerminalFrame.stackClock p rounds N root [] →
      motion.move row = B.move row) :
    terminalGraphReply p rounds N F a resolve accept motion root =
      terminalGraphReply p rounds N F a resolve accept B root := by
  funext q x
  cases q with
  | idle => rfl
  | step node =>
    cases node with
    | select k =>
      simp only [terminalGraphReply, terminalGraph, terminalStep,
        graph_step_congr p rounds N root resolve accept motion B agree x k]
    | exact | arrived => rfl
    | complete records => cases records <;> rfl
  | back node idx =>
    cases node <;> cases idx <;> first
      | rfl
      | simp only [terminalGraphReply, terminalGraph, terminalPre,
          graph_pre_congr p rounds N root resolve accept motion B agree]

private theorem terminalGraphReply_oracle (root : Context m) :
    (terminalGraph p rounds N root resolve accept motion F a).Oracle
      (TerminalLegal p rounds N root F.dIn) (fun _ => True)
      (terminalGraphReply p rounds N F a resolve accept motion root) := by
  let g := terminalGraph p rounds N root resolve accept motion F a
  have move (x : ℕ) (r : Option (ℕ × TerminalState K)) :
      let o := terminalResult x r
      (Tour.answerNode (some o.1)).map (o.2, ·) = r ∧ (r = none → o.2 = x) := by
    rcases r with _ | ⟨y, k⟩ <;> simp [terminalResult, Tour.answerNode]
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro k i x _ _ _
    exact move x (g.pre (x, k) i)
  · intro k x _ _
    exact move x (g.step (x, k))

private noncomputable def contourFamily (params : Context m × ContourCommand K) :=
  terminalGraph p rounds N (replayRoot rounds depth params.1) resolve accept motion F a

private theorem contourView_space (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    ComputableInSpace
      (fun ⟨params, f, reply⟩ => (contourFamily p rounds N depth F a resolve accept motion
        params).toControl.act params.2.cap f reply)
      (Tour.encViewInput (encContourParameters m K) (encTerminalContour K) (encTerminalAnswer K))
      (Tour.encViewOutput (encTerminalContour K) (encTerminalRequest K) (encTerminalAnswer K))
      fun x => (Tour.encViewInput (encContourParameters m K) (encTerminalContour K)
        (encTerminalAnswer K) x).length := by
  let init (x : Context m × ContourCommand K) := replayRoot rounds depth x.1
  let cap (x : Context m × ContourCommand K) := x.2.cap
  have initSpace := budget_comp_linear (replayRoot_inSpace m rounds depth)
    (fst (encContext (m := m)) (encFinite (ContourCommand K)))
  have view := terminalAct_inSpace p rounds N K F.dIn depth init cap initSpace
    (contourCap_space m K) hN hdepth (fun x => (replayRoot_valid rounds depth x.1).1)
    (fun x => (replayRoot_valid rounds depth x.1).2.1)
    (fun x => (replayRoot_valid rounds depth x.1).2.2)
  exact view.of_enc_eq fun ⟨t, f, o⟩ => congrArg _
    (terminalAct_eq p rounds N (init t) resolve accept motion F a hN (cap t) f o).symm

private theorem contourFrame_bound (params : Context m × ContourCommand K) :
    let root := replayRoot rounds depth params.1
    let ctl := (contourFamily p rounds N depth F a resolve accept motion params).toControl
    ∃ W, ∀ f, ctl.Legal (TerminalLegal p rounds N root F.dIn) params.2.cap f →
      (encTerminalContour K f).length ≤ W := by
  intro root ctl
  obtain ⟨A, hA⟩ := terminalFrame_charge (m := m) p rounds N K F.dIn
  refine ⟨22 + 4 * (encNat (params.2.cap + 1)).length +
    A * (TerminalFrame.stackClock p rounds N root [] + 1), ?_⟩
  exact fun _ hf => hA (replayRoot_valid rounds depth params.1).2.1 hf

/-- The extra tally slot distinguishes columns with at most the allowed
number of sources from columns that overflow. The contour restores the
target cursor even when its count saturates. -/
theorem terminalContour_tally_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (y : ℕ) :
    let root := replayRoot rounds depth initial
    let g := terminalGraph p rounds N root resolve accept motion F a
    let clock := TerminalFrame.stackClock p rounds N root []
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .tally)
    let starts := g.marks true (clock + clock + 4) (y, .complete [])
    proc.RunsTo params (terminalGraphReply p rounds N F a resolve accept motion root)
      (proc.start params, none) y (some (.inl (min (K + 1) starts.length)), y) := by
  intro root graph clock proc params starts
  obtain ⟨_, frameBound⟩ := contourFrame_bound p rounds N depth F a resolve accept motion params
  exact Tour.Oracle.runsTo_tally (tour := contourFamily p rounds N depth F a resolve accept motion)
    (P := fun t => TerminalLegal p rounds N (replayRoot rounds depth t.1) F.dIn)
    (K := fun t => t.2.cap) (p := params) (start := fun t => t.2.start)
    (hstart := contourStart_space m K)
    (hview := contourView_space p rounds N depth F a resolve accept motion hN hdepth)
    (terminalGraphReply_oracle p rounds N F a resolve accept motion root) frameBound
    (terminalGraph_sound p rounds N root resolve accept motion F a)
    (terminalLegal_complete_nil p rounds N root F.dIn) trivial
    (terminalGraph_complete_below p rounds N root resolve accept motion F a y [])
    (show graph.step (y, .complete []) = none from rfl) none

/-- The inverse command selects a marked start by reverse position. Overflow
and missing positions both reject and restore the target cursor. -/
theorem terminalContour_backward_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (y : ℕ) (position : Fin (K + 1)) :
    let root := replayRoot rounds depth initial
    let g := terminalGraph p rounds N root resolve accept motion F a
    let clock := TerminalFrame.stackClock p rounds N root []
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .backward position)
    let starts := g.marks true (clock + clock + 4) (y, .complete [])
    proc.RunsTo params (terminalGraphReply p rounds N F a resolve accept motion root)
      (proc.start params, none) y
      (if starts.length ≤ K then
        starts.reverse[position.val]?.elim (none, y) (fun x => (some (.inr x.2), x.1))
      else (none, y)) := by
  intro root graph clock proc params starts
  obtain ⟨_, frameBound⟩ := contourFrame_bound p rounds N depth F a resolve accept motion params
  exact Tour.Oracle.runsTo_down_at
    (tour := contourFamily p rounds N depth F a resolve accept motion)
    (P := fun t => TerminalLegal p rounds N (replayRoot rounds depth t.1) F.dIn)
    (K := fun t => t.2.cap) (p := params) (start := fun t => t.2.start)
    (hstart := contourStart_space m K)
    (hview := contourView_space p rounds N depth F a resolve accept motion hN hdepth)
    (terminalGraphReply_oracle p rounds N F a resolve accept motion root) frameBound
    (terminalGraph_sound p rounds N root resolve accept motion F a)
    (terminalLegal_complete_nil p rounds N root F.dIn) trivial
    (terminalGraph_complete_below p rounds N root resolve accept motion F a y [])
    (show graph.step (y, .complete []) = none from rfl)
    (Nat.le_of_lt_succ position.isLt) none

/-- At any halted terminal node reached by a marked start, forward traversal
reports the matching inverse position if the node is final and its column
fits. A nonfinal halt or an overflowing column restores the source cursor. -/
private theorem terminalContour_forward_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x : ℕ) (port : Fin K) (sink : ℕ × TerminalState K) (height : ℕ) :
    let root := replayRoot rounds depth initial
    let g := terminalGraph p rounds N root resolve accept motion F a
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .forward port)
    let source := (x, TerminalState.select (.start port))
    let starts := g.marks true height sink
    TerminalLegal p rounds N root F.dIn sink.2 →
    g.Below height sink → g.step sink = none → g.Reach source sink →
    ∃ before after, starts = before ++ source :: after ∧
      proc.RunsTo params (terminalGraphReply p rounds N F a resolve accept motion root)
        (proc.start params, none) x
        (if starts.length ≤ K ∧ g.final sink.2 = true then
          (some (.inl after.length), sink.1) else (none, x)) := by
  intro root graph proc params source starts legalSink below halt reaches
  have sound := terminalGraph_sound p rounds N root resolve accept motion F a
  have mem := sound.mem_marks_of_reach (b := true)
    (terminalLegal_start p rounds N root F.dIn port)
    trivial (show graph.mark source.2 = true from rfl) reaches below
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp mem
  refine ⟨before, after, split, ?_⟩
  obtain ⟨_, frameBound⟩ := contourFrame_bound p rounds N depth F a resolve accept motion params
  exact Tour.Oracle.runsTo_up (tour := contourFamily p rounds N depth F a resolve accept motion)
    (P := fun t => TerminalLegal p rounds N (replayRoot rounds depth t.1) F.dIn)
    (K := fun t => t.2.cap) (p := params) (start := fun t => t.2.start)
    (hstart := contourStart_space m K)
    (hview := contourView_space p rounds N depth F a resolve accept motion hN hdepth)
    (terminalGraphReply_oracle p rounds N F a resolve accept motion root) frameBound
    sound legalSink trivial below halt split none

/-- Each forward command has a restoring-or-successful run, including when
the source cannot reach a final terminal node. -/
theorem terminalContour_forward_total (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x : ℕ) (port : Fin K) :
    let root := replayRoot rounds depth initial
    let g := terminalGraph p rounds N root resolve accept motion F a
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .forward port)
    let source := (x, TerminalState.select (.start port))
    ∃ sink height before after,
      g.Reach source sink ∧ g.step sink = none ∧ g.Below height sink ∧
      g.marks true height sink = before ++ source :: after ∧
      proc.RunsTo params (terminalGraphReply p rounds N F a resolve accept motion root)
        (proc.start params, none) x
        (if (g.marks true height sink).length ≤ K ∧ g.final sink.2 = true then
          (some (.inl after.length), sink.1) else (none, x)) := by
  intro root graph proc params source
  obtain ⟨sink, reaches, halt⟩ :=
    terminalGraph_halts p rounds N root resolve accept motion F a source
  have sound := terminalGraph_sound p rounds N root resolve accept motion F a
  have legal := (sound.reach_legal reaches (terminalLegal_start p rounds N root F.dIn port)
    trivial).1
  obtain ⟨height, below⟩ :=
    terminalGraph_hasBelow p rounds N root resolve accept motion F a sink
  obtain ⟨before, after, split, run⟩ := terminalContour_forward_runsTo p rounds N depth F a
    resolve accept motion hN hdepth initial x port sink height legal below halt reaches
  exact ⟨sink, height, before, after, reaches, halt, below, split, run⟩

/-- In a column that fits, using the position returned by the forward
command recovers both the original source port and cursor. -/
theorem terminalContour_roundTrip_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x y : ℕ) (port : Fin K) :
    let root := replayRoot rounds depth initial
    let g := terminalGraph p rounds N root resolve accept motion F a
    let clock := TerminalFrame.stackClock p rounds N root []
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let reply := terminalGraphReply p rounds N F a resolve accept motion root
    let source := (x, TerminalState.select (.start port))
    let sink := (y, TerminalState.complete [])
    g.Reach source sink → (g.marks true (clock + clock + 4) sink).length ≤ K →
    ∃ position : Fin K,
      let forward : Context m × ContourCommand K := (initial, .forward port)
      let backward : Context m × ContourCommand K :=
        (initial, .backward ⟨position.val, position.isLt.trans (Nat.lt_succ_self K)⟩)
      (g.marks true (clock + clock + 4) sink).reverse[position.val]? = some source ∧
      proc.RunsTo forward reply (proc.start forward, none) x (some (.inl position.val), y) ∧
      proc.RunsTo backward reply (proc.start backward, none) y (some (.inr source.2), x) := by
  intro root graph clock proc reply source sink reaches fits
  have below := terminalGraph_complete_below p rounds N root resolve accept motion F a y []
  obtain ⟨before, after, split, forward⟩ := terminalContour_forward_runsTo p rounds N depth F a
    resolve accept motion hN hdepth initial x port sink (clock + clock + 4)
    (terminalLegal_complete_nil p rounds N root F.dIn) below rfl reaches
  let starts := graph.marks true (clock + clock + 4) sink
  change starts = before ++ source :: after at split
  change starts.length ≤ K at fits
  have position_lt : after.length < K := by
    rw [split, List.length_append, List.length_cons] at fits
    omega
  have atPosition : starts.reverse[after.length]? = some source := by
    rw [split, List.reverse_append, List.reverse_cons, List.append_assoc]
    rw [List.getElem?_append_right (by simp only [List.length_reverse, le_refl])]
    simp only [List.length_reverse, Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
  have backward := terminalContour_backward_runsTo p rounds N depth F a resolve accept motion
    hN hdepth initial y ⟨after.length, position_lt.trans (Nat.lt_succ_self K)⟩
  have final : graph.final sink.2 = true := rfl
  change proc.RunsTo (initial, .forward port) reply _ x
    (if starts.length ≤ K ∧ graph.final sink.2 = true then
      (some (.inl after.length), y) else (none, x)) at forward
  change proc.RunsTo (initial, .backward _) reply _ y
    (if starts.length ≤ K then
      starts.reverse[after.length]?.elim (none, y) (fun u => (some (.inr u.2), u.1))
    else (none, y)) at backward
  rw [ite_eq_left ⟨fits, final⟩] at forward
  rw [ite_eq_left fits, atPosition, Option.elim_some] at backward
  exact ⟨⟨after.length, position_lt⟩, atPosition, forward, backward⟩

/-- The two traversal commands define the same partial matching of source and
target ports. In each direction the returned port is the inverse argument. -/
theorem terminalContour_inverse (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x y : ℕ) (port position : Fin K) :
    let root := replayRoot rounds depth initial
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let reply := terminalGraphReply p rounds N F a resolve accept motion root
    let forParams : Context m × ContourCommand K := (initial, .forward port)
    let backParams : Context m × ContourCommand K :=
      (initial, .backward ⟨position.val, position.isLt.trans (Nat.lt_succ_self K)⟩)
    proc.RunsTo forParams reply (proc.start forParams, none) x (some (.inl position.val), y) ↔
      proc.RunsTo backParams reply (proc.start backParams, none) y
        (some (.inr (.select (.start port))), x) := by
  intro root proc reply forParams backParams
  let g := terminalGraph p rounds N root resolve accept motion F a
  let source := (x, TerminalState.select (.start port))
  let target := (y, TerminalState.complete ([] : List (SourceRecord K)))
  let clock := TerminalFrame.stackClock p rounds N root []
  let starts := g.marks true (clock + clock + 4) target
  have targetBelow : g.Below (clock + clock + 4) target :=
    terminalGraph_complete_below p rounds N root resolve accept motion F a y []
  have backSpec := terminalContour_backward_runsTo p rounds N depth F a resolve accept motion
    hN hdepth initial y ⟨position.val, position.isLt.trans (Nat.lt_succ_self K)⟩
  change proc.RunsTo backParams reply (proc.start backParams, none) y
    (if starts.length ≤ K then
      starts.reverse[position.val]?.elim (none, y) (fun u => (some (.inr u.2), u.1))
    else (none, y)) at backSpec
  constructor
  · intro moved
    obtain ⟨sink, height, _, _, reaches, _, below, _, specification⟩ :=
      terminalContour_forward_total p rounds N depth F a resolve accept motion
        hN hdepth initial x port
    have agrees := specification.unique moved
    change (if (g.marks true height sink).length ≤ K ∧ g.final sink.2 = true then
      _ else (none, x)) = _ at agrees
    split at agrees
    · rename_i fits
      have finalNode : sink.2 = .complete [] := by
        have final := fits.2
        rcases sink with ⟨_, k⟩
        cases k with
        | complete records => cases records <;> first | rfl | cases final
        | select _ | exact _ _ | arrived _ _ _ => cases final
      have same : sink = target := Prod.ext (congrArg Prod.snd agrees) finalNode
      subst sink
      have heights : g.marks true height target = starts := by
        rcases le_total height (clock + clock + 4) with lesser | greater
        · exact (below.marks_eq lesser true).symm
        · exact targetBelow.marks_eq greater true
      have withinCap : starts.length ≤ K := heights ▸ fits.1
      obtain ⟨j, _, forward, backward⟩ :=
        terminalContour_roundTrip_runsTo p rounds N depth F a resolve accept motion
          hN hdepth initial x y port reaches withinCap
      have indices := congrArg Prod.fst (forward.unique moved)
      have samePort : j = position := by
        simpa only [Option.some.injEq, Sum.inl.injEq, Fin.val_inj] using indices
      subst j
      exact backward
    · cases agrees
  · intro moved
    have agrees := backSpec.unique moved
    split at agrees
    · rename_i fits
      cases found : starts.reverse[position.val]? with
      | none =>
        simp only [found, Option.elim_none] at agrees
        cases agrees
      | some u =>
        simp only [found, Option.elim_some, Prod.mk.injEq, Option.some.injEq, Sum.inr.injEq]
          at agrees
        have same : u = source := Prod.ext agrees.2 agrees.1
        subst u
        have mem : source ∈ starts := by
          rw [← List.mem_reverse]
          exact List.mem_of_getElem? found
        have sound := terminalGraph_sound p rounds N root resolve accept motion F a
        have legal := terminalLegal_complete_nil p rounds N root F.dIn (K := K)
        have reaches := (sound.mem_marks legal trivial mem).2.2.2
        obtain ⟨j, atJ, forward, _⟩ :=
          terminalContour_roundTrip_runsTo p rounds N depth F a resolve accept motion
            hN hdepth initial x y port reaches fits
        have nd : starts.reverse.Nodup :=
          List.nodup_reverse.mpr (sound.nodup_marks (b := true) legal trivial targetBelow)
        have samePort : j = position := by
          apply Fin.ext
          exact (nd.getElem?_inj (List.getElem?_eq_some_iff.1 atJ).1).1 (atJ.trans found.symm)
        subst j
        exact forward
    · cases agrees

private def contourMoveRun (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (cursor : ℕ) (out : Fin K × ℕ) : Prop :=
  let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
  let root := replayRoot rounds depth initial
  let reply := terminalGraphReply p rounds N F a resolve accept motion root
  let command := if dir then ContourCommand.forward port
    else .backward ⟨port.val, port.isLt.trans (Nat.lt_succ_self K)⟩
  let params := (initial, command)
  let answer := if dir then Sum.inl out.1.val else .inr (.select (.start out.1))
  proc.RunsTo params reply (proc.start params, none) cursor (some answer, out.2)

private theorem contourMoveRun_unique (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    {initial : Context m} {dir : Bool} {port : Fin K} {cursor : ℕ} {u v : Fin K × ℕ}
    (hu : contourMoveRun p rounds N depth F a resolve accept motion hN hdepth
      initial dir port cursor u)
    (hv : contourMoveRun p rounds N depth F a resolve accept motion hN hdepth
      initial dir port cursor v) : u = v := by
  unfold contourMoveRun at hu hv
  have eq := hu.unique hv
  apply Prod.ext
  · have ans := Option.some.inj (congrArg Prod.fst eq)
    cases dir
    · exact State.start.inj (TerminalState.select.inj (Sum.inr.inj ans))
    · exact Fin.ext (Sum.inl.inj ans)
  · exact congrArg (fun r : Option (ℕ ⊕ TerminalState K) × ℕ => r.2) eq

private noncomputable def contourMove (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (cursor : ℕ) : Option (Fin K × ℕ) := by
  classical
  exact if h : ∃ out, contourMoveRun p rounds N depth F a resolve accept motion hN hdepth
        initial dir port cursor out then some (Classical.choose h) else none

private theorem contourMove_eq_some (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (cursor : ℕ) (out : Fin K × ℕ) :
    contourMove p rounds N depth F a resolve accept motion hN hdepth initial dir port cursor =
      some out ↔ contourMoveRun p rounds N depth F a resolve accept motion hN hdepth
        initial dir port cursor out := by
  unfold contourMove
  split
  · rename_i h
    have chosen := Classical.choose_spec h
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ chosen, fun run =>
      contourMoveRun_unique p rounds N depth F a resolve accept motion hN hdepth chosen run⟩
  · rename_i h
    refine ⟨?_, fun run => (h ⟨out, run⟩).elim⟩
    intro eq
    cases eq

/-- Turn the terminal traversal with specified elementary replies into a
reversible row motion. Each row supplies the initial context for both
directions. The caller still supplies the lower row motion used by the
terminal graph. -/
noncomputable def terminalPairedRowMotion (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : RowCallData m → Context m) : PairedRowMotion m K where
  move row := contourMove p rounds N depth F a resolve accept motion hN hdepth (initial row)
  inverse row dir i j x y := by
    rw [contourMove_eq_some, contourMove_eq_some]
    cases dir
    · exact (terminalContour_inverse p rounds N depth F a resolve accept motion
        hN hdepth (initial row) y x j i).symm
    · exact terminalContour_inverse p rounds N depth F a resolve accept motion
        hN hdepth (initial row) x y i j

/-- A successful terminal row move is exactly a traversal run returning
the corresponding port and cursor. -/
theorem terminalPairedRowMotion_eq_some (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : RowCallData m → Context m) (row : RowCallData m)
    (dir : Bool) (i j : Fin K) (x y : ℕ) :
    let paired := terminalPairedRowMotion p rounds N depth F a resolve accept motion
      hN hdepth initial
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let root := replayRoot rounds depth (initial row)
    let reply := terminalGraphReply p rounds N F a resolve accept motion root
    let command := if dir then ContourCommand.forward i
      else .backward ⟨i.val, i.isLt.trans (Nat.lt_succ_self K)⟩
    let params := (initial row, command)
    let answer := if dir then Sum.inl j.val else .inr (.select (.start j))
    paired.move row dir i x = some (j, y) ↔
      proc.RunsTo params reply (proc.start params, none) x (some answer, y) :=
  contourMove_eq_some p rounds N depth F a resolve accept motion hN hdepth
    (initial row) dir i x (j, y)

private theorem terminalPairedRowMotion_forward_eq_some
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : RowCallData m → Context m) (row : RowCallData m)
    (i j : Fin K) (x y : ℕ) :
    let root := replayRoot rounds depth (initial row)
    let g := terminalGraph p rounds N root resolve accept motion F a
    let clock := TerminalFrame.stackClock p rounds N root []
    let starts := g.marks true (clock + clock + 4) (y, .complete [])
    (terminalPairedRowMotion p rounds N depth F a resolve accept motion
      hN hdepth initial).move row true i x = some (j, y) ↔
      starts.length ≤ K ∧ starts.reverse[j.val]? = some (x, .select (.start i)) := by
  intro root graph clock starts
  let paired := terminalPairedRowMotion p rounds N depth F a resolve accept motion hN hdepth initial
  change paired.move row true i x = some (j, y) ↔ _
  rw [paired.inverse row true i j x y]
  change paired.move row false j y = some (i, x) ↔ _
  rw [show paired.move row false j y = some (i, x) ↔ _ from
    terminalPairedRowMotion_eq_some p rounds N depth F a resolve accept motion
      hN hdepth initial row false j i y x]
  let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
  let output : Option (ℕ ⊕ TerminalState K) × ℕ :=
    if starts.length ≤ K then starts.reverse[j.val]?.elim (none, y)
      (fun z => (some (.inr z.2), z.1)) else (none, y)
  have backward := terminalContour_backward_runsTo p rounds N depth F a resolve accept motion
    hN hdepth (initial row) y j.castSucc
  change proc.RunsTo _ _ _ y output at backward
  constructor
  · intro run
    have result := backward.unique run
    dsimp only [output] at result
    split at result
    · rename_i fits
      cases found : starts.reverse[j.val]? with
      | none => simp [found] at result
      | some z =>
        simp only [found, Option.elim_some, Prod.mk.injEq, Option.some.injEq,
          Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at result
        exact ⟨fits, congrArg some (Prod.ext result.2 result.1)⟩
    · cases result
  · rintro ⟨fits, found⟩
    rw [show output = (some (.inr (.select (.start i))), x) by
      simp only [output, fits, ↓reduceIte, found, Option.elim_some]] at backward
    exact backward

/-- A successful contour returns the opposite port in its directional answer format.
A rejected contour returns no port and keeps the original cursor. -/
def contourMotionAnswer (dir : Bool) (x : ℕ) (move : Option (Fin K × ℕ)) :
    Option (ℕ ⊕ TerminalState K) × ℕ :=
  move.elim (none, x) fun (port, y) =>
    (some (if dir then .inl port.val else .inr (.select (.start port))), y)

private theorem contourMove_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (x : ℕ) :
    let root := replayRoot rounds depth initial
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let reply := terminalGraphReply p rounds N F a resolve accept motion root
    let command := if dir then ContourCommand.forward port else .backward port.castSucc
    let params := (initial, command)
    let out := contourMove p rounds N depth F a resolve accept motion hN hdepth initial dir port x
    proc.RunsTo params reply (proc.start params, none) x (contourMotionAnswer dir x out) := by
  intro root proc reply command params out
  suffices total : ∃ result, proc.RunsTo params reply (proc.start params, none) x
      (contourMotionAnswer dir x result) by
    obtain ⟨result, run⟩ := total
    have same : out = result := by
      cases result with
      | none =>
        cases actual : out with
        | none => rfl
        | some edge =>
          have moved := (contourMove_eq_some p rounds N depth F a resolve accept motion
            hN hdepth initial dir port x edge).mp actual
          cases run.unique moved
      | some edge =>
        exact (contourMove_eq_some p rounds N depth F a resolve accept motion
          hN hdepth initial dir port x edge).mpr run
    rwa [same]
  let g := terminalGraph p rounds N root resolve accept motion F a
  cases dir with
  | true =>
    obtain ⟨sink, height, before, after, _, _, _, marks, run⟩ :=
      terminalContour_forward_total p rounds N depth F a resolve accept motion
        hN hdepth initial x port
    change proc.RunsTo params reply (proc.start params, none) x
      (if (g.marks true height sink).length ≤ K ∧ g.final sink.2 = true then
        (some (.inl after.length), sink.1) else (none, x)) at run
    split at run
    · rename_i fits
      have count := fits.1
      rw [marks, List.length_append, List.length_cons] at count
      exact ⟨some (⟨after.length, by omega⟩, sink.1), run⟩
    · exact ⟨none, run⟩
  | false =>
    let clock := TerminalFrame.stackClock p rounds N root []
    let starts := g.marks true (clock + clock + 4) (x, .complete [])
    have run := terminalContour_backward_runsTo p rounds N depth F a resolve accept motion
      hN hdepth initial x port.castSucc
    change proc.RunsTo params reply (proc.start params, none) x
      (if starts.length ≤ K then starts.reverse[port.val]?.elim (none, x)
        (fun s => (some (.inr s.2), s.1)) else (none, x)) at run
    split at run
    · cases found : starts.reverse[port.val]? with
      | none => exact ⟨none, by rwa [found, Option.elim_none] at run⟩
      | some source =>
        have mem : source ∈ starts := List.mem_reverse.mp (List.mem_of_getElem? found)
        have sound := terminalGraph_sound p rounds N root resolve accept motion F a
        have marked := (sound.mem_marks
          (terminalLegal_complete_nil p rounds N root F.dIn) trivial mem).1
        obtain ⟨y, node⟩ := source
        cases node with
        | select state =>
          cases state with
          | start i => exact ⟨some (i, y), by rwa [found, Option.elim_some] at run⟩
          | entered => cases marked
        | exact | arrived | complete => cases marked
    · exact ⟨none, run⟩

private theorem terminalPairedRowMotion_congr (B : PairedRowMotion m K)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (initial : RowCallData m → Context m)
    (row : RowCallData m)
    (agree : ∀ child,
      child.clock <
        TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] →
      motion.move child = B.move child) :
    (terminalPairedRowMotion p rounds N depth F a resolve accept motion
      hN hdepth initial).move row =
    (terminalPairedRowMotion p rounds N depth F a resolve accept B
      hN hdepth initial).move row := by
  funext dir port cursor
  apply Option.ext
  intro out
  change contourMove p rounds N depth F a resolve accept motion hN hdepth
      (initial row) dir port cursor = some out ↔
    contourMove p rounds N depth F a resolve accept B hN hdepth
      (initial row) dir port cursor = some out
  rw [contourMove_eq_some, contourMove_eq_some]
  unfold contourMoveRun
  dsimp only
  rw [terminalGraphReply_congr p rounds N F a resolve accept motion _ B agree]

end TerminalContourSemantics

section RecursiveTerminalMotion

variable (p : EstimatorParams) (rounds N depth : ℕ)
  {α : Type} {ea : α ↪ List Bool} (F : PairedTimeLayerFamily ea) (a : α)
  (resolve : Context m → ℕ → Option TerminalFrame) (accept : Context m → ℕ × Node K → Bool)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (initial : RowCallData m → Context m)

private def motionBelowStep (limit : ℕ)
    (lower : (c : ℕ) → c < limit → PairedRowMotion m K) : PairedRowMotion m K where
  move row :=
    if h : 0 < row.clock ∧ row.clock < limit then
      (terminalPairedRowMotion p rounds N depth F a resolve
        (accept (replayRoot rounds depth (initial row))) (lower row.clock h.2)
        hN hdepth initial).move row
    else fun _ _ _ => none
  inverse row dir i j x y := by
    by_cases h : 0 < row.clock ∧ row.clock < limit
    · simp only [dite_eq_left h]
      exact (terminalPairedRowMotion p rounds N depth F a resolve
        (accept (replayRoot rounds depth (initial row))) (lower row.clock h.2)
        hN hdepth initial).inverse row dir i j x y
    · simp only [dite_eq_right h, reduceCtorEq]

private def terminalMotionBelow (limit : ℕ) : PairedRowMotion m K :=
  Nat.strongRecOn limit (motionBelowStep p rounds N depth F a resolve accept hN hdepth initial)

private theorem terminalMotionBelow_move (limit : ℕ) (row : RowCallData m) :
    (terminalMotionBelow p rounds N depth F a resolve accept hN hdepth initial limit).move row =
      if _h : 0 < row.clock ∧ row.clock < limit then
        (terminalPairedRowMotion p rounds N depth F a resolve
          (accept (replayRoot rounds depth (initial row)))
          (terminalMotionBelow p rounds N depth F a resolve accept hN hdepth initial row.clock)
          hN hdepth initial).move row
      else fun _ _ _ => none := by
  conv_lhs =>
    unfold terminalMotionBelow
    rw [Nat.strongRecOn_eq]
  rfl

/-- Interpret both directions of terminal row motion by recursion on the row
clock. A zero-clock row rejects. Positive rows use the same terminal
traversal with the accepted sources of their replayed row and paired calls to earlier rows. -/
noncomputable def terminalRecursivePairedRowMotion : PairedRowMotion m K where
  move row :=
    (terminalMotionBelow p rounds N depth F a resolve accept
      hN hdepth initial (row.clock + 1)).move row
  inverse row :=
    (terminalMotionBelow p rounds N depth F a resolve accept
      hN hdepth initial (row.clock + 1)).inverse row

private theorem terminalMotionBelow_agree (row : RowCallData m) (limit : ℕ)
    (earlier : row.clock < limit) :
    (terminalMotionBelow p rounds N depth F a resolve accept hN hdepth initial limit).move row =
      (terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
        hN hdepth initial).move row := by
  change _ = (terminalMotionBelow p rounds N depth F a resolve accept
    hN hdepth initial (row.clock + 1)).move row
  rw [terminalMotionBelow_move, terminalMotionBelow_move]
  simp only [earlier, Nat.lt_succ_self, and_true]

/-- At a positive row the recursive motion is the terminal traversal with the
same recursive motion as its lower callback. The root clock bound ensures
that every requested child lies in the portion already defined. -/
theorem terminalRecursivePairedRowMotion_eq (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) :
    let motion := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
      hN hdepth initial
    motion.move row = if 0 < row.clock then
      (terminalPairedRowMotion p rounds N depth F a resolve
        (accept (replayRoot rounds depth (initial row))) motion hN hdepth initial).move row
    else fun _ _ _ => none := by
  intro motion
  change (terminalMotionBelow p rounds N depth F a resolve accept
    hN hdepth initial (row.clock + 1)).move row = _
  rw [terminalMotionBelow_move]
  simp only [Nat.lt_succ_self, and_true]
  split
  · exact terminalPairedRowMotion_congr p rounds N depth F a resolve
      (accept (replayRoot rounds depth (initial row))) _ motion hN hdepth initial row
      (fun child earlier => terminalMotionBelow_agree p rounds N depth F a resolve
        accept hN hdepth initial child row.clock (earlier.trans_le bound))
  · rfl

/-- Zero-clock calls reject before trying a terminal traversal. -/
theorem terminalRecursivePairedRowMotion_zero (row : RowCallData m) (clock : row.clock = 0) :
    (terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
      hN hdepth initial).move row = fun _ _ _ => none := by
  change (terminalMotionBelow p rounds N depth F a resolve accept
    hN hdepth initial (row.clock + 1)).move row = _
  simp [terminalMotionBelow_move, clock]

/-- A recursive lookup returns the endpoint of a completed forward contour
whose column fits. The characterization covers missing ports and overfull
columns, and uses the same lower motion as the executable contour. -/
theorem terminalRecursivePairedRowMotion_position_eq_some_iff (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (x y : ℕ) :
    let motion := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
      hN hdepth initial
    let root := replayRoot rounds depth (initial row)
    let graph := terminalGraph p rounds N root resolve (accept root) motion F a
    let clock := TerminalFrame.stackClock p rounds N root []
    let sink := (y, TerminalState.complete (K := K) [])
    (motion.left row x).map Prod.snd = some y ↔
      0 < row.clock ∧
        ∃ i : Fin K, outgoingPort row = some i ∧
          graph.Reach (x, .select (.start i)) sink ∧
          (graph.marks true (clock + clock + 4) sink).length ≤ K := by
  intro motion root graph clock sink
  have move := terminalRecursivePairedRowMotion_eq p rounds N depth F a resolve accept
    hN hdepth initial row bound
  change motion.move row = _ at move
  by_cases positive : 0 < row.clock
  · rw [ite_eq_left positive] at move
    have sound := terminalGraph_sound p rounds N root resolve (accept root) motion F a
    have legal := terminalLegal_complete_nil p rounds N root F.dIn (K := K)
    constructor
    · intro found
      obtain ⟨⟨j, target⟩, hleft, rfl⟩ := Option.map_eq_some_iff.mp found
      change (outgoingPort row).bind (fun i => motion.move row true i x) =
        some (j, target) at hleft
      obtain ⟨i, port, arrived⟩ := Option.bind_eq_some_iff.mp hleft
      rw [move] at arrived
      obtain ⟨fits, selected⟩ := (terminalPairedRowMotion_forward_eq_some p rounds N depth F a
        resolve (accept root) motion hN hdepth initial row i j x target).mp arrived
      have mem : (x, TerminalState.select (.start i)) ∈
          graph.marks true (clock + clock + 4) sink :=
        List.mem_reverse.mp (List.mem_of_getElem? selected)
      exact ⟨positive, i, port, (sound.mem_marks legal trivial mem).2.2.2, fits⟩
    · rintro ⟨_, i, port, reaches, fits⟩
      obtain ⟨incoming, selected, _, _⟩ :=
        terminalContour_roundTrip_runsTo p rounds N depth F a resolve (accept root) motion
          hN hdepth (initial row) x y i reaches fits
      have arrived := (terminalPairedRowMotion_forward_eq_some p rounds N depth F a
        resolve (accept root) motion hN hdepth initial row i incoming x y).mpr ⟨fits, selected⟩
      rw [← move] at arrived
      unfold PairedRowMotion.left
      exact Option.map_eq_some_iff.mpr
        ⟨(incoming, y), Option.bind_eq_some_iff.mpr ⟨i, port, arrived⟩, rfl⟩
  · rw [ite_eq_right positive] at move
    change ((outgoingPort row).bind (fun i => motion.move row true i x)).map Prod.snd = _ ↔ _
    rw [move]
    cases outgoingPort row <;> simp [positive]

/-- A successful recursive lookup reconstructs the descriptor descent of the
requested port and returns the endpoint of its terminal maps. -/
theorem terminalRecursivePairedRowMotion_position_resolves (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (x y : ℕ) :
    let motion := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
      hN hdepth initial
    let owner := (replayRoot rounds depth (initial row)).withOrdinal row.port
    (motion.left row x).map Prod.snd = some y →
    ∃ o u v incoming, ResolvesOrigin F a p rounds N motion.left resolve owner x o u v incoming ∧
      TerminalFrame.completionEndpoint p rounds N owner o.stack v = some y := by
  intro motion owner found
  obtain ⟨_, port, requested, reaches, _⟩ :=
    (terminalRecursivePairedRowMotion_position_eq_some_iff p rounds N depth F a resolve accept
      hN hdepth initial row bound x y).mp found
  have ordinal : port.val = row.port := by
    unfold outgoingPort at requested
    split at requested
    · exact congrArg Fin.val (Option.some.inj requested).symm
    · cases requested
  have resolved := terminalGraph_resolvesOrigin_of_reach p rounds N
    (replayRoot rounds depth (initial row)) resolve
    (accept (replayRoot rounds depth (initial row))) motion F a x y port reaches
  simpa only [owner, ordinal] using resolved

/-- An admitted descriptor descent yields the requested endpoint when its
positive-clock row's incoming column fits the motion's capacity. -/
theorem terminalRecursivePairedRowMotion_position_of_resolves (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (positive : 0 < row.clock) (x y : ℕ)
    (port : Fin K) (requested : outgoingPort row = some port)
    (o : ExactOrigin) (u v incoming : ℕ) :
    let motion := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
      hN hdepth initial
    let root := replayRoot rounds depth (initial row)
    let owner := root.withOrdinal port.val
    let g := terminalGraph p rounds N root resolve (accept root) motion F a
    let clock := TerminalFrame.stackClock p rounds N root []
    ContourEntriesAdmitted p rounds N root resolve (accept root) motion F a x port →
    ResolvesOrigin F a p rounds N motion.left resolve owner x o u v incoming →
    TerminalFrame.completionEndpoint p rounds N owner o.stack v = some y →
    (g.marks true (clock + clock + 4) (y, .complete [])).length ≤ K →
    (motion.left row x).map Prod.snd = some y := by
  intro motion root owner graph clock admitted descends endpoint fits
  have reached := terminalGraph_reach_of_resolvesOrigin p rounds N root resolve (accept root)
    motion F a x y port descends endpoint admitted
  exact (terminalRecursivePairedRowMotion_position_eq_some_iff p rounds N depth F a resolve
    accept hN hdepth initial row bound x y).mpr ⟨positive, port, requested, reached, fits⟩

/-- A positive row's forward and backward commands run to the recursive
motion's answer. A rejected move returns the original cursor. -/
theorem terminalRecursivePairedRowMotion_runsTo (row : RowCallData m) (positive : 0 < row.clock)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (dir : Bool) (port : Fin K) (x : ℕ) :
    let paired := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
      hN hdepth initial
    let root := replayRoot rounds depth (initial row)
    let proc := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let reply := terminalGraphReply p rounds N F a resolve (accept root) paired root
    let command := if dir then ContourCommand.forward port else .backward port.castSucc
    let params := (initial row, command)
    let move := paired.move row dir port x
    let result := contourMotionAnswer dir x move
    proc.RunsTo params reply (proc.start params, none) x result := by
  intro paired root proc reply command params move result
  have unfoldMove := terminalRecursivePairedRowMotion_eq p rounds N depth F a resolve accept
    hN hdepth initial row bound
  change paired.move row = _ at unfoldMove
  rw [ite_eq_left positive] at unfoldMove
  change proc.RunsTo params reply (proc.start params, none) x
    (contourMotionAnswer dir x (paired.move row dir port x))
  rw [unfoldMove]
  exact contourMove_runsTo p rounds N depth F a resolve (accept root) paired
    hN hdepth (initial row) dir port x

end RecursiveTerminalMotion

/-- An ordinary evaluator request, a terminal move, or a terminal traversal. -/
abbrev TerminalCall (Q : Type) (K : ℕ) := Call Q K ⊕ (TerminalRequest K ⊕ ContourCommand K)

/-- Tag the ordinary and terminal routes, then the move and traversal routes. -/
abbrev encTerminalCall {Q : Type} (eq : Q ↪ List Bool) (K : ℕ) :=
  encSum (encCall eq K) (encSum (encTerminalRequest K) (encFinite (ContourCommand K)))

/-- Tag an ordinary reply or the terminal probe's answer. -/
abbrev encTerminalReply {B : Type} (eb : B ↪ List Bool) (K : ℕ) :=
  encSum (encStackReply eb K) (encTerminalAnswer K)

private def forwardState : TerminalRequest K → Option (State K)
  | .step (.select k) => some k
  | _ => none

private theorem forwardState_space (K : ℕ) :
    let en := encTerminalRequest K
    ComputableInSpace forwardState en (encOption (encState K)) fun q => (en q).length := by
  intro en
  exact (budget_comp_linear (optionElim none (encTerminalState_select_field0?_inSpace K))
    (encTerminalRequest_step_field0?_inSpace K)).of_enc_eq fun q => by
      cases q with
      | step node => cases node <;> rfl
      | idle | back => rfl

/-- Recover the forward source state or the predecessor an inverse selector
will recheck. Its entered records determine the scope of ordinal subcalls. -/
def selectionState (q : TerminalRequest K) : Option (State K) :=
  (forwardState q).or ((inverseSite q).map Prod.fst)

private theorem selectionState_back (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
    (node : TerminalState K) (index : TerminalIndex K) :
    selectionState (.back node index) =
      (inverseSelectionAt p rounds N root (.back node index)).map InverseSelection.previous := by
  simp only [selectionState, forwardState, Option.none_or, inverseSelectionAt, Option.map_map,
    Function.comp_def]

private theorem selectionState_space (K : ℕ) :
    let en := encTerminalRequest K
    ComputableInSpace selectionState en (encOption (encState K)) fun q => (en q).length := by
  intro en
  let left := forwardState_space K
  let es := encState K
  let eg := encSum encTerminalFrame (encSourceRecord (K := K))
  let right := budget_comp_linear (optionElim none (budget_optionSome (fst es eg)))
    (inverseSite_inSpace K)
  refine (budget_ite (budget_optionIsSome left) left right).of_enc_eq ?_
  intro q
  cases h : forwardState q <;> simp [selectionState, h]
  cases inverseSite q <;> rfl

private theorem waitingStep_avoids {α Par Q B S Z : Type}
    {ea : α ↪ List Bool} {ep : Par ↪ List Bool} {eq : Q ↪ List Bool}
    {eb : B ↪ List Bool} {es : S ↪ List Bool} {m K : ℕ}
    (base : ProcSystem ea ep eq eb es)
    (rowCall : OrdinalStack.Request K → Q)
    (blocked : Q) (synthetic : ∀ r, rowCall r ≠ blocked)
    (waiting : List (Call Q K × Z))
    (noMarker : ∀ r ∈ waiting, r.1 ≠ .inl blocked) :
    ∀ f ∈ (waiting.foldr
      (fun r => waitingStep (m := m) base rowCall r.1) (onlyFrames [])).frames,
      f.1 ≠ blocked := by
  let clean (l : List base.Frame) := ∀ f ∈ l, f.1 ≠ blocked
  have empty : clean [] := List.forall_mem_nil _
  have append {x y : List base.Frame} (hx : clean x) (hy : clean y) : clean (x ++ y) :=
    List.forall_mem_append.mpr ⟨hx, hy⟩
  have scopes (requests : List (ForwardTerminal.Request K)) :
      clean (requests.map (scopeFrame base rowCall)) := by
    intro f hf
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    exact synthetic _
  let good (acc : WaitingReplay base.Frame) :=
    clean acc.guard ∧ clean acc.move ∧ clean acc.undo ∧ clean acc.product ∧ clean acc.frames
  have just {frames} (hf : clean frames) : good (onlyFrames frames) :=
    ⟨empty, empty, empty, empty, hf⟩
  let step (r : Call Q K × Z) := waitingStep (m := m) base rowCall r.1
  have fold (l : List (Call Q K × Z)) (hl : ∀ r ∈ l, r.1 ≠ .inl blocked) :
      good (l.foldr step (onlyFrames [])) := by
    induction l with
    | nil => exact just empty
    | cons r l ih =>
      obtain ⟨hr, hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨guard, move, undo, product, frames⟩ := ih hl
      rcases r with ⟨(r | (query | tag)), _⟩
      · apply just
        intro f hf
        rcases List.mem_cons.mp hf with rfl | h
        · exact fun h => hr (congrArg Sum.inl h)
        · exact frames f h
      · exact ⟨scopes _, scopes _, scopes _, empty, frames⟩
      · cases tag with
        | guard => exact just (append guard frames)
        | move => exact ⟨empty, empty, empty, move, frames⟩
        | undo => exact ⟨empty, empty, empty, undo, frames⟩
        | product tag =>
          cases tag <;> first | exact just (append product frames) | exact just frames
        | _ => exact just frames
  obtain ⟨_, _, _, _, frames⟩ := fold waiting noMarker
  exact frames


section TerminalReplay

variable {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool}
  (ordinary : ProcSystem ea ep (encCall eq K) (encStackReply eb K) es)
  (ordinalCall : OrdinalStack.Request K → Q)
  (hrowCall : ComputableInSpace ordinalCall (OrdinalStack.encRequest K) eq
    fun q => (OrdinalStack.encRequest K q).length)

private def selectorScope (q : TerminalRequest K) : List ordinary.Frame :=
  let records := (selectionState q).elim [] State.records
  (TerminalFrame.scopeRequests K m (records.map SourceRecord.terminal)).map
    fun r => (.inl (ordinalCall (scopeRequest r)), none)

include hrowCall in
private theorem selectorScope_space :
    let en := encTerminalRequest K
    ComputableInSpace (selectorScope (m := m) ordinary ordinalCall) en (encList ordinary.encFrame)
      fun q => (en q).length := by
  intro en
  have records := budget_comp_linear (optionElim [] (stateRecords_inSpace K))
    (selectionState_space K)
  have terminals := budget_listMap (encSourceRecord_terminal_budget (budget_id (.refl _))) records
  have requests := budget_comp_linear (TerminalFrame.scopeRequests_inSpace K m) terminals
  have tagged := scopeRequest_space K
  have request := budget_comp_linear hrowCall tagged
  have encoded := budget_sumInl (encC := encSum (encQuery K) (encFinite (Callback K)))
    request
  refine (budget_comp_linear (mapRequestFrames_space ordinary _ encoded) requests).of_enc_eq ?_
  intro q
  unfold selectorScope
  cases selectionState q <;> rfl

variable (m) in
private def terminalReplayStep (q : TerminalCall Q K)
    (waiting : List ordinary.Frame × List ordinary.Frame) :
    List ordinary.Frame × List ordinary.Frame :=
  match q with
  | .inl (.inl q) => ([], (.inl q, none) :: (waiting.1 ++ waiting.2))
  | .inl (.inr q) => ([], (.inr q, none) :: waiting.2)
  | .inr (.inl q) => (selectorScope (m := m) ordinary ordinalCall q, waiting.2)
  | .inr (.inr _) => ([], waiting.2)

private abbrev encTerminalReplay := encPair (encList ordinary.encFrame) (encList ordinary.encFrame)

private theorem appendReplay_space :
    ComputableInSpace (fun x => x.1 ++ x.2) (encTerminalReplay ordinary)
      (encList ordinary.encFrame) fun x => (encTerminalReplay ordinary x).length := by
  let ef := encList ordinary.encFrame
  have first := fst ef ef
  have second := snd ef ef
  have joined := first.append second (fun x => encList_append _ x.1 x.2)
  exact joined.weaken (.add (.refl _) (.refl _))

include hrowCall in
private theorem terminalReplayStep_space :
    let e := encPair (encTerminalReplay ordinary) (encTerminalCall eq K)
    ComputableInSpace (fun x => terminalReplayStep m ordinary ordinalCall x.2 x.1)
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
  let terminal := budget_comp_linear (selectorScope_space (m := m) ordinary ordinalCall hrowCall)
    (snd en (encTerminalRequest K))
  refine (sumElimSnd
    (sumElimSnd (budget_prod (budget_const (encB := ef) []) regular)
      (budget_prod (budget_const (encB := ef) []) motion))
    (sumElimSnd (budget_prod terminal (fst en (encTerminalRequest K)).snd')
      (budget_prod (budget_const (encB := ef) []) (fst en (encFinite (ContourCommand K))).snd')))
    |>.of_enc_eq ?_
  rintro ⟨waiting, (q | q) | (q | cmd)⟩ <;> rfl

include hrowCall in
private theorem terminalReplay_space :
    let e := encList (encTerminalCall eq K)
    ComputableInSpace (fun l => l.foldr (terminalReplayStep m ordinary ordinalCall) ([], []))
      e (encTerminalReplay ordinary) fun l => (e l).length := by
  intro e
  obtain ⟨C, hC⟩ := (selectorScope_space (m := m) ordinary ordinalCall hrowCall).length_le
  refine budget_foldr (terminalReplayStep_space (m := m) ordinary ordinalCall hrowCall)
    (C := 2 * C + 8) ?_ (budget_id (.refl _)) (budget_const ([], []))
  intro q waiting
  rcases q with (q | q) | (q | cmd)
  · simp only [terminalReplayStep, encTerminalReplay, length_encPair, encList_cons, length_frame,
      encList_append, List.length_append, ProcSystem.encFrame, encOption_none, encList_nil,
      List.length_nil, length_encSum, Sum.elim_inl, Nat.add_mul]
    omega
  · simp only [terminalReplayStep, encTerminalReplay, length_encPair, encList_cons, length_frame,
      List.length_append, ProcSystem.encFrame, encOption_none, encList_nil,
      List.length_nil, length_encSum,
      Sum.elim_inl, Sum.elim_inr, Nat.add_mul]
    omega
  · have h := Nat.mul_le_mul_left 2 (hC q)
    simp only [terminalReplayStep, encTerminalReplay, length_encPair, length_encSum, Sum.elim_inr,
      Sum.elim_inl, Nat.mul_add, Nat.add_mul, Nat.mul_one, ← Nat.mul_assoc] at h ⊢
    omega
  · simp only [terminalReplayStep, encTerminalReplay, length_encPair, encList_nil,
      List.length_nil]
    omega

private abbrev encOrdinaryProjection := encPair (encCall eq K) (encList ordinary.encFrame)

/-- Project a terminal call trace onto the ordinary evaluator. An ordinal child
installs the selected row's scope at the site of the call. A motion child uses the
enclosing row, because its query already contains the trail. -/
def terminalProjection (q : TerminalCall Q K) (waiting : List (TerminalCall Q K)) :
    Call Q K × List ordinary.Frame :=
  let replayed := waiting.foldr (terminalReplayStep m ordinary ordinalCall) ([], [])
  match q with
  | .inl (.inl q) => (.inl q, replayed.1 ++ replayed.2)
  | .inl (.inr q) => (.inr q, replayed.2)
  | .inr _ => (.inr (.inl .nop), replayed.2)

private theorem terminalProjection_avoids (blocked : Q)
    (synthetic : ∀ r, ordinalCall r ≠ blocked)
    (q : TerminalCall Q K) (waiting : List (TerminalCall Q K))
    (noMarker : ∀ r ∈ waiting, r ≠ .inl (.inl blocked)) :
    ∀ f ∈ (terminalProjection (m := m) ordinary ordinalCall q waiting).2,
      f.1 ≠ .inl blocked := by
  let clean (l : List ordinary.Frame) := ∀ f ∈ l, f.1 ≠ Sum.inl blocked
  have empty : clean [] := List.forall_mem_nil _
  have append {x y : List ordinary.Frame} (hx : clean x) (hy : clean y) : clean (x ++ y) :=
    List.forall_mem_append.mpr ⟨hx, hy⟩
  have scope (r : TerminalRequest K) : clean (selectorScope (m := m) ordinary ordinalCall r) := by
    intro f hf
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    exact fun h => synthetic _ (Sum.inl.inj h)
  let step := terminalReplayStep m ordinary ordinalCall
  have fold (l : List (TerminalCall Q K)) (hl : ∀ r ∈ l, r ≠ .inl (.inl blocked)) :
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
private theorem terminalProjection_space :
    let e := encPair (encTerminalCall eq K) (encList (encTerminalCall eq K))
    ComputableInSpace (fun x => terminalProjection (m := m) ordinary ordinalCall x.1 x.2)
      e (encOrdinaryProjection ordinary) fun x => (e x).length := by
  intro e
  let et := encTerminalCall eq K
  let en := encTerminalReplay ordinary
  let ordinaryRequest := encCall eq K
  let eg := encSum (encQuery K) (encFinite (Callback K))
  let waiting := budget_comp_linear (terminalReplay_space (m := m) ordinary ordinalCall hrowCall)
    (snd et (encList et))
  let routeInput := budget_prod waiting (fst et (encList et))
  let withScope := budget_comp_linear (appendReplay_space ordinary) (fst en eq)
  let ordinaryRead := sumElimSnd (budget_prod (budget_sumInl (encC := eg) (snd en eq)) withScope)
    (budget_prod (budget_sumInr (encB := eq) (snd en eg)) (fst en eg).snd')
  let terminalInput := encSum (encTerminalRequest K) (encFinite (ContourCommand K))
  let terminalRead : ComputableInSpace (fun x => ((.inr (.inl .nop) : Call Q K), x.1.2))
      (encPair en terminalInput) (encOrdinaryProjection ordinary)
      (fun x => (encPair en terminalInput x).length) :=
    budget_prod (budget_const (encB := ordinaryRequest) (.inr (.inl .nop)))
      (fst en terminalInput).snd'
  exact (budget_comp_linear (sumElimSnd ordinaryRead terminalRead) routeInput).of_enc_eq fun x => by
    obtain ⟨(q | q) | q, waiting⟩ := x <;> unfold terminalProjection <;> rfl

/-- An older ordinary caller remains at the tail of the projected terminal history. -/
theorem terminalProjection_append_ordinary (q : TerminalCall Q K)
    (waiting : List (TerminalCall Q K)) (request : Q) :
    terminalProjection (m := m) ordinary ordinalCall q (waiting ++ [.inl (.inl request)]) =
      (terminalProjection (m := m) ordinary ordinalCall q waiting).map id
        (· ++ [(.inl request, none)]) := by
  let step := terminalReplayStep m ordinary ordinalCall
  let append (acc : List ordinary.Frame × List ordinary.Frame) :=
    (acc.1, acc.2 ++ [(.inl request, none)])
  have distribute (frames : List (TerminalCall Q K)) :
      frames.foldr step ([], [(.inl request, none)]) =
        append (frames.foldr step ([], [])) := by
    apply List.foldr_hom append (g₁ := step) (g₂ := step) (init := ([], []))
    intro f acc
    rcases f with (r | r) | (r | r)
    · simp [step, terminalReplayStep, append, List.append_assoc]
    · rfl
    · rfl
    · rfl
  let oldest : TerminalCall Q K := .inl (.inl request)
  have split : (waiting ++ [oldest]).foldr step ([], []) =
      append (waiting.foldr step ([], [])) := by
    rw [List.foldr_append]
    exact distribute waiting
  unfold terminalProjection
  rw [split]
  rcases q with (r | r) | r
  · simp [step, append, List.append_assoc]
  · rfl
  · rfl

/-- Enter the replayed owner of a forward selection before performing its
ordinal read. The marked root has no entered records. -/
theorem terminalProjection_forward (k : State K) (q : Q) (waiting : List (TerminalCall Q K)) :
    let scope := TerminalFrame.scopeRequests K m (k.records.map SourceRecord.terminal)
    let frames := scope.map (fun r => ((Sum.inl (ordinalCall (.inr (.inr (.inl (.inl r))))),
      none) : ordinary.Frame))
    terminalProjection (m := m) ordinary ordinalCall (.inl (.inl q))
      (Sum.inr (Sum.inl (.step (.select k))) :: waiting) =
        ((Sum.inl q : Call Q K), frames ++
          (terminalProjection (m := m) ordinary ordinalCall (.inr (.inl .idle)) waiting).2) := by
  rfl

private theorem terminalProjection_selection (request : TerminalRequest K) (state : State K)
    (q : Q) (waiting : List (TerminalCall Q K)) (scope : selectionState request = some state) :
    let requests := TerminalFrame.scopeRequests K m (state.records.map SourceRecord.terminal)
    let frames := requests.map (fun r => ((Sum.inl (ordinalCall (.inr (.inr (.inl (.inl r))))),
      none) : ordinary.Frame))
    terminalProjection (m := m) ordinary ordinalCall (.inl (.inl q))
      (Sum.inr (Sum.inl request) :: waiting) =
        ((Sum.inl q : Call Q K), frames ++
          (terminalProjection (m := m) ordinary ordinalCall (.inr (.inl .idle)) waiting).2) := by
  simp only [terminalProjection, List.foldr_cons, terminalReplayStep, selectorScope,
    scope, Option.elim_some, scopeRequest]

/-- Move and return queries already replay their trails. A waiting selector
leaves their ordinary motion requests at the enclosing row. -/
theorem terminalProjection_motion (owner : TerminalRequest K)
    (q : Query K ⊕ Callback K) (waiting : List (TerminalCall Q K)) :
    terminalProjection (m := m) ordinary ordinalCall (.inl (.inr q))
      (Sum.inr (Sum.inl owner) :: waiting) =
      ((Sum.inr q : Call Q K),
        (terminalProjection (m := m) ordinary ordinalCall (.inr (.inl .idle)) waiting).2) := by
  rfl

/-- Recheck an inverse at the recovered predecessor's row. The record being
undone is not part of this scope. -/
theorem terminalProjection_inverse (r : SourceRecord K) (older : List (SourceRecord K))
    (token : Option (Fin K)) (q : Q) (waiting : List (TerminalCall Q K))
    (h : older.isEmpty = token.isSome) :
    let scope := TerminalFrame.scopeRequests K m (older.map SourceRecord.terminal)
    let frames := scope.map (fun r => ((Sum.inl (ordinalCall (.inr (.inr (.inl (.inl r))))),
      none) : ordinary.Frame))
    terminalProjection (m := m) ordinary ordinalCall (.inl (.inl q))
      (Sum.inr (Sum.inl (.back (.select (.entered r older)) (.select token))) :: waiting) =
        ((Sum.inl q : Call Q K), frames ++
          (terminalProjection (m := m) ordinary ordinalCall (.inr (.inl .idle)) waiting).2) := by
  intro scope frames
  cases older with
  | nil =>
    cases token with
    | none => simp at h
    | some _ => rfl
  | cons _ _ =>
    cases token with
    | none => rfl
    | some _ => simp at h

end TerminalReplay

/-- Use the checked child's motion port for the traversal direction. The row
ordinal can differ from this port, particularly when undoing a backward move. -/
def childContourCommand (child : PairedChild m K) : ContourCommand K :=
  if child.forward then .forward child.port else .backward child.port.castSucc

private theorem childContourCommand_space (m K : ℕ) :
    let e := encPairedChild (m := m) (K := K)
    ComputableInSpace childContourCommand e (encFinite (ContourCommand K))
      fun c => (e c).length := by
  intro e
  have child := budget_id (enc := e) (.refl _)
  have port := encPairedChild_port_budget child
  exact budget_ite (encPairedChild_forward_budget child)
    (budget_finite (encC := encFinite (ContourCommand K)) ContourCommand.forward port)
    (budget_finite (encC := encFinite (ContourCommand K))
      (ContourCommand.backward ∘ Fin.castSucc) port)

private def contourReplyPort : Option (ℕ ⊕ TerminalState K) → Option (Fin K)
  | some (.inl n) => if h : n < K then some ⟨n, h⟩ else none
  | some (.inr (.select (.start port))) => some port
  | _ => none

private theorem contourReplyPort_space (K : ℕ) :
    let e := encTerminalAnswer K
    ComputableInSpace contourReplyPort e (encOption (encFinite (Fin K)))
      fun r => (e r).length := by
  intro e
  let ep := encOption (encFinite (Fin K))
  have fromIndex : ComputableInSpace (fun n => contourReplyPort (some (.inl n))) encNat ep
      fun n => (encNat n).length := by
    by_cases hK : 0 < K
    · have value := budget_id (enc := encNat) (.refl _)
      have port := budget_finite (encC := encFinite (Fin K)) id (budget_finMod hK value)
      refine (budget_ite (budget_natLt value (budget_const K))
        (budget_optionSome port) (budget_const none)).of_enc_eq ?_
      intro n
      by_cases hn : n < K
      · simp [contourReplyPort, hn, ep, Nat.mod_eq_of_lt hn]
      · simp [contourReplyPort, hn, ep]
    · refine (budget_const (encB := ep) none).of_enc_eq ?_
      intro n
      have hn : ¬ n < K := by omega
      simp [contourReplyPort, hn]
  have fromNode := budget_comp_linear (optionElim none (encState_start_field0?_inSpace K))
    (encTerminalState_select_field0?_inSpace K)
  refine (optionElim none (sumElim fromIndex fromNode)).of_enc_eq ?_
  rintro (_ | (n | k))
  · rfl
  · rfl
  · cases k with
    | select k => cases k <;> rfl
    | exact | arrived | complete => rfl

/-- Return the contour's opposite motion port on the first move, or the
acknowledgement used by a restoring undo. -/
def productContourReply {B : Type} (undo : Option (Fin K))
    (reply : StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) :
    StackReply B K ⊕ Option (ℕ ⊕ TerminalState K) :=
  .inl (productReply
    (if undo.isSome then .inr (.inl false)
      else (reply.elim (fun _ => none) contourReplyPort).elim (.inr (.inl false)) Sum.inl))

private theorem productContourReply_contourMotionAnswer {B S : Type} {K : ℕ}
    (undo : Option (Fin K)) (dir : Bool) (x : ℕ) (move : Option (Fin K × ℕ))
    (keep : ℕ → S) :
    ((contourMotionAnswer dir x move).map Sum.inr keep).map (productContourReply (B := B) undo) id =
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
          StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)), keep target) = _
        dsimp only [reply]
        rw [dite_eq_left port.isLt]
        rfl

private theorem productContourReply_space {B : Type} (eb : B ↪ List Bool) (K : ℕ)
    (undo : Option (Fin K)) :
    let e := encTerminalReply eb K
    ComputableInSpace (productContourReply undo) e e fun r => (e r).length := by
  intro e
  cases undo with
  | some i => exact budget_const (encB := e) (.inl (productReply (.inr (.inl false))))
  | none =>
    have port := sumElim (budget_const (encIn := encStackReply eb K) none)
      (contourReplyPort_space K)
    let ep := encFinite (ProductVisit.Answer K Bool)
    have answer := budget_comp_linear
      (optionElim (encE := ep) (.inr (.inl false)) (of_finite Sum.inl)) port
    exact (budget_sumInl (budget_comp_linear (productReply_space eb K) answer)).of_enc_eq
      fun r => by
        cases r with
        | inl => rfl
        | inr reply => cases contourReplyPort reply <;> rfl

private def productContourAt (p : EstimatorParams) (rounds N depth : ℕ)
    (undo : Option (Fin K)) (site : Option (Context m × Query K)) : Option (ContourCommand K) :=
  (productRowInput p rounds N depth (undo.elim .left .undo) site).map childContourCommand

private theorem productContourAt_space (p : EstimatorParams) (rounds N depth : ℕ)
    (undo : Option (Fin K)) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    let e := encOption (encMotionSite m K)
    ComputableInSpace (productContourAt p rounds N depth undo) e
      (encOption (encFinite (ContourCommand K))) fun x => (e x).length :=
  (budget_comp_linear (optionElim none (budget_optionSome (childContourCommand_space m K)))
    (productRowInput_space p m K rounds N depth (undo.elim .left .undo) hN hdepth)).of_enc_eq
    fun site => by unfold productContourAt; cases productRowInput .. <;> rfl

private def productContourProc {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
    (p : EstimatorParams) (rounds N depth : ℕ)
    (undo : Option (Fin K)) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    Proc (encOption (encMotionSite m K)) (encTerminalCall eq K)
      (encTerminalReply eb K) (encTerminalReply eb K) :=
  let hc := productContourAt_space (m := m) p rounds N depth undo hN hdepth
  let k := Proc.ask (fun site => .inr (.inr ((productContourAt p rounds N depth undo site).getD
    .tally))) (fun x => productContourReply undo x.2)
    (budget_sumInr (budget_sumInr (budget_optionGetD .tally hc)))
    (budget_comp_linear (productContourReply_space eb K undo) (snd _ _))
  k.guard (.inl (productReply (.inr (.inl false)))) (budget_optionIsSome hc)

private def productMoveToken {Q : Type} : Call Q K → Option (Option (Fin K))
  | .inr (.inr (.product .left)) => some none
  | .inr (.inr (.product (.undo i))) => some (some i)
  | _ => none

private theorem productMoveToken_space {Q : Type} (eq : Q ↪ List Bool) (K : ℕ) :
    let e := encCall eq K
    ComputableInSpace productMoveToken e (encOption (encFinite (Option (Fin K))))
      fun q => (e q).length :=
  (sumElim (budget_const (encIn := eq) none)
    (sumElim (budget_const (encIn := encQuery K) none)
      (of_finite fun t : Callback K => productMoveToken (Q := Q) (.inr (.inr t))))).of_enc_eq
    fun q => by rcases q with _ | (_ | _) <;> rfl

/-- Reconstructed parameters of the shared terminal evaluator. -/
structure TerminalParameters (Par : Type) (m K : ℕ) where
  /-- The ordinary evaluator's parameters. -/
  ordinary : Par
  /-- The active forward selector and its replayed row query. -/
  forwardSelector : State K × Option KeptVisitInput
  /-- The proposed predecessor's selector, when a reverse request has one. -/
  inverseSelector : Option (InverseSelection K)
  /-- The enclosing row and finite entry command for a traversal. -/
  contour : Context m × ContourCommand K
  /-- The owner of a guarded product callback, when its waiting requests match. -/
  motionSite : Option (Context m × Query K)

/-- Frame the ordinary parameters, selectors, and contour before the optional motion site. -/
enc_structure encTerminalParameters (ep : Par ↪ List Bool) : TerminalParameters Par m K where
  ordinary : ep, forwardSelector : (encForwardSelection K),
  inverseSelector : (encOption (encInverseSelection (K := K))),
  contour : (encContourParameters m K), motionSite : (encOption (encMotionSite m K))


/-- Terminal-specific controllers on a stack shared with the ordinary row
evaluator. The product tag records the port for an undo request. -/
inductive TerminalCallbackKind (K : ℕ) where
  /-- Select a forward source or a reverse predecessor. -/
  | selector (forward : Bool)
  /-- Traverse a terminal contour in the selected row. -/
  | contour
  /-- Enter a product child, with the returned port when undoing. -/
  | product (undo : Option (Fin K))
  deriving Fintype

section TerminalEvaluator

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
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (F : PairedTimeLayerFamily ea)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)

local notation "etq" => encTerminalCall eq K
local notation "etb" => encTerminalReply eb K
local notation "etp" => encTerminalParameters (m := m) (K := K) ep

private def evaluatorKind : TerminalCall Q K → Option (ordinary.κ ⊕ TerminalCallbackKind K)
  | .inl q => (productMoveToken q).elim ((ordinary.kind q).map .inl)
      fun i => some (.inr (.product i))
  | .inr (.inl q) =>
    if needsSelection q then some (.inr (.selector (forwardState q).isSome)) else none
  | .inr (.inr _) => some (.inr .contour)

private theorem evaluatorKind_space :
    let _ := ordinary.finite
    ComputableInSpace (evaluatorKind ordinary) etq (encOption (encFinite _))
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
  let mode := budget_optionIsSome (forwardState_space K)
  let tag : ComputableInSpace (fun x : Bool => some (Sum.inr (TerminalCallbackKind.selector x)))
      encBool out fun x => (encBool x).length := of_finite _
  let branch := budget_ite (needsSelection_inSpace K)
    (budget_comp_linear tag mode) (budget_const none)
  refine (sumElim ordinaryKind
    (sumElim branch (budget_const (some (.inr .contour))))).of_enc_eq ?_
  rintro (q | (q | cmd))
  · cases hmove : productMoveToken q <;> cases hk : ordinary.kind q <;>
      simp [evaluatorKind, hmove, hk, out]
  · by_cases h : needsSelection q = true <;> simp [evaluatorKind, h, out]
  · rfl

private def liftTerminalSelector {X : Type} {eX : X ↪ List Bool}
    (controller : RawProc eX (encCall eq K) (encStackReply eb K) (encTerminalAnswer K))
    (parameters : TerminalParameters Par m K → X)
    (space : ComputableInSpace parameters etp eX fun z => (etp z).length) :
    RawProc etp etq etb etb :=
  let k := (controller.comap parameters space).mapAnswers
    (Sum.elim some (fun _ => none)) Sum.inr
    (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (budget_sumInr (budget_id (.refl _)))
  k.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))

/-- Lift an ordinary controller to the terminal stack. -/
private def ordinaryTerminalController (k : ordinary.κ) : RawProc etp etq etb etb :=
  let k := ((ordinary.proc k).comap TerminalParameters.ordinary
    (encTerminalParameters_ordinary_budget ep (budget_id (.refl _)))).mapAnswers
    (Sum.elim some (fun _ => none)) Sum.inl
    (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (budget_sumInl (budget_id (.refl _)))
  k.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))

/-- The terminal-specific controllers, independent of the ordinary system. -/
private def callbackController : TerminalCallbackKind K → RawProc etp etq etb etb
  | .selector true => liftTerminalSelector (ep := ep)
    (forwardSelectionOnStack (m := m)
        (K := K) p N ordinalCall hrowCall ordinalReply hrowReply capacity)
    TerminalParameters.forwardSelector
    (encTerminalParameters_forwardSelector_budget ep (budget_id (.refl _)))
  | .selector false => liftTerminalSelector (ep := ep)
    (backwardSelectionOnStack (m := m)
        (K := K) p N ordinalCall hrowCall ordinalReply hrowReply capacity)
    TerminalParameters.inverseSelector
    (encTerminalParameters_inverseSelector_budget ep (budget_id (.refl _)))
  | .contour =>
    let k := (terminalContourProc p rounds N m K F.dIn depth hN hdepth).comap
      TerminalParameters.contour (encTerminalParameters_contour_budget ep (budget_id (.refl _)))
    let tagged := k.mapAnswers (Sum.elim (fun _ => none) some) Sum.inr
      (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))
      (budget_sumInr (budget_id (.refl _)))
    tagged.mapAsk (fun x => .inr (.inl x.2)) (budget_sumInr (budget_sumInl (snd _ _)))
  | .product undo =>
    (productContourProc (m := m) p rounds N depth undo hN hdepth).raw.comap
      TerminalParameters.motionSite
      (encTerminalParameters_motionSite_budget ep (budget_id (.refl _)))

/-- The terminal stack's controllers. `Sum.elim` keeps the controllers of an ordinary
system with a replaced leaf definitionally equal to the original ones. -/
private def terminalController : ordinary.κ ⊕ TerminalCallbackKind K → RawProc etp etq etb etb :=
  Sum.elim (ordinaryTerminalController ordinary) (callbackController (m := m) ordinalCall
    hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth)

local notation "tctrl" =>
  terminalController (m := m) ordinary ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth

private abbrev encEvaluatorSaved :=
  let _ := ordinary.finite
  encOption (encSigma (encFinite (ordinary.κ ⊕ TerminalCallbackKind K)) fun k => (tctrl k).enc)

local notation "etz" =>
  encEvaluatorSaved (m := m) ordinary ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth
private abbrev EvaluatorTrace :=
  TerminalCall Q K × List (TerminalCall Q K × Option (Σ k, (tctrl k).Z))

local notation "ttrace" =>
  EvaluatorTrace (m := m) ordinary ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth
local notation "etr" => ProcSystem.encRequestStack etq etz

private def liftedProjection {Z : Type} (x : TerminalCall Q K × List (TerminalCall Q K × Z)) :
    Call Q K × List ordinary.Frame :=
  terminalProjection (m := m) ordinary ordinalCall x.1 (x.2.map Prod.fst)

private theorem liftedProjection_erase {Z : Type} (q : TerminalCall Q K)
    (waiting : List (TerminalCall Q K × Option Z)) :
    liftedProjection (m := m) ordinary ordinalCall
        (q, waiting.map fun f => (f.1, (none : Option Z))) =
      liftedProjection (m := m) ordinary ordinalCall (q, waiting) :=
  congrArg (terminalProjection (m := m) ordinary ordinalCall q) List.map_map

include hrowCall in
private theorem liftedProjection_space {Z : Type} (eZ : Z ↪ List Bool) :
    let routeInput := ProcSystem.encRequestStack etq eZ
    ComputableInSpace (liftedProjection (m := m) ordinary ordinalCall) routeInput
      (encOrdinaryProjection ordinary) fun x => (routeInput x).length := by
  intro routeInput
  let stack := encList (encPair etq eZ)
  have waiting := budget_listMap (fst etq eZ) (snd etq stack)
  have projected := budget_comp_linear
    (terminalProjection_space (m := m) ordinary ordinalCall hrowCall)
    (budget_prod (fst etq stack) waiting)
  exact projected.of_enc_eq fun _ => rfl

private def activeTerminal : TerminalCall Q K → Option (TerminalRequest K)
  | .inr (.inl q) => some q
  | _ => none

private def activeContour : TerminalCall Q K → ContourCommand K
  | .inr (.inr cmd) => cmd
  | _ => .tally

private theorem activeTerminal_space :
    ComputableInSpace activeTerminal etq (encOption (encTerminalRequest K))
      fun q => (etq q).length :=
  (sumElim (budget_const (encIn := encCall eq K) none)
    (sumElim (budget_optionSome (budget_id (enc := encTerminalRequest K) (.refl _)))
      (budget_const none))).of_enc_eq fun q => by rcases q with _ | (_ | _) <;> rfl

private theorem activeContour_space :
    ComputableInSpace activeContour etq (encFinite (ContourCommand K)) fun q => (etq q).length :=
  (sumElim (budget_const (encIn := encCall eq K) .tally)
    (sumElim (budget_const (encIn := encTerminalRequest K) .tally)
      (budget_id (.refl _)))).of_enc_eq fun q => by rcases q with _ | (_ | _) <;> rfl

private def evaluatorParametersAt (projection : Call Q K × List ordinary.Frame)
    (request : TerminalCall Q K) (a : α) :=
  let ordinaryPar := ordinary.par (projection, a)
  let req := (activeTerminal request).getD .idle
  let raw := replayContext ordinaryPar
  let root := replayRoot rounds depth raw
  let state := (forwardState req).getD (.entered ⟨⟨0, 0⟩, none⟩ [])
  (⟨ordinaryPar, (state, state.selectionQuery p rounds N root),
    inverseSelectionAt p rounds N root req, (raw, activeContour request),
    motionSite ordinaryPar⟩ : TerminalParameters Par m K)

private def evaluatorParameters (x : ttrace × α) :=
  evaluatorParametersAt ordinary replayContext motionSite p rounds N depth
    (liftedProjection (m := m) ordinary ordinalCall x.1) x.1.1 x.2

include hreplayContext hmotionSite hN hdepth in
private theorem evaluatorParameters_space :
    ComputableInSpace (evaluatorParameters ordinary replayContext motionSite ordinalCall hrowCall
      ordinalReply hrowReply p rounds capacity N depth F hN hdepth) (encPair etr ea) etp
      (fun x => (etr x.1).length + (ea x.2).length.log2) := by
  let cover : CoversContext etr ea _ := .refl _
  have input : (fun x : _ × α => (ea x.2).length.log2) ≼
      (fun x => (etr x.1).length + (ea x.2).length.log2) :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers cover
  have proj := budget_comp_linear
    (liftedProjection_space (m := m) ordinary ordinalCall hrowCall etz) regs
  have par := budget_let (S := fun a => (ea a).length.log2) proj ordinary.par_space cover input
  have raw := budget_comp_linear hreplayContext par
  have root := budget_comp_linear (replayRoot_inSpace m rounds depth) raw
  have active := budget_comp_linear activeTerminal_space regs.fst'
  have req := budget_optionGetD .idle active
  have cmd := budget_comp_linear activeContour_space regs.fst'
  have state := budget_optionGetD (.entered ⟨⟨0, 0⟩, none⟩ [])
    (budget_comp_linear (forwardState_space K) req)
  have fwd := budget_selectionQuery p rounds N depth root state hN hdepth
    (fun x => (replayRoot_valid rounds depth _).1)
    (fun x => (replayRoot_valid rounds depth _).2.1)
    (fun x => (replayRoot_valid rounds depth _).2.2)
  have rev := budget_inverseSelectionAt p rounds N depth root req hN hdepth
    (fun x => (replayRoot_valid rounds depth _).1)
    (fun x => (replayRoot_valid rounds depth _).2.1)
    (fun x => (replayRoot_valid rounds depth _).2.2)
  exact encTerminalParameters_mk_budget ep par (budget_prod state fwd) rev (budget_prod raw cmd)
    (budget_comp_linear hmotionSite par)

private def evaluatorLeafAt (projection : Call Q K × List ordinary.Frame)
    (request : TerminalCall Q K) (live : ℕ × ℕ × C) (a : α) :
    (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C :=
  match request with
  | .inl _ => (ordinary.leaf ((projection, live), a)).map Sum.inl id
  | .inr (.inl q) =>
    let root := replayRoot rounds depth (replayContext (ordinary.par (projection, a)))
    let (word, cursor, memory) := live
    let (reply, target) := terminalLocalReply p rounds N root F a q cursor
    (.inr reply, word, target, memory)
  | .inr (.inr _) => (.inr none, live)

private def evaluatorLeaf (x : (ttrace × (ℕ × ℕ × C)) × α) :=
  evaluatorLeafAt ordinary replayContext p rounds N depth F
    (liftedProjection (m := m) ordinary ordinalCall x.1.1) x.1.1.1 x.1.2 x.2

include hreplayContext hN hdepth in
private theorem evaluatorLeaf_space : ordinary.Spaced →
    let input := encPair etr (encMotionState em)
    ComputableInSpace (evaluatorLeaf ordinary replayContext ordinalCall hrowCall
      ordinalReply hrowReply p rounds capacity N depth F hN hdepth) (encPair input ea)
      (encPair etb (encMotionState em))
      (fun x => (input x.1).length + (ea x.2).length.log2) := by
  intro spaced input
  let cover : CoversContext input ea _ := .refl _
  have logarithm : (fun x : _ × α => (ea x.2).length.log2) ≼
      (fun x => (input x.1).length + (ea x.2).length.log2) :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers cover
  have proj := budget_comp_linear
    (liftedProjection_space (m := m) ordinary ordinalCall hrowCall etz) regs.fst'
  have par := budget_let (S := fun a => (ea a).length.log2) proj ordinary.par_space cover logarithm
  have root := budget_comp_linear (replayRoot_inSpace m rounds depth)
    (budget_comp_linear hreplayContext par)
  have base := budget_let (S := fun a => (ea a).length.log2) (budget_prod proj regs.snd')
    (ordinary.leaf_space spaced) cover logarithm
  have active := budget_comp_linear activeTerminal_space regs.fst'.fst'
  have req := budget_optionGetD .idle active
  have cursor := regs.snd'.snd'.fst'
  have leaf := budget_terminalLocalReply p rounds N F depth root req cursor cover logarithm hN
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

/-- Run terminal traversals and their elementary moves beside an ordinary evaluator
on one stack. Selectors call the existing ordinal and guarded-motion routes.
Exact moves and completions read the cursor at a leaf. A moving product callback
starts another traversal after checking its child row and motion port. -/
def withTerminalEvaluator : ProcSystem ea etp etq etb (encMotionState em) where
  κ := ordinary.κ ⊕ TerminalCallbackKind K
  finite := let _ := ordinary.finite; inferInstance
  kind := evaluatorKind ordinary
  proc := tctrl
  par := evaluatorParameters ordinary replayContext motionSite ordinalCall hrowCall ordinalReply
    hrowReply p rounds capacity N depth F hN hdepth
  leaf := evaluatorLeaf ordinary replayContext ordinalCall hrowCall
    ordinalReply hrowReply p rounds capacity N depth F hN hdepth
  kind_space := evaluatorKind_space ordinary
  par_space := evaluatorParameters_space ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall
    hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
  Spaced := ordinary.Spaced
  leaf_space := evaluatorLeaf_space ordinary replayContext hreplayContext ordinalCall
    hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth

/-- Replacing the leaves of the ordinary system replaces only the leaves of the terminal
evaluator. -/
theorem withTerminalEvaluator_leafVariant
    {ordinary₁ ordinary₀ :
      ProcSystem ea ep (encCall eq K) (encStackReply eb K) (encMotionState em)}
    (hordinary : ordinary₁.LeafVariant ordinary₀) :
    (withTerminalEvaluator ordinary₁ replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN
      hdepth).LeafVariant
    (withTerminalEvaluator ordinary₀ replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth) := by
  obtain ⟨_, _, _, rfl⟩ := hordinary
  exact ⟨_, _, _, rfl⟩

local notation "terminalSystem" =>
  withTerminalEvaluator ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth

/-- The kind used when the terminal evaluator delegates to an ordinary controller. -/
def terminalLiftedKind (k : ordinary.κ) : (terminalSystem).κ := by
  exact Sum.inl k

local notation "liftedKind" =>
  terminalLiftedKind ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth

/-- Lifting an ordinary controller to the terminal stack adds the request's
outer tag and the common kind code, with the controller state unchanged. -/
private theorem terminalEvaluator_lifted_frame_charge :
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

private def terminalOrdinaryFrame (f : ordinary.Frame) : (terminalSystem).Frame :=
  (.inl f.1, f.2.map fun ⟨k, z⟩ => ⟨liftedKind k, z⟩)

private theorem terminalOrdinaryFrame_charge (f : ordinary.Frame) :
    let P := terminalSystem
    let _ := P.finite
    (P.encFrame (terminalOrdinaryFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth f)).length
          + 1 ≤
      (2 * Nat.card P.κ + 3) * ((ordinary.encFrame f).length + 1) := by
  intro P inst
  let lift := terminalOrdinaryFrame ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
  let D := 2 * Nat.card P.κ + 2
  have overhead : (P.encFrame (lift f)).length ≤ (ordinary.encFrame f).length + D := by
    rcases f with ⟨q, _ | ⟨k, z⟩⟩
    · simp only [lift, terminalOrdinaryFrame, Option.map_none, ProcSystem.encFrame,
        length_encPair, encOption_none, List.length_nil]
      have htag : (etq (.inl q)).length = ((encCall eq K) q).length + 1 := rfl
      rw [htag]
      dsimp only [D]
      omega
    · exact terminalEvaluator_lifted_frame_charge ordinary replayContext hreplayContext
        motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
        p rounds capacity N depth F hN hdepth k q z
  change (P.encFrame (lift f)).length + 1 ≤ (D + 1) * _
  have paid : D ≤ D * ((ordinary.encFrame f).length + 1) :=
    Nat.le_mul_of_pos_right D (Nat.succ_pos (ordinary.encFrame f).length)
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem terminalEvaluator_ordinary_body (a : α) (request : Call Q K)
    (safe : productMoveToken request = none)
    (waiting : List (terminalSystem).Frame) (l : List ordinary.Frame)
    (projected : terminalProjection (m := m) ordinary ordinalCall (.inl request)
      (waiting.map Prod.fst) = (request, l))
    (stored : Option (Σ k, (ordinary.proc k).Z)) (answer : Option (StackReply B K))
    (s : ℕ × ℕ × C) :
    let P := terminalSystem
    let lift := terminalOrdinaryFrame ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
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
      (((terminalProjection (m := m) ordinary ordinalCall (.inl request)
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
      change ordinary.par ((terminalProjection (m := m) ordinary ordinalCall
        (.inl request) (waiting.map Prod.fst)), a) = _
      rw [projected]
    have untagged : (stored.map save).bind (untag (Z := fun t => (P.proc t).Z) (tag k)) =
        stored.bind (untag k) := by
      have h := untag_map (Z' := fun t => (P.proc t).Z) tag (fun _ z => z) k stored
      rw [Option.map_id_fun'] at h
      exact h
    let replyTag : StackReply B K → StackReply B K ⊕ Option (ℕ ⊕ TerminalState K) := Sum.inl
    have decode : (answer.map replyTag).bind (Sum.elim some (fun _ => none)) = answer := by
      cases answer <;> rfl
    have step : (P.proc (tag k)).again outer (stored.bind (untag k)) (answer.map replyTag) =
        ((ordinary.proc k).again inner (stored.bind (untag k)) answer).map
          (Prod.map id Sum.inl) Sum.inl := by
      change (tctrl (.inl k)).again _ _ _ = _
      refine (RawProc.again_routed (ordinary.proc k)
        (encTerminalParameters_ordinary_budget ep (budget_id (.refl _)))
        (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
        (budget_sumInl (budget_id (.refl _))) (budget_sumInl (snd _ _)) outer _ _).trans ?_
      rw [hparams, decode]
      rfl
    rw [untagged]
    erw [step]
    cases (ordinary.proc k).again inner (stored.bind (untag k)) answer <;> rfl

private theorem terminalEvaluator_lifted_saves :
    let P := terminalSystem
    ∀ (k : ordinary.κ) (params : TerminalParameters Par m K)
      (z : (ordinary.proc k).Z) (child : TerminalCall Q K),
      (P.proc (liftedKind k)).Saves params z child ↔
        ∃ request, (ordinary.proc k).Saves params.ordinary z request ∧
          child = .inl request := by
  intro P k params z child
  rfl

/-- The terminal stack's controllers reconstruct their next parameters from
the active and waiting requests. A caller's local saved state is immaterial
to this replay. -/
theorem terminalEvaluator_replay_cons (a : α) (q : TerminalCall Q K)
    (caller : (terminalSystem).Frame) (waiting : List (terminalSystem).Frame) :
    let P := terminalSystem
    P.withRequestTrace.par ((q, caller :: waiting), a) =
      P.replayRequest a (P.withRequestTrace.par ((caller.1, waiting), a)) q := by
  intro P
  apply P.withRequestTrace_par_cons a
  intro request frames
  change evaluatorParameters ordinary replayContext motionSite ordinalCall hrowCall
      ordinalReply hrowReply p rounds capacity N depth F hN hdepth ((request, frames.map _), a) =
    evaluatorParameters ordinary replayContext motionSite ordinalCall hrowCall
      ordinalReply hrowReply p rounds capacity N depth F hN hdepth ((request, frames), a)
  have projected := liftedProjection_erase (m := m) ordinary ordinalCall request frames
  exact congrArg (fun pstack =>
    evaluatorParametersAt ordinary replayContext motionSite p rounds N depth pstack request a)
    projected

/-- Terminal leaves have the same reply and shared-state update when replayed
from the request trace with empty saved controller states. -/
theorem terminalEvaluator_replay_leaf (a : α) (q : TerminalCall Q K)
    (waiting : List (terminalSystem).Frame) (s : ℕ × ℕ × C) :
    let P := terminalSystem
    let (_, active, callers) := P.withRequestTrace.par ((q, waiting), a)
    P.withRequestTrace.leaf (((q, waiting), s), a) =
      P.leaf (((active, callers.map fun req => (req, none)), s), a) := by
  intro P
  apply P.withRequestTrace_leaf a
  intro request frames live
  change evaluatorLeaf ordinary replayContext ordinalCall hrowCall ordinalReply hrowReply
      p rounds capacity N depth F hN hdepth (((request, frames.map _), live), a) =
    evaluatorLeaf ordinary replayContext ordinalCall hrowCall ordinalReply hrowReply
      p rounds capacity N depth F hN hdepth (((request, frames), live), a)
  have projected := liftedProjection_erase (m := m) ordinary ordinalCall request frames
  exact congrArg (fun pstack =>
    evaluatorLeafAt ordinary replayContext p rounds N depth F pstack request live a) projected

/-- Select the forward or inverse procedure kind in the combined evaluator. -/
def terminalSelectorKind (forward : Bool) : (terminalSystem).κ := by
  exact Sum.inr (.selector forward)

local notation "selectorKind" =>
  terminalSelectorKind ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth

/-- The forward callback dispatches to ordinal selection and guarded entry. -/
theorem terminalEvaluator_forward_kind (k : State K) :
    (terminalSystem).kind (.inr (.inl (.step (.select k)))) = some (selectorKind true) := by
  rfl

/-- A backward selector dispatches to the inverse controller. -/
theorem terminalEvaluator_inverse_kind (k : TerminalState K) (i : TerminalIndex K)
    (h : needsSelection (.back k i) = true) :
    (terminalSystem).kind (.inr (.inl (.back k i))) = some (selectorKind false) := by
  change (if needsSelection (.back k i) then
      some (Sum.inr (TerminalCallbackKind.selector ((forwardState (.back k i)).isSome)))
    else none) = _
  rw [h]
  rfl

/-- Build the terminal root by replaying the enclosing evaluator requests at
a no-op motion query. The terminal request itself supplies its local trail. -/
def terminalEvaluatorRoot (waiting : List (terminalSystem).Frame) (a : α) : Context m :=
  replayRoot rounds depth (replayContext (ordinary.par (terminalProjection (m := m)
    ordinary ordinalCall (.inr (.inl .idle)) (waiting.map Prod.fst), a)))

local notation "terminalRoot" =>
  terminalEvaluatorRoot ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth

/-- The actual evaluator leaf implements the local graph transition.
It leaves the word and catalytic state unchanged, including on rejection. -/
theorem terminalEvaluator_local (resolve : Context m → ℕ → Option TerminalFrame)
    (accept : ℕ × Node K → Bool) (motion : PairedRowMotion m K)
    (q : TerminalRequest K) (waiting : List (terminalSystem).Frame) (a : α)
    (word x : ℕ) (memory : C) (h : needsSelection q = false) :
    let root := terminalRoot waiting a
    let answer := terminalGraphReply p rounds N F a resolve accept motion root q x
    (terminalSystem).kind (.inr (.inl q)) = none ∧
      (terminalSystem).leaf ((((.inr (.inl q), waiting), (word, x, memory)), a)) =
        (.inr answer.1, word, answer.2, memory) := by
  intro root answer
  constructor
  · change (if needsSelection q then
      some (Sum.inr (TerminalCallbackKind.selector (forwardState q).isSome)) else none) = _
    rw [h]
    rfl
  · change (let result := terminalLocalReply p rounds N root F a q x
            (Sum.inr result.1, word, result.2, memory)) = _
    rw [terminalLocalReply_eq p rounds N root resolve accept motion F a q x h]
    rfl

private theorem terminalEvaluator_lifted_runsTo (k : ordinary.κ)
    (params : TerminalParameters Par m K)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (s : ℕ × ℕ × C) (out : StackReply B K × ℕ × ℕ × C)
    (run : (ordinary.proc k).RunsTo params.ordinary reply
      ((ordinary.proc k).start params.ordinary, none) s out)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) :
    let routed := (terminalSystem).proc (liftedKind k)
    routed.RunsTo params oracle (routed.start params, none) s (out.map Sum.inl id) := by
  intro routed
  let hparams := encTerminalParameters_ordinary_budget ep (m := m) (K := K)
    (budget_id (.refl _))
  let prepared := (ordinary.proc k).comap TerminalParameters.ordinary hparams
  have computed := RawProc.RunsTo.mapAnswers (encB' := etb) (encR' := etb) (p := prepared)
    (c := (prepared.start params, none))
    (oracle' := fun q => oracle (.inl q))
    (decode := Sum.elim some (fun _ => none)) (encode := Sum.inl)
    (hdecode := sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (hencode := budget_sumInl (budget_id (.refl _)))
    (run.comap hparams) (by intro q live; rw [hanswer]; exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInl (snd _ _)) computed

private theorem liftTerminalSelector_runsTo {X : Type} {eX : X ↪ List Bool}
    (controller : RawProc eX (encCall eq K) (encStackReply eb K) (encTerminalAnswer K))
    (params : TerminalParameters Par m K → X)
    (hparams : ComputableInSpace params etp eX fun z => (etp z).length)
    {z : TerminalParameters Par m K}
    {reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C}
    {oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C}
    {s : ℕ × ℕ × C} {out : Option (ℕ ⊕ TerminalState K) × ℕ × ℕ × C}
    (run : controller.RunsTo (params z) reply (controller.start (params z), none) s out)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) :
    let lifted := liftTerminalSelector (ep := ep) controller params hparams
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

/-- A verified forward-selector run with the reconstructed row is a run on
the actual common evaluator. The ordinary subcalls retain their reply tags. -/
theorem terminalEvaluator_forward_runsTo (k : State K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id)
    (live : ℕ × ℕ × C) (out : Option (ℕ ⊕ TerminalState K) × ℕ × ℕ × C) :
    let selector := forwardSelectionOnStack
        (m := m) p N ordinalCall hrowCall ordinalReply hrowReply capacity
    let par := (k, k.selectionQuery p rounds N (terminalRoot waiting a))
    let proc := (terminalSystem).proc (selectorKind true)
    let actual := (terminalSystem).par ((.inr (.inl (.step (.select k))), waiting), a)
    selector.RunsTo par reply (selector.start par, none) live out →
      proc.RunsTo actual oracle (proc.start actual, none) live (.inr out.1, out.2) := by
  intro selector par proc actual run
  exact liftTerminalSelector_runsTo selector TerminalParameters.forwardSelector
    (encTerminalParameters_forwardSelector_budget ep (budget_id (.refl _))) run hanswer

/-- A verified inverse-selector run uses the common evaluator and keeps its
cursor rollback semantics under the reply tag. -/
theorem terminalEvaluator_inverse_runsTo (k : TerminalState K) (i : TerminalIndex K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (hanswer : ∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id)
    (live : ℕ × ℕ × C) (out : Option (ℕ ⊕ TerminalState K) × ℕ × ℕ × C) :
    let selector := backwardSelectionOnStack (m := m) p N ordinalCall hrowCall
      ordinalReply hrowReply capacity
    let par := inverseSelectionAt p rounds N (terminalRoot waiting a) (.back k i)
    let proc := (terminalSystem).proc (selectorKind false)
    let actual := (terminalSystem).par ((.inr (.inl (.back k i)), waiting), a)
    selector.RunsTo par reply (selector.start par, none) live out →
      proc.RunsTo actual oracle (proc.start actual, none) live (.inr out.1, out.2) := by
  intro selector par proc actual run
  exact liftTerminalSelector_runsTo selector TerminalParameters.inverseSelector
    (encTerminalParameters_inverseSelector_budget ep (budget_id (.refl _))) run hanswer


/-- A selector computes the corresponding graph transition from row lookups
and source motion. An inverse query at a root start rejects without a lookup. -/
theorem terminalEvaluator_selector_graph_runsTo (req : TerminalRequest K) (direction : Bool)
    (waiting : List (terminalSystem).Frame) (a : α)
    (resolve : Context m → ℕ → Option TerminalFrame) (accept : ℕ × Node K → Bool)
    (motion : PairedRowMotion m K)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (word x : ℕ) (memory : C) :
    let root := terminalRoot waiting a
    let entry : TerminalCall Q K := .inr (.inl req)
    let proc := (terminalSystem).proc (selectorKind direction)
    let params := (terminalSystem).par ((entry, waiting), a)
    let out := terminalGraphReply p rounds N F a resolve accept motion root req x
    (terminalSystem).kind entry = some (selectorKind direction) →
    (∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) →
    (∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := Q) (B := B)
        (transitionReply ((SourceTour.graph p rounds N root
          motion.left motion.back F a).guardSteps accept)) (.inr (.inl q)) live) →
    (∀ k, selectionState req = some k → ∀ cursor,
      SelectorLookup p rounds capacity N root resolve ordinalCall ordinalReply reply k word cursor
          memory) →
    proc.RunsTo params oracle (proc.start params, none) (word, x, memory)
      (.inr out.1, word, out.2, memory) := by
  intro root entry proc params out dispatched hanswer hmotion hlookup
  have wrong (h : needsSelection req = false) : False := by
    change (if needsSelection req then
      some (Sum.inr (TerminalCallbackKind.selector (forwardState req).isSome)) else none) =
        some (Sum.inr (TerminalCallbackKind.selector direction)) at dispatched
    rw [h] at dispatched
    cases dispatched
  cases req with
  | idle => exact (wrong rfl).elim
  | step node =>
    cases node with
    | exact | arrived | complete => exact (wrong rfl).elim
    | select k =>
      have hd : true = direction :=
        TerminalCallbackKind.selector.inj (Sum.inr.inj (Option.some.inj dispatched))
      subst direction
      exact terminalEvaluator_forward_runsTo ordinary replayContext hreplayContext motionSite
        hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN
            hdepth k
        waiting a reply oracle hanswer (word, x, memory) _
        (forwardSelectionOnStack_runsTo p rounds N root resolve accept motion F a ordinalCall
          hrowCall ordinalReply hrowReply capacity k reply word x memory (hlookup k rfl x)
          hmotion)
  | back node index =>
    have hd : false = direction := by
      change (if needsSelection (.back node index) then
        some (Sum.inr (TerminalCallbackKind.selector false)) else none) =
          some (Sum.inr (TerminalCallbackKind.selector direction)) at dispatched
      split at dispatched
      · exact TerminalCallbackKind.selector.inj (Sum.inr.inj (Option.some.inj dispatched))
      · cases dispatched
    subst direction
    cases index with
    | terminal => cases node <;> exact (wrong rfl).elim
    | select token =>
      cases node with
      | arrived | complete => exact (wrong rfl).elim
      | exact records leaf =>
        exact terminalEvaluator_inverse_runsTo ordinary replayContext hreplayContext motionSite
          hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN
              hdepth
          (.exact records leaf) (.select token) waiting a reply oracle hanswer (word, x, memory) _
          (backwardSelectionOnStack_exact_runsTo p rounds N root resolve accept motion F a
            ordinalCall hrowCall ordinalReply hrowReply capacity reply word memory hmotion
            records leaf token x (fun k found =>
              hlookup k ((selectionState_back p rounds N root _ _).trans found)))
      | select state =>
        apply terminalEvaluator_inverse_runsTo ordinary replayContext hreplayContext motionSite
          hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN
              hdepth
          (.select state) (.select token) waiting a reply oracle hanswer (word, x, memory)
          (out.1, word, out.2, memory)
        cases state with
        | entered r older =>
          exact backwardSelectionOnStack_entry_runsTo p rounds N root resolve accept motion F a
            ordinalCall hrowCall ordinalReply hrowReply capacity reply word memory hmotion
            r older token x (fun k found =>
              hlookup k ((selectionState_back p rounds N root _ _).trans found))
        | start port =>
          let core := backwardSelectionProc (m := m) (K := K) p N
            ordinalCall hrowCall ordinalReply hrowReply capacity
          have run := core.runsTo_raw none reply (word, x, memory)
          have reject : (core.script none).run reply (word, x, memory) =
              (none, word, x, memory) := by
            dsimp only [core, backwardSelectionProc]
            rw [Proc.run_guard]
            rfl
          rw [reject] at run
          exact run

/-- A suspended selector ordinal call is addressed in the selected row. Its
common saved frame, delimiter and outgoing request fit the addressed group's slack
after accounting for the incoming selector request. -/
theorem terminalEvaluator_selector_ordinal_charge :
    let P := terminalSystem
    ∃ C : ℕ, ∀ (forward : Bool) {par : TerminalParameters Par m K}
      {entry : TerminalCall Q K} {z : (P.proc (selectorKind forward)).Z} {next : TerminalCall Q K},
      let query := if forward then par.forwardSelector.2
        else par.inverseSelector.bind InverseSelection.query
      (P.proc (selectorKind forward)).Saves par z next →
      (∀ q : Query K, next ≠ .inl (.inr (.inl q))) →
      (∀ q ∈ query, q.producingGroup < groups q.budget ∧ q.ordinal ≤ max K N) →
      ∃ q r lag, query = some q ∧ next = .inl (.inl (ordinalCall (.inr (.inl r)))) ∧
        lag ≤ q.producingGroup ∧
        (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
          ((⟨lag, i⟩ : TerminalFrame.OrdinalRequest).replay q).validCandidate
            m p.walk capacity N = true) ∧
        (P.encFrame (entry, some ⟨selectorKind forward, z⟩)).length + 1 +
          2 * (etq next).length ≤
          2 * (etq entry).length +
            C * Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  intro P
  let _ := P.finite
  obtain ⟨A, scanBound⟩ := TerminalFrame.resolveKeptProc_saves m p.walk capacity N (max K N)
  obtain ⟨B, wireBound⟩ := (childGuardRequest_space (K := K) ordinalCall hrowCall).length_le
  let D := 2 * Nat.card P.κ + 13
  refine ⟨(2 * B + 1) * A + D, ?_⟩
  intro forward par entry z next query hSave other valid
  let scan := TerminalFrame.resolveKeptProc m p.walk capacity N
  have lookup : ∃ q r frame, query = some q ∧ next = .inl (childGuardRequest ordinalCall r) ∧
      scan.Saves q frame r ∧ ((P.proc (selectorKind forward)).enc z).length ≤
        (scan.enc frame).length + 7 := by
    cases forward <;> rcases hSave with ⟨ordinaryRequest, step, tag⟩
    all_goals
      change next = .inl ordinaryRequest at tag
      subst next
      have noMotion (q : Query K) : ordinaryRequest ≠ sourceCall q :=
        fun h => other q (congrArg Sum.inl h)
    · obtain ⟨a, q, r, frame, ha, hq, tag, step, size⟩ :=
        backwardSelection_ordinal_save p N ordinalCall hrowCall ordinalReply hrowReply capacity
            noMotion step
      refine ⟨q, r, frame, ?_, congrArg Sum.inl tag, step, size⟩
      simp only [query, Bool.false_eq_true, ↓reduceIte, ha, Option.bind_some, hq]
    · obtain ⟨q, r, frame, hq, tag, step, size⟩ :=
        forwardSelection_ordinal_save p N ordinalCall hrowCall ordinalReply hrowReply capacity
            noMotion step
      exact ⟨q, r, frame, hq, congrArg Sum.inl tag, step, size⟩
  obtain ⟨q, r, frame, hq, rfl, hs, size⟩ := lookup
  obtain ⟨group, port⟩ := valid q (Option.mem_def.mpr hq)
  obtain ⟨lag, hl, route, bound⟩ := scanBound group port hs
  refine ⟨q, r, lag, hq, rfl, hl, route, ?_⟩
  let bits := (encOption TerminalFrame.encOrdinalRequest r).length
  let slack := Cslib.RowCompression.dyadicSlack (groups q.budget) (q.producingGroup - lag)
  change (scan.enc frame).length + bits + 1 ≤ A * slack at bound
  have wire : ((encCall eq K) (childGuardRequest ordinalCall r)).length ≤ B * (bits + 1) :=
    wireBound r
  have askLen : (etq (.inl (childGuardRequest ordinalCall r))).length =
      ((encCall eq K) (childGuardRequest ordinalCall r)).length + 1 := rfl
  have kind : (encFinite P.κ (selectorKind forward)).length ≤ Nat.card P.κ :=
    (length_encFinite_lt (α := P.κ) (selectorKind forward)).le
  have overhead : 2 * (encFinite P.κ (selectorKind forward)).length + 13 ≤ D := by
    dsimp only [D]
    omega
  have fixed : D ≤ D * slack :=
    Nat.le_mul_of_pos_right _ (Cslib.RowCompression.dyadicSlack_pos _ _)
  have paid : ((encCall eq K) (childGuardRequest ordinalCall r)).length ≤ B * (A * slack) :=
    wire.trans (Nat.mul_le_mul_left B (by omega))
  rw [P.length_encFrame_some, askLen]
  calc
    _ ≤ 2 * (etq entry).length + (2 * (B * (A * slack)) + A * slack + D * slack) := by omega
    _ = _ := by
      change _ = 2 * (etq entry).length + ((2 * B + 1) * A + D) * slack
      ring

private theorem terminalEvaluator_selector_query (request : TerminalRequest K)
    (waiting : List (terminalSystem).Frame) (a : α) (direction : Bool)
    (kind : (terminalSystem).kind (.inr (.inl request)) = some (selectorKind direction)) :
    let root := terminalRoot waiting a
    let par := (terminalSystem).par ((.inr (.inl request), waiting), a)
    (if direction then par.forwardSelector.2 else par.inverseSelector.bind InverseSelection.query) =
      (selectionState request).bind (State.selectionQuery p rounds N root) := by
  intro root par
  change (if needsSelection request then
    some (Sum.inr (TerminalCallbackKind.selector (forwardState request).isSome)) else none) =
      some (Sum.inr (TerminalCallbackKind.selector direction)) at kind
  by_cases enabled : needsSelection request = true
  · rw [ite_eq_left enabled] at kind
    have move := TerminalCallbackKind.selector.inj (Sum.inr.inj (Option.some.inj kind))
    subst direction
    change (if (forwardState request).isSome then
      ((forwardState request).getD (.entered ⟨⟨0, 0⟩, none⟩ [])).selectionQuery p rounds N root
      else (inverseSelectionAt p rounds N root request).bind InverseSelection.query) =
        (selectionState request).bind (State.selectionQuery p rounds N root)
    cases hf : forwardState request with
    | some state =>
      unfold selectionState
      rw [hf]
      rfl
    | none =>
      unfold selectionState inverseSelectionAt
      rw [hf]
      cases inverseSite request <;> rfl
  · rw [ite_eq_right enabled] at kind
    cases kind

/-- The traversal entry runs the indexed contour controller. -/
def terminalContourKind : (terminalSystem).κ := by
  exact Sum.inr .contour

local notation "contourKind" =>
  terminalContourKind ordinary replayContext hreplayContext motionSite hmotionSite
    ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth

/-- Calls from a traversal use the same validated row as their caller.
The suspended traversal contributes no ordinary row requests. -/
theorem terminalEvaluatorRoot_under_contour (command : ContourCommand K)
    (z : Option (Σ k, ((terminalSystem).proc k).Z))
    (waiting : List (terminalSystem).Frame) (a : α) :
    terminalRoot ((.inr (.inr command), z) :: waiting) a = terminalRoot waiting a := by
  rfl

/-- Each traversal command enters the same contour controller. -/
theorem terminalEvaluator_contour_kind (cmd : ContourCommand K) :
    (terminalSystem).kind (.inr (.inr cmd)) = some contourKind := by
  rfl

/-- Lift a verified traversal to the shared evaluator, with its elementary
moves tagged separately and its cursor stored beside the catalytic registers. -/
theorem terminalEvaluator_contour_runsTo (cmd : ContourCommand K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (reply : TerminalRequest K → ℕ → Option (ℕ ⊕ TerminalState K) × ℕ)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (hanswer : ∀ q word x memory, oracle (.inr (.inl q)) (word, x, memory) =
      (reply q x).map Sum.inr (fun y => (word, y, memory)))
    (word x : ℕ) (memory : C) (out : Option (ℕ ⊕ TerminalState K) × ℕ) :
    let actual := (terminalSystem).par ((.inr (.inr cmd), waiting), a)
    let contourParams := actual.contour
    let contour := terminalContourProc p rounds N m K F.dIn depth hN hdepth
    let proc := (terminalSystem).proc contourKind
    contour.RunsTo contourParams reply (contour.start contourParams, none) x out →
    proc.RunsTo actual oracle (proc.start actual, none)
      (word, x, memory) (.inr out.1, word, out.2, memory) := by
  intro actual contourParams contour proc run
  let contourInput := encTerminalParameters_contour_budget ep
    (budget_id (enc := etp) (.refl _))
  let core := contour.comap TerminalParameters.contour contourInput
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
transitions of the terminal graph for the reconstructed row. -/
theorem terminalEvaluator_tally_runsTo (waiting : List (terminalSystem).Frame) (a : α)
    (resolve : Context m → ℕ → Option TerminalFrame) (accept : ℕ × Node K → Bool)
    (motion : PairedRowMotion m K)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (word target : ℕ) (memory : C) :
    let root := terminalRoot waiting a
    let clock := TerminalFrame.stackClock p rounds N root []
    let graph := terminalGraph p rounds N root resolve accept motion F a
    let count := (graph.marks true (clock + clock + 4) (target, .complete [])).length
    let params := (terminalSystem).par ((.inr (.inr .tally), waiting), a)
    let proc := (terminalSystem).proc contourKind
    (∀ q w x mem, oracle (.inr (.inl q)) (w, x, mem) =
      (terminalGraphReply p rounds N F a resolve accept motion root q x).map Sum.inr
        (fun y => (w, y, mem))) →
    proc.RunsTo params oracle (proc.start params, none)
      (word, target, memory) (.inr (some (.inl (min (K + 1) count))), word, target, memory) := by
  intro root clock graph count params proc reply
  have raw := terminalContour_tally_runsTo p rounds N depth F a resolve accept motion
    hN hdepth params.contour.1 target
  exact terminalEvaluator_contour_runsTo ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall
    ordinalReply hrowReply p rounds capacity N depth F hN hdepth .tally waiting a
    (terminalGraphReply p rounds N F a resolve accept motion root) oracle reply
    word target memory _ raw

/-- Charge the suspended contour and its tagged move request together,
including the incoming command, controller kind and stack delimiter. -/
theorem terminalEvaluator_contour_charge :
    let systemHere := terminalSystem
    let proc := systemHere.proc contourKind
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List systemHere.Frame} {a : α}
      {f : proc.Z} {q : TerminalRequest K},
      let req : TerminalCall Q K := .inr (.inr cmd)
      let ask : TerminalCall Q K := .inr (.inl q)
      let clock := TerminalFrame.stackClock p rounds N (terminalRoot waiting a) []
      proc.Saves (systemHere.par ((req, waiting), a)) f ask →
      (systemHere.encFrame (req, some ⟨contourKind, f⟩)).length + 1 +
          2 * (etq ask).length ≤
        2 * (etq req).length + 2 * Nat.card systemHere.κ + 66 +
          8 * (encNat (cmd.cap + 1)).length + C * (clock + 1) := by
  intro systemHere proc
  let _ := systemHere.finite
  obtain ⟨A, hA⟩ := terminalSaved_charge (m := m) p rounds N K F.dIn
  refine ⟨2 * A, ?_⟩
  intro cmd waiting a f q req ask clock hsave
  let root := terminalRoot waiting a
  change ∃ r, (terminalControl p rounds N root F.dIn).Saves
    (TerminalLegal p rounds N root F.dIn) cmd.cap f r ∧ ask = .inr (.inl r) at hsave
  obtain ⟨r, hr, tag⟩ := hsave
  have move : q = r := Sum.inl.inj (Sum.inr.inj tag)
  subst r
  have group : root.ValidGroup := (replayRoot_valid rounds depth _).2.1
  have bounds := hA group hr
  have frame := systemHere.length_encFrame_some req contourKind f
  have kind : ((encFinite systemHere.κ) contourKind).length ≤ Nat.card systemHere.κ :=
    (length_encFinite_lt (α := systemHere.κ) contourKind).le
  have fs : (proc.enc f).length = (encTerminalContour K f).length := rfl
  have child : (etq ask).length = (encTerminalRequest K q).length + 2 := rfl
  rw [fs] at frame
  rw [frame, child, Nat.mul_assoc]
  change (encTerminalContour K f).length + (encTerminalRequest K q).length ≤
    29 + 4 * (encNat (cmd.cap + 1)).length + A * (clock + 1) at bounds
  omega

private theorem terminalEvaluator_selection_contour_size :
    let P := terminalSystem
    let proc := P.proc contourKind
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {f : proc.Z} {request : TerminalRequest K} {state : State K},
      let entry : TerminalCall Q K := .inr (.inr cmd)
      let ask : TerminalCall Q K := .inr (.inl request)
      let trail := (encList encTerminalFrame (state.records.map SourceRecord.terminal)).length
      proc.Saves (P.par ((entry, waiting), a)) f ask →
      (request = .step (.select state) ∨ ∃ token,
        request = .back (.select state) (.select token)) →
      TerminalFrame.Replays p rounds N (terminalRoot waiting a)
          (state.records.map SourceRecord.terminal) ∧
        (P.encFrame (entry, some ⟨contourKind, f⟩)).length + 1 + 2 * (etq ask).length ≤
        2 * (etq entry).length + C * (trail + 1) := by
  intro P proc
  let _ := P.finite
  let coeff := 15 * (4 * (2 * K + 5))
  let fixed := 2 * Nat.card P.κ + 44 + 4 * (encNat (K + 2)).length + 15 * (4 * K + 12)
  refine ⟨coeff + fixed, ?_⟩
  intro cmd waiting a f request state entry ask trail hsave route
  let root := terminalRoot waiting a
  change ∃ r, (terminalControl p rounds N root F.dIn).Saves
    (TerminalLegal p rounds N root F.dIn) cmd.cap f r ∧ ask = .inr (.inl r) at hsave
  obtain ⟨r, hr, tag⟩ := hsave
  have reqEq : request = r := Sum.inl.inj (Sum.inr.inj tag)
  subst r
  obtain ⟨trailLegal, bound⟩ := terminalSelectionSaved_charge p rounds N root hr route
  refine ⟨trailLegal, ?_⟩
  have cap : (encNat (cmd.cap + 1)).length ≤ (encNat (K + 2)).length := by
    apply Turing.MultiTapeTM.length_encNat_mono
    cases cmd <;> simp [ContourCommand.cap]
  have kind : ((encFinite P.κ) contourKind).length ≤ Nat.card P.κ :=
    (length_encFinite_lt (α := P.κ) contourKind).le
  have frameLen : (proc.enc f).length = (encTerminalContour K f).length := rfl
  have askLen : (etq ask).length = (encTerminalRequest K request).length + 2 := rfl
  rw [P.length_encFrame_some, frameLen, askLen]
  change 2 * (etq entry).length + 2 * ((encFinite P.κ) contourKind).length +
      (encTerminalContour K f).length + 3 + 1 + 2 * ((encTerminalRequest K request).length + 2) ≤
    2 * (etq entry).length + (coeff + fixed) * (trail + 1)
  have rearrange : 36 + 4 * (encNat (cmd.cap + 1)).length +
      15 * (4 * (2 * K + 5) * trail + 4 * K + 12) =
      coeff * trail + (36 + 4 * (encNat (cmd.cap + 1)).length + 15 * (4 * K + 12)) := by
    simp only [coeff, Nat.mul_add, ← Nat.mul_assoc]
    omega
  change _ ≤ 36 + 4 * (encNat (cmd.cap + 1)).length +
    15 * (4 * (2 * K + 5) * trail + 4 * K + 12) at bound
  rw [rearrange] at bound
  have allowance : 2 * ((encFinite P.κ) contourKind).length + 8 +
      (36 + 4 * (encNat (cmd.cap + 1)).length + 15 * (4 * K + 12)) ≤ fixed := by
    dsimp only [fixed]
    omega
  have need : coeff * trail + fixed ≤ (coeff + fixed) * (trail + 1) := by
    simp only [Nat.add_mul, Nat.mul_succ]
    omega
  apply le_trans _ (Nat.add_le_add_left need _)
  omega

private theorem terminalEvaluator_selection_motion_pay (forward : Bool)
    {entry ask : TerminalCall Q K} {frame : (terminalSystem).Frame}
    {z : ((terminalSystem).proc (selectorKind forward)).Z} {q : Query K}
    {A B D bits rootClock childClock : ℕ}
    (contourSize : ((terminalSystem).encFrame frame).length + 1 + 2 * (etq ask).length ≤
      2 * (etq entry).length + A * (bits + 1))
    (selectorSize : (((terminalSystem).proc (selectorKind forward)).enc z).length +
      2 * (encQuery K q).length + 1 ≤ B * (bits + 1))
    (pays : bits + 1 + D * childClock ≤ D * rootClock) :
    let P := terminalSystem
    let _ := P.finite
    let C := (A + B + (2 * Nat.card P.κ + 13)) * D
    let motion : TerminalCall Q K := .inl (.inr (.inl q))
    (P.encFrame frame).length + 1 +
        ((P.encFrame (ask, some ⟨selectorKind forward, z⟩)).length +
          1 + 2 * (etq motion).length) + C * childClock ≤
      2 * (etq entry).length + C * rootClock := by
  intro P _ C motion
  let fixed := 2 * Nat.card P.κ + 13
  have kind : ((encFinite P.κ) (selectorKind forward)).length ≤ Nat.card P.κ :=
    (length_encFinite_lt (α := P.κ) (selectorKind forward)).le
  have motionLen : (etq motion).length = (encQuery K q).length + 3 := rfl
  have paidSelector : (P.encFrame (ask, some ⟨selectorKind forward, z⟩)).length + 1 +
      2 * (etq motion).length ≤ 2 * (etq ask).length + (B + fixed) * (bits + 1) := by
    rw [P.length_encFrame_some, motionLen, Nat.add_mul]
    have budget : 2 * ((encFinite P.κ) (selectorKind forward)).length + 9 ≤ fixed := by
      dsimp only [fixed]
      omega
    have overhead : fixed ≤ fixed * (bits + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change ((P.proc (selectorKind forward)).enc z).length +
      2 * (encQuery K q).length + 1 ≤ B * (bits + 1) at selectorSize
    omega
  have paid := Nat.mul_le_mul_left (A + B + fixed) pays
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_mul, Nat.add_mul] at paid
  rw [Nat.add_mul] at paidSelector
  change (P.encFrame frame).length + 1 +
      ((P.encFrame (ask, some ⟨selectorKind forward, z⟩)).length +
        1 + 2 * (etq motion).length) +
      ((A + B + fixed) * D) * childClock ≤
    2 * (etq entry).length + ((A + B + fixed) * D) * rootClock
  change (P.encFrame frame).length + 1 + 2 * (etq ask).length ≤
    2 * (etq entry).length + A * (bits + 1) at contourSize
  omega

/-- A forward contour and its suspended selector fit within the clock released
by the selected product child. The bound includes both encoded frames, both
stack delimiters and the outgoing motion request. -/
theorem terminalEvaluator_forward_motion_charge :
    let P := terminalSystem
    let contour := P.proc contourKind
    let selector := P.proc (selectorKind true)
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {state : State K} {f : contour.Z} {z : selector.Z} {q : Query K}
      {tag : ProductVisit.Request K} {child : PairedChild m K},
      let entry : TerminalCall Q K := .inr (.inr cmd)
      let ask : TerminalCall Q K := .inr (.inl (.step (.select state)))
      let motion : TerminalCall Q K := .inl (.inr (.inl q))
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
  obtain ⟨A, hA⟩ := terminalEvaluator_selection_contour_size ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth
  obtain ⟨B, hB⟩ := forwardSelection_motion_size (m := m) (K := K)
    p N ordinalCall hrowCall ordinalReply hrowReply capacity
  obtain ⟨D, hD⟩ := pairedSite_child_trail_charge (m := m) p rounds N depth K
  let fixed := 2 * Nat.card P.κ + 13
  refine ⟨(A + B + fixed) * D, ?_⟩
  intro cmd waiting a state f z q tag child entry ask motion frame root hsave selected lower
  have lowered := (Option.filter_eq_some_iff.mp lower).1
  obtain ⟨addr, address, pays⟩ := hD (replayRoot_valid rounds depth _).2.1 lowered
  have actual := (hA (state := state) hsave (.inl rfl)).2
  let raw := forwardSelectionOnStack (m := m) (K := K) p N
    ordinalCall hrowCall ordinalReply hrowReply capacity
  obtain ⟨request, transition, he⟩ : ∃ request,
      raw.Saves (state, state.selectionQuery p rounds N root) z request ∧
      motion = .inl request := selected
  have requestEq : request = .inr (.inl q) := (Sum.inl.inj he).symm
  subst request
  obtain ⟨record, trail, selectorSize⟩ := hB address transition
  let bits := (encList encTerminalFrame (addr.origin.stack.drop addr.offset)).length
  have suffix : (encList encTerminalFrame (state.records.map SourceRecord.terminal)).length ≤
      bits := by
    simp only [bits, trail, encList_cons, List.length_append, length_frame]
    omega
  have contourSize :
      (P.encFrame frame).length + 1 + 2 * (etq ask).length ≤
        2 * (etq entry).length + A * (bits + 1) :=
    actual.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left A (Nat.succ_le_succ suffix)) (2 * (etq entry).length))
  exact terminalEvaluator_selection_motion_pay ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
    true (z := z) (q := q) contourSize selectorSize pays

/-- An inverse contour and its selector fit in the clock released by a checked
product child. Recovery and rollback replay the same trail, and the bound
includes the saved comparison bit and the tagged motion request. -/
theorem terminalEvaluator_backward_motion_charge :
    let P := terminalSystem
    let contour := P.proc contourKind
    let selector := P.proc (selectorKind false)
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {record : SourceRecord K} {older : List (SourceRecord K)} {token : Option (Fin K)}
      {f : contour.Z} {z : selector.Z} {q : Query K}
      {tag : ProductVisit.Request K} {child : PairedChild m K},
      let entry : TerminalCall Q K := .inr (.inr cmd)
      let request : TerminalRequest K := .back (.select (.entered record older)) (.select token)
      let ask : TerminalCall Q K := .inr (.inl request)
      let motion : TerminalCall Q K := .inl (.inr (.inl q))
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
  obtain ⟨A, hA⟩ := terminalEvaluator_selection_contour_size ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth
  obtain ⟨B, hB⟩ := backwardSelection_motion_size (m := m) (K := K)
    p rounds N ordinalCall hrowCall ordinalReply hrowReply capacity
  obtain ⟨D, hD⟩ := pairedSite_child_trail_charge (m := m) p rounds N depth K
  refine ⟨(A + B + (2 * Nat.card P.κ + 13)) * D, ?_⟩
  intro cmd waiting a record older token f z q tag child entry request ask motion frame root
    hsave selected lower
  have lowered := (Option.filter_eq_some_iff.mp lower).1
  obtain ⟨addr, address, pays⟩ := hD (replayRoot_valid rounds depth _).2.1 lowered
  have actual := (hA (state := .entered record older) hsave (.inr ⟨token, rfl⟩)).2
  let raw := backwardSelectionOnStack (m := m) (K := K) p N
    ordinalCall hrowCall ordinalReply hrowReply capacity
  obtain ⟨ordinaryRequest, transition, he⟩ : ∃ ordinaryRequest,
      raw.Saves (inverseSelectionAt p rounds N root request) z ordinaryRequest ∧
      motion = .inl ordinaryRequest := selected
  have requestEq : ordinaryRequest = .inr (.inl q) := (Sum.inl.inj he).symm
  subst ordinaryRequest
  obtain ⟨trail, selectorSize⟩ := hB (initial := root) (token := token) address transition
  rw [trail] at selectorSize pays
  exact terminalEvaluator_selection_motion_pay ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
    false (z := z) (q := q) actual selectorSize pays

/-- The selected motion, including a no-op between selector phases, fits in
one linear reserve at the current contour clock. -/
private theorem terminalEvaluator_selection_motion_charge :
    let P := terminalSystem
    let contour := P.proc contourKind
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {request : TerminalRequest K} {direction : Bool} {f : contour.Z}
      {z : (P.proc (selectorKind direction)).Z} {q : Query K},
      let entry : TerminalCall Q K := .inr (.inr cmd)
      let ask : TerminalCall Q K := .inr (.inl request)
      let motion : TerminalCall Q K := .inl (.inr (.inl q))
      let frame : P.Frame := (entry, some ⟨contourKind, f⟩)
      let fs : P.Frame := (ask, some ⟨selectorKind direction, z⟩)
      let root := terminalRoot waiting a
      P.kind ask = some (selectorKind direction) →
      contour.Saves (P.par ((entry, waiting), a)) f ask →
      (P.proc (selectorKind direction)).Saves (P.par ((ask, frame :: waiting), a)) z motion →
      ((P.encFrame frame).length + (P.encFrame fs).length + 2 + 2 * (etq motion).length ≤
        2 * (etq entry).length + C * ((root.query.getD ⟨0, 0, 0⟩).budget + 1)) ∧
      (q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i))) ∧
      (q ≠ .nop → (direction = true ∧ ∃ state, request = .step (.select state)) ∨
        (direction = false ∧ ∃ record older token,
          request = .back (.select (.entered record older)) (.select token))) := by
  intro P contour
  let _ := P.finite
  obtain ⟨A, hA⟩ := terminalEvaluator_selection_contour_size ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth
  obtain ⟨Fwd, hF⟩ := forwardSelection_motion_charge (m := m) (K := K)
    p N ordinalCall hrowCall ordinalReply hrowReply capacity
  obtain ⟨Bwd, hB⟩ := backwardSelection_motion_charge (m := m) (K := K)
    p rounds N ordinalCall hrowCall ordinalReply hrowReply capacity
  obtain ⟨T, hT⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  obtain ⟨D, hD⟩ := TerminalFrame.candidate_charge m p.walk N
  obtain ⟨E, hE⟩ := terminalEvaluator_contour_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F
        hN hdepth
  let exactCost := 2 * Nat.card P.κ + 66 + 8 * (encNat (K + 2)).length +
    (2 * Nat.card P.κ + 13) + 13 + 2 * (encQuery K (Query.nop : Query K)).length
  let coeff := T + 2 * D + 1
  let selectorCoeff := Fwd + Bwd
  let ordinaryCost := (A + selectorCoeff + (2 * Nat.card P.κ + 13)) * coeff
  refine ⟨ordinaryCost + (E + exactCost), ?_⟩
  intro cmd waiting a req direction f z q entry ask motion frame fs root kind hc hs
  let clock := (root.query.getD ⟨0, 0, 0⟩).budget
  have route : ((direction = true ∧ ∃ state, req = .step (.select state)) ∨
        (direction = false ∧ ∃ record older token,
          req = .back (.select (.entered record older)) (.select token))) ∨
      (direction = false ∧ ∃ records leaf token,
        req = .back (.exact records leaf) (.select token)) := by
    change (if needsSelection req then
      some (Sum.inr (TerminalCallbackKind.selector (forwardState req).isSome)) else none) =
        some (Sum.inr (TerminalCallbackKind.selector direction)) at kind
    by_cases active : needsSelection req = true
    · rw [ite_eq_left active] at kind
      have directionEq := TerminalCallbackKind.selector.inj (Sum.inr.inj (Option.some.inj kind))
      subst direction
      cases req with
      | idle => cases active
      | step node =>
        cases node with
        | select state => exact .inl (.inl ⟨rfl, state, rfl⟩)
        | exact | arrived | complete => cases active
      | back node index =>
        cases index with
        | terminal i token => cases node <;> cases active
        | select token =>
          cases node with
          | select state =>
            cases state with
            | start port =>
              let raw := backwardSelectionOnStack (m := m) (K := K) p N
                ordinalCall hrowCall ordinalReply hrowReply capacity
              obtain ⟨request, transition, _⟩ : ∃ request,
                  raw.Saves none z request ∧ motion = .inl request := hs
              change False at transition
              exact transition.elim
            | entered record older => exact .inl (.inr ⟨rfl, record, older, token, rfl⟩)
          | exact records leaf => exact .inr ⟨rfl, records, leaf, token, rfl⟩
          | arrived | complete => cases active
    · rw [ite_eq_right active] at kind
      cases kind
  rcases route with route | ⟨rfl, records, leaf, token, rfl⟩
  swap
  · let raw := backwardSelectionOnStack (m := m) (K := K) p N
      ordinalCall hrowCall ordinalReply hrowReply capacity
    obtain ⟨request, transition, tag⟩ : ∃ request,
        raw.Saves (inverseSelectionAt p rounds N root
          (.back (.exact records leaf) (.select token))) z request ∧
          motion = .inl request := hs
    obtain rfl : request = .inr (.inl q) := (Sum.inl.inj tag).symm
    obtain ⟨idle, hl⟩ := backwardSelection_exact_motion p rounds N
      ordinalCall hrowCall ordinalReply hrowReply capacity transition
    refine ⟨?_, ?_, fun moving => (moving idle).elim⟩
    swap
    · subst q
      exact ⟨trivial, by simp⟩
    subst q
    change (raw.enc z).length ≤ 12 at hl
    have charged := hE hc
    change (P.encFrame frame).length + 1 + 2 * (etq ask).length ≤
      2 * (etq entry).length + 2 * Nat.card P.κ + 66 +
        8 * (encNat (cmd.cap + 1)).length + E * (TerminalFrame.stackClock p rounds N root [] + 1)
      at charged
    rw [TerminalFrame.stackClock_nil] at charged
    have cap : (encNat (cmd.cap + 1)).length ≤ (encNat (K + 2)).length := by
      apply Turing.MultiTapeTM.length_encNat_mono
      cases cmd <;> simp [ContourCommand.cap]
    have selKind : (encFinite P.κ (selectorKind false)).length ≤ Nat.card P.κ :=
      (length_encFinite_lt (α := P.κ) (selectorKind false)).le
    have sel : (P.encFrame fs).length + 1 + 2 * (etq motion).length ≤
        2 * (etq ask).length + (2 * Nat.card P.κ + 13) +
          13 + 2 * (encQuery K (Query.nop : Query K)).length := by
      change (P.encFrame (ask, some ⟨selectorKind false, z⟩)).length + 1 +
        2 * (etq (.inl (.inr (.inl (Query.nop : Query K))))).length ≤ _
      rw [P.length_encFrame_some]
      change 2 * (etq ask).length + 2 * (encFinite P.κ (selectorKind false)).length +
        (raw.enc z).length + 3 + 1 + 2 * ((encQuery K (Query.nop : Query K)).length + 3) ≤ _
      omega
    have const : exactCost ≤ exactCost * (clock + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos clock)
    change (P.encFrame frame).length + (P.encFrame fs).length + 2 + 2 * (etq motion).length ≤
      2 * (etq entry).length + (ordinaryCost + (E + exactCost)) * (clock + 1)
    rw [Nat.add_mul, Nat.add_mul]
    have constantPay : 2 * Nat.card P.κ + 66 + 8 * (encNat (cmd.cap + 1)).length +
        (2 * Nat.card P.κ + 13) + 13 + 2 * (encQuery K (Query.nop : Query K)).length ≤
        exactCost * (clock + 1) := by
      refine le_trans ?_ const
      dsimp only [exactCost]
      omega
    change _ ≤ _ + E * (clock + 1) at charged
    omega
  let reserve := coeff * (clock + 1)
  have trailBound (state : State K) (legal : TerminalFrame.Replays p rounds N root
      (state.records.map SourceRecord.terminal)) (selected : Option TerminalFrame)
      (found : ∀ t ∈ selected, ∃ row, state.selectionQuery p rounds N root = some row ∧
        t ∈ TerminalFrame.candidates m p.walk N row) :
      (encList encTerminalFrame
        (selected.toList ++ state.records.map SourceRecord.terminal)).length + 1 ≤ reserve := by
    obtain ⟨owner, replayed⟩ := legal
    obtain ⟨group, clockLe, trail⟩ := hT (replayRoot_valid rounds depth _).2.1 replayed
    have old : (encList encTerminalFrame (state.records.map SourceRecord.terminal)).length ≤
        T * (clock + 1) := by
      change _ + T * (owner.query.getD ⟨0, 0, 0⟩).budget ≤ T * clock at trail
      rw [Nat.mul_succ]
      omega
    change (owner.query.getD ⟨0, 0, 0⟩).budget ≤ clock at clockLe
    have sum := Nat.add_le_add_right old (2 * D * (clock + 1) + (clock + 1))
    change _ ≤ T * (clock + 1) + (2 * D * (clock + 1) + (clock + 1)) at sum
    dsimp only [reserve, coeff]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    cases selected with
    | none =>
      change (encList encTerminalFrame (state.records.map SourceRecord.terminal)).length + 1 ≤ _
      omega
    | some t =>
      obtain ⟨query, hquery, candidate⟩ := found t (by simp)
      unfold State.selectionQuery at hquery
      rw [replayed, Option.bind_some] at hquery
      obtain ⟨row, rowEq, budget, producing⟩ := state.selectionContext_query hquery
      have groupBound : query.producingGroup < groups query.budget := by
        rw [budget, producing]
        exact (Context.validGroup_iff_of_row rowEq).1 group
      have queryLe : query.budget ≤ clock := by
        rwa [Context.query_of_row rowEq, Option.getD_some, ← budget] at clockLe
      have slack : t.slack query ≤ clock + 1 :=
        (dyadicSlack_groups_le query.budget (query.producingGroup - t.groupLag)).trans
          (Nat.succ_le_succ queryLe)
      have cost := (hD groupBound candidate).trans (Nat.mul_le_mul_left D slack)
      change (encList encTerminalFrame
        (t :: state.records.map SourceRecord.terminal)).length + 1 ≤ _
      simp only [encList_cons, List.length_append, length_frame]
      rw [Nat.mul_assoc]
      have twice := Nat.mul_le_mul_left 2 cost
      omega
  have combine (state : State K) (selected : Option TerminalFrame)
      (found : ∀ t ∈ selected, ∃ row, state.selectionQuery p rounds N root = some row ∧
        t ∈ TerminalFrame.candidates m p.walk N row)
      (legal : TerminalFrame.Replays p rounds N root (state.records.map SourceRecord.terminal))
      (hframe : (P.encFrame frame).length + 1 + 2 * (etq ask).length ≤
        2 * (etq entry).length + A *
          ((encList encTerminalFrame (state.records.map SourceRecord.terminal)).length + 1))
      (hsel : ((P.proc (selectorKind direction)).enc z).length + 2 * (encQuery K q).length + 1 ≤
        selectorCoeff * ((encList encTerminalFrame
          (selected.toList ++ state.records.map SourceRecord.terminal)).length + 1)) :
      (P.encFrame frame).length + (P.encFrame fs).length + 2 + 2 * (etq motion).length ≤
        2 * (etq entry).length + (A + selectorCoeff + (2 * Nat.card P.κ + 13)) * reserve := by
    let bits := (encList encTerminalFrame
      (selected.toList ++ state.records.map SourceRecord.terminal)).length
    have old : (encList encTerminalFrame (state.records.map SourceRecord.terminal)).length ≤
        bits := by
      simp only [bits, encList_append, List.length_append]
      omega
    have head := hframe.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left A (Nat.succ_le_succ old)) _)
    have available : bits + 1 + coeff * 0 ≤ coeff * (clock + 1) := by
      simpa only [Nat.mul_zero, Nat.add_zero] using trailBound state legal selected found
    have paid := terminalEvaluator_selection_motion_pay ordinary replayContext hreplayContext
      motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth
          F hN
      hdepth direction (z := z) (q := q) head hsel available
    change _ + (A + selectorCoeff + (2 * Nat.card P.κ + 13)) * coeff * 0 ≤ _ at paid
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_assoc] at paid
    change (P.encFrame frame).length + 1 +
        ((P.encFrame fs).length + 1 + 2 * (etq motion).length) ≤
      2 * (etq entry).length + (A + selectorCoeff + (2 * Nat.card P.κ + 13)) * reserve at paid
    omega
  suffices result : ((P.encFrame frame).length + (P.encFrame fs).length + 2 +
      2 * (etq motion).length ≤ 2 * (etq entry).length +
        (A + selectorCoeff + (2 * Nat.card P.κ + 13)) * reserve) ∧
      q.Normalized ∧ (∀ k i, q ≠ .pre k (.motion i)) by
    obtain ⟨bound, queryShape⟩ := result
    have paid : (P.encFrame frame).length + (P.encFrame fs).length + 2 +
        2 * (etq motion).length ≤ 2 * (etq entry).length + ordinaryCost * (clock + 1) := by
      simpa only [reserve, ordinaryCost, Nat.mul_assoc] using bound
    exact ⟨paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _),
      queryShape, fun _ => route⟩
  rcases route with ⟨rfl, state, rfl⟩ | ⟨rfl, record, older, token, rfl⟩
  · obtain ⟨legal, contourSize⟩ := hA (state := state) hc (.inl rfl)
    let raw := forwardSelectionOnStack (m := m) (K := K) p N
      ordinalCall hrowCall ordinalReply hrowReply capacity
    obtain ⟨call, transfer, tag⟩ : ∃ call,
        raw.Saves (state, state.selectionQuery p rounds N root) z call ∧
        motion = .inl call := hs
    obtain rfl : call = .inr (.inl q) := (Sum.inl.inj tag).symm
    obtain ⟨selected, found, size, _, queryShape⟩ := hF transfer
    have allowed := size.trans (Nat.mul_le_mul_right _ (Nat.le_add_right Fwd Bwd))
    exact ⟨combine state selected found legal contourSize allowed, queryShape⟩
  · let state : State K := .entered record older
    obtain ⟨legal, contourSize⟩ := hA (state := state) hc (.inr ⟨token, rfl⟩)
    let raw := backwardSelectionOnStack (m := m) (K := K) p N
      ordinalCall hrowCall ordinalReply hrowReply capacity
    obtain ⟨call, transfer, tag⟩ : ∃ call,
        raw.Saves (inverseSelectionAt p rounds N root
          (.back (.select state) (.select token))) z call ∧ motion = .inl call := hs
    obtain rfl : call = .inr (.inl q) := (Sum.inl.inj tag).symm
    obtain ⟨size, _, queryShape⟩ := hB (initial := root) (token := token) transfer
    have allowed := size.trans (Nat.mul_le_mul_right _ (Nat.le_add_left Bwd Fwd))
    exact ⟨combine state none (by simp) legal contourSize allowed, queryShape⟩

/-- The selected product's clock drop pays for the contour and selector, as
well as the fixed extra cost of the guarded callback chain. Inverse rollback
uses the forward edge of the same selected row. -/
private theorem terminalEvaluator_selection_product_charge (B : ℕ) :
    let P := terminalSystem
    let contour := P.proc contourKind
    ∃ C : ℕ, ∀ {cmd : ContourCommand K} {waiting : List P.Frame} {a : α}
      {request : TerminalRequest K} {forward rollback : Bool} {f : contour.Z}
      {z : (P.proc (selectorKind forward)).Z} {q : Query K}
      {undo : Option (Fin K)} {child : PairedChild m K} {tailCost : ℕ},
      let entry : TerminalCall Q K := .inr (.inr cmd)
      let ask : TerminalCall Q K := .inr (.inl request)
      let motion : TerminalCall Q K := .inl (.inr (.inl q))
      let frame : P.Frame := (entry, some ⟨contourKind, f⟩)
      let selector : P.Frame := (ask, some ⟨selectorKind forward, z⟩)
      let root := terminalRoot waiting a
      ((forward = true ∧ ∃ state, request = .step (.select state)) ∨
        (forward = false ∧ ∃ record older token,
          request = .back (.select (.entered record older)) (.select token))) →
      contour.Saves (P.par ((entry, waiting), a)) f ask →
      (P.proc (selectorKind forward)).Saves (P.par ((ask, frame :: waiting), a)) z motion →
      productRowInput p rounds N depth (undo.elim .left .undo)
        ((motionQuery q (if rollback then .undo else .move)).map (root, ·)) = some child →
      tailCost ≤ 2 * (etq motion).length + B →
      (P.encFrame frame).length + (P.encFrame selector).length + 2 + tailCost +
          C * child.row.clock ≤
        2 * (etq entry).length + C * (root.query.getD ⟨0, 0, 0⟩).budget := by
  intro P contour
  obtain ⟨A, payForward⟩ := terminalEvaluator_forward_motion_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth
  obtain ⟨D, payBackward⟩ := terminalEvaluator_backward_motion_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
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
  rcases route with ⟨rfl, state, rfl⟩ | ⟨rfl, record, older, token, rfl⟩
  · exact pay A D (payForward contourSaved selectorSaved hselected)
  · rw [Nat.add_comm A D]
    exact pay D A (payBackward contourSaved selectorSaved hselected)

/-- The wrapper calls a terminal traversal from a checked moving product callback. -/
def terminalProductKind (undo : Option (Fin K)) : (terminalSystem).κ := by
  exact Sum.inr (.product undo)

local notation "productKindHere" =>
  terminalProductKind ordinary replayContext hreplayContext motionSite hmotionSite ordinalCall
    hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth

/-- Both moving phases enter the wrapper. The return token distinguishes undo
from the first move and remains in the incoming request. -/
theorem terminalEvaluator_product_kind (undo : Option (Fin K)) :
    (terminalSystem).kind (.inl (productCall (undo.elim .left .undo))) =
      some (productKindHere undo) := by
  cases undo <;> rfl

/-- Inspect the first shared-evaluator step of a moving callback. The result
exposes the child command but erases the bookkeeping frame of the caller. -/
theorem terminalEvaluator_product_dispatch (undo : Option (Fin K))
    (waiting : List (terminalSystem).Frame) (a : α) (live : ℕ × ℕ × C) :
    let entry : TerminalCall Q K := .inl (productCall (undo.elim .left .undo))
    let projected := terminalProjection (m := m) ordinary ordinalCall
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
    (terminalEvaluator_product_kind ordinary replayContext hreplayContext motionSite hmotionSite
      ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth undo)]
  have replay : ((terminalSystem).par ((entry, waiting), a)).motionSite =
      motionSite ordinaryPar := by
    cases undo <;> rfl
  let rejected : StackReply B K ⊕ Option (ℕ ⊕ TerminalState K) :=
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
theorem terminalEvaluator_product_runsTo (undo : Option (Fin K))
    (waiting : List (terminalSystem).Frame) (a : α)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (live : ℕ × ℕ × C) :
    let entry : TerminalCall Q K := .inl (productCall (undo.elim .left .undo))
    let params := (terminalSystem).par ((entry, waiting), a)
    let proc := (terminalSystem).proc (productKindHere undo)
    let answer := (productRowInput p rounds N depth (undo.elim .left .undo) params.motionSite).elim
      (.inl (productReply (.inr (.inl false))), live) fun child =>
        (oracle (.inr (.inr (childContourCommand child))) live).map (productContourReply undo) id
    proc.RunsTo params oracle (proc.start params, none) live answer := by
  intro entry params proc answer
  let body := productContourProc (m := m) (eq := eq) (eb := eb) p rounds N depth undo hN hdepth
  let site := params.motionSite
  let reader := encTerminalParameters_motionSite_budget ep (budget_id (enc := etp) (.refl _))
  have raw := (body.runsTo_raw site oracle live).comap (x' := params) reader
  suffices (body.script site).run oracle live = answer by rwa [this] at raw
  unfold body productContourProc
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
theorem terminalEvaluator_product_child_root (undo : Option (Fin K))
    (owner : Context m) (q : Query K) (child : PairedChild m K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (z : Option (Σ k, ((terminalSystem).proc k).Z))
    (checked : productRowInput p rounds N depth (undo.elim .left .undo)
      (some (owner, q)) = some child) :
    let call : Call Q K := productCall (undo.elim .left .undo)
    let projected := terminalProjection (m := m) ordinary ordinalCall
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
specified by the terminal graph, and both catalytic registers are preserved. -/
theorem terminalEvaluator_product_child_runsTo (undo : Option (Fin K))
    (owner : Context m) (q : Query K) (child : PairedChild m K)
    (waiting : List (terminalSystem).Frame) (a : α)
    (z : Option (Σ k, ((terminalSystem).proc k).Z))
    (resolve : Context m → ℕ → Option TerminalFrame) (accept : Context m → ℕ × Node K → Bool)
    (initial : RowCallData m → Context m) (initialEq : initial child.row = child.context)
    (checked : productRowInput p rounds N depth (undo.elim .left .undo)
      (some (owner, q)) = some child)
    (oracle : TerminalCall Q K → (ℕ × ℕ × C) →
      (StackReply B K ⊕ Option (ℕ ⊕ TerminalState K)) × ℕ × ℕ × C)
    (word x : ℕ) (memory : C) :
    let call : Call Q K := productCall (undo.elim .left .undo)
    let projected := terminalProjection (m := m) ordinary ordinalCall
      (.inr (.inl .idle)) (waiting.map Prod.fst)
    let trail := (.inl call, z) :: waiting
    let cmd := childContourCommand child
    let replaySystem := (terminalSystem).withRequestTrace
    let par := replaySystem.par ((.inr (.inr cmd), trail), a)
    let proc := replaySystem.proc contourKind
    let paired := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
      hN hdepth initial
    let reply :=
      terminalGraphReply p rounds N F a resolve (accept child.context) paired child.context
    let result := contourMotionAnswer child.forward x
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
    terminalEvaluator_product_child_root ordinary replayContext hreplayContext motionSite
      hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
      undo owner q child waiting a z checked replay
  have normalized : replayRoot rounds depth (initial child.row) = child.context := by
    change replayRoot rounds depth par.1.contour.1 = child.context at root
    have rawContext : par.1.contour.1 = child.context := congrArg Prod.fst raw
    exact (congrArg (replayRoot rounds depth) (initialEq.trans rawContext.symm)).trans root
  have bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial child.row))
      [] ≤ child.row.clock := by
    rw [normalized, PairedChild.context_clock]
  have run := terminalRecursivePairedRowMotion_runsTo p rounds N depth F a resolve accept
    hN hdepth initial child.row positive bound child.forward child.port x
  let controller := terminalContourProc p rounds N m K F.dIn depth hN hdepth
  let args : Context m × ContourCommand K := (initial child.row, cmd)
  change controller.RunsTo args
    (terminalGraphReply p rounds N F a resolve
      (accept (replayRoot rounds depth (initial child.row))) paired
      (replayRoot rounds depth (initial child.row))) (controller.start args, none) x result at run
  rw [normalized, show args = par.1.contour from (congrArg (·, cmd) initialEq).trans raw.symm]
    at run
  have native := terminalEvaluator_contour_runsTo ordinary replayContext hreplayContext motionSite
    hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
    cmd trail a reply oracle answers word x memory result run
  exact (terminalSystem).withRequestTrace_runsTo native

/-- The product wrapper's suspended frame contains only finite tags. The caller
can charge it to the positive clock decrease at the verified lower-row call. -/
theorem terminalEvaluator_product_charge :
    let evaluator := terminalSystem
    ∃ B : ℕ, ∀ {undo : Option (Fin K)} {params : TerminalParameters Par m K}
      {z : (evaluator.proc (productKindHere undo)).Z} {q : TerminalCall Q K},
      let entry : TerminalCall Q K := .inl (productCall (undo.elim .left .undo))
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
theorem terminalEvaluator_guarded_product_charge (guardKind pairedKind : ordinary.κ) (G D : ℕ)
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
      {childReq : TerminalCall Q K} (rollback : Bool),
      let entry : TerminalCall Q K := .inl (.inr (.inl q))
      let phase : TerminalCall Q K := .inl (.inr (.inr (if rollback then .undo else .move)))
      let product : TerminalCall Q K := .inl (productCall (undo.elim .left .undo))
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
  obtain ⟨B, charge⟩ := terminalEvaluator_product_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F
        hN hdepth
  let frame := terminalEvaluator_lifted_frame_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F
        hN hdepth
  let saves := terminalEvaluator_lifted_saves ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F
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
  let frames := (terminalProjection (m := m) ordinary ordinalCall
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

/-- From a contour selection to a recursive product traversal, the same
clock drop pays for all five suspended common frames, their stack delimiters
and the outgoing request. The site equation identifies the query replayed by
the ordinary motion evaluator. -/
theorem terminalEvaluator_contour_product_charge (guardKind pairedKind : ordinary.κ) (G D : ℕ)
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
      {request : TerminalRequest K} {forward rollback : Bool} {q : Query K}
      {undo : Option (Fin K)} {childReq : TerminalCall Q K}
      {f : (P.proc contourKind).Z} {z : (P.proc (selectorKind forward)).Z}
      {zg : (P.proc (liftedKind guardKind)).Z} {zm : (P.proc (liftedKind pairedKind)).Z}
      {zp : (P.proc (productKindHere undo)).Z},
      let entry : TerminalCall Q K := .inr (.inr cmd)
      let ask : TerminalCall Q K := .inr (.inl request)
      let motion : TerminalCall Q K := .inl (.inr (.inl q))
      let phase : TerminalCall Q K := .inl (.inr (.inr (if rollback then .undo else .move)))
      let product : TerminalCall Q K := .inl (productCall (undo.elim .left .undo))
      let fc : P.Frame := (entry, some ⟨contourKind, f⟩)
      let fs : P.Frame := (ask, some ⟨selectorKind forward, z⟩)
      let fg : P.Frame := (motion, some ⟨liftedKind guardKind, zg⟩)
      let fm : P.Frame := (phase, some ⟨liftedKind pairedKind, zm⟩)
      let fp : P.Frame := (product, some ⟨productKindHere undo, zp⟩)
      let productPar := P.par ((product, fm :: fg :: fs :: fc :: waiting), a)
      let root := terminalRoot waiting a
      ((forward = true ∧ ∃ state, request = .step (.select state)) ∨
        (forward = false ∧ ∃ r older token,
          request = .back (.select (.entered r older)) (.select token))) →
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
  obtain ⟨B, payTail⟩ := terminalEvaluator_guarded_product_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
    p rounds capacity N depth F hN hdepth guardKind pairedKind G D guardCharge pairedCharge
  obtain ⟨C, payHead⟩ := terminalEvaluator_selection_product_charge ordinary replayContext
    hreplayContext motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply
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

/-- A suspended product call in the request-trace evaluator replays the
checked child context. The strict clock drop pays for its saved frame,
delimiter and the child's request credit. -/
theorem terminalEvaluator_product_replay_charge :
    let P := terminalSystem
    let replay := P.withRequestTrace
    ∃ A : ℕ, ∀ (undo : Option (Fin K)) (a : α) (owner : Context m) (q : Query K)
      (waiting : List P.Frame)
      (z : (P.proc (productKindHere undo)).Z) (childReq : TerminalCall Q K),
      let call : Call Q K := productCall (undo.elim .left .undo)
      let entry : TerminalCall Q K := .inl call
      let parent := replay.par ((entry, waiting), a)
      let childPar := P.replayRequest a parent childReq
      let projected := terminalProjection (m := m) ordinary ordinalCall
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
  obtain ⟨A, charge⟩ := terminalEvaluator_product_charge ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F
        hN hdepth
  refine ⟨A, ?_⟩
  intro undo a owner q waiting z childReq call entry parent childPar projected site saves scope
  have native : (P.proc (productKindHere undo)).Saves parent.1 z childReq := saves
  obtain ⟨child, checked, request, size⟩ := charge (undo := undo) native
  rw [site] at checked
  let frame : P.Frame := (entry, some ⟨productKindHere undo, z⟩)
  obtain ⟨raw, _, positive, drop⟩ :=
    terminalEvaluator_product_child_root ordinary replayContext hreplayContext motionSite
      hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F hN hdepth
      undo owner q child waiting a frame.2 checked scope
  have parameters := terminalEvaluator_replay_cons ordinary replayContext hreplayContext
    motionSite hmotionSite ordinalCall hrowCall ordinalReply hrowReply p rounds capacity N depth F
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

end TerminalEvaluator

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
