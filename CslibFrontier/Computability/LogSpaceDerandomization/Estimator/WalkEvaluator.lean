/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TerminalEvaluator
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkReach
-- The walk commands reuse the private command spaces of the terminal evaluator.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TerminalEvaluator
-- The contour runs unfold the private walk view and its family of walk contours.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour
-- The contour runs read the private replayed roots and paired motions of the source stack.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack

/-!
# Contour commands on the walk contour

A contour command runs the walk contour from a root port or from the empty completion, with the
walk view of `walkRawProc`. The forward and backward commands define a partial matching of
source and target ports, and the recursive row motion built from them reconstructs the kept
descriptor descent of `keptResolve`.

## Main results

* `walkContour_inverse`: the forward and backward commands invert each other.
* `walkRecursivePairedRowMotion_eq`: the recursive motion is the walk-contour motion with itself
  as the lower callback.
* `walkRecursivePairedRowMotion_position_resolves`,
  `walkRecursivePairedRowMotion_position_of_resolves`: a recursive lookup is a kept descriptor
  descent whose column fits.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ContributionStack

variable {m K : ℕ}

namespace ActiveTrail

/-- Initialize the walk contour's controller, at a marked root port for forward motion and at
the empty-trail sink for inverse motion and tallying. -/
def ContourCommand.walkStart : ContourCommand K → Tour.Frame (WalkState K) (WalkIndex K)
  | .forward port => ⟨.out, K + 1, 0, .node (.select (.start port)), .exit⟩
  | .backward pos => ⟨.chk true, K + 1, pos.val, .node (.complete []), .enter⟩
  | .tally => ⟨.tally, K + 2, 0, .node (.complete []), .enter⟩

private theorem walkStart_space (m K : ℕ) :
    let e := encContourParameters m K
    ComputableInSpace (fun x => x.2.walkStart) e (encWalkContour K) fun x => (e x).length :=
  budget_comp_linear (of_finite ContourCommand.walkStart) (snd encContext _)

/-- Run the walk contour with a root checked by the replay guard. The view requests one
elementary walk-contour move at a time. -/
def walkContourProc (p : EstimatorParams) (rounds N m K capacity ports depth : ℕ)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    RawProc (encContourParameters m K) (encWalkRequest K) (encWalkAnswer K) (encWalkAnswer K) :=
  walkRawProc p rounds N capacity K ports depth (fun x => replayRoot rounds depth x.1)
    (fun x => x.2.cap)
    (fun x => WalkLegal p rounds N (replayRoot rounds depth x.1) capacity ports)
    (fun x => x.2.walkStart)
    (budget_comp_linear (replayRoot_inSpace m rounds depth) (fst encContext _))
    (contourCap_space m K) (walkStart_space m K) hN hdepth
    (fun x => (replayRoot_valid rounds depth x.1).1)
    (fun x => let ⟨_, group, _⟩ := replayRoot_valid rounds depth x.1; group)
    (fun x => let ⟨_, _, kind⟩ := replayRoot_valid rounds depth x.1; kind)

section WalkContourSemantics

variable (p : EstimatorParams) (rounds N depth : ℕ)
  {α : Type} {ea : α ↪ List Bool} (F : PairedTimeLayerFamily ea) (a : α)
  (capacity : ℕ) (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
  (motion : PairedRowMotion m K)

private noncomputable def walkContourFamily (params : Context m × ContourCommand K) :=
  walkGraph p rounds N (replayRoot rounds depth params.1) capacity keep exposed motion F a

private theorem walkContourView_space (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) :
    ComputableInSpace
      (fun ⟨params, f, reply⟩ => (walkContourFamily p rounds N depth F a capacity keep exposed
        motion params).toControl.act params.2.cap f reply)
      (Tour.encViewInput (encContourParameters m K) (encWalkContour K) (encWalkAnswer K))
      (Tour.encViewOutput (encWalkContour K) (encWalkRequest K) (encWalkAnswer K))
      fun x => (Tour.encViewInput (encContourParameters m K) (encWalkContour K)
        (encWalkAnswer K) x).length := by
  let init (x : Context m × ContourCommand K) := replayRoot rounds depth x.1
  let cap (x : Context m × ContourCommand K) := x.2.cap
  have initSpace := budget_comp_linear (replayRoot_inSpace m rounds depth)
    (fst (encContext (m := m)) (encFinite (ContourCommand K)))
  have view := walkAct_inSpace p rounds N capacity K F.dIn depth init cap initSpace
    (contourCap_space m K) hN hdepth (fun x => (replayRoot_valid rounds depth x.1).1)
    (fun x => (replayRoot_valid rounds depth x.1).2.1)
    (fun x => (replayRoot_valid rounds depth x.1).2.2)
  exact view.of_enc_eq fun ⟨t, f, o⟩ => congrArg _
    (walkAct_eq p rounds N (init t) capacity keep exposed motion F a hN (cap t) f o).symm

private theorem walkContourFrame_bound (hN : 0 < N) (params : Context m × ContourCommand K) :
    let root := replayRoot rounds depth params.1
    let ctl :=
      (walkContourFamily p rounds N depth F a capacity keep exposed motion params).toControl
    ∃ W, ∀ f, ctl.Legal (WalkLegal p rounds N root capacity F.dIn) params.2.cap f →
      (encWalkContour K f).length ≤ W := by
  intro root ctl
  obtain ⟨A, hA⟩ := walkFrame_charge (m := m) p rounds N capacity K F.dIn hN
  refine ⟨22 + 4 * (encNat (params.2.cap + 1)).length +
    A * (TerminalFrame.stackClock p rounds N root [] + 1), ?_⟩
  exact fun _ hf => hA (replayRoot_valid rounds depth params.1).2.1 hf

/-- The extra tally slot distinguishes columns with at most the allowed
number of sources from columns that overflow. The contour restores the
target cursor even when its count saturates. -/
theorem walkContour_tally_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (y : ℕ) :
    let root := replayRoot rounds depth initial
    let g := walkGraph p rounds N root capacity keep exposed motion F a
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .tally)
    let starts := g.marks true (walkSinkHeight p rounds N root) (y, .node (.complete []))
    proc.RunsTo params (walkGraphReply p rounds N root capacity keep exposed motion F a)
      (proc.start params, none) y (some (.inl (min (K + 1) starts.length)), y) := by
  intro root graph proc params starts
  obtain ⟨_, frameBound⟩ :=
    walkContourFrame_bound p rounds N depth F a capacity keep exposed motion hN params
  exact Tour.Oracle.runsTo_tally
    (tour := walkContourFamily p rounds N depth F a capacity keep exposed motion)
    (P := fun t => WalkLegal p rounds N (replayRoot rounds depth t.1) capacity F.dIn)
    (K := fun t => t.2.cap) (p := params) (start := fun t => t.2.walkStart)
    (hstart := walkStart_space m K)
    (hview := walkContourView_space p rounds N depth F a capacity keep exposed motion hN hdepth)
    (walkGraphReply_oracle p rounds N root capacity keep exposed motion F a) frameBound
    (walkGraph_sound p rounds N root capacity keep exposed motion F a)
    (walkLegal_complete_nil p rounds N root capacity F.dIn) trivial
    (walkGraph_sink_below p rounds N root capacity keep exposed motion F a y)
    (show graph.step (y, .node (.complete [])) = none from rfl) none

/-- The inverse command selects a marked start by reverse position. Overflow
and missing positions both reject and restore the target cursor. -/
theorem walkContour_backward_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (y : ℕ) (position : Fin (K + 1)) :
    let root := replayRoot rounds depth initial
    let g := walkGraph p rounds N root capacity keep exposed motion F a
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .backward position)
    let starts := g.marks true (walkSinkHeight p rounds N root) (y, .node (.complete []))
    proc.RunsTo params (walkGraphReply p rounds N root capacity keep exposed motion F a)
      (proc.start params, none) y
      (if starts.length ≤ K then
        starts.reverse[position.val]?.elim (none, y) (fun x => (some (.inr x.2), x.1))
      else (none, y)) := by
  intro root graph proc params starts
  obtain ⟨_, frameBound⟩ :=
    walkContourFrame_bound p rounds N depth F a capacity keep exposed motion hN params
  exact Tour.Oracle.runsTo_down_at
    (tour := walkContourFamily p rounds N depth F a capacity keep exposed motion)
    (P := fun t => WalkLegal p rounds N (replayRoot rounds depth t.1) capacity F.dIn)
    (K := fun t => t.2.cap) (p := params) (start := fun t => t.2.walkStart)
    (hstart := walkStart_space m K)
    (hview := walkContourView_space p rounds N depth F a capacity keep exposed motion hN hdepth)
    (walkGraphReply_oracle p rounds N root capacity keep exposed motion F a) frameBound
    (walkGraph_sound p rounds N root capacity keep exposed motion F a)
    (walkLegal_complete_nil p rounds N root capacity F.dIn) trivial
    (walkGraph_sink_below p rounds N root capacity keep exposed motion F a y)
    (show graph.step (y, .node (.complete [])) = none from rfl)
    (Nat.le_of_lt_succ position.isLt) none

/-- At any halted walk-contour state reached by a marked start, forward traversal
reports the matching inverse position if the node is final and its column
fits. A nonfinal halt or an overflowing column restores the source cursor. -/
private theorem walkContour_forward_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x : ℕ) (port : Fin K) (sink : ℕ × WalkState K) (height : ℕ) :
    let root := replayRoot rounds depth initial
    let g := walkGraph p rounds N root capacity keep exposed motion F a
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .forward port)
    let source := (x, WalkState.node (.select (.start port)))
    let starts := g.marks true height sink
    WalkLegal p rounds N root capacity F.dIn sink.2 →
    g.Below height sink → g.step sink = none → g.Reach source sink →
    ∃ before after, starts = before ++ source :: after ∧
      proc.RunsTo params (walkGraphReply p rounds N root capacity keep exposed motion F a)
        (proc.start params, none) x
        (if starts.length ≤ K ∧ g.final sink.2 = true then
          (some (.inl after.length), sink.1) else (none, x)) := by
  intro root graph proc params source starts legalSink below halt reaches
  have sound := walkGraph_sound p rounds N root capacity keep exposed motion F a
  have mem := sound.mem_marks_of_reach (b := true)
    (walkLegal_start p rounds N root capacity F.dIn port)
    trivial (show graph.mark source.2 = true from rfl) reaches below
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp mem
  refine ⟨before, after, split, ?_⟩
  obtain ⟨_, frameBound⟩ :=
    walkContourFrame_bound p rounds N depth F a capacity keep exposed motion hN params
  exact Tour.Oracle.runsTo_up
    (tour := walkContourFamily p rounds N depth F a capacity keep exposed motion)
    (P := fun t => WalkLegal p rounds N (replayRoot rounds depth t.1) capacity F.dIn)
    (K := fun t => t.2.cap) (p := params) (start := fun t => t.2.walkStart)
    (hstart := walkStart_space m K)
    (hview := walkContourView_space p rounds N depth F a capacity keep exposed motion hN hdepth)
    (walkGraphReply_oracle p rounds N root capacity keep exposed motion F a) frameBound
    sound legalSink trivial below halt split none

/-- Each forward command has a restoring-or-successful run, including when
the source cannot reach a final state. -/
theorem walkContour_forward_total (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x : ℕ) (port : Fin K) :
    let root := replayRoot rounds depth initial
    let g := walkGraph p rounds N root capacity keep exposed motion F a
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let params : Context m × ContourCommand K := (initial, .forward port)
    let source := (x, WalkState.node (.select (.start port)))
    ∃ sink height before after,
      g.Reach source sink ∧ g.step sink = none ∧ g.Below height sink ∧
      g.marks true height sink = before ++ source :: after ∧
      proc.RunsTo params (walkGraphReply p rounds N root capacity keep exposed motion F a)
        (proc.start params, none) x
        (if (g.marks true height sink).length ≤ K ∧ g.final sink.2 = true then
          (some (.inl after.length), sink.1) else (none, x)) := by
  intro root graph proc params source
  obtain ⟨sink, reaches, halt⟩ :=
    walkGraph_halts p rounds N root capacity keep exposed motion F a source
  have sound := walkGraph_sound p rounds N root capacity keep exposed motion F a
  have legal := (sound.reach_legal reaches (walkLegal_start p rounds N root capacity F.dIn port)
    trivial).1
  obtain ⟨height, below⟩ :=
    walkGraph_hasBelow p rounds N root capacity keep exposed motion F a sink
  obtain ⟨before, after, split, run⟩ := walkContour_forward_runsTo p rounds N depth F a
    capacity keep exposed motion hN hdepth initial x port sink height legal below halt reaches
  exact ⟨sink, height, before, after, reaches, halt, below, split, run⟩

/-- In a column that fits, using the position returned by the forward
command recovers both the original source port and cursor. -/
theorem walkContour_roundTrip_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x y : ℕ) (port : Fin K) :
    let root := replayRoot rounds depth initial
    let g := walkGraph p rounds N root capacity keep exposed motion F a
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let reply := walkGraphReply p rounds N root capacity keep exposed motion F a
    let source := (x, WalkState.node (.select (.start port)))
    let sink := (y, WalkState.node (.complete []))
    g.Reach source sink → (g.marks true (walkSinkHeight p rounds N root) sink).length ≤ K →
    ∃ position : Fin K,
      let forward : Context m × ContourCommand K := (initial, .forward port)
      let backward : Context m × ContourCommand K :=
        (initial, .backward ⟨position.val, position.isLt.trans (Nat.lt_succ_self K)⟩)
      (g.marks true (walkSinkHeight p rounds N root) sink).reverse[position.val]? = some source ∧
      proc.RunsTo forward reply (proc.start forward, none) x (some (.inl position.val), y) ∧
      proc.RunsTo backward reply (proc.start backward, none) y (some (.inr source.2), x) := by
  intro root graph proc reply source sink reaches fits
  have below := walkGraph_sink_below p rounds N root capacity keep exposed motion F a y
  obtain ⟨before, after, split, forward⟩ := walkContour_forward_runsTo p rounds N depth F a
    capacity keep exposed motion hN hdepth initial x port sink (walkSinkHeight p rounds N root)
    (walkLegal_complete_nil p rounds N root capacity F.dIn) below rfl reaches
  let starts := graph.marks true (walkSinkHeight p rounds N root) sink
  change starts = before ++ source :: after at split
  change starts.length ≤ K at fits
  have position_lt : after.length < K := by
    rw [split, List.length_append, List.length_cons] at fits
    omega
  have atPosition : starts.reverse[after.length]? = some source := by
    rw [split, List.reverse_append, List.reverse_cons, List.append_assoc]
    rw [List.getElem?_append_right (by simp only [List.length_reverse, le_refl])]
    simp only [List.length_reverse, Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
  have backward := walkContour_backward_runsTo p rounds N depth F a capacity keep exposed motion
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
theorem walkContour_inverse (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (x y : ℕ) (port position : Fin K) :
    let root := replayRoot rounds depth initial
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let reply := walkGraphReply p rounds N root capacity keep exposed motion F a
    let forParams : Context m × ContourCommand K := (initial, .forward port)
    let backParams : Context m × ContourCommand K :=
      (initial, .backward ⟨position.val, position.isLt.trans (Nat.lt_succ_self K)⟩)
    proc.RunsTo forParams reply (proc.start forParams, none) x (some (.inl position.val), y) ↔
      proc.RunsTo backParams reply (proc.start backParams, none) y
        (some (.inr (.node (.select (.start port)))), x) := by
  intro root proc reply forParams backParams
  let g := walkGraph p rounds N root capacity keep exposed motion F a
  let source := (x, WalkState.node (.select (.start port)))
  let target := (y, WalkState.node (.complete ([] : List (SourceRecord K))))
  let clock := TerminalFrame.stackClock p rounds N root []
  let starts := g.marks true (walkSinkHeight p rounds N root) target
  have targetBelow : g.Below (walkSinkHeight p rounds N root) target :=
    walkGraph_sink_below p rounds N root capacity keep exposed motion F a y
  have backSpec := walkContour_backward_runsTo p rounds N depth F a capacity keep exposed motion
    hN hdepth initial y ⟨position.val, position.isLt.trans (Nat.lt_succ_self K)⟩
  change proc.RunsTo backParams reply (proc.start backParams, none) y
    (if starts.length ≤ K then
      starts.reverse[position.val]?.elim (none, y) (fun u => (some (.inr u.2), u.1))
    else (none, y)) at backSpec
  constructor
  · intro moved
    obtain ⟨sink, height, _, _, reaches, _, below, _, specification⟩ :=
      walkContour_forward_total p rounds N depth F a capacity keep exposed motion
        hN hdepth initial x port
    have agrees := specification.unique moved
    change (if (g.marks true height sink).length ≤ K ∧ g.final sink.2 = true then
      _ else (none, x)) = _ at agrees
    split at agrees
    · rename_i fits
      have finalNode : sink.2 = .node (.complete []) := by
        have final := fits.2
        rcases sink with ⟨_, _ | k⟩
        · cases final
        cases k with
        | complete records => cases records <;> first | rfl | cases final
        | select _ | exact _ _ | arrived _ _ _ => cases final
      have same : sink = target := Prod.ext (congrArg Prod.snd agrees) finalNode
      subst sink
      have heights : g.marks true height target = starts := by
        rcases le_total height (walkSinkHeight p rounds N root) with lesser | greater
        · exact (below.marks_eq lesser true).symm
        · exact targetBelow.marks_eq greater true
      have withinCap : starts.length ≤ K := heights ▸ fits.1
      obtain ⟨j, _, forward, backward⟩ :=
        walkContour_roundTrip_runsTo p rounds N depth F a capacity keep exposed motion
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
        have sound := walkGraph_sound p rounds N root capacity keep exposed motion F a
        have legal := walkLegal_complete_nil p rounds N root capacity F.dIn (K := K)
        have reaches := (sound.mem_marks legal trivial mem).2.2.2
        obtain ⟨j, atJ, forward, _⟩ :=
          walkContour_roundTrip_runsTo p rounds N depth F a capacity keep exposed motion
            hN hdepth initial x y port reaches fits
        have nd : starts.reverse.Nodup :=
          List.nodup_reverse.mpr (sound.nodup_marks (b := true) legal trivial targetBelow)
        have samePort : j = position := by
          apply Fin.ext
          exact (nd.getElem?_inj (List.getElem?_eq_some_iff.1 atJ).1).1 (atJ.trans found.symm)
        subst j
        exact forward
    · cases agrees

private def walkMoveRun (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (cursor : ℕ) (out : Fin K × ℕ) : Prop :=
  let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
  let root := replayRoot rounds depth initial
  let reply := walkGraphReply p rounds N root capacity keep exposed motion F a
  let command := if dir then ContourCommand.forward port
    else .backward ⟨port.val, port.isLt.trans (Nat.lt_succ_self K)⟩
  let params := (initial, command)
  let answer := if dir then Sum.inl out.1.val else .inr (.node (.select (.start out.1)))
  proc.RunsTo params reply (proc.start params, none) cursor (some answer, out.2)

private theorem walkMoveRun_unique (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    {initial : Context m} {dir : Bool} {port : Fin K} {cursor : ℕ} {u v : Fin K × ℕ}
    (hu : walkMoveRun p rounds N depth F a capacity keep exposed motion hN hdepth
      initial dir port cursor u)
    (hv : walkMoveRun p rounds N depth F a capacity keep exposed motion hN hdepth
      initial dir port cursor v) : u = v := by
  unfold walkMoveRun at hu hv
  have eq := hu.unique hv
  apply Prod.ext
  · have ans := Option.some.inj (congrArg Prod.fst eq)
    cases dir
    · exact State.start.inj (TerminalState.select.inj (WalkState.node.inj (Sum.inr.inj ans)))
    · exact Fin.ext (Sum.inl.inj ans)
  · exact congrArg (fun r : Option (ℕ ⊕ WalkState K) × ℕ => r.2) eq

private noncomputable def walkMove (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (cursor : ℕ) : Option (Fin K × ℕ) := by
  classical
  exact if h : ∃ out, walkMoveRun p rounds N depth F a capacity keep exposed motion hN hdepth
        initial dir port cursor out then some (Classical.choose h) else none

private theorem walkMove_eq_some (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (cursor : ℕ) (out : Fin K × ℕ) :
    walkMove p rounds N depth F a capacity keep exposed motion hN hdepth initial dir port cursor =
      some out ↔ walkMoveRun p rounds N depth F a capacity keep exposed motion hN hdepth
        initial dir port cursor out := by
  unfold walkMove
  split
  · rename_i h
    have chosen := Classical.choose_spec h
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ chosen, fun run =>
      walkMoveRun_unique p rounds N depth F a capacity keep exposed motion hN hdepth chosen run⟩
  · rename_i h
    refine ⟨?_, fun run => (h ⟨out, run⟩).elim⟩
    intro eq
    cases eq

/-- Turn the walk-contour traversal with specified elementary replies into a
reversible row motion. Each row supplies the initial context for both
directions. The caller still supplies the lower row motion used by the
walk contour. -/
noncomputable def walkPairedRowMotion (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : RowCallData m → Context m) : PairedRowMotion m K where
  move row := walkMove p rounds N depth F a capacity keep exposed motion hN hdepth (initial row)
  inverse row dir i j x y := by
    rw [walkMove_eq_some, walkMove_eq_some]
    cases dir
    · exact (walkContour_inverse p rounds N depth F a capacity keep exposed motion
        hN hdepth (initial row) y x j i).symm
    · exact walkContour_inverse p rounds N depth F a capacity keep exposed motion
        hN hdepth (initial row) x y i j

/-- A successful walk-contour row move is exactly a traversal run returning
the corresponding port and cursor. -/
theorem walkPairedRowMotion_eq_some (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : RowCallData m → Context m) (row : RowCallData m)
    (dir : Bool) (i j : Fin K) (x y : ℕ) :
    let paired := walkPairedRowMotion p rounds N depth F a capacity keep exposed motion
      hN hdepth initial
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let root := replayRoot rounds depth (initial row)
    let reply := walkGraphReply p rounds N root capacity keep exposed motion F a
    let command := if dir then ContourCommand.forward i
      else .backward ⟨i.val, i.isLt.trans (Nat.lt_succ_self K)⟩
    let params := (initial row, command)
    let answer := if dir then Sum.inl j.val else .inr (.node (.select (.start j)))
    paired.move row dir i x = some (j, y) ↔
      proc.RunsTo params reply (proc.start params, none) x (some answer, y) :=
  walkMove_eq_some p rounds N depth F a capacity keep exposed motion hN hdepth
    (initial row) dir i x (j, y)

private theorem walkPairedRowMotion_forward_eq_some
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : RowCallData m → Context m) (row : RowCallData m)
    (i j : Fin K) (x y : ℕ) :
    let root := replayRoot rounds depth (initial row)
    let g := walkGraph p rounds N root capacity keep exposed motion F a
    let starts := g.marks true (walkSinkHeight p rounds N root) (y, .node (.complete []))
    (walkPairedRowMotion p rounds N depth F a capacity keep exposed motion
      hN hdepth initial).move row true i x = some (j, y) ↔
      starts.length ≤ K ∧ starts.reverse[j.val]? = some (x, .node (.select (.start i))) := by
  intro root graph starts
  let paired :=
    walkPairedRowMotion p rounds N depth F a capacity keep exposed motion hN hdepth initial
  change paired.move row true i x = some (j, y) ↔ _
  rw [paired.inverse row true i j x y]
  change paired.move row false j y = some (i, x) ↔ _
  rw [show paired.move row false j y = some (i, x) ↔ _ from
    walkPairedRowMotion_eq_some p rounds N depth F a capacity keep exposed motion
      hN hdepth initial row false j i y x]
  let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
  let output : Option (ℕ ⊕ WalkState K) × ℕ :=
    if starts.length ≤ K then starts.reverse[j.val]?.elim (none, y)
      (fun z => (some (.inr z.2), z.1)) else (none, y)
  have backward := walkContour_backward_runsTo p rounds N depth F a capacity keep exposed motion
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
    rw [show output = (some (.inr (.node (.select (.start i)))), x) by
      simp only [output, fits, ↓reduceIte, found, Option.elim_some]] at backward
    exact backward

/-- A successful contour returns the opposite port in its directional answer format.
A rejected contour returns no port and keeps the original cursor. -/
def walkMotionAnswer (dir : Bool) (x : ℕ) (move : Option (Fin K × ℕ)) :
    Option (ℕ ⊕ WalkState K) × ℕ :=
  move.elim (none, x) fun (port, y) =>
    (some (if dir then .inl port.val else .inr (.node (.select (.start port)))), y)

private theorem walkMove_runsTo (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (initial : Context m) (dir : Bool) (port : Fin K) (x : ℕ) :
    let root := replayRoot rounds depth initial
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let reply := walkGraphReply p rounds N root capacity keep exposed motion F a
    let command := if dir then ContourCommand.forward port else .backward port.castSucc
    let params := (initial, command)
    let out :=
      walkMove p rounds N depth F a capacity keep exposed motion hN hdepth initial dir port x
    proc.RunsTo params reply (proc.start params, none) x (walkMotionAnswer dir x out) := by
  intro root proc reply command params out
  suffices total : ∃ result, proc.RunsTo params reply (proc.start params, none) x
      (walkMotionAnswer dir x result) by
    obtain ⟨result, run⟩ := total
    have same : out = result := by
      cases result with
      | none =>
        cases actual : out with
        | none => rfl
        | some edge =>
          have moved := (walkMove_eq_some p rounds N depth F a capacity keep exposed motion
            hN hdepth initial dir port x edge).mp actual
          cases run.unique moved
      | some edge =>
        exact (walkMove_eq_some p rounds N depth F a capacity keep exposed motion
          hN hdepth initial dir port x edge).mpr run
    rwa [same]
  let g := walkGraph p rounds N root capacity keep exposed motion F a
  cases dir with
  | true =>
    obtain ⟨sink, height, before, after, _, _, _, marks, run⟩ :=
      walkContour_forward_total p rounds N depth F a capacity keep exposed motion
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
    let starts := g.marks true (walkSinkHeight p rounds N root) (x, .node (.complete []))
    have run := walkContour_backward_runsTo p rounds N depth F a capacity keep exposed motion
      hN hdepth initial x port.castSucc
    change proc.RunsTo params reply (proc.start params, none) x
      (if starts.length ≤ K then starts.reverse[port.val]?.elim (none, x)
        (fun s => (some (.inr s.2), s.1)) else (none, x)) at run
    split at run
    · cases found : starts.reverse[port.val]? with
      | none => exact ⟨none, by rwa [found, Option.elim_none] at run⟩
      | some source =>
        have mem : source ∈ starts := List.mem_reverse.mp (List.mem_of_getElem? found)
        have sound := walkGraph_sound p rounds N root capacity keep exposed motion F a
        have marked := (sound.mem_marks
          (walkLegal_complete_nil p rounds N root capacity F.dIn) trivial mem).1
        obtain ⟨y, _ | node⟩ := source
        · cases marked
        cases node with
        | select state =>
          cases state with
          | start i => exact ⟨some (i, y), by rwa [found, Option.elim_some] at run⟩
          | entered => cases marked
        | exact | arrived | complete => cases marked
    · exact ⟨none, run⟩

private theorem walkPairedRowMotion_congr (B : PairedRowMotion m K)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (initial : RowCallData m → Context m)
    (row : RowCallData m)
    (agree : ∀ child,
      child.clock <
        TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] →
      motion.move child = B.move child) :
    (walkPairedRowMotion p rounds N depth F a capacity keep exposed motion
      hN hdepth initial).move row =
    (walkPairedRowMotion p rounds N depth F a capacity keep exposed B
      hN hdepth initial).move row := by
  funext dir port cursor
  apply Option.ext
  intro out
  change walkMove p rounds N depth F a capacity keep exposed motion hN hdepth
      (initial row) dir port cursor = some out ↔
    walkMove p rounds N depth F a capacity keep exposed B hN hdepth
      (initial row) dir port cursor = some out
  rw [walkMove_eq_some, walkMove_eq_some]
  unfold walkMoveRun
  dsimp only
  rw [walkGraphReply_congr p rounds N _ capacity keep exposed motion F a B agree]

end WalkContourSemantics

section RecursiveWalkMotion

variable (p : EstimatorParams) (rounds N depth : ℕ)
  {α : Type} {ea : α ↪ List Bool} (F : PairedTimeLayerFamily ea) (a : α)
  (capacity : ℕ) (keep : Context m → ℕ → ℕ → ℕ → Bool)
  (exposed : Context m → ℕ → Fin K → Bool)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (initial : RowCallData m → Context m)

private def walkMotionBelowStep (limit : ℕ)
    (lower : (c : ℕ) → c < limit → PairedRowMotion m K) : PairedRowMotion m K where
  move row :=
    if h : 0 < row.clock ∧ row.clock < limit then
      (walkPairedRowMotion p rounds N depth F a capacity keep
        (exposed (replayRoot rounds depth (initial row))) (lower row.clock h.2)
        hN hdepth initial).move row
    else fun _ _ _ => none
  inverse row dir i j x y := by
    by_cases h : 0 < row.clock ∧ row.clock < limit
    · simp only [dite_eq_left h]
      exact (walkPairedRowMotion p rounds N depth F a capacity keep
        (exposed (replayRoot rounds depth (initial row))) (lower row.clock h.2)
        hN hdepth initial).inverse row dir i j x y
    · simp only [dite_eq_right h, reduceCtorEq]

private def walkMotionBelow (limit : ℕ) : PairedRowMotion m K :=
  Nat.strongRecOn limit
    (walkMotionBelowStep p rounds N depth F a capacity keep exposed hN hdepth initial)

private theorem walkMotionBelow_move (limit : ℕ) (row : RowCallData m) :
    (walkMotionBelow p rounds N depth F a capacity keep exposed hN hdepth initial limit).move row =
      if _h : 0 < row.clock ∧ row.clock < limit then
        (walkPairedRowMotion p rounds N depth F a capacity keep
          (exposed (replayRoot rounds depth (initial row)))
          (walkMotionBelow p rounds N depth F a capacity keep exposed hN hdepth initial row.clock)
          hN hdepth initial).move row
      else fun _ _ _ => none := by
  conv_lhs =>
    unfold walkMotionBelow
    rw [Nat.strongRecOn_eq]
  rfl

/-- Interpret both directions of walk-contour row motion by recursion on the row
clock. A zero-clock row rejects. Positive rows use the same terminal
traversal with the accepted sources of their replayed row and paired calls to earlier rows. -/
noncomputable def walkRecursivePairedRowMotion : PairedRowMotion m K where
  move row :=
    (walkMotionBelow p rounds N depth F a capacity keep exposed
      hN hdepth initial (row.clock + 1)).move row
  inverse row :=
    (walkMotionBelow p rounds N depth F a capacity keep exposed
      hN hdepth initial (row.clock + 1)).inverse row

private theorem walkMotionBelow_agree (row : RowCallData m) (limit : ℕ)
    (earlier : row.clock < limit) :
    (walkMotionBelow p rounds N depth F a capacity keep exposed hN hdepth initial limit).move row =
      (walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
        hN hdepth initial).move row := by
  change _ = (walkMotionBelow p rounds N depth F a capacity keep exposed
    hN hdepth initial (row.clock + 1)).move row
  rw [walkMotionBelow_move, walkMotionBelow_move]
  simp only [earlier, Nat.lt_succ_self, and_true]

/-- At a positive row the recursive motion is the walk-contour traversal with the
same recursive motion as its lower callback. The root clock bound ensures
that every requested child lies in the portion already defined. -/
theorem walkRecursivePairedRowMotion_eq (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) :
    let motion := walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
      hN hdepth initial
    motion.move row = if 0 < row.clock then
      (walkPairedRowMotion p rounds N depth F a capacity keep
        (exposed (replayRoot rounds depth (initial row))) motion hN hdepth initial).move row
    else fun _ _ _ => none := by
  intro motion
  change (walkMotionBelow p rounds N depth F a capacity keep exposed
    hN hdepth initial (row.clock + 1)).move row = _
  rw [walkMotionBelow_move]
  simp only [Nat.lt_succ_self, and_true]
  split
  · exact walkPairedRowMotion_congr p rounds N depth F a capacity keep
      (exposed (replayRoot rounds depth (initial row))) _ motion hN hdepth initial row
      (fun child earlier => walkMotionBelow_agree p rounds N depth F a capacity keep
        exposed hN hdepth initial child row.clock (earlier.trans_le bound))
  · rfl

/-- Zero-clock calls reject before trying a walk-contour traversal. -/
theorem walkRecursivePairedRowMotion_zero (row : RowCallData m) (clock : row.clock = 0) :
    (walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
      hN hdepth initial).move row = fun _ _ _ => none := by
  change (walkMotionBelow p rounds N depth F a capacity keep exposed
    hN hdepth initial (row.clock + 1)).move row = _
  simp [walkMotionBelow_move, clock]

/-- A recursive lookup returns the endpoint of a completed forward contour
whose column fits. The characterization covers missing ports and overfull
columns, and uses the same lower motion as the executable contour. -/
theorem walkRecursivePairedRowMotion_position_eq_some_iff (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (x y : ℕ) :
    let motion := walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
      hN hdepth initial
    let root := replayRoot rounds depth (initial row)
    let graph := walkGraph p rounds N root capacity keep (exposed root) motion F a
    let sink := (y, WalkState.node (.complete (K := K) []))
    (motion.left row x).map Prod.snd = some y ↔
      0 < row.clock ∧
        ∃ i : Fin K, outgoingPort row = some i ∧
          graph.Reach (x, .node (.select (.start i))) sink ∧
          (graph.marks true (walkSinkHeight p rounds N root) sink).length ≤ K := by
  intro motion root graph sink
  have move := walkRecursivePairedRowMotion_eq p rounds N depth F a capacity keep exposed
    hN hdepth initial row bound
  change motion.move row = _ at move
  by_cases positive : 0 < row.clock
  · rw [ite_eq_left positive] at move
    have sound := walkGraph_sound p rounds N root capacity keep (exposed root) motion F a
    have legal := walkLegal_complete_nil p rounds N root capacity F.dIn (K := K)
    constructor
    · intro found
      obtain ⟨⟨j, target⟩, hleft, rfl⟩ := Option.map_eq_some_iff.mp found
      change (outgoingPort row).bind (fun i => motion.move row true i x) =
        some (j, target) at hleft
      obtain ⟨i, port, arrived⟩ := Option.bind_eq_some_iff.mp hleft
      rw [move] at arrived
      obtain ⟨fits, selected⟩ := (walkPairedRowMotion_forward_eq_some p rounds N depth F a
        capacity keep (exposed root) motion hN hdepth initial row i j x target).mp arrived
      have mem : (x, WalkState.node (.select (.start i))) ∈
          graph.marks true (walkSinkHeight p rounds N root) sink :=
        List.mem_reverse.mp (List.mem_of_getElem? selected)
      exact ⟨positive, i, port, (sound.mem_marks legal trivial mem).2.2.2, fits⟩
    · rintro ⟨_, i, port, reaches, fits⟩
      obtain ⟨incoming, selected, _, _⟩ :=
        walkContour_roundTrip_runsTo p rounds N depth F a capacity keep (exposed root) motion
          hN hdepth (initial row) x y i reaches fits
      have arrived := (walkPairedRowMotion_forward_eq_some p rounds N depth F a
        capacity keep (exposed root) motion hN hdepth initial row i incoming x y).mpr
        ⟨fits, selected⟩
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
theorem walkRecursivePairedRowMotion_position_resolves (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (x y : ℕ) (accept : ℕ × Node K → Bool)
    (agree : EntryAgrees p rounds N (replayRoot rounds depth (initial row)) capacity keep accept
      (exposed (replayRoot rounds depth (initial row)))) :
    let motion := walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
      hN hdepth initial
    let owner := (replayRoot rounds depth (initial row)).withOrdinal row.port
    (motion.left row x).map Prod.snd = some y →
    ∃ o u v incoming,
      ResolvesOrigin F a p rounds N motion.left (keptResolve p N capacity keep) owner x o u v
        incoming ∧
      TerminalFrame.completionEndpoint p rounds N owner o.stack v = some y := by
  intro motion owner found
  obtain ⟨_, port, requested, reaches, _⟩ :=
    (walkRecursivePairedRowMotion_position_eq_some_iff p rounds N depth F a capacity keep exposed
      hN hdepth initial row bound x y).mp found
  have ordinal : port.val = row.port := by
    unfold outgoingPort at requested
    split at requested
    · exact congrArg Fin.val (Option.some.inj requested).symm
    · cases requested
  have resolved := walkGraph_resolvesOrigin_of_reach p rounds N
    (replayRoot rounds depth (initial row)) capacity keep accept
    (exposed (replayRoot rounds depth (initial row))) motion F a agree x y port reaches
  simpa only [owner, ordinal] using resolved

/-- An admitted descriptor descent yields the requested endpoint when its
positive-clock row's incoming column fits the motion's capacity. -/
theorem walkRecursivePairedRowMotion_position_of_resolves (row : RowCallData m)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (positive : 0 < row.clock) (x y : ℕ)
    (port : Fin K) (requested : outgoingPort row = some port)
    (o : ExactOrigin) (u v incoming : ℕ) (accept : ℕ × Node K → Bool)
    (agree : EntryAgrees p rounds N (replayRoot rounds depth (initial row)) capacity keep accept
      (exposed (replayRoot rounds depth (initial row)))) :
    let motion := walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
      hN hdepth initial
    let root := replayRoot rounds depth (initial row)
    let owner := root.withOrdinal port.val
    let g := walkGraph p rounds N root capacity keep (exposed root) motion F a
    ContourEntriesAdmitted p rounds N root (keptResolve p N capacity keep) accept motion F a
      x port →
    ResolvesOrigin F a p rounds N motion.left (keptResolve p N capacity keep) owner x o u v
      incoming →
    TerminalFrame.completionEndpoint p rounds N owner o.stack v = some y →
    (g.marks true (walkSinkHeight p rounds N root) (y, .node (.complete []))).length ≤ K →
    (motion.left row x).map Prod.snd = some y := by
  intro motion root owner graph admitted descends endpoint fits
  have reached := walkGraph_reach_of_resolvesOrigin p rounds N root capacity keep accept
    (exposed root) motion F a agree x y port descends endpoint admitted
  exact (walkRecursivePairedRowMotion_position_eq_some_iff p rounds N depth F a capacity keep
    exposed hN hdepth initial row bound x y).mpr ⟨positive, port, requested, reached, fits⟩

/-- A positive row's forward and backward commands run to the recursive
motion's answer. A rejected move returns the original cursor. -/
theorem walkRecursivePairedRowMotion_runsTo (row : RowCallData m) (positive : 0 < row.clock)
    (bound : TerminalFrame.stackClock p rounds N (replayRoot rounds depth (initial row)) [] ≤
      row.clock) (dir : Bool) (port : Fin K) (x : ℕ) :
    let paired := walkRecursivePairedRowMotion p rounds N depth F a capacity keep exposed
      hN hdepth initial
    let root := replayRoot rounds depth (initial row)
    let proc := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let reply := walkGraphReply p rounds N root capacity keep (exposed root) paired F a
    let command := if dir then ContourCommand.forward port else .backward port.castSucc
    let params := (initial row, command)
    let move := paired.move row dir port x
    let result := walkMotionAnswer dir x move
    proc.RunsTo params reply (proc.start params, none) x result := by
  intro paired root proc reply command params move result
  have unfoldMove := walkRecursivePairedRowMotion_eq p rounds N depth F a capacity keep exposed
    hN hdepth initial row bound
  change paired.move row = _ at unfoldMove
  rw [ite_eq_left positive] at unfoldMove
  change proc.RunsTo params reply (proc.start params, none) x
    (walkMotionAnswer dir x (paired.move row dir port x))
  rw [unfoldMove]
  exact walkMove_runsTo p rounds N depth F a capacity keep (exposed root) paired
    hN hdepth (initial row) dir port x

end RecursiveWalkMotion

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
