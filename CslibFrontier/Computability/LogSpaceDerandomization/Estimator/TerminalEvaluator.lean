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

The shared vocabulary of the terminal evaluators: the finite contour commands that start a
capped traversal at a source port or at the target, the contour each paired child runs, the
contour a guarded product enters, and the terminal callback kinds that an evaluator adds to the
ordinary row evaluator. `WalkTerminalEvaluator` and `ScoredTerminalEvaluator` build the
evaluators on the walk contour from these pieces.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma)
open ContributionStack
open ScoreStack (TourScope)

variable {m K : ℕ}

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

/-- Frame the enclosing row before the finite command. -/
abbrev encContourParameters (m K : ℕ) :=
  encPair (encContext (m := m)) (encFinite (ContourCommand K))

private theorem contourCap_space (m K : ℕ) :
    let e := encContourParameters m K
    ComputableInSpace (fun x => x.2.cap) e encNat fun x => (e x).length :=
  budget_comp_linear (of_finite ContourCommand.cap) (snd encContext _)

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

private abbrev encTerminalReplay := encPair (encList ordinary.encFrame) (encList ordinary.encFrame)

private theorem appendReplay_space :
    ComputableInSpace (fun x => x.1 ++ x.2) (encTerminalReplay ordinary)
      (encList ordinary.encFrame) fun x => (encTerminalReplay ordinary x).length := by
  let ef := encList ordinary.encFrame
  have first := fst ef ef
  have second := snd ef ef
  have joined := first.append second (fun x => encList_append _ x.1 x.2)
  exact joined.weaken (.add (.refl _) (.refl _))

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

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
