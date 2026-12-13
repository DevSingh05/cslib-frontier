/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
public import CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour

/-!
# States and encodings of the terminal walk

The source and terminal states encode the entered trail. The walk adds intermediate states for
stepping through the producing groups. The score reader and traversal use the same encodings
for requests about these states.
-/

public section
noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Turing.MultiTapeTM Cslib.StreamArithmetic

/-- List framing for the entered source records that still need to be undone. -/
abbrev encPendingSource (K : ℕ) := encList (encSourceRecord (K := K))

namespace ActiveTrail

variable {K : ℕ}

/-- A start is a cursor with an outgoing row port. After the first entry,
the child row and outgoing port are both replayed from the entered trail. -/
inductive State (K : ℕ) where
  /-- Start of a root row port before any recursive entry. -/
  | start (port : Fin K)
  /-- The most recent entered record and its enclosing records. -/
  | entered (record : SourceRecord K) (older : List (SourceRecord K))

/-- Terminal states keep the entered source records through the exact move.
Endpoint completion consumes a record and its reverse port together. -/
inductive TerminalState (K : ℕ) where
  /-- Select the descriptor at the replayed row and cursor. -/
  | select (ready : State K)
  /-- An exact leaf has been selected; the cursor is still at its source. -/
  | exact (records : List (SourceRecord K)) (leaf : TerminalFrame)
  /-- An exact move returned an incoming port at the current cursor. -/
  | arrived (records : List (SourceRecord K)) (leaf : TerminalFrame) (incoming : ℕ)
  /-- The remaining endpoint maps, innermost first. An empty stack is the sink. -/
  | complete (records : List (SourceRecord K))

/-- The terminal graph uses the source selector's index before the exact
move and the terminal traversal's index after it. A completion also records
the bounded source port erased with the completed record. -/
inductive TerminalIndex (K : ℕ) where
  /-- Predecessor of a source entry or exact selection. -/
  | select (port : Option (Fin K))
  /-- A terminal predecessor, with the extra token used by completions. -/
  | terminal (candidate : TerminalTour.Candidate) (token : Option (Fin K))
  deriving DecidableEq

/-- An optional bounded inverse port. -/
abbrev encTerminalToken (K : ℕ) := encOption (encFinite (Fin K))

/-- The state tag distinguishes a bounded root port from a framed entered
record followed by its older records. -/
enc_inductive encState (K : ℕ) : State K where
  | start : (encFinite (Fin K))
  | entered : (encSourceRecord (K := K)), (encPendingSource K)

/-- The stage tag precedes the state payload. Exact nodes store the entered
trail and the selected leaf. Arrivals add the binary incoming port. -/
enc_inductive encTerminalState (K : ℕ) : TerminalState K where
  | select : (encState K)
  | exact : (encPendingSource K), encTerminalFrame
  | arrived : (encPendingSource K), encTerminalFrame, encNat
  | complete : (encPendingSource K)

/-- A finite source selector, or a framed terminal guess with its bounded token. -/
enc_inductive encTerminalIndex (K : ℕ) : TerminalIndex K where
  | select : (encTerminalToken K)
  | terminal : TerminalTour.encCandidate, (encTerminalToken K)

/-- The terminal contour states, with walk states between a selection and its result. -/
inductive WalkState (K : ℕ) where
  /-- Walk the kept lists of the row selected at `ready`: the pending ordinal `o` in the list
  produced at group `producingGroup - lag`. -/
  | walk (ready : State K) (lag o : ℕ)
  /-- A state of the terminal contour. -/
  | node (k : TerminalState K)

/-- A predecessor index: a walk guess with the ready state's token, or a terminal index. -/
inductive WalkIndex (K : ℕ) where
  /-- The previous walk ordinal, with the token that recovers the ready state. -/
  | walk (port : Option (Fin K)) (o : ℕ)
  /-- An index of the terminal contour. -/
  | node (i : TerminalIndex K)
  deriving DecidableEq

/-- A request for one edge of the walk contour. -/
inductive WalkRequest (K : ℕ) where
  /-- Administrative request. -/
  | idle
  /-- Follow a forward edge. -/
  | step (node : WalkState K)
  /-- Probe one candidate predecessor. -/
  | back (node : WalkState K) (candidate : WalkIndex K)

/-- The walk state tag precedes its payload: the ready state with the binary group lag and walk
ordinal, or a terminal state. -/
enc_inductive encWalkState (K : ℕ) : WalkState K where
  | walk : (encState K), encNat, encNat
  | node : (encTerminalState K)

/-- A walk guess with its bounded token and binary walk ordinal, or a terminal index. -/
enc_inductive encWalkIndex (K : ℕ) : WalkIndex K where
  | walk : (encTerminalToken K), encNat
  | node : (encTerminalIndex K)

/-- A request tag, followed by the walk state and a candidate for a probe. -/
enc_inductive encWalkRequest (K : ℕ) : WalkRequest K where
  | idle
  | step : (encWalkState K)
  | back : (encWalkState K), (encWalkIndex K)

/-- A rejection, or a tagged binary count or new walk-contour state. -/
abbrev encWalkAnswer (K : ℕ) :=
  encOption (encSum encNat (encWalkState K))

/-- A scored walk request carries a walk-contour state and either a walk or a score index. -/
abbrev encScoredWalkQuery (K : ℕ) :=
  ScoreTerminalTour.encRequest (WalkState K) (WalkIndex K) (encWalkState K) (encWalkIndex K)

/-- A scored walk reply is rejection, a binary count, or the next scored walk node. -/
abbrev encScoredWalkAnswer (K : ℕ) := ScoreTerminalTour.encAnswer (encWalkState K)

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
