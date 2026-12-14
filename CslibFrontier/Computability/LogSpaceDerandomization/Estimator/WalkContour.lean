/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The walk reuses the private trail states, exact edges, candidates and legality of the tour.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The height bound unfolds the private replayed query behind the trail clock.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# The terminal contour with a group walk

The terminal contour `terminalGraph` selects the descriptor of a ready state in one edge: the
selected kept ordinal is resolved through all producing groups at once, and the inverse edge
recovers the ordinal from the descriptor. A suspended frame of either direction then waits on
scans of groups whose slack is much smaller than the record it holds.

`walkGraph` replaces that edge by a *group walk*. A ready state `.select k` steps to
`.walk k 0 o` with the ordinal `o` that the replayed row selects. A walk state `.walk k lag o`
runs the single-group step `keptRouteAt` of group `producingGroup - lag` at the current cursor:
an old-list position `c` continues at `.walk k (lag + 1) c`, and a descriptor `i` is the
selected record `⟨lag, i⟩`, which becomes an exact leaf or is entered as before. The inverse of a
walk edge guesses the previous ordinal and accepts it only if the forward step reproduces the
observed result; `keptRouteAt_inj` makes the accepted guess unique. No edge inverts a selection,
and the cursor never moves during the walk. The exact moves, arrivals and completions are those
of `terminalGraph` without source guards.

Only a record selected at a root port is tested for exposure, whether it becomes an exact leaf
or is entered: `exposed x port` decides the selection at cursor `x` (`startExposed`), and nested
entries pass. So every completed walk from a root port passed the exposure test of that port.
The selectors run this test inline on the replayed row query and its ordinal, the port, through a
supplied port exposure procedure whose row requests go to the base evaluator (`exposeOnStack`);
no record waits during the test.

## Main results

* `walkGraph_sound`: the walk contour is a sound predecessor tour on legal states.
* `walkGraph_complete_below`: an explicit predecessor height of every completion state.
* `walkGraph_hasBelow`: every state has a finite predecessor height.
* `walkAct_inSpace`, `walkAct_eq`: the native view of the walk contour enumerates its numbered
  candidates in linear workspace and agrees with the tour controller; `walkRawProc` is the
  resulting contour procedure.
* `walkScanProc_run`, `walkScanProc_saves`: one walk step on the common stack returns the
  scanned group's `keptRouteAt` and suspends within that group's slack.
* `walkForwardOnStack_select_runsTo`, `walkForwardOnStack_walk_runsTo`: the forward walk selector
  follows `walkGraph`'s forward edges from selections and walk states, given retention replies
  for the scanned group (`WalkLookup`), exposure runs at root ports (`WalkExposure`) and the
  unguarded motion replies.
* `walkBackwardOnStack_walk_runsTo`, `walkBackwardOnStack_select_runsTo`,
  `walkBackwardOnStack_exact_runsTo`: the backward walk selector follows `walkGraph`'s indexed
  predecessors of walk states, selected records and exact leaves; a rejected recursive guess
  replays the guarded entry and restores the queried cursor.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
namespace ActiveTrail

open Cslib.Complexity Cslib.RowCompression Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ContributionStack

variable {m K : ℕ}

variable (p : EstimatorParams) (rounds N : ℕ) (root : Context m) (capacity : ℕ)
  (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
  (motion : PairedRowMotion m K) {α : Type} {e : α ↪ List Bool}
  (F : PairedTimeLayerFamily e) (input : α)

/-- The replayed owner row of a trail of records. -/
private abbrev trailOwner (records : List (SourceRecord K)) : Option (Context m) :=
  TerminalFrame.replay p rounds N root (records.map SourceRecord.terminal)

/-- One walk step of the row selected by `k` at cursor `x`: the single-group `keptRouteAt` of
group `producingGroup - lag`, using that row's retention tests at the cursor. -/
def walkRoute (k : State K) (lag o x : ℕ) : Option (ℕ ⊕ ℕ) :=
  (trailOwner p rounds N root k.records).bind fun owner =>
    let scope := k.selectionContext owner
    scope.query.bind fun q =>
      if lag ≤ q.producingGroup then
        TerminalFrame.keptRouteAt m p.walk capacity N q.budget (keep scope x)
          (q.producingGroup - lag) o
      else none

/-- The ordinal that the row selected by `k` resolves: the root port, or the entered child's. -/
def startOrdinal (k : State K) : Option ℕ :=
  (trailOwner p rounds N root k.records).bind fun owner =>
    (k.selectionContext owner).query.map KeptVisitInput.ordinal

/-- A resolved record is an exact leaf if its descriptor is exact and passes the completion
range check of the replayed row. -/
def exactLeaf (records : List (SourceRecord K)) (f : TerminalFrame) : Bool :=
  (DescriptorTerminal.kindAt m f.descriptor).isNone &&
    TerminalTour.validCompletion p rounds N root (records.map SourceRecord.terminal) f

/-- The number of raw candidates of the list scanned at relative group `lag` of the row replayed
from `records`; it bounds the walk ordinals in that list. -/
def walkBound (records : List (SourceRecord K)) (lag : ℕ) : ℕ :=
  ((trailOwner p rounds N root records).bind Context.query).elim 0 fun q =>
    descriptorCandidateCount m p.walk capacity N (groups q.budget) (q.producingGroup - lag)

/-- The number of walk guesses below `bound`: one block of `bound` ordinals per root port when
the trail is empty (`wide`), and a single block for the token of an entered record. -/
def guessCount (wide : Bool) (bound : ℕ) : ℕ := (if wide then K else 1) * bound

/-- The token of the walk guess numbered `j`: the root port `j / bound` when the trail is empty,
and the entered record's empty token otherwise. -/
def guessToken (wide : Bool) (bound j : ℕ) : Option (Fin K) :=
  if wide then (if h : j / bound < K then some ⟨j / bound, h⟩ else none) else none

/-- The walk guess numbered `j`: the token of block `j / bound` with walk ordinal `j % bound`. -/
def walkGuessAt (wide : Bool) (bound j : ℕ) : WalkIndex K :=
  .walk (guessToken wide bound j) (j % bound)

/-- The number of a walk guess, when it is one of the guesses below `bound`. -/
def guessCursor (wide : Bool) (bound : ℕ) : WalkIndex K → Option ℕ
  | .walk t o => if o < bound ∧ t.isSome = wide then some (t.elim 0 Fin.val * bound + o) else none
  | .node _ => none

/-- All walk guesses at relative group `lag` for a ready state with these records, numbered
port-major. -/
def walkTokens (records : List (SourceRecord K)) (lag : ℕ) : List (WalkIndex K) :=
  let bound := walkBound p rounds N root capacity records lag
  (List.range (guessCount (K := K) records.isEmpty bound)).map
    (walkGuessAt records.isEmpty bound)

/-- The candidate predecessors. A walk state's predecessor is the previous walk state or the
selection; a selected record's predecessors are the guesses of the last walk step. -/
def walkCandidates (ports : ℕ) : WalkState K → List (WalkIndex K)
  | .walk k 0 _ => [.node (.select (index k))]
  | .walk k (lag + 1) _ =>
    (List.range (walkBound p rounds N root capacity k.records lag)).map (.walk (index k))
  | .node (.select (.start _)) => []
  | .node (.select (.entered r older)) =>
    walkTokens p rounds N root capacity older r.terminal.groupLag
  | .node (.exact records leaf) => walkTokens p rounds N root capacity records leaf.groupLag
  | .node k => (terminalCandidates p rounds N root ports k).map .node

/-- The index of a state among the predecessors of its successor. -/
def walkIndex : WalkState K → WalkIndex K
  | .walk k _ o => .walk (index k) o
  | .node k => .node (terminalIndex k)

/-- The control of the walk contour. Root selections are the starts. -/
def walkControl (ports : ℕ) :
    Tour.Control (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K)) where
  cands := walkCandidates p rounds N root capacity ports
  idx := walkIndex
  mark
    | .node (.select k) => mark k
    | _ => false
  final
    | .node (.complete []) => true
    | _ => false
  out := id
  nop := .idle
  ask := .back
  got _ _ := Tour.answerNode
  askUp := .step
  gotUp _ := Tour.answerNode

/-- The terminal contour whose selection is not used: its exact, arrival and completion edges. -/
private abbrev baseGraph :=
  terminalGraph p rounds N root (fun _ _ => none) (fun _ => true) motion F input

/-- The exposure test of a resolved record: at a root port it is `exposed` at the cursor before
the move; a nested entry needs no test, since its record is the forward-resolved one. -/
def startExposed (exposed : ℕ → Fin K → Bool) : State K → ℕ → Bool
  | .start port, x => exposed x port
  | .entered _ _, _ => true

/-- The record resolved by the walk becomes an exact leaf, or is entered through the source move
from the replayed owner. A record selected at a root port, exact or recursive, must first pass
the exposure test of that port. -/
def enterLeaf (k : State K) (f : TerminalFrame) (x : ℕ) : Option (ℕ × WalkState K) :=
  if startExposed exposed k x then
    if exactLeaf p rounds N root k.records f then some (x, .node (.exact k.records f)) else
      (trailOwner p rounds N root k.records).bind fun owner =>
        (f.sourceEntry p rounds N owner motion.left x).bind fun moved =>
          some (moved.2, .node (.select (.entered ⟨f, moved.1⟩ k.records)))
  else none

/-- The forward edges. A selection starts the walk, a walk state takes one single-group step,
and the remaining states move as in the terminal contour. -/
def walkStep : ℕ × WalkState K → Option (ℕ × WalkState K)
  | (x, .walk k lag o) =>
    (walkRoute p rounds N root capacity keep k lag o x).bind fun r =>
      r.elim (fun c => some (x, .walk k (lag + 1) c))
        (fun i => enterLeaf p rounds N root exposed motion k ⟨lag, i⟩ x)
  | (x, .node (.select k)) =>
    (startOrdinal p rounds N root k).map fun o => (x, .walk k 0 o)
  | (x, .node k) =>
    ((baseGraph p rounds N root motion F input).step (x, k)).map (Prod.map id .node)

/-- The indexed predecessors. A guessed walk ordinal is accepted only if the forward walk step
at the same cursor reproduces the observed state. -/
def walkPre : ℕ × WalkState K → WalkIndex K → Option (ℕ × WalkState K)
  | (y, .walk k (lag + 1) c), .walk t o =>
    if t = index k ∧ walkRoute p rounds N root capacity keep k lag o y = some (.inl c) then
      some (y, .walk k lag o)
    else none
  | (y, .walk k 0 o), .node (.select t) =>
    if t = index k ∧ startOrdinal p rounds N root k = some o then some (y, .node (.select k))
    else none
  | (y, .node (.select (.entered r older))), .walk t o =>
    (predecessor older t).bind fun k => (trailOwner p rounds N root older).bind fun owner =>
      (r.terminal.sourceReturn p rounds N owner motion.back r.incoming y).bind fun x =>
        if walkRoute p rounds N root capacity keep k r.terminal.groupLag o x =
              some (.inr r.terminal.descriptor) ∧
            exactLeaf p rounds N root older r.terminal = false ∧ startExposed exposed k x = true
          then some (x, .walk k r.terminal.groupLag o)
        else none
  | (y, .node (.exact records leaf)), .walk t o =>
    (predecessor records t).bind fun k =>
      if walkRoute p rounds N root capacity keep k leaf.groupLag o y =
            some (.inr leaf.descriptor) ∧ exactLeaf p rounds N root records leaf = true ∧
            startExposed exposed k y = true
        then some (y, .walk k leaf.groupLag o)
      else none
  | (y, .node (.arrived records leaf q)), .node i =>
    ((baseGraph p rounds N root motion F input).pre (y, .arrived records leaf q) i).map
      (Prod.map id .node)
  | (y, .node (.complete records)), .node i =>
    ((baseGraph p rounds N root motion F input).pre (y, .complete records) i).map
      (Prod.map id .node)
  | _, _ => none

/-- The terminal contour with the group walk. -/
def walkGraph :
    Tour ℕ (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K)) where
  toControl := walkControl p rounds N root capacity F.dIn
  step := walkStep p rounds N root capacity keep exposed motion F input
  pre := walkPre p rounds N root capacity keep exposed motion F input

/-- A walk ordinal is the ordinal the selection starts from, a position below the candidate
count of its list, or a position of the preceding list, which is below the candidate count one
group later. -/
def WalkOrdinal (k : State K) (lag o : ℕ) : Prop :=
  startOrdinal p rounds N root k = some o ∨
    o < walkBound p rounds N root capacity k.records lag ∨
    ∃ l, lag = l + 1 ∧ o < walkBound p rounds N root capacity k.records l

/-- A bound on every group lag of a walk state: the root clock, or the root row's producing
group. Child rows produce at most at the logarithm of their clock. -/
def walkLagBound : ℕ :=
  max (TerminalFrame.stackClock p rounds N root []) (root.query.getD ⟨0, 0, 0⟩).producingGroup

/-- Walk states replay their ready state's trail, with a bounded lag and walk ordinal; the
other states are legal as in the terminal contour. -/
def WalkLegal (ports : ℕ) : WalkState K → Prop
  | .walk k lag o => TerminalFrame.Replays p rounds N root (k.records.map SourceRecord.terminal) ∧
    lag ≤ walkLagBound p rounds N root ∧ WalkOrdinal p rounds N root capacity k lag o
  | .node k => TerminalLegal p rounds N root ports k

section Sound

private theorem ordinal_lt_of_keptRouteAt {M j o : ℕ} {test : ℕ → ℕ → Bool} {r : ℕ ⊕ ℕ}
    (h : TerminalFrame.keptRouteAt m p.walk capacity N M test j o = some r) :
    o < descriptorCandidateCount m p.walk capacity N (groups M) j := by
  obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hcN, ho⟩ := Proc.nthTrue_eq_some_iff.mp hc
  unfold Proc.trueOrdinal at ho
  split at ho
  · obtain rfl := Option.some.inj ho
    have hle : ((List.range c).filter (test j)).length ≤ c := by
      simpa using List.length_filter_le (test j) (List.range c)
    omega
  · cases ho

/-- A successful walk step comes from an ordinal below the walk bound. -/
private theorem walkRoute_lt {k : State K} {lag o x : ℕ} {r : ℕ ⊕ ℕ}
    (h : walkRoute p rounds N root capacity keep k lag o x = some r) :
    o < walkBound p rounds N root capacity k.records lag := by
  obtain ⟨owner, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨row, hrow, hb, hg⟩ := State.selectionContext_query k hq
    have hlt := ordinal_lt_of_keptRouteAt p N capacity h
    simp only [walkBound, hr, Option.bind_some, Context.query_of_row hrow, Option.elim_some]
    rw [← hb, ← hg]
    exact hlt
  · cases h

/-- A replayed trail has at most the root clock. -/
private theorem stackClock_le_of_replay {frames : List TerminalFrame} {owner : Context m}
    (h : TerminalFrame.replay p rounds N root frames = some owner) :
    TerminalFrame.stackClock p rounds N root frames ≤
      TerminalFrame.stackClock p rounds N root [] := by
  induction frames generalizing owner with
  | nil => exact le_rfl
  | cons f frames ih =>
    change TerminalFrame.replayStep p rounds N f (TerminalFrame.replay p rounds N root frames) =
      some owner at h
    obtain ⟨parent, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨call, ht, -⟩ := Option.bind_eq_some_iff.mp h
    exact (TerminalFrame.stackClock_cons_lt p rounds N root hp ht).le.trans (ih hp)

/-- Every replayed row produces at a group within `walkLagBound`. -/
private theorem producingGroup_le_of_replay {frames : List TerminalFrame} {owner : Context m}
    {row : Row m} (h : TerminalFrame.replay p rounds N root frames = some owner)
    (hrow : owner.row = some row) :
    row.query.producingGroup ≤ walkLagBound p rounds N root := by
  cases frames with
  | nil =>
    obtain rfl := Option.some.inj h
    simp [walkLagBound, Context.query_of_row hrow]
  | cons f frames =>
    have hclock := stackClock_le_of_replay p rounds N root h
    change TerminalFrame.replayStep p rounds N f (TerminalFrame.replay p rounds N root frames) =
      some owner at h
    obtain ⟨parent, hp, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨call, ht, he⟩ := Option.bind_eq_some_iff.mp h'
    obtain rfl := Option.some.inj he
    obtain rfl := Option.some.inj hrow.symm
    have hreplay : TerminalFrame.replay p rounds N root (f :: frames) =
        some { parent with row := some (Row.ofCall call.row) } := h
    simp only [TerminalFrame.stackClock, TerminalFrame.stackQuery, hreplay, Option.bind_some,
      Context.query, Option.map_some, Option.getD_some, Row.ofCall] at hclock
    simp only [Row.ofCall, walkLagBound, groups, Nat.add_sub_cancel]
    exact le_max_of_le_left ((Nat.log_le_self 2 _).trans hclock)

/-- A successful walk step has a group lag within `walkLagBound`. -/
private theorem walkRoute_lag_le {k : State K} {lag o x : ℕ} {r : ℕ ⊕ ℕ}
    (h : walkRoute p rounds N root capacity keep k lag o x = some r) :
    lag ≤ walkLagBound p rounds N root := by
  obtain ⟨owner, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hlag
    obtain ⟨row, hrow, -, hg⟩ := State.selectionContext_query k hq
    exact hg ▸ hlag |>.trans (producingGroup_le_of_replay p rounds N root hr hrow)
  · cases h

/-- A walk step into the preceding list leaves a group above the current one, and its position
is below the candidate count of the current list. -/
private theorem walkRoute_old {k : State K} {lag o x c : ℕ}
    (h : walkRoute p rounds N root capacity keep k lag o x = some (.inl c)) :
    lag + 1 ≤ walkLagBound p rounds N root ∧
      c < walkBound p rounds N root capacity k.records lag := by
  obtain ⟨owner, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hlag
    obtain ⟨row, hrow, hb, hg⟩ := State.selectionContext_query k hq
    obtain ⟨hc, -⟩ := (TerminalFrame.keptRouteAt_eq_old m p.walk capacity N q.budget _).mp h
    have hpos : 0 < q.producingGroup - lag := by
      rcases hj : q.producingGroup - lag with _ | j
      · rw [hj] at hc
        exact absurd hc (Nat.not_lt_zero _)
      · exact Nat.succ_pos _
    refine ⟨?_, ?_⟩
    · have := producingGroup_le_of_replay p rounds N root hr hrow
      rw [← hg] at this
      omega
    · simp only [walkBound, hr, Option.bind_some, Context.query_of_row hrow, Option.elim_some]
      rw [← hb, ← hg]
      unfold descriptorCandidateCount
      omega
  · cases h

private theorem index_mem_select (k : State K) : index k ∈ selectCandidates k.records := by
  cases k <;> simp [index, selectCandidates, State.records]

/-- The cursor of a numbered guess is its number. -/
theorem guessCursor_walkGuessAt {wide : Bool} {bound j : ℕ}
    (hj : j < guessCount (K := K) wide bound) :
    guessCursor wide bound (walkGuessAt (K := K) wide bound j) = some j := by
  cases wide with
  | false =>
    have hb : j < bound := by simpa [guessCount] using hj
    simp [walkGuessAt, guessCursor, guessToken, Nat.mod_eq_of_lt hb, hb]
  | true =>
    have hpos : 0 < bound := Nat.pos_of_ne_zero fun h => by simp [guessCount, h] at hj
    have hk : j / bound < K := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      simpa [guessCount] using hj
    simp [walkGuessAt, guessCursor, guessToken, hk, Nat.mod_lt _ hpos, Nat.div_add_mod']

/-- A guess with a cursor is the numbered guess at that cursor. -/
theorem walkGuessAt_of_guessCursor {wide : Bool} {bound j : ℕ} {i : WalkIndex K}
    (h : guessCursor wide bound i = some j) :
    j < guessCount (K := K) wide bound ∧ walkGuessAt wide bound j = i := by
  rcases i with ⟨t, o⟩ | i
  · simp only [guessCursor] at h
    split at h
    · rename_i hv
      obtain rfl := Option.some.inj h
      obtain ⟨ho, ht⟩ := hv
      rcases t with _ | ⟨i, hi⟩
      · obtain rfl : wide = false := by simpa using ht.symm
        simp [guessCount, walkGuessAt, guessToken, ho, Nat.mod_eq_of_lt ho]
      · obtain rfl : wide = true := by simpa using ht.symm
        have hdiv : (i * bound + o) / bound = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho,
            Nat.zero_add]
        have hmod : (i * bound + o) % bound = o := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
        refine ⟨?_, by simp [walkGuessAt, guessToken, hdiv, hmod, hi]⟩
        simp only [guessCount, ↓reduceIte, Option.elim]
        calc i * bound + o < (i + 1) * bound := by rw [Nat.succ_mul]; omega
          _ ≤ K * bound := Nat.mul_le_mul_right _ hi
    · cases h
  · cases h

private theorem mem_walkTokens {records : List (SourceRecord K)} {lag : ℕ}
    {t : Option (Fin K)} {o : ℕ} :
    WalkIndex.walk t o ∈ walkTokens p rounds N root capacity records lag ↔
      t ∈ selectCandidates records ∧ o < walkBound p rounds N root capacity records lag := by
  set bound := walkBound p rounds N root capacity records lag
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    have hc := guessCursor_walkGuessAt (List.mem_range.mp hj)
    rw [he] at hc
    simp only [guessCursor] at hc
    split at hc
    · rename_i hv
      refine ⟨?_, hv.1⟩
      rcases records with _ | ⟨r, older⟩ <;> rcases t with _ | t
      · simp at hv
      · simp [selectCandidates]
      · simp [selectCandidates]
      · simp at hv
    · cases hc
  · rintro ⟨ht, ho⟩
    have hwide : t.isSome = records.isEmpty := by
      rcases records with _ | ⟨r, older⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
        rfl
      · obtain rfl := List.mem_singleton.mp ht
        rfl
    have hc : guessCursor records.isEmpty bound (WalkIndex.walk t o) =
        some (t.elim 0 Fin.val * bound + o) := by
      simp [guessCursor, ho, hwide]
    obtain ⟨hj, he⟩ := walkGuessAt_of_guessCursor hc
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr hj, he⟩

private theorem walk_of_mem_walkTokens {records : List (SourceRecord K)} {lag : ℕ}
    {i : WalkIndex K} (h : i ∈ walkTokens p rounds N root capacity records lag) :
    ∃ t o, i = .walk t o := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  exact ⟨_, _, rfl⟩

private theorem walkTokens_nodup (records : List (SourceRecord K)) (lag : ℕ) :
    (walkTokens p rounds N root capacity records lag).Nodup := by
  refine List.nodup_range.map_on fun a ha b hb he => ?_
  have hca := guessCursor_walkGuessAt (K := K) (List.mem_range.mp ha)
  rw [he, guessCursor_walkGuessAt (List.mem_range.mp hb)] at hca
  exact (Option.some.inj hca).symm

/-- The terminal edges below a selection are those of the base contour. -/
private theorem walkStep_node {x : ℕ} {k : TerminalState K} (hk : ∀ s, k ≠ .select s) :
    walkStep p rounds N root capacity keep exposed motion F input (x, .node k) =
      ((baseGraph p rounds N root motion F input).step (x, k)).map
        (Prod.map id .node) := by
  cases k with
  | select s => exact (hk s rfl).elim
  | _ => rfl

/-- A base step from an exact, arrived or completion state reaches an arrival or completion. -/
private theorem baseStep_shape {x : ℕ} {k : TerminalState K} {y : ℕ × TerminalState K}
    (hk : ∀ s, k ≠ .select s)
    (h : (baseGraph p rounds N root motion F input).step (x, k) = some y) :
    (∃ records, y.2 = .complete records) ∨ ∃ records leaf q, y.2 = .arrived records leaf q := by
  rcases k with s | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records
  · exact (hk s rfl).elim
  · obtain ⟨q, _, he⟩ := exact_step_shape p rounds N root (fun _ _ => none) (fun _ => true) motion F
      input (y := y.1) (next := y.2) h
    exact .inr ⟨_, _, _, he⟩
  · cases h
    exact .inl ⟨_, rfl⟩
  · rcases records with _ | ⟨r, older⟩
    · cases h
    · simp only [terminalGraph, terminalStep, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .inl ⟨_, rfl⟩

/-- A base predecessor of an arrival or completion is never a selection. -/
private theorem basePre_shape {y : ℕ} {k : TerminalState K} {i : TerminalIndex K}
    {x : ℕ × TerminalState K}
    (hk : (∃ records, k = .complete records) ∨ ∃ records leaf q, k = .arrived records leaf q)
    (h : (baseGraph p rounds N root motion F input).pre (y, k) i = some x) :
    ∀ s, x.2 ≠ .select s := by
  intro s hs
  obtain ⟨x, state⟩ := x
  change state = .select s at hs
  subst hs
  rcases hk with ⟨records, rfl⟩ | ⟨records, leaf, q, rfl⟩
  · rcases i with _ | ⟨c, token⟩
    · cases h
    · rcases c with _ | _ | _ <;> cases token <;>
        simp [terminalGraph, terminalPre] at h
  · rcases i with _ | ⟨c, token⟩
    · cases h
    · rcases c with _ | _ | _ <;> cases token <;>
        simp [terminalGraph, terminalPre] at h

private theorem walk_pre_eq_node {x : ℕ} {s : TerminalState K} {y : ℕ × WalkState K}
    (hns : ∀ s', s ≠ .select s') (hx : TerminalLegal p rounds N root F.dIn s)
    (h : walkStep p rounds N root capacity keep exposed motion F input (x, .node s) = some y) :
    WalkIndex.node (terminalIndex s) ∈ walkCandidates p rounds N root capacity F.dIn y.2 ∧
      walkPre p rounds N root capacity keep exposed motion F input y (.node (terminalIndex s)) =
        some (x, .node s) := by
  rw [walkStep_node p rounds N root capacity keep exposed motion F input hns] at h
  obtain ⟨⟨y1, y2⟩, hy', rfl⟩ := Option.map_eq_some_iff.mp h
  have old := terminal_pre_eq p rounds N root (fun _ _ => none) (fun _ => true) motion F input
    (x := (x, s)) (y := (y1, y2)) hx hy'
  have old1 : terminalIndex s ∈ terminalCandidates p rounds N root F.dIn y2 := old.1
  have old2 : (baseGraph p rounds N root motion F input).pre (y1, y2) (terminalIndex s) =
      some (x, s) := old.2
  rcases baseStep_shape p rounds N root motion F input hns hy' with
    ⟨records', he⟩ | ⟨records', leaf', q', he⟩
  · change y2 = _ at he
    subst he
    refine ⟨List.mem_map_of_mem old1, ?_⟩
    change Option.map (Prod.map id WalkState.node) ((baseGraph p rounds N root motion F
      input).pre (y1, .complete records') (terminalIndex s)) = some (x, .node s)
    rw [old2]
    rfl
  · change y2 = _ at he
    subst he
    refine ⟨List.mem_map_of_mem old1, ?_⟩
    change Option.map (Prod.map id WalkState.node) ((baseGraph p rounds N root motion F
      input).pre (y1, .arrived records' leaf' q') (terminalIndex s)) = some (x, .node s)
    rw [old2]
    rfl

private theorem walk_pre_eq {x y : ℕ × WalkState K}
    (hx : WalkLegal p rounds N root capacity F.dIn x.2)
    (h : (walkGraph p rounds N root capacity keep exposed motion F input).step x = some y) :
    let t := walkGraph p rounds N root capacity keep exposed motion F input
    t.idx x.2 ∈ t.cands y.2 ∧ t.pre y (t.idx x.2) = some x := by
  intro t
  rcases x with ⟨x, ⟨k, lag, o⟩ | s⟩
  · change (walkRoute p rounds N root capacity keep k lag o x).bind _ = some y at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    have hlt := walkRoute_lt p rounds N root capacity keep hr
    rcases r with c | i
    · cases h
      refine ⟨List.mem_map_of_mem (List.mem_range.mpr hlt), ?_⟩
      simp [t, walkGraph, walkControl, walkPre, walkIndex, hr]
    · change enterLeaf p rounds N root exposed motion k ⟨lag, i⟩ x = some y at h
      unfold enterLeaf at h
      split at h
      swap
      · cases h
      rename_i hguard
      have hp := (predecessor_eq_some_iff (k := k) (older := k.records)
        (i := index k)).mpr ⟨rfl, rfl⟩
      split at h
      · rename_i hexact
        cases h
        refine ⟨(mem_walkTokens p rounds N root capacity).mpr ⟨index_mem_select k, hlt⟩, ?_⟩
        simp [t, walkGraph, walkControl, walkPre, walkIndex, hp, hr, hexact, hguard]
      · rename_i hexact
        obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨token, z⟩, hmove, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        refine ⟨(mem_walkTokens p rounds N root capacity).mpr
          ⟨index_mem_select k, hlt⟩, ?_⟩
        have hback := (TerminalFrame.sourceEntry_eq_some_iff p rounds N ⟨lag, i⟩ owner
          motion.left motion.back motion.left_eq_some_iff).mp hmove
        simp only [Bool.not_eq_true] at hexact
        simp [t, walkGraph, walkControl, walkPre, walkIndex, hp, hown, hback, hr, hexact, hguard]
  · have hs : walkStep p rounds N root capacity keep exposed motion F input (x, .node s) =
        some y := h
    cases s with
    | select k =>
      change (startOrdinal p rounds N root k).map _ = some y at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨List.mem_singleton_self _, by simp [t, walkGraph, walkControl, walkPre, walkIndex,
        terminalIndex, ho]⟩
    | exact records leaf | arrived records leaf q | complete records =>
      exact walk_pre_eq_node p rounds N root capacity keep exposed motion F input
        (fun s h => by cases h) hx hs

/-- Below a selection, a predecessor of an arrival or completion is a base predecessor. -/
private theorem walkPre_node_eq {y : ℕ} {s : TerminalState K} {i : WalkIndex K}
    {x : ℕ × WalkState K}
    (hs : (∃ records, s = .complete records) ∨ ∃ records leaf q, s = .arrived records leaf q)
    (h : (walkGraph p rounds N root capacity keep exposed motion F input).pre (y, .node s) i =
      some x) :
    ∃ i' x' s', i = .node i' ∧ x = (x', .node s') ∧
      (baseGraph p rounds N root motion F input).pre (y, s) i' = some (x', s') := by
  have h : walkPre p rounds N root capacity keep exposed motion F input (y, .node s) i =
      some x := h
  rcases i with ⟨t, o⟩ | i'
  · rcases hs with ⟨records, rfl⟩ | ⟨records, leaf, q, rfl⟩ <;> cases h
  · have hm : ((baseGraph p rounds N root motion F input).pre (y, s) i').map
        (Prod.map id WalkState.node) = some x := by
      rcases hs with ⟨records, rfl⟩ | ⟨records, leaf, q, rfl⟩ <;> exact h
    obtain ⟨⟨x', s'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨i', x', s', rfl, rfl, hp⟩

private theorem walk_step_eq {x y : ℕ × WalkState K} {i : WalkIndex K}
    (hi : i ∈ (walkGraph p rounds N root capacity keep exposed motion F input).cands y.2)
    (h : (walkGraph p rounds N root capacity keep exposed motion F input).pre y i = some x) :
    let t := walkGraph p rounds N root capacity keep exposed motion F input
    t.step x = some y ∧ t.idx x.2 = i := by
  intro t
  rcases y with ⟨y, ⟨k, _ | lag, c⟩ | s⟩
  · change i ∈ [WalkIndex.node (.select (index k))] at hi
    obtain rfl := List.mem_singleton.mp hi
    change (if index k = index k ∧ startOrdinal p rounds N root k = some c then
      some (y, WalkState.node (.select k)) else none) = some x at h
    split at h
    · rename_i hc
      cases h
      exact ⟨by simp [t, walkGraph, walkStep, hc.2], rfl⟩
    · cases h
  · change i ∈ (List.range _).map (WalkIndex.walk (index k)) at hi
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hi
    change (if index k = index k ∧ walkRoute p rounds N root capacity keep k lag o y =
      some (.inl c) then some (y, WalkState.walk k lag o) else none) = some x at h
    split at h
    · rename_i hc
      cases h
      exact ⟨by simp [t, walkGraph, walkStep, hc.2], rfl⟩
    · cases h
  · rcases s with (port | ⟨⟨⟨lag, d⟩, token⟩, older⟩) | ⟨records, ⟨lag, d⟩⟩ |
      ⟨records, leaf, q⟩ | records
    · cases hi
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor older t').bind _ = some x at h
      obtain ⟨k, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x', hback, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hc
        obtain ⟨hroute, hexact, hguard⟩ := hc
        cases h
        obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
        have hmove := (TerminalFrame.sourceEntry_eq_some_iff p rounds N ⟨lag, d⟩ owner
          motion.left motion.back motion.left_eq_some_iff).mpr hback
        refine ⟨?_, rfl⟩
        change (walkRoute p rounds N root capacity keep k lag o x').bind _ = _
        rw [hroute]
        change enterLeaf p rounds N root exposed motion k ⟨lag, d⟩ x' = _
        simp only [enterLeaf] at hexact ⊢
        simp [hexact, hown, hmove, hguard]
      · cases h
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor records t').bind _ = some x at h
      obtain ⟨k, hp, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hc
        obtain ⟨hroute, hexact, hguard⟩ := hc
        cases h
        obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
        refine ⟨?_, rfl⟩
        change (walkRoute p rounds N root capacity keep k lag o y).bind _ = _
        rw [hroute]
        change enterLeaf p rounds N root exposed motion k ⟨lag, d⟩ y = _
        simp [enterLeaf, hexact, hguard]
      · cases h
    all_goals
      obtain ⟨i', hmem, rfl⟩ := List.mem_map.mp hi
      obtain ⟨_, x', s', he, rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep exposed
        motion F input (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩) h
      cases he
      have old := terminal_step_eq p rounds N root (fun _ _ => none) (fun _ => true) motion F input
        (x := (x', s')) hmem hp
      have hns := basePre_shape p rounds N root motion F input
        (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩) hp
      refine ⟨?_, congrArg WalkIndex.node old.2⟩
      change walkStep p rounds N root capacity keep exposed motion F input (x', .node s') = _
      rw [walkStep_node p rounds N root capacity keep exposed motion F input hns]
      change ((baseGraph p rounds N root motion F input).step (x', s')).map _ = _
      rw [old.1]
      rfl

private theorem walk_pre_legal {x y : ℕ × WalkState K} {i : WalkIndex K}
    (hy : WalkLegal p rounds N root capacity F.dIn y.2)
    (hi : i ∈ (walkGraph p rounds N root capacity keep exposed motion F input).cands y.2)
    (h : (walkGraph p rounds N root capacity keep exposed motion F input).pre y i = some x) :
    WalkLegal p rounds N root capacity F.dIn x.2 := by
  have edge := walk_step_eq p rounds N root capacity keep exposed motion F input hi h
  rcases y with ⟨y, ⟨k, _ | lag, c⟩ | s⟩
  · change i ∈ [WalkIndex.node (.select (index k))] at hi
    obtain rfl := List.mem_singleton.mp hi
    change (if index k = index k ∧ startOrdinal p rounds N root k = some c then
      some (y, WalkState.node (.select k)) else none) = some x at h
    split at h
    · cases h
      exact hy.1
    · cases h
  · change i ∈ (List.range _).map (WalkIndex.walk (index k)) at hi
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hi
    change (if index k = index k ∧ walkRoute p rounds N root capacity keep k lag o y =
      some (.inl c) then some (y, WalkState.walk k lag o) else none) = some x at h
    split at h
    · rename_i hc
      cases h
      exact ⟨hy.1, by have := hy.2.1; omega,
        .inr (.inl (walkRoute_lt p rounds N root capacity keep hc.2))⟩
    · cases h
  · rcases s with (port | ⟨r, older⟩) | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records
    · cases hi
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor older t').bind _ = some x at h
      obtain ⟨k, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x', -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hc
        cases h
        obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
        exact ⟨⟨owner, hown⟩, walkRoute_lag_le p rounds N root capacity keep hc.1,
          .inr (.inl (walkRoute_lt p rounds N root capacity keep hc.1))⟩
      · cases h
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor records t').bind _ = some x at h
      obtain ⟨k, hp, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hc
        cases h
        obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
        exact ⟨TerminalTour.replays_of_legal p rounds N root F.dIn
          (k := .source (origin k.records leaf)) hy,
          walkRoute_lag_le p rounds N root capacity keep hc.1,
          .inr (.inl (walkRoute_lt p rounds N root capacity keep hc.1))⟩
      · cases h
    all_goals
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
      obtain ⟨_, x', s', he, rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep exposed
        motion F input (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩) h
      cases he
      exact ((terminalGraph_sound p rounds N root (fun _ _ => none) (fun _ => true) motion F
        input).pre_legal
        (y := (y, _)) (x := (x', s')) (by exact hy) trivial hi' hp).1

private theorem walk_step_legal {x y : ℕ × WalkState K}
    (hx : WalkLegal p rounds N root capacity F.dIn x.2)
    (h : (walkGraph p rounds N root capacity keep exposed motion F input).step x = some y) :
    WalkLegal p rounds N root capacity F.dIn y.2 := by
  rcases x with ⟨x, ⟨k, lag, o⟩ | s⟩
  · change (walkRoute p rounds N root capacity keep k lag o x).bind _ = some y at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    rcases r with c | i
    · cases h
      obtain ⟨hl, hc⟩ := walkRoute_old p rounds N root capacity keep hr
      exact ⟨hx.1, hl, .inr (.inr ⟨lag, rfl, hc⟩)⟩
    · change enterLeaf p rounds N root exposed motion k ⟨lag, i⟩ x = some y at h
      unfold enterLeaf at h
      split at h
      swap
      · cases h
      split at h
      · rename_i hexact
        cases h
        exact (TerminalTour.legal_source_iff_validCompletion p rounds N root F.dIn _).mpr
          (Bool.and_eq_true_iff.mp hexact).2
      · obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨token, z⟩, hmove, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨_, call, _, _, read, _⟩ := TerminalFrame.sourceEntry_child p rounds N hmove
        exact ⟨_, TerminalFrame.replay_cons_of_read p rounds N root hown read⟩
  · have hs : walkStep p rounds N root capacity keep exposed motion F input (x, .node s) =
        some y := h
    cases s with
    | select k =>
      change (startOrdinal p rounds N root k).map _ = some y at hs
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨hx, Nat.zero_le _, .inl ho⟩
    | exact | arrived | complete =>
      rw [walkStep_node p rounds N root capacity keep exposed motion F input
        (fun s h => by cases h)] at hs
      obtain ⟨⟨y1, y2⟩, hy', rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ((terminalGraph_sound p rounds N root (fun _ _ => none) (fun _ => true) motion F
        input).step_legal (by exact hx) trivial hy').1

private theorem walkCandidates_nodup (ports : ℕ) (s : WalkState K) :
    (walkCandidates p rounds N root capacity ports s).Nodup := by
  rcases s with ⟨k, _ | lag, o⟩ | (port | ⟨r, older⟩) | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ |
    records
  · exact List.nodup_singleton _
  · exact List.nodup_range.map (fun _ _ h => (WalkIndex.walk.inj h).2)
  · exact List.nodup_nil
  · exact walkTokens_nodup p rounds N root capacity older _
  · exact walkTokens_nodup p rounds N root capacity records _
  all_goals
    exact (terminalCandidates_nodup p rounds N root ports _).map
      (fun _ _ h => WalkIndex.node.inj h)

/-- The walk contour is a sound predecessor tour: every edge, including each single-group walk
step and the guarded entry of the walk's record, has a unique indexed inverse on legal states,
and both directions preserve legality. -/
theorem walkGraph_sound :
    (walkGraph p rounds N root capacity keep exposed motion F input).Sound
      (WalkLegal p rounds N root capacity F.dIn) (fun _ => True) where
  step_eq _ _ hi h := walk_step_eq p rounds N root capacity keep exposed motion F input hi h
  pre_eq hx _ h := walk_pre_eq p rounds N root capacity keep exposed motion F input hx h
  pre_legal hy _ hi h :=
    ⟨walk_pre_legal p rounds N root capacity keep exposed motion F input hy hi h, trivial⟩
  step_legal hx _ h :=
    ⟨walk_step_legal p rounds N root capacity keep exposed motion F input hx h, trivial⟩
  nodup := walkCandidates_nodup p rounds N root capacity F.dIn
  mark_cands := by
    rintro (_ | (⟨port⟩ | ⟨r, older⟩) | _ | _ | _) h <;> first | rfl | cases h

end Sound


section Below

/-- Walk states unwind to their selection one group at a time. -/
private theorem walk_below_le {k : State K} {B : ℕ}
    (hk : ∀ x, (walkGraph p rounds N root capacity keep exposed motion F input).Below B
      (x, .node (.select k))) (lag x o : ℕ) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Below (B + lag + 1)
      (x, .walk k lag o) := by
  induction lag generalizing x o with
  | zero =>
    refine Or.inr fun i hi z hz => ?_
    change i ∈ [WalkIndex.node (.select (index k))] at hi
    obtain rfl := List.mem_singleton.mp hi
    change (if index k = index k ∧ startOrdinal p rounds N root k = some o then
      some (x, WalkState.node (.select k)) else none) = some z at hz
    split at hz
    · cases hz
      exact hk x
    · cases hz
  | succ lag ih =>
    refine Or.inr fun i hi z hz => ?_
    change i ∈ (List.range _).map (WalkIndex.walk (index k)) at hi
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
    change (if index k = index k ∧ walkRoute p rounds N root capacity keep k lag c x =
      some (.inl o) then some (x, WalkState.walk k lag c) else none) = some z at hz
    split at hz
    · cases hz
      exact ih x c
    · cases hz

/-- A selection with `d` records unwinds within `(walkLagBound + 2) * d + 1` steps: each record
is undone by a walk of at most `walkLagBound + 1` states. -/
private theorem select_below_le (k : State K) (x : ℕ) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Below
      ((walkLagBound p rounds N root + 2) * k.records.length + 1) (x, .node (.select k)) := by
  generalize hd : k.records.length = d
  induction d generalizing k x with
  | zero =>
    rcases k with port | ⟨r, older⟩
    · exact Or.inr fun i hi => by cases hi
    · simp [State.records] at hd
  | succ d ih =>
    refine Or.inr fun i hi z hz => ?_
    rcases k with port | ⟨r, older⟩
    · simp [State.records] at hd
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor older t').bind _ = some z at hz
      obtain ⟨k, hp, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨owner, -, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨x', -, hz⟩ := Option.bind_eq_some_iff.mp hz
      split at hz
      · rename_i hc
        cases hz
        obtain ⟨hrec, -⟩ := predecessor_eq_some_iff.mp hp
        have hlag := walkRoute_lag_le p rounds N root capacity keep hc.1
        have hlen : k.records.length = d := by
          rw [← hrec]
          simpa [State.records] using hd
        refine (walk_below_le p rounds N root capacity keep exposed motion F input
          (fun x => ih k x hlen) _ _ _).mono _ ?_
        rw [Nat.mul_succ]
        omega
      · cases hz

/-- An exact leaf over `d` records has a predecessor height certificate of at most
`(walkLagBound + 2) * (d + 1) + 1`. -/
private theorem exact_below_le (x : ℕ) (records : List (SourceRecord K)) (leaf : TerminalFrame) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Below
      ((walkLagBound p rounds N root + 2) * (records.length + 1) + 1)
      (x, .node (.exact records leaf)) := by
  refine Or.inr fun i hi z hz => ?_
  obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
  change (predecessor records t').bind _ = some z at hz
  obtain ⟨k, hp, hz⟩ := Option.bind_eq_some_iff.mp hz
  split at hz
  · rename_i hc
    cases hz
    obtain ⟨hrec, -⟩ := predecessor_eq_some_iff.mp hp
    have hlag := walkRoute_lag_le p rounds N root capacity keep hc.1
    refine (walk_below_le p rounds N root capacity keep exposed motion F input
      (fun x => select_below_le p rounds N root capacity keep exposed motion F input k x)
      _ _ _).mono _ ?_
    rw [hrec, Nat.mul_succ]
    omega
  · cases hz

private theorem arrived_below_le (x : ℕ) (records : List (SourceRecord K)) (leaf : TerminalFrame)
    (q : ℕ) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Below
      ((walkLagBound p rounds N root + 2) * (records.length + 1) + 2)
      (x, .node (.arrived records leaf q)) := by
  refine Or.inr fun i hi z hz => ?_
  obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
  change i' ∈ [TerminalIndex.terminal .source none] at hi'
  obtain rfl := List.mem_singleton.mp hi'
  obtain ⟨_, x', s', he, rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep exposed
    motion F input (.inr ⟨_, _, _, rfl⟩) hz
  cases he
  simp only [baseGraph, terminalGraph, terminalPre, Option.map_eq_some_iff] at hp
  obtain ⟨_, _, he⟩ := hp
  cases he
  exact exact_below_le p rounds N root capacity keep exposed motion F input _ _ _

/-- An explicit predecessor height of a completion state. A completion inverse adds a record
only by spending row clock; an arrival inverts to an exact leaf over at most `stackClock []`
records, and each record unwinds through a group walk of at most `walkLagBound + 1` states. The
bound also covers isolated completion states. -/
theorem walkGraph_complete_below (x : ℕ) (records : List (SourceRecord K)) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Below
      (TerminalFrame.stackClock p rounds N root [] +
        TerminalFrame.stackClock p rounds N root (records.map SourceRecord.terminal) + 3 +
        (walkLagBound p rounds N root + 2) * (TerminalFrame.stackClock p rounds N root [] + 1))
      (x, .node (.complete records)) := by
  generalize he : TerminalFrame.stackClock p rounds N root (records.map SourceRecord.terminal) = n
  generalize hA : TerminalFrame.stackClock p rounds N root [] = A
  generalize hW : walkLagBound p rounds N root + 2 = W
  induction n using Nat.strong_induction_on generalizing x records with
  | ind n ih =>
    rw [show A + n + 3 + W * (A + 1) = (A + n + 2 + W * (A + 1)) + 1 by omega]
    refine Or.inr fun i hi z hz => ?_
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, x', s', he', rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep exposed
      motion F input (.inl ⟨_, rfl⟩) hz
    cases he'
    rcases i' with port | ⟨_ | f | ⟨leaf, q⟩, token⟩
    · cases hp
    · cases hp
    · simp only [baseGraph, terminalGraph, terminalPre, Option.map_eq_some_iff] at hp
      obtain ⟨⟨y, fs⟩, hu, he2⟩ := hp
      cases he2
      obtain ⟨rfl, _⟩ := TerminalFrame.unpopStack_spec p rounds N root hu
      have drop := TerminalFrame.unpopStack_clock_lt p rounds N root hu
      rw [he] at drop
      exact (ih _ drop y (⟨f, token⟩ :: records) rfl).mono _ (by omega)
    · cases token
      · cases hp
        have legal := (TerminalTour.arrival_mem_cands_iff p rounds N root F.dIn
          (fun _ => false) (records.map SourceRecord.terminal) leaf q).mp
          (complete_cands_project p rounds N root hi')
        have length := SourceTour.arrival_length_le p rounds N root F legal
        change (records.map SourceRecord.terminal).length ≤ _ at length
        rw [List.length_map, hA] at length
        refine (arrived_below_le p rounds N root capacity keep exposed motion F input
          x records leaf q).mono _ ?_
        rw [hW]
        have := Nat.mul_le_mul_left W (Nat.add_le_add_right length 1)
        omega
      · cases hp

/-- Every node of the walk contour has a predecessor height certificate: inverse completions
spend row clock, an arrival inverts to an exact leaf, a selected record unwinds through its
group walk, and each such walk ends in a selection with one record fewer. -/
theorem walkGraph_hasBelow (node : ℕ × WalkState K) :
    ∃ h, (walkGraph p rounds N root capacity keep exposed motion F input).Below h node := by
  rcases node with ⟨x, ⟨k, lag, o⟩ | (k | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records)⟩
  · exact ⟨_, walk_below_le p rounds N root capacity keep exposed motion F input
      (fun x => select_below_le p rounds N root capacity keep exposed motion F input k x) lag x o⟩
  · exact ⟨_, select_below_le p rounds N root capacity keep exposed motion F input k x⟩
  · exact ⟨_, exact_below_le p rounds N root capacity keep exposed motion F input x records leaf⟩
  · exact ⟨_, arrived_below_le p rounds N root capacity keep exposed motion F input x records
      leaf q⟩
  · exact ⟨_, walkGraph_complete_below p rounds N root capacity keep exposed motion F input x
      records⟩

end Below

section View

/-- The contour frame with a tagged walk-contour state and candidate. -/
abbrev encWalkContour (K : ℕ) :=
  Tour.encFrame (encWalkState K) (encWalkIndex K)

/-- Resume a numbered candidate list: start at the end given by the direction, or move from the
candidate at a cursor to its neighbour. A candidate without a cursor ends the search. -/
def numberedSearch (count : ℕ) (f : ℕ → WalkIndex K) (b : Bool) :
    Option (Option ℕ) → Tour.Sub (WalkIndex K)
  | none => Tour.atOrExit count f (if b then 0 else count - 1)
  | some none => .exit
  | some (some j) =>
    if b then Tour.atOrExit count f (j + 1) else if 0 < j then .ask (f (j - 1)) else .exit

private theorem numberedSearch_eq {count : ℕ} {f : ℕ → WalkIndex K}
    {cursor : WalkIndex K → Option ℕ}
    (hat : ∀ j < count, cursor (f j) = some j)
    (hof : ∀ {i j}, cursor i = some j → j < count ∧ f j = i) (b : Bool)
    (after : Option (WalkIndex K)) :
    let l := ordered b ((List.range count).map f)
    numberedSearch count f b (after.map cursor) =
      Tour.go (after.elim l (fun i => Tour.after i l)) := by
  intro l
  have inj : ∀ a < count, ∀ c < count, f a = f c → a = c := fun a ha c hc he => by
    have := hat a ha
    rw [he, hat c hc] at this
    exact (Option.some.inj this).symm
  cases after with
  | none =>
    cases b
    · exact (Tour.go_reverse_map_range f count).symm
    · exact (Tour.go_map_range f count).symm
  | some i =>
    change numberedSearch count f b (some (cursor i)) = Tour.go (Tour.after i l)
    cases hc : cursor i with
    | none =>
      have absent : i ∉ l := fun hi => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((mem_ordered b).mp hi)
        rw [hat j (List.mem_range.mp hj)] at hc
        cases hc
      rw [Tour.after_of_not_mem absent]
      rfl
    | some j =>
      obtain ⟨hj, rfl⟩ := hof hc
      have step := Tour.go_after_map_range f inj hj b
      change _ = Tour.go (Tour.after (f j) (if b then _ else _))
      rw [step]
      cases b <;> rfl

/-- The number of the guess `.walk tok o` in the list of a walk state with token `tok`. -/
def walkCursor (tok : Option (Fin K)) (bound : ℕ) : WalkIndex K → Option ℕ
  | .walk t o => if t = tok ∧ o < bound then some o else none
  | .node _ => none

/-- Enumerate the guesses of the last walk step below a record selected at relative group
`lag` over these records. -/
def guessSearch (records : List (SourceRecord K)) (lag : ℕ) (b : Bool)
    (after : Option (WalkIndex K)) : Tour.Sub (WalkIndex K) :=
  let bound := walkBound p rounds N root capacity records lag
  numberedSearch (guessCount (K := K) records.isEmpty bound) (walkGuessAt records.isEmpty bound)
    b (after.map (guessCursor records.isEmpty bound))

/-- Enumerate one predecessor index of the walk contour. The walk lists are numbered, and a
completion uses the indexed row scan of the terminal contour. -/
def walkSearch (ports : ℕ) (b : Bool) (node : WalkState K) (after : Option (WalkIndex K)) :
    Tour.Sub (WalkIndex K) :=
  match node with
  | .walk k 0 _ => if after.isNone then .ask (.node (.select (index k))) else .exit
  | .walk k (lag + 1) _ =>
    let bound := walkBound p rounds N root capacity k.records lag
    numberedSearch bound (.walk (index k)) b (after.map (walkCursor (index k) bound))
  | .node (.select (.start _)) => .exit
  | .node (.select (.entered r older)) =>
    guessSearch p rounds N root capacity older r.terminal.groupLag b after
  | .node (.exact records leaf) =>
    guessSearch p rounds N root capacity records leaf.groupLag b after
  | .node (.arrived _ _ _) =>
    if after.isNone then .ask (.node (.terminal .source none)) else .exit
  | .node (.complete records) =>
    match after with
    | none => Tour.mapSub .node
        (completeSearch p rounds N root ports b (records.map SourceRecord.terminal) none)
    | some (.node i) => Tour.mapSub .node
        (completeSearch p rounds N root ports b (records.map SourceRecord.terminal) (some i))
    | some (.walk _ _) => .exit

private theorem single_search (b : Bool) (c : WalkIndex K) (after : Option (WalkIndex K)) :
    (if after.isNone then Tour.Sub.ask c else .exit) =
      Tour.go (after.elim (ordered b [c]) (fun i => Tour.after i (ordered b [c]))) := by
  cases after with
  | none => cases b <;> rfl
  | some i =>
    cases b <;> simp only [ordered, List.reverse_singleton] <;>
      by_cases h : c = i <;> simp [Tour.after, h, Tour.go]

private theorem guessSearch_eq (records : List (SourceRecord K)) (lag : ℕ) (b : Bool)
    (after : Option (WalkIndex K)) :
    let l := ordered b (walkTokens p rounds N root capacity records lag)
    guessSearch p rounds N root capacity records lag b after =
      Tour.go (after.elim l (fun i => Tour.after i l)) :=
  numberedSearch_eq (fun _ hj => guessCursor_walkGuessAt hj) walkGuessAt_of_guessCursor b after

/-- The numbered search implements the walk contour's candidate order, including at a
previous index that the graph would never produce. -/
private theorem walkSearch_eq (ports : ℕ) (hN : 0 < N) (b : Bool) (node : WalkState K)
    (after : Option (WalkIndex K)) :
    let l := (walkControl p rounds N root capacity ports).order b node
    walkSearch p rounds N root capacity ports b node after =
      Tour.go (after.elim l (fun i => Tour.after i l)) := by
  rcases node with ⟨k, _ | lag, o⟩ | (k | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records)
  · exact single_search b _ after
  · refine numberedSearch_eq (fun j hj => ?_) (fun {i j} h => ?_) b after
    · simp [walkCursor, hj]
    · rcases i with ⟨t, o⟩ | i
      · simp only [walkCursor] at h
        split at h
        · rename_i hv
          obtain rfl := Option.some.inj h
          exact ⟨hv.2, by rw [hv.1]⟩
        · cases h
      · cases h
  · rcases k with port | ⟨r, older⟩
    · cases after <;> cases b <;> rfl
    · exact guessSearch_eq p rounds N root capacity older _ b after
  · exact guessSearch_eq p rounds N root capacity records _ b after
  · exact single_search b _ after
  · let T := terminalCandidates p rounds N root ports (.complete records)
    have base := terminalSearch_eq p rounds N root ports hN b (.complete records)
    have hl : (walkControl p rounds N root capacity ports).order b (.node (.complete records)) =
        (ordered b T).map WalkIndex.node :=
      ordered_map b WalkIndex.node T
    intro l
    rw [show l = (ordered b T).map WalkIndex.node from hl]
    rcases after with _ | (⟨t, o⟩ | i)
    · change Tour.mapSub WalkIndex.node
        (terminalSearch p rounds N root ports b (.complete records) none) = _
      rw [base]
      exact (Tour.go_map _ _).symm
    · have absent : WalkIndex.walk t o ∉ (ordered b T).map WalkIndex.node := fun h => by
        obtain ⟨_, _, he⟩ := List.mem_map.mp h
        cases he
      rw [Option.elim_some, Tour.after_of_not_mem absent]
      rfl
    · change Tour.mapSub WalkIndex.node
        (terminalSearch p rounds N root ports b (.complete records) (some i)) = _
      rw [base, Option.elim_some, Option.elim_some,
        Tour.after_map (fun _ _ h => WalkIndex.node.inj h)]
      exact (Tour.go_map _ _).symm

section SearchSpace

variable {X : Type} {eX : X ↪ List Bool} {B : X → ℕ}

/-- The walk bound of a trail replays the trail and counts the candidates of one group, within
the workspace of the root and the trail. -/
theorem budget_walkBound (depth : ℕ) {c : X → Context m}
    {records : X → List (SourceRecord K)} {lag : X → ℕ}
    (hc : ComputableInSpace c eX encContext B)
    (hr : ComputableInSpace records eX (encPendingSource K) B)
    (hl : ComputableInSpace lag eX encNat B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ x, (c x).ValidEnvironment) (hgroup : ∀ x, (c x).ValidGroup)
    (hkind : ∀ x, ∀ r ∈ (c x).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => walkBound p rounds N (c x) capacity (records x) (lag x)) eX
      encNat B := by
  have frames := budget_listMap (encSourceRecord_terminal_budget (budget_id (.refl _))) hr
  have replay := TerminalFrame.replay_inSpace p rounds N depth hc frames hN hdepth henv hgroup
    hkind
  have query := budget_query (budget_optionGetD (⟨0, 0, none⟩ : Context m) replay)
  have q := budget_optionGetD (⟨0, 0, 0⟩ : KeptVisitInput) query
  have hclock := encKeptVisitInput_budget_budget q
  have hj := budget_natSub (encKeptVisitInput_producingGroup_budget q) hl
  have hg := budget_groupCount (budget_unaryToNat hclock)
  have hlen := hclock.length_le
  simp only [encUnary_apply, List.length_replicate] at hlen
  have hS := (BigOLe.of_le fun x => dyadicSlack_groups_le _
    ((((TerminalFrame.replay p rounds N (c x) ((records x).map SourceRecord.terminal)).getD
      ⟨0, 0, none⟩).query.getD ⟨0, 0, 0⟩).producingGroup - lag x)).trans
    (hlen.add (.const 1 B))
  have count := budget_descriptorCandidateCount m p.walk capacity N hg hj hS
  refine (budget_ite (budget_optionIsSome replay)
    (budget_ite (budget_optionIsSome query) count (budget_const 0)) (budget_const 0)).of_enc_eq ?_
  intro x
  unfold walkBound
  cases hx : TerminalFrame.replay p rounds N (c x) ((records x).map SourceRecord.terminal) with
  | none => simp [hx]
  | some owner =>
    cases hq : owner.query <;> simp [hx, hq]

private theorem budget_atOrExit {count j : X → ℕ} {f : X → ℕ → WalkIndex K}
    (hcount : ComputableInSpace count eX encNat B)
    (hf : ∀ {j : X → ℕ}, ComputableInSpace j eX encNat B →
      ComputableInSpace (fun x => f x (j x)) eX (encWalkIndex K) B)
    (hj : ComputableInSpace j eX encNat B) :
    ComputableInSpace (fun x => Tour.atOrExit (count x) (f x) (j x)) eX
      (Tour.encSub (encWalkIndex K)) B :=
  budget_iteProp (budget_natLt hj hcount)
    (Tour.budget_subCandidate (budget_const false) (hf hj))
    (budget_const (Tour.Sub.exit : Tour.Sub (WalkIndex K)))

private theorem budget_numberedSearch {count : X → ℕ} {f : X → ℕ → WalkIndex K}
    {b : X → Bool} {cur : X → Option (Option ℕ)}
    (hcount : ComputableInSpace count eX encNat B)
    (hf : ∀ {j : X → ℕ}, ComputableInSpace j eX encNat B →
      ComputableInSpace (fun x => f x (j x)) eX (encWalkIndex K) B)
    (hb : ComputableInSpace b eX encBool B)
    (hcur : ComputableInSpace cur eX (encOption (encOption encNat)) B) :
    ComputableInSpace (fun x => numberedSearch (count x) (f x) (b x) (cur x)) eX
      (Tour.encSub (encWalkIndex K)) B := by
  have start := budget_atOrExit hcount hf
    (budget_ite hb (budget_const 0) (budget_natSub hcount (budget_const 1)))
  have inner := budget_optionGetD none hcur
  have j := budget_optionGetD 0 inner
  have fwd := budget_atOrExit hcount hf (budget_natAdd j (budget_const 1))
  have back := budget_iteProp (budget_natLt (budget_const 0) j)
    (Tour.budget_subCandidate (budget_const false) (hf (budget_natSub j (budget_const 1))))
    (budget_const (Tour.Sub.exit : Tour.Sub (WalkIndex K)))
  refine (budget_ite (budget_optionIsSome hcur)
    (budget_ite (budget_optionIsSome inner) (budget_ite hb fwd back)
      (budget_const (Tour.Sub.exit : Tour.Sub (WalkIndex K))))
    start).of_enc_eq ?_
  intro x
  rcases cur x with _ | _ | j <;> cases b x <;> rfl

private theorem walkIndex_walk_space (K : ℕ) :
    ComputableInSpace (fun x : Option (Fin K) × ℕ => WalkIndex.walk x.1 x.2)
      (encPair (encTerminalToken K) encNat) (encWalkIndex K)
      fun x => (encPair (encTerminalToken K) encNat x).length :=
  (encWalkIndex_walk_inSpace K (fst (encTerminalToken K) encNat)
    (snd (encTerminalToken K) encNat)).weaken ⟨4, fun _ => by dsimp only; omega⟩

private theorem walkIndex_node_space (K : ℕ) :
    ComputableInSpace (WalkIndex.node (K := K)) (encTerminalIndex K) (encWalkIndex K)
      fun x => (encTerminalIndex K x).length :=
  (encWalkIndex_node_inSpace K (budget_id (enc := encTerminalIndex K) (.refl _))).weaken
    ⟨4, fun _ => by dsimp only; omega⟩

private theorem budget_guessToken {wide : X → Bool} {bound j : X → ℕ}
    (hw : ComputableInSpace wide eX encBool B) (hb : ComputableInSpace bound eX encNat B)
    (hj : ComputableInSpace j eX encNat B) :
    ComputableInSpace (fun x => guessToken (K := K) (wide x) (bound x) (j x)) eX
      (encTerminalToken K) B := by
  have block := budget_natDiv hj hb
  by_cases hK : 0 < K
  · have port := budget_finite (encC := encFinite (Fin K)) id (budget_finMod hK block)
    refine (budget_ite hw (budget_iteProp (budget_natLt block (budget_const K))
      (budget_optionSome port) (budget_const none)) (budget_const none)).of_enc_eq ?_
    intro x
    unfold guessToken
    cases wide x
    · rfl
    · by_cases h : j x / bound x < K
      · simp only [↓reduceIte, h, dite_true, id]
        congr 2
        exact Fin.ext (Nat.mod_eq_of_lt h).symm
      · simp only [↓reduceIte, h, dite_false]
  · obtain rfl : K = 0 := by omega
    refine (budget_const (encIn := eX) (encB := encTerminalToken 0) (Bs := B)
      (none : Option (Fin 0))).of_enc_eq ?_
    intro x
    unfold guessToken
    cases wide x
    · rfl
    · simp

/-- The numbered walk guess, built from its number within the walk bound. -/
private theorem budget_walkGuessAt {wide : X → Bool} {bound j : X → ℕ}
    (hw : ComputableInSpace wide eX encBool B) (hb : ComputableInSpace bound eX encNat B)
    (hj : ComputableInSpace j eX encNat B) :
    ComputableInSpace (fun x => walkGuessAt (K := K) (wide x) (bound x) (j x)) eX
      (encWalkIndex K) B :=
  (budget_comp_linear (walkIndex_walk_space K)
    (budget_prod (budget_guessToken hw hb hj) (budget_natMod hj hb))).of_enc_eq fun _ => rfl

private theorem budget_walkListSearch {tok : X → Option (Fin K)} {bound : X → ℕ}
    {b : X → Bool} {cur : X → Option (Option ℕ)}
    (htok : ComputableInSpace tok eX (encTerminalToken K) B)
    (hbound : ComputableInSpace bound eX encNat B) (hb : ComputableInSpace b eX encBool B)
    (hcur : ComputableInSpace cur eX (encOption (encOption encNat)) B) :
    ComputableInSpace (fun x => numberedSearch (bound x) (.walk (tok x)) (b x) (cur x)) eX
      (Tour.encSub (encWalkIndex K)) B :=
  budget_numberedSearch (f := fun x => WalkIndex.walk (tok x)) hbound
    (fun hj => (budget_comp_linear (walkIndex_walk_space K) (budget_prod htok hj)).of_enc_eq
      fun _ => rfl) hb hcur

private theorem budget_guessListSearch {wide : X → Bool} {bound : X → ℕ}
    {b : X → Bool} {cur : X → Option (Option ℕ)}
    (hw : ComputableInSpace wide eX encBool B)
    (hbound : ComputableInSpace bound eX encNat B) (hb : ComputableInSpace b eX encBool B)
    (hcur : ComputableInSpace cur eX (encOption (encOption encNat)) B) :
    ComputableInSpace (fun x => numberedSearch (guessCount (K := K) (wide x) (bound x))
      (walkGuessAt (wide x) (bound x)) (b x) (cur x)) eX (Tour.encSub (encWalkIndex K)) B :=
  budget_numberedSearch (f := fun x => walkGuessAt (wide x) (bound x))
    (count := fun x => guessCount (K := K) (wide x) (bound x))
    ((budget_natMul (budget_ite hw (budget_const K) (budget_const 1)) hbound).of_enc_eq
      fun x => by cases wide x <;> rfl)
    (fun hj => budget_walkGuessAt hw hbound hj) hb hcur

/-- The walk-contour search uses linear workspace in the root, the trail and the previous
index; the walk bounds are recomputed by replaying the trail. -/
theorem budget_walkSearch (ports depth : ℕ)
    {c : X → Context m} {b : X → Bool} {node : X → WalkState K}
    {prev : X → Option (WalkIndex K)}
    (hc : ComputableInSpace c eX encContext B) (hb : ComputableInSpace b eX encBool B)
    (hn : ComputableInSpace node eX (encWalkState K) B)
    (ha : ComputableInSpace prev eX (encOption (encWalkIndex K)) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ x, (c x).ValidEnvironment) (hgroup : ∀ x, (c x).ValidGroup)
    (hkind : ∀ x, ∀ r ∈ (c x).row, r.task.kind.depth rounds ≤ depth) :
    ComputableInSpace
      (fun x => walkSearch p rounds N (c x) capacity ports (b x) (node x) (prev x))
      eX (Tour.encSub (encWalkIndex K)) B := by
  let es := Tour.encSub (encWalkIndex K)
  have exit := budget_const (encIn := eX) (encB := es) (Bs := B) Tour.Sub.exit
  have fresh := budget_boolNot (budget_optionIsSome ha)
  have prevTok := budget_comp_linear (optionElim none (encWalkIndex_walk_field0?_inSpace K)) ha
  have prevOrd := budget_optionGetD 0
    (budget_comp_linear (optionElim none (encWalkIndex_walk_field1?_inSpace K)) ha)
  have prevNode := budget_comp_linear (optionElim none (encWalkIndex_node_field0?_inSpace K)) ha
  -- Walk states.
  have ready := budget_comp_linear (encWalkState_walk_field0?_inSpace K) hn
  have k := budget_optionGetD (State.entered ⟨⟨0, 0⟩, none⟩ [] : State K) ready
  have lag := budget_optionGetD 0 (budget_comp_linear (encWalkState_walk_field1?_inSpace K) hn)
  have tok := budget_comp_linear (encState_start_field0?_inSpace K) k
  have trail := budget_comp_linear (stateRecords_inSpace K) k
  have boundW := budget_walkBound p rounds N capacity depth hc trail
    (budget_natSub lag (budget_const 1)) hN hdepth henv hgroup hkind
  have selectBuild := (encTerminalIndex_select_inSpace K
    (budget_id (enc := encTerminalToken K) (.refl _))).weaken
    (show _ ≼ fun x => (encTerminalToken K x).length from ⟨4, fun _ => by dsimp only; omega⟩)
  have selectIdx := budget_comp_linear (walkIndex_node_space K) (budget_comp_linear selectBuild tok)
  have walk0 := budget_ite fresh (Tour.budget_subCandidate (budget_const false) selectIdx) exit
  let ep := encPair (encOption (encTerminalToken K)) (encTerminalToken K)
  have sameTok := budget_comp_linear
    (of_finite (encIn := ep) (encB := encBool) fun a : Option (Option (Fin K)) × Option (Fin K) =>
      decide (a.1 = some a.2)) (budget_prod prevTok tok)
  have curW := budget_ite (budget_optionIsSome ha)
    (budget_optionSome (budget_ite (budget_boolAnd sameTok (budget_natLt prevOrd boundW))
      (budget_optionSome prevOrd) (budget_const none))) (budget_const none)
  have walkS := budget_walkListSearch tok boundW hb curW
  have walkPart := budget_ite (budget_natIsZero lag) walk0 walkS
  -- Terminal states.
  have nd := budget_comp_linear (encWalkState_node_field0?_inSpace K) hn
  have sel := budget_comp_linear (optionElim none (encTerminalState_select_field0?_inSpace K)) nd
  have enteredRec := budget_comp_linear (optionElim none (encState_entered_field0?_inSpace K)) sel
  have older := budget_comp_linear (optionElim none (encState_entered_field1?_inSpace K)) sel
  have exRecs := budget_comp_linear (optionElim none (encTerminalState_exact_field0?_inSpace K)) nd
  have exLeaf := budget_comp_linear (optionElim none (encTerminalState_exact_field1?_inSpace K)) nd
  have pending := budget_optionGetD [] (budget_ite (budget_optionIsSome exRecs) exRecs older)
  have leafLag := encTerminalFrame_groupLag_budget (budget_optionGetD ⟨0, 0⟩ exLeaf)
  have recordLag := encTerminalFrame_groupLag_budget
    (encSourceRecord_terminal_budget (budget_optionGetD ⟨⟨0, 0⟩, none⟩ enteredRec))
  have lagG := budget_ite (budget_optionIsSome exLeaf) leafLag recordLag
  have wide := budget_isEmpty pending
  have boundG := budget_walkBound p rounds N capacity depth hc pending lagG hN hdepth henv
    hgroup hkind
  have tokSome := budget_finite (encC := encBool)
    (fun a : Option (Option (Fin K)) => (a.getD none).isSome) prevTok
  have tokVal := budget_finite (encC := encNat)
    (fun a : Option (Option (Fin K)) => (a.getD none).elim 0 Fin.val) prevTok
  have sameWide := budget_finite (encC := encBool) (fun a : Bool × Bool => decide (a.1 = a.2))
    (budget_prod tokSome wide)
  have isWalk := budget_optionIsSome prevTok
  have curG := budget_ite (budget_optionIsSome ha)
    (budget_optionSome (budget_ite
      (budget_boolAnd isWalk (budget_boolAnd (budget_natLt prevOrd boundG) sameWide))
      (budget_optionSome (budget_natAdd (budget_natMul tokVal boundG) prevOrd))
      (budget_const none))) (budget_const none)
  have guess := budget_guessListSearch (K := K) wide boundG hb curG
  have arrived := budget_comp_linear
    (optionElim false (encTerminalState_arrived_matches_inSpace K)) nd
  have arrivedS := budget_ite fresh
    (Tour.budget_subCandidate (budget_const false)
      (budget_const (WalkIndex.node (.terminal .source none) : WalkIndex K))) exit
  have compRecs := budget_comp_linear
    (optionElim none (encTerminalState_complete_field0?_inSpace K)) nd
  have frames := budget_listMap (encSourceRecord_terminal_budget (budget_id (.refl _)))
    (budget_optionGetD [] compRecs)
  have cs := budget_completeSearch p rounds N ports depth hc hb frames prevNode hN hdepth henv
    hgroup hkind
  have complete := budget_ite isWalk exit
    (budget_comp_linear (Tour.mapSub_inSpace (walkIndex_node_space K)) cs)
  have nodePart := budget_ite (budget_optionIsSome compRecs) complete
    (budget_ite arrived arrivedS
      (budget_ite (budget_boolOr (budget_optionIsSome exRecs) (budget_optionIsSome enteredRec))
        guess exit))
  refine (budget_ite (budget_optionIsSome ready) walkPart nodePart).of_enc_eq ?_
  intro x
  refine congrArg es ?_
  generalize node x = n
  generalize prev x = a
  generalize b x = d
  have f1 : ∀ s : TerminalState K, encWalkState_node_field0? K (.node s) = some s := fun _ => rfl
  have f2 : ∀ s : TerminalState K, encWalkState_walk_field0? K (.node s) = none := fun _ => rfl
  have f3 : ∀ k : State K, encTerminalState_select_field0? K (.select k) = some k := fun _ => rfl
  have f4 : ∀ k : State K, encTerminalState_exact_field0? K (.select k) = none := fun _ => rfl
  have f5 : ∀ k : State K, encTerminalState_exact_field1? K (.select k) = none := fun _ => rfl
  have f6 : ∀ k : State K, encTerminalState_complete_field0? K (.select k) = none := fun _ => rfl
  have f7 : ∀ k : State K, encTerminalState_arrived_matches K (.select k) = false := fun _ => rfl
  have f8 : ∀ (r : SourceRecord K) older, encState_entered_field0? K (.entered r older) = some r :=
    fun _ _ => rfl
  have f9 : ∀ (r : SourceRecord K) older,
      encState_entered_field1? K (.entered r older) = some older := fun _ _ => rfl
  have g1 : ∀ records (leaf : TerminalFrame),
      encTerminalState_exact_field0? K (.exact records leaf) = some records := fun _ _ => rfl
  have g2 : ∀ (records : List (SourceRecord K)) leaf,
      encTerminalState_exact_field1? K (.exact records leaf) = some leaf := fun _ _ => rfl
  have g3 : ∀ (records : List (SourceRecord K)) leaf,
      encTerminalState_select_field0? K (.exact records leaf) = none := fun _ _ => rfl
  have g4 : ∀ (records : List (SourceRecord K)) leaf,
      encTerminalState_complete_field0? K (.exact records leaf) = none := fun _ _ => rfl
  have g5 : ∀ (records : List (SourceRecord K)) leaf,
      encTerminalState_arrived_matches K (.exact records leaf) = false := fun _ _ => rfl
  have w1 : ∀ (t : Option (Fin K)) o, encWalkIndex_walk_field0? K (.walk t o) = some t :=
    fun _ _ => rfl
  have w2 : ∀ (t : Option (Fin K)) o, encWalkIndex_walk_field1? K (.walk t o) = some o :=
    fun _ _ => rfl
  rcases n with ⟨k, _ | lag, o⟩ | (k | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records)
  · cases a <;> cases k <;> rfl
  · cases a with
    | none => rfl
    | some i =>
      rcases i with ⟨t, o'⟩ | i
      · have e3 : encState_start_field0? K k = index k := by cases k <;> rfl
        have e1 : encWalkState_walk_field0? K (WalkState.walk k (lag + 1) o) = some k := rfl
        have e2 : encWalkState_walk_field1? K (WalkState.walk k (lag + 1) o) = some (lag + 1) :=
          rfl
        have e4 : encWalkIndex_walk_field0? K (WalkIndex.walk t o') = some t := rfl
        have e5 : encWalkIndex_walk_field1? K (WalkIndex.walk t o') = some o' := rfl
        simp only [e1, e2, e3, e4, e5, Option.getD_some, Option.elim_some, Nat.add_sub_cancel]
        by_cases h1 : t = index k <;>
          by_cases h2 : o' < walkBound p rounds N (c x) capacity k.records lag <;>
          simp [walkSearch, walkCursor, h1, h2]
      · rfl
  · cases k with
    | start => cases a <;> rfl
    | entered r older =>
      cases a with
      | none => rfl
      | some i =>
        rcases i with ⟨t, o'⟩ | i
        · simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, w1, w2, Option.elim_some,
            Option.getD_some, Option.isSome_some, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte]
          by_cases h : o' < walkBound p rounds N (c x) capacity older r.terminal.groupLag <;>
            rcases t with _ | t <;> rcases older with _ | ⟨r', older⟩ <;>
            simp [h, walkSearch, guessSearch, guessCursor]
        · rfl
  · cases a with
    | none => rfl
    | some i =>
      rcases i with ⟨t, o'⟩ | i
      · simp only [f1, f2, g1, g2, g3, g4, g5, w1, w2, Option.elim_some,
          Option.getD_some, Option.isSome_some, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h : o' < walkBound p rounds N (c x) capacity records leaf.groupLag <;>
          rcases t with _ | t <;> rcases records with _ | ⟨r', older⟩ <;>
          simp [h, walkSearch, guessSearch, guessCursor]
      · rfl
  · cases a <;> rfl
  · rcases a with _ | (⟨t, o'⟩ | i)
    · rfl
    · rfl
    · rfl

end SearchSpace

/-- Advance the walk contour using the numbered candidates and the existing tour controller's
phases, counters and answer processing. -/
def walkAct (ports cap : ℕ) (frame : Tour.Frame (WalkState K) (WalkIndex K))
    (answer : Option (Option (ℕ ⊕ WalkState K))) :
    (Tour.Frame (WalkState K) (WalkIndex K) × WalkRequest K) ⊕ Option (ℕ ⊕ WalkState K) :=
  (walkControl p rounds N root capacity ports).actWithCandidates
    (fun b k => walkSearch p rounds N root capacity ports b k none)
    (fun b k i => walkSearch p rounds N root capacity ports b k (some i)) cap frame answer

private theorem walkIndex_space (K : ℕ) :
    ComputableInSpace walkIndex (encWalkState K) (encWalkIndex K)
      fun x => (encWalkState K x).length := by
  let e := encWalkState K
  have ready := encWalkState_walk_field0?_inSpace K
  have k := budget_optionGetD (State.entered ⟨⟨0, 0⟩, none⟩ [] : State K) ready
  have tok := budget_comp_linear (encState_start_field0?_inSpace K) k
  have o := budget_optionGetD 0 (encWalkState_walk_field2?_inSpace K)
  have walk := budget_comp_linear (walkIndex_walk_space K) (budget_prod tok o)
  have nd := budget_optionGetD (TerminalState.complete []) (encWalkState_node_field0?_inSpace K)
  have node := budget_comp_linear (walkIndex_node_space K)
    (budget_comp_linear (terminalIndex_space K) nd)
  refine (budget_ite (budget_optionIsSome ready) walk node).of_enc_eq ?_
  rintro (⟨k, lag, o⟩ | s)
  · cases k <;> rfl
  · rfl

/-- The active walk view uses linear workspace in its encoded frame, replayed row and answer. -/
theorem walkAct_inSpace {P : Type} {eP : P ↪ List Bool} (K ports depth : ℕ)
    (initial : P → Context m) (cap : P → ℕ)
    (hinit : ComputableInSpace initial eP encContext fun x => (eP x).length)
    (hcap : ComputableInSpace cap eP encNat fun x => (eP x).length)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ x, (initial x).ValidEnvironment) (hgroup : ∀ x, (initial x).ValidGroup)
    (hkind : ∀ x, ∀ r ∈ (initial x).row, r.task.kind.depth rounds ≤ depth) :
    let viewInput := Tour.encViewInput eP (encWalkContour K) (encWalkAnswer K)
    ComputableInSpace
      (fun (t, f, a) => walkAct p rounds N (initial t) capacity ports (cap t) f a) viewInput
      (Tour.encViewOutput (encWalkContour K) (encWalkRequest K) (encWalkAnswer K))
      fun x => (viewInput x).length := by
  intro viewInput
  let g := walkControl p rounds N (default : Context m) capacity ports (K := K)
  let en := encWalkState K
  let ec := encWalkIndex K
  let eb := encWalkAnswer K
  let ef := encPair encBool en
  let et := encPair encBool (encPair en ec)
  have first := budget_walkSearch p rounds N capacity ports depth
    (budget_comp_linear hinit (fst eP ef)) (snd eP ef).fst' (snd eP ef).snd'
    (budget_const none) hN hdepth (fun x => henv x.1) (fun x => hgroup x.1) (fun x => hkind x.1)
  have next := budget_walkSearch p rounds N capacity ports depth
    (budget_comp_linear hinit (fst eP et)) (snd eP et).fst' (snd eP et).snd'.fst'
    (budget_optionSome (snd eP et).snd'.snd') hN hdepth
    (fun x => henv x.1) (fun x => hgroup x.1) (fun x => hkind x.1)
  have marked : ComputableInSpace g.mark en encBool fun x => (en x).length := by
    refine (budget_comp_linear (optionElim false (budget_comp_linear
      (optionElim false (encState_start_matches_inSpace K))
      (encTerminalState_select_field0?_inSpace K))) (encWalkState_node_field0?_inSpace K)
      ).of_enc_eq ?_
    rintro (_ | (k | _ | _ | _))
    · rfl
    · cases k <;> rfl
    all_goals rfl
  have final : ComputableInSpace g.final en encBool fun x => (en x).length := by
    have empty := budget_isEmpty (budget_id (enc := encPendingSource K) (.refl _))
    refine (budget_comp_linear (optionElim false (budget_comp_linear (optionElim false empty)
      (encTerminalState_complete_field0?_inSpace K))) (encWalkState_node_field0?_inSpace K)
      ).of_enc_eq ?_
    rintro (_ | (_ | _ | _ | records))
    · rfl
    all_goals try rfl
    cases records <;> rfl
  have idx := budget_comp_linear (walkIndex_space K) (snd eP en)
  have ask := (encWalkRequest_back_inSpace K (fst en ec) (snd en ec)).weaken
    (show _ ≼ (fun x => (encPair en ec x).length) from ⟨4, fun _ => by dsimp; omega⟩)
  have askUp := (encWalkRequest_step_inSpace K (budget_id (enc := en) (.refl _))).weaken
    (show _ ≼ (fun x => (en x).length) from ⟨4, fun _ => by dsimp; omega⟩)
  have answer := Tour.answerNode_inSpace en
  have got := budget_comp_linear answer (snd en (encPair ec (encOption eb))).snd'
  have gotUp := budget_comp_linear answer (snd en (encOption eb))
  have view := Tour.actWithCandidates_inSpace g cap
    (fun t b k => walkSearch p rounds N (initial t) capacity ports b k none)
    (fun t b k i => walkSearch p rounds N (initial t) capacity ports b k (some i))
    (fun _ => g.idx) hcap first next marked final (budget_id (enc := eb) (.refl _)) idx ask got
    askUp gotUp
  refine view.of_enc_eq ?_
  rintro ⟨t, ⟨phase, ctr, tok, node, sub⟩, answer⟩
  cases sub <;> rfl

private theorem walkAct_control_eq (ports : ℕ) (hN : 0 < N) (cap : ℕ)
    (frame : Tour.Frame (WalkState K) (WalkIndex K))
    (answer : Option (Option (ℕ ⊕ WalkState K))) :
    walkAct p rounds N root capacity ports cap frame answer =
      (walkControl p rounds N root capacity ports).act cap frame answer := by
  have first := funext fun b => funext fun k =>
    walkSearch_eq (K := K) p rounds N root capacity ports hN b k none
  have next := funext fun b => funext fun k => funext fun i =>
    walkSearch_eq (K := K) p rounds N root capacity ports hN b k (some i)
  unfold walkAct
  rw [first, next]
  rfl

/-- The native view and the walk contour agree on every frame. -/
theorem walkAct_eq (hN : 0 < N) (cap : ℕ) (frame : Tour.Frame (WalkState K) (WalkIndex K))
    (answer : Option (Option (ℕ ⊕ WalkState K))) :
    walkAct p rounds N root capacity F.dIn cap frame answer =
      (walkGraph p rounds N root capacity keep exposed motion F input).toControl.act cap
        frame answer :=
  walkAct_control_eq p rounds N root capacity F.dIn hN cap frame answer

/-- The common contour procedure for the walk contour. Its view enumerates candidates in linear
workspace. The motion, walk and probe replies are supplied by the surrounding evaluator. -/
def walkRawProc {P : Type} {eP : P ↪ List Bool} (K ports depth : ℕ)
    (initial : P → Context m) (cap : P → ℕ) (legal : P → WalkState K → Prop)
    (start : P → Tour.Frame (WalkState K) (WalkIndex K))
    (hinit : ComputableInSpace initial eP encContext fun x => (eP x).length)
    (hcap : ComputableInSpace cap eP encNat fun x => (eP x).length)
    (hstart : ComputableInSpace start eP (encWalkContour K) fun x => (eP x).length)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ x, (initial x).ValidEnvironment) (hgroup : ∀ x, (initial x).ValidGroup)
    (hkind : ∀ x, ∀ r ∈ (initial x).row, r.task.kind.depth rounds ≤ depth) :
    RawProc eP (encWalkRequest K) (encWalkAnswer K) (encWalkAnswer K) :=
  Tour.Control.rawProc (fun t => walkControl p rounds N (initial t) capacity ports)
    legal cap start hstart
    ((walkAct_inSpace p rounds N capacity K ports depth initial cap hinit hcap hN hdepth henv
      hgroup hkind).of_enc_eq fun ⟨t, f, reply⟩ => congrArg _
        (walkAct_control_eq p rounds N (initial t) capacity ports hN (cap t) f reply).symm)

end View

section WalkScan

variable {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
  (rowCall : OrdinalStack.Request K → Q)
  (hcall : ComputableInSpace rowCall (OrdinalStack.encRequest K) eq
    fun r => (OrdinalStack.encRequest K r).length)
  (rowReply : B → Option (OrdinalStack.Reply K))
  (hreply : ComputableInSpace rowReply eb (encOption (OrdinalStack.encReply K))
    fun r => (eb r).length)
  (expose : Proc encRetainedPortInput (OrdinalStack.encRequest K) (OrdinalStack.encReply K)
    encBool)

/-- The input of a walk step on the stack: the replayed row query, then the binary group lag and
walk ordinal. -/
abbrev encWalkScan := encPair (encOption encKeptVisitInput) (encPair encNat encNat)

/-- A walk step runs only on a replayed row whose producing group covers the lag. -/
def walkScanEnabled (a : Option KeptVisitInput × ℕ × ℕ) : Bool :=
  a.1.elim false fun q => decide (a.2.1 ≤ q.producingGroup)

private theorem walkScanEnabled_space :
    ComputableInSpace walkScanEnabled encWalkScan encBool fun a => (encWalkScan a).length := by
  have query := fst (encOption encKeptVisitInput) (encPair encNat encNat)
  have lag := (snd (encOption encKeptVisitInput) (encPair encNat encNat)).fst'
  have group := encKeptVisitInput_producingGroup_budget (budget_optionGetD ⟨0, 0, 0⟩ query)
  refine (budget_boolAnd (budget_optionIsSome query)
    (budget_boolNot (budget_natLt group lag))).of_enc_eq ?_
  rintro ⟨_ | q, lag, o⟩
  · rfl
  · by_cases h : lag ≤ q.producingGroup <;> simp [walkScanEnabled, h]; omega

/-- The walk step input of a stack walk step. -/
def walkScanInput (a : Option KeptVisitInput × ℕ × ℕ) : KeptVisitInput × ℕ × ℕ :=
  (a.1.getD (⟨0, 0, 0⟩ : KeptVisitInput), a.2.1, a.2.2)

private theorem walkScanInput_space :
    ComputableInSpace walkScanInput encWalkScan TerminalFrame.encWalkInput
      fun a => (encWalkScan a).length :=
  budget_prod (budget_optionGetD (⟨0, 0, 0⟩ : KeptVisitInput) (fst _ _)) (snd _ _)

/-- One step of the group walk on the common stack. The retention tests of the scanned group are
asked as ordinal callbacks; only the presence of an answer is used. A trail without a replayed
row, or a lag beyond its producing group, rejects without a subcall. -/
noncomputable def walkScanProc (walk capacity N : ℕ) :
    Proc encWalkScan (encCall eq K) (encStackReply eb K) encKeptRoute :=
  let step := (TerminalFrame.walkStepProc m walk capacity N).comap walkScanInput
    walkScanInput_space
  let ask := budget_comp_linear (childGuardRequest_space (K := K) rowCall hcall)
    (snd encWalkScan (encOption TerminalFrame.encOrdinalRequest))
  let asked := step.mapAsk (fun x => childGuardRequest rowCall x.2) ask
  let answered := asked.mapAns (fun r => (childGuardReply (K := K) rowReply r).isSome)
    (budget_optionIsSome (childGuardReply_space (K := K) rowReply hreply))
  answered.guard none walkScanEnabled_space

/-- With restoring retention answers for the scanned group, a stack walk step returns that
group's `keptRouteAt` and leaves the shared state in place. -/
theorem walkScanProc_run {S : Type} (walk capacity N : ℕ) (q : KeptVisitInput) (lag o : ℕ)
    (hlag : lag ≤ q.producingGroup) (keep : ℕ → ℕ → Bool)
    (reply : Call Q K → S → StackReply B K × S) (s : S)
    (hn : (reply (.inl (rowCall (.inr (.inl none)))) s).2 = s)
    (hkeep : ∀ i < descriptorCandidateCount m walk capacity N (groups q.budget)
        (q.producingGroup - lag),
      (childGuardReply rowReply
          (reply (.inl (rowCall (.inr (.inl (some ⟨lag, i⟩))))) s).1).isSome =
        keep (q.producingGroup - lag) i ∧
        (reply (.inl (rowCall (.inr (.inl (some ⟨lag, i⟩))))) s).2 = s) :
    ((walkScanProc (m := m) rowCall hcall rowReply hreply walk capacity N).script
      (some q, lag, o)).run reply s =
      (TerminalFrame.keptRouteAt m walk capacity N q.budget keep (q.producingGroup - lag) o,
        s) := by
  have enabled : walkScanEnabled (some q, lag, o) = true := by simp [walkScanEnabled, hlag]
  dsimp only [walkScanProc]
  rw [Proc.run_guard]
  simp only [enabled, ↓reduceIte]
  rw [Proc.run_mapAns _ _
    (oracle := fun r live => (reply r live).map (fun r => (childGuardReply rowReply r).isSome) id)
    (fun _ _ => rfl)]
  change (((TerminalFrame.walkStepProc m walk capacity N).script (q, lag, o)).mapAsk
    (childGuardRequest rowCall)).run _ s = _
  rw [Proc.run_mapAsk (childGuardRequest rowCall) _ (fun _ _ => rfl)]
  refine TerminalFrame.run_walkStepProc m walk capacity N q lag o keep _ s hn ?_
  intro i hi
  obtain ⟨hk, hs⟩ := hkeep i hi
  exact Prod.ext hk hs

/-- A suspended stack walk step fits the slack of the scanned group: its frame is the frame of
`walkStepProc`, and every request is an in-range retention test of that group. -/
theorem walkScanProc_saves (walk capacity N : ℕ) :
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {lag o : ℕ}
      {z : (walkScanProc (m := m) rowCall hcall rowReply hreply walk capacity N).Z}
      {next : Call Q K}, q.producingGroup < groups q.budget →
      (walkScanProc (m := m) rowCall hcall rowReply hreply walk capacity N).Saves
        (some q, lag, o) z next →
      lag ≤ q.producingGroup ∧ ∃ r, next = .inl (rowCall (.inr (.inl r))) ∧
        (r = none ∨ ∃ i, r = some ⟨lag, i⟩ ∧
          ((⟨lag, i⟩ : TerminalFrame.OrdinalRequest).replay q).validCandidate m walk capacity N =
            true) ∧
        ((walkScanProc (m := m) rowCall hcall rowReply hreply walk capacity N).enc z).length +
          (encOption TerminalFrame.encOrdinalRequest r).length + 1 ≤
            C * dyadicSlack (groups q.budget) (q.producingGroup - lag) := by
  obtain ⟨C, hC⟩ := TerminalFrame.walkStepProc_saves m walk capacity N
  refine ⟨C, fun {q lag o z next} hg saved => ?_⟩
  change (if walkScanEnabled (some q, lag, o) then
    ∃ r, (TerminalFrame.walkStepProc m walk capacity N).Saves (q, lag, o) z r ∧
      next = childGuardRequest rowCall r else False) at saved
  by_cases enabled : walkScanEnabled (some q, lag, o) = true
  · simp only [enabled, ↓reduceIte] at saved
    have hlag : lag ≤ q.producingGroup := by simpa [walkScanEnabled] using enabled
    obtain ⟨r, hs, rfl⟩ := saved
    obtain ⟨requests, size⟩ := hC hlag hg hs
    exact ⟨hlag, r, rfl, requests, size⟩
  · simp [enabled] at saved

/-- The result of a walk edge as a reply and live cursor. Rejection preserves the cursor. -/
def walkResult (x : ℕ) (move : Option (ℕ × WalkState K)) : Option (ℕ ⊕ WalkState K) × ℕ :=
  move.elim (none, x) fun (y, k) => (some (.inr k), y)

/-- The ordinal replies answer the retention tests of group `producingGroup - lag` of the row
selected by `k` with `keep` at the live cursor, and restore all shared registers. -/
def WalkLookup {C : Type} (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (k : State K) (lag word cursor : ℕ) (memory : C) : Prop :=
  ∀ owner, TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
    ∀ q, (k.selectionContext owner).query = some q → lag ≤ q.producingGroup →
      (reply (.inl (rowCall (.inr (.inl none)))) (word, cursor, memory)).2 =
          (word, cursor, memory) ∧
        ∀ i < descriptorCandidateCount m p.walk capacity N (groups q.budget)
            (q.producingGroup - lag),
          (childGuardReply rowReply
              (reply (.inl (rowCall (.inr (.inl (some ⟨lag, i⟩))))) (word, cursor, memory)).1
              ).isSome = keep (k.selectionContext owner) cursor (q.producingGroup - lag) i ∧
            (reply (.inl (rowCall (.inr (.inl (some ⟨lag, i⟩))))) (word, cursor, memory)).2 =
              (word, cursor, memory)

/-- A ready state's ordinal changes only the position, so its replayed producing group
and clock satisfy the same bounds as the row reached by its trail. -/
theorem State.selectionContext_budget {m K : ℕ} (p : EstimatorParams) (rounds N : ℕ)
    {root owner : Context m} (ready : root.ValidGroup) (k : State K)
    (recovered : TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) =
      some owner) {q : KeptVisitInput} (query : (k.selectionContext owner).query = some q) :
    q.producingGroup < groups q.budget ∧ q.budget ≤ (root.query.getD ⟨0, 0, 0⟩).budget := by
  obtain ⟨C, bound⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  obtain ⟨valid, clock, _⟩ := bound ready recovered
  obtain ⟨row, rowEq, budget, group⟩ := k.selectionContext_query query
  rw [group, budget]
  exact ⟨(Context.validGroup_iff_of_row rowEq).mp valid,
    (by simpa only [Context.query_of_row rowEq, Option.getD_some] using clock)⟩

/-- The selected query inherits group validity and the clock bound from its walk root. -/
theorem State.selectionQuery_budget {m K : ℕ} (p : EstimatorParams) (rounds N : ℕ)
    {root : Context m} (ready : root.ValidGroup) (k : State K) {q : KeptVisitInput}
    (query : k.selectionQuery p rounds N root = some q) :
    q.producingGroup < groups q.budget ∧ q.budget ≤ (root.query.getD ⟨0, 0, 0⟩).budget := by
  obtain ⟨owner, replayed, row⟩ := Option.bind_eq_some_iff.mp query
  exact k.selectionContext_budget p rounds N ready replayed row

/-- The selected group's restoring ordinal reply supplies the retention test used
by the walk scan. Only the decoded ordinal tag and restored state are needed. -/
theorem WalkLookup.of_ordinalRetentionReply {m K : ℕ} {Q B C : Type}
    (p : EstimatorParams) (rounds N : ℕ) (root : Context m) (capacity : ℕ)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (rowCall : OrdinalStack.Request K → Q)
    (rowReply : B → Option (OrdinalStack.Reply K)) (ready : root.ValidGroup)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (k : State K) (lag word cursor : ℕ) (memory : C)
    (answers : ∀ {owner q},
      TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
      (k.selectionContext owner).query = some q → ∀ address : Option TerminalFrame.OrdinalRequest,
      let out := reply (.inl (rowCall (.inr (.inl address)))) (word, cursor, memory)
      let ret := TerminalFrame.ordinalRetentionReply m p.walk capacity N q
        (fun r i live => (i.elim false (keep (k.selectionContext owner) cursor
          (q.producingGroup - r.lag)), live)) address (cursor, memory)
      childGuardReply rowReply out.1 = ret.1 ∧ out.2 = (word, ret.2)) :
    WalkLookup p rounds N root capacity keep rowCall rowReply reply k lag word cursor memory := by
  intro owner recovered q query lagLe
  refine ⟨(answers recovered query none).2, fun i hi => ?_⟩
  let address : TerminalFrame.OrdinalRequest := ⟨lag, i⟩
  have queryReady := (k.selectionContext_budget p rounds N ready recovered query).1
  have valid : (address.replay q).validCandidate m p.walk capacity N = true := by
    change (⟨q.budget, q.producingGroup - lag, i⟩ : KeptVisitInput).validCandidate .. = true
    rw [KeptVisitInput.validCandidate_iff]
    exact ⟨lt_of_le_of_lt (Nat.sub_le _ _) queryReady, hi⟩
  obtain ⟨decoded, restored⟩ := answers recovered query (some address)
  have ret := TerminalFrame.run_ordinalRetentionReply_some m p.walk capacity N q address
    (cursor, memory) (keep (k.selectionContext owner) cursor)
    (fun r i live => (i.elim false (keep (k.selectionContext owner) cursor
      (q.producingGroup - r.lag)), live)) rfl (fun _ _ => rfl)
  dsimp only at ret
  rw [ite_eq_left valid] at ret
  rw [ret] at decoded restored
  refine ⟨?_, restored⟩
  change (childGuardReply rowReply
    (reply (.inl (rowCall (.inr (.inl (some address))))) (word, cursor, memory)).1).isSome = _
  rw [decoded]
  change (Proc.trueOrdinal (keep (k.selectionContext owner) cursor
    (q.producingGroup - lag)) i).isSome = _
  unfold Proc.trueOrdinal
  split <;> simp only [Option.isSome_some, Option.isSome_none, *]

/-- Under a walk lookup, the stack walk step on the replayed query returns `walkRoute` and
restores the shared registers. -/
theorem walkScan_run {C : Type} (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (k : State K) (lag o word x : ℕ) (memory : C)
    (h : WalkLookup p rounds N root capacity keep rowCall rowReply reply k lag word x memory) :
    ((walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N).script
        (k.selectionQuery p rounds N root, lag, o)).run reply (word, x, memory) =
      (walkRoute p rounds N root capacity keep k lag o x, word, x, memory) := by
  have off : ∀ a, walkScanEnabled a = false →
      ((walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N).script a).run
        reply (word, x, memory) = (none, word, x, memory) := by
    intro a ha
    dsimp only [walkScanProc]
    rw [Proc.run_guard]
    simp [ha]
  unfold State.selectionQuery walkRoute trailOwner
  rcases hr : TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal)
    with _ | owner
  · exact off _ rfl
  · simp only [Option.bind_some]
    rcases hq : (k.selectionContext owner).query with _ | q
    · exact off _ rfl
    · by_cases hlag : lag ≤ q.producingGroup
      · obtain ⟨hn, hk⟩ := h owner hr q hq hlag
        rw [walkScanProc_run rowCall hcall rowReply hreply p.walk capacity N q lag o hlag
          (keep (k.selectionContext owner) x) reply _ hn hk]
        simp [hlag]
      · rw [off _ (by simp [walkScanEnabled, hlag])]
        simp [hlag]

/-- A frame selected by a walk step is a completion candidate of the replayed row. -/
theorem walkRoute_validCompletion {k : State K} {lag o x i : ℕ}
    (h : walkRoute p rounds N root capacity keep k lag o x = some (.inr i)) :
    TerminalTour.validCompletion p rounds N root (k.records.map SourceRecord.terminal) ⟨lag, i⟩ =
      true := by
  obtain ⟨owner, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hlag
    obtain ⟨hi, -⟩ := (TerminalFrame.keptRouteAt_eq_new m p.walk capacity N _ _).mp h
    exact selection_validCompletion p rounds N root hr hq
      (TerminalFrame.mem_candidates.mpr ⟨hlag, hi⟩)
  · cases h

/-- A forward walk selection: the ready state, the query of its replayed row, and the walk
position to scan, or none at the selection itself. -/
structure WalkForward (K : ℕ) where
  /-- The ready state whose selected row is walked. -/
  ready : State K
  /-- The query of the ready state's replayed row. -/
  query : Option KeptVisitInput
  /-- The group lag and walk ordinal of a walk state, or none at a selection. -/
  position : Option (ℕ × ℕ)

/-- Frame the ready state and query before the optional binary lag and walk ordinal. -/
enc_structure encWalkForward : WalkForward K where
  ready : (encState K), query : (encOption encKeptVisitInput),
  position : (encOption (encPair encNat encNat))

/-- The forward walk selection of a forward request from a selection or a walk state. -/
def walkForwardAt : WalkRequest K → Option (WalkForward K)
  | .step (.node (.select k)) => some ⟨k, k.selectionQuery p rounds N root, none⟩
  | .step (.walk k lag o) => some ⟨k, k.selectionQuery p rounds N root, some (lag, o)⟩
  | _ => none

private def forwardSite : WalkRequest K → Option (State K × Option (ℕ × ℕ))
  | .step (.node (.select k)) => some (k, none)
  | .step (.walk k lag o) => some (k, some (lag, o))
  | _ => none

private theorem forwardSite_space (K : ℕ) :
    let e := encWalkRequest K
    ComputableInSpace forwardSite e (encOption (encPair (encState K) (encOption
      (encPair encNat encNat)))) fun q => (e q).length := by
  intro e
  have node := encWalkRequest_step_field0?_inSpace K
  have ready := budget_comp_linear (optionElim none (encWalkState_walk_field0?_inSpace K)) node
  have lag := budget_optionGetD 0
    (budget_comp_linear (optionElim none (encWalkState_walk_field1?_inSpace K)) node)
  have o := budget_optionGetD 0
    (budget_comp_linear (optionElim none (encWalkState_walk_field2?_inSpace K)) node)
  have sel := budget_comp_linear (optionElim none (budget_comp_linear
    (optionElim none (encTerminalState_select_field0?_inSpace K))
    (encWalkState_node_field0?_inSpace K))) node
  let fallback : State K := .entered ⟨⟨0, 0⟩, none⟩ []
  have walk := budget_optionSome (budget_prod (budget_optionGetD fallback ready)
    (budget_optionSome (budget_prod lag o)))
  have start := budget_optionSome (budget_prod (budget_optionGetD fallback sel)
    (budget_const (encB := encOption (encPair encNat encNat)) none))
  refine (budget_ite (budget_optionIsSome ready) walk
    (budget_ite (budget_optionIsSome sel) start (budget_const none))).of_enc_eq ?_
  rintro (_ | (⟨k, lag, o⟩ | (k | _ | _ | _)) | _) <;> rfl

/-- Decode a forward walk request, replaying the ready state's query, in the workspace of the
root and the request. -/
theorem budget_walkForwardAt {X : Type} {eX : X ↪ List Bool} {B : X → ℕ}
    (depth : ℕ) {init : X → Context m} {request : X → WalkRequest K}
    (hc : ComputableInSpace init eX encContext B)
    (hq : ComputableInSpace request eX (encWalkRequest K) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ row ∈ (init a).row, row.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => walkForwardAt p rounds N (init x) (request x)) eX
      (encOption encWalkForward) B := by
  have site := budget_comp_linear (forwardSite_space K) hq
  have args := budget_optionGetD ((.entered ⟨⟨0, 0⟩, none⟩ [] : State K), none) site
  have query := budget_selectionQuery p rounds N depth hc args.fst' hN hdepth henv hgroup hkind
  have out := encWalkForward_mk_budget args.fst' query args.snd'
  refine (budget_ite (budget_optionIsSome site) (budget_optionSome out)
    (budget_const none)).of_enc_eq ?_
  intro x
  rcases request x with _ | (⟨k, lag, o⟩ | (k | _ | _ | _)) | _ <;> rfl

private def WalkForward.scan (a : WalkForward K) : Option KeptVisitInput × ℕ × ℕ :=
  (a.query, a.position.getD (0, 0))

private theorem walkForwardScan_space :
    ComputableInSpace (WalkForward.scan (K := K)) encWalkForward encWalkScan
      fun a => (encWalkForward a).length :=
  let h := budget_id (enc := encWalkForward (K := K)) (.refl _)
  budget_prod (encWalkForward_query_budget h)
    (budget_optionGetD (0, 0) (encWalkForward_position_budget h))

/-- The lag of a forward walk position, zero at a selection. -/
private def WalkForward.lag (a : WalkForward K) : ℕ := a.position.elim 0 Prod.fst

private theorem walkForwardLag_space :
    ComputableInSpace (WalkForward.lag (K := K)) encWalkForward encNat
      fun a => (encWalkForward a).length :=
  (budget_optionGetD 0 (budget_comp_linear (optionElim none
    (budget_optionSome (fst encNat encNat)))
    (encWalkForward_position_budget (budget_id (.refl _))))).of_enc_eq fun a => by
      rcases a with ⟨k, q, _ | ⟨lag, o⟩⟩ <;> rfl

/-- The frame a walk step selects: its descriptor at the scanned lag. -/
private def routeFrame (lag : ℕ) : Option (ℕ ⊕ ℕ) → Option TerminalFrame
  | some (.inr i) => some ⟨lag, i⟩
  | _ => none

private theorem routeFrame_space :
    let e := encPair encNat encKeptRoute
    ComputableInSpace (fun x => routeFrame x.1 x.2) e (encOption encTerminalFrame)
      fun x => (e x).length := by
  intro e
  have new := budget_optionSome (encTerminalFrame_mk_budget (fst encNat encNat)
    (snd encNat encNat))
  have pick := optionElimSnd (budget_const (encIn := encNat)
      (encB := encOption encTerminalFrame) none)
    (sumElimSnd (budget_const (encIn := encPair encNat encNat) none) new)
  refine pick.of_enc_eq ?_
  rintro ⟨lag, _ | (_ | _)⟩ <;> rfl

/-- The answer of a forward walk step: the next walk state for an old-list position, and the
exact leaf or entered record of a selected descriptor. -/
private def walkFinish (a : WalkForward K) (route : Option (ℕ ⊕ ℕ))
    (prepared : Option (TerminalFrame ⊕ SourceRecord K)) : Option (ℕ ⊕ WalkState K) :=
  match route with
  | some (.inl c) => some (.inr (.walk a.ready (a.lag + 1) c))
  | _ => (finishSelection a.ready prepared).map (Sum.map id .node)

private theorem liftAnswer_space (K : ℕ) :
    ComputableInSpace (fun x : Option (ℕ ⊕ TerminalState K) => x.map (Sum.map id .node))
      (encTerminalAnswer K) (encWalkAnswer K) fun x => (encTerminalAnswer K x).length := by
  have node := (encWalkState_node_inSpace K (budget_id (enc := encTerminalState K) (.refl _))
    ).weaken (show _ ≼ fun x => (encTerminalState K x).length from
      ⟨4, fun _ => by dsimp only; omega⟩)
  refine (optionElim none (budget_optionSome (sumElim
    (budget_sumInl (budget_id (enc := encNat) (.refl _))) (budget_sumInr node)))).of_enc_eq ?_
  rintro (_ | (_ | _)) <;> rfl

private theorem walkState_walk_space {X : Type} {eX : X ↪ List Bool} {k : X → State K}
    {lag o : X → ℕ} (hk : ComputableInSpace k eX (encState K) fun x => (eX x).length)
    (hl : ComputableInSpace lag eX encNat fun x => (eX x).length)
    (ho : ComputableInSpace o eX encNat fun x => (eX x).length) :
    ComputableInSpace (fun x => WalkState.walk (k x) (lag x) (o x)) eX (encWalkState K)
      fun x => (eX x).length :=
  (encWalkState_walk_inSpace K hk hl ho).weaken ⟨5, fun _ => by dsimp only; omega⟩

private theorem walkFinish_space (K : ℕ) :
    let e := encPair (encPair (encWalkForward (K := K)) encKeptRoute) (encPreparedSource K)
    ComputableInSpace (fun x => walkFinish x.1.1 x.1.2 x.2) e (encWalkAnswer K)
      fun x => (e x).length := by
  intro e
  have a := (fst (encPair (encWalkForward (K := K)) encKeptRoute) (encPreparedSource K)).fst'
  have route := (fst (encPair (encWalkForward (K := K)) encKeptRoute) (encPreparedSource K)).snd'
  have prepared := snd (encPair (encWalkForward (K := K)) encKeptRoute) (encPreparedSource K)
  have ready := encWalkForward_ready_budget a
  have old := budget_comp_linear (optionElim none (sumElim (budget_optionSome
    (budget_id (enc := encNat) (.refl _))) (budget_const none))) route
  have next := budget_natAdd (budget_comp_linear walkForwardLag_space a) (budget_const 1)
  have walk := budget_optionSome (budget_sumInr (encB := encNat)
    (walkState_walk_space ready next (budget_optionGetD 0 old)))
  have node := budget_comp_linear (liftAnswer_space K)
    (budget_comp_linear (finishSelection_inSpace K) (budget_prod ready prepared))
  refine (budget_ite (budget_optionIsSome old) walk node).of_enc_eq ?_
  rintro ⟨⟨a, _ | (c | i)⟩, prepared⟩ <;> rfl

/-- A procedure that returns a linear-space function of its parameters without a call. -/
private noncomputable def pureProc {X R : Type} {eX : X ↪ List Bool} {eR : R ↪ List Bool}
    (f : X → R) (hf : ComputableInSpace f eX eR fun x => (eX x).length) :
    Proc eX (encCall eq K) (encStackReply eb K) eR :=
  let ask : Proc eX (encCall eq K) (encStackReply eb K) encUnit :=
    Proc.ask (fun _ => sourceCall .nop) (fun _ => ()) (budget_const _) (budget_const ())
  (ask.guard () (budget_const false)).map (fun x => f x.1) (budget_comp_linear hf (fst _ _))

private theorem pureProc_run {X R S : Type} {eX : X ↪ List Bool} {eR : R ↪ List Bool}
    (f : X → R) (hf : ComputableInSpace f eX eR fun x => (eX x).length)
    (reply : Call Q K → S → StackReply B K × S) (x : X) (s : S) :
    ((pureProc (eq := eq) (eb := eb) f hf).script x).run reply s = (f x, s) := by
  dsimp only [pureProc]
  rw [Proc.script_map, Script.run_bind, Proc.run_guard]
  rfl

private theorem walkStart_space (K : ℕ) :
    ComputableInSpace (fun a : WalkForward K => (a.query.map KeptVisitInput.ordinal).map
        fun o => (.inr (.walk a.ready 0 o) : ℕ ⊕ WalkState K))
      encWalkForward (encWalkAnswer K) fun a => (encWalkForward a).length := by
  let h := budget_id (enc := encWalkForward (K := K)) (.refl _)
  have query := encWalkForward_query_budget h
  have o := encKeptVisitInput_ordinal_budget (budget_optionGetD ⟨0, 0, 0⟩ query)
  have walk := budget_optionSome (budget_sumInr (encB := encNat)
    (walkState_walk_space (encWalkForward_ready_budget h) (budget_const 0) o))
  refine (budget_ite (budget_optionIsSome query) walk (budget_const none)).of_enc_eq ?_
  rintro ⟨k, _ | q, pos⟩ <;> rfl

/-- Enter the descriptor a walk step selects: run the guarded scoped entry for a recursive
descriptor; an exact descriptor and an old-list position need no call. -/
private noncomputable def walkEnterProc :
    Proc (encPair (encWalkForward (K := K)) encKeptRoute) (encCall eq K) (encStackReply eb K)
      (encWalkAnswer K) :=
  let ea := encPair (encWalkForward (K := K)) encKeptRoute
  let site : ComputableInSpace (fun x : WalkForward K × Option (ℕ ⊕ ℕ) =>
      (routeFrame x.1.lag x.2, x.1.ready.records)) ea (encActiveSourceSelection K)
      fun x => (ea x).length :=
    budget_prod (budget_comp_linear routeFrame_space (budget_prod
      (budget_comp_linear walkForwardLag_space (fst _ _)) (snd _ _)))
      (budget_comp_linear (stateRecords_inSpace K) (encWalkForward_ready_budget (fst _ _)))
  let selected := (prepareActiveSourceProc m K).comap _ site
  let tagged := (selected.mapAsk (sourceCall ∘ Prod.snd) (sourceCall_space eq ea K)).mapAns
    decodeMotion decodeMotion_inSpace
  tagged.map (fun x => walkFinish x.1.1 x.1.2 x.2) (walkFinish_space K)

/-- Decode a base row reply for the port exposure check; any other reply reads as a rejection. -/
def walkExposureReply (r : StackReply B K) : OrdinalStack.Reply K :=
  (Sum.elim rowReply (fun _ => none) r).getD (.inl false)

include hreply in
private theorem walkExposureReply_space :
    ComputableInSpace (walkExposureReply (K := K) rowReply) (encStackReply eb K)
      (OrdinalStack.encReply K) fun r => (encStackReply eb K r).length :=
  (budget_optionGetD (.inl false) (sumElim hreply (budget_const none))).of_enc_eq fun r => by
    rcases r with _ | _ <;> rfl

/-- The replies seen by the port exposure check: its row requests go through the base tag. -/
def walkExposureOracle {S : Type} (reply : Call Q K → S → StackReply B K × S)
    (r : OrdinalStack.Request K) (s : S) : OrdinalStack.Reply K × S :=
  (reply (.inl (rowCall r)) s).map (walkExposureReply rowReply) id

/-- The port exposure check on the common stack: its row requests go to the base evaluator. -/
noncomputable def exposeOnStack :
    Proc encRetainedPortInput (encCall eq K) (encStackReply eb K) encBool :=
  (expose.mapAsk (fun x => .inl (rowCall x.2))
    (budget_sumInl (budget_comp_linear hcall (snd _ _)))).mapAns (walkExposureReply rowReply)
    (walkExposureReply_space rowReply hreply)

/-- The stack exposure check runs the port check under the decoded row replies. -/
theorem exposeOnStack_run {S : Type} (reply : Call Q K → S → StackReply B K × S)
    (x : KeptVisitInput × ℕ) (s : S) :
    ((exposeOnStack rowCall hcall rowReply hreply expose).script x).run reply s =
      (expose.script x).run (walkExposureOracle rowCall rowReply reply) s := by
  dsimp only [exposeOnStack]
  rw [Proc.run_mapAns _ _ (oracle := fun r live => (reply r live).map (walkExposureReply rowReply)
    id) (fun _ _ => rfl)]
  exact Proc.run_mapAsk (fun r => (Sum.inl (rowCall r) : Call Q K)) _ (fun _ _ => rfl) s

/-- The port exposure check of a ready state at a root port: the replayed row query, which has
the port as its ordinal. -/
def readyPort (query : Option KeptVisitInput) : KeptVisitInput × ℕ :=
  let q := query.getD ⟨0, 0, 0⟩
  (q, q.ordinal)

private theorem readyPort_space :
    ComputableInSpace readyPort (encOption encKeptVisitInput) encRetainedPortInput
      fun q => (encOption encKeptVisitInput q).length :=
  let q := budget_optionGetD (⟨0, 0, 0⟩ : KeptVisitInput) (budget_id (.refl _))
  budget_prod q (encKeptVisitInput_ordinal_budget q)

/-- The descriptor a walk step selects, if any. -/
def routeDescriptor : Option (ℕ ⊕ ℕ) → Option ℕ
  | some (.inr i) => some i
  | _ => none

private theorem routeDescriptor_space :
    ComputableInSpace routeDescriptor encKeptRoute (encOption encNat)
      fun r => (encKeptRoute r).length :=
  (optionElim none (sumElim (budget_const none)
    (budget_optionSome (budget_id (enc := encNat) (.refl _))))).of_enc_eq fun r => by
      rcases r with _ | (_ | _) <;> rfl

/-- A walk step needs the start exposure when it selects a descriptor at a root port, whose
ready state has no records. -/
def needsExposure (records : List (SourceRecord K)) (route : Option (ℕ ⊕ ℕ)) : Bool :=
  records.isEmpty && (routeDescriptor route).isSome

private theorem needsExposure_space (K : ℕ) :
    let e := encPair (encWalkForward (K := K)) encKeptRoute
    ComputableInSpace (fun x => needsExposure x.1.ready.records x.2) e encBool
      fun x => (e x).length := by
  intro e
  have records := budget_comp_linear (stateRecords_inSpace K)
    (encWalkForward_ready_budget (fst (encWalkForward (K := K)) encKeptRoute))
  have d := budget_comp_linear routeDescriptor_space (snd (encWalkForward (K := K)) encKeptRoute)
  exact budget_boolAnd (budget_isEmpty records) (budget_optionIsSome d)

/-- Test the exposure of a root port before resolving the descriptor it selects; any other walk
step passes without a call. -/
private noncomputable def walkExposeProc :
    Proc (encPair (encWalkForward (K := K)) encKeptRoute) (encCall eq K) (encStackReply eb K)
      encBool :=
  let ea := encPair (encWalkForward (K := K)) encKeptRoute
  let site : ComputableInSpace (fun x : WalkForward K × Option (ℕ ⊕ ℕ) => readyPort x.1.query)
      ea encRetainedPortInput fun x => (ea x).length :=
    budget_comp_linear readyPort_space (encWalkForward_query_budget (fst _ _))
  ((exposeOnStack rowCall hcall rowReply hreply expose).comap _ site).guard true
    (needsExposure_space K)

/-- Enter the selected descriptor only after a passed exposure test. -/
private noncomputable def walkGatedEnterProc :
    Proc (encPair (encPair (encWalkForward (K := K)) encKeptRoute) encBool) (encCall eq K)
      (encStackReply eb K) (encWalkAnswer K) :=
  let ea := encPair (encWalkForward (K := K)) encKeptRoute
  ((walkEnterProc (m := m) (K := K) (eq := eq) (eb := eb)).comap Prod.fst (fst ea encBool)).guard
    none (snd ea encBool)

private noncomputable def walkForwardProc :
    Proc (encOption (encWalkForward (K := K))) (encCall eq K) (encStackReply eb K)
      (encWalkAnswer K) :=
  let scan := (walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N).comap
    WalkForward.scan walkForwardScan_space
  let enter := (walkExposeProc rowCall hcall rowReply hreply expose).seq
    (walkGatedEnterProc (m := m) (K := K) (eq := eq) (eb := eb)) (sourceCall .nop)
  let step := scan.seq enter (sourceCall .nop)
  let start := pureProc (eq := eq) (eb := eb) _ (walkStart_space K)
  let h := budget_id (enc := encWalkForward (K := K)) (.refl _)
  let walk := Proc.cond (fun a => a.position.isSome)
    (budget_optionIsSome (encWalkForward_position_budget h)) step start
  let site := budget_id (enc := encOption (encWalkForward (K := K))) (.refl _)
  let empty : WalkForward K := ⟨.entered ⟨⟨0, 0⟩, none⟩ [], none, none⟩
  (walk.comap (·.getD empty) (budget_optionGetD empty site)).guard none (budget_optionIsSome site)

/-- The forward walk selector on the common stack. A selection starts its walk without a call;
a walk state runs one stack walk step, tests the exposure of a root port that selects a
descriptor, then makes an exact leaf or enters a recursive descriptor through the scoped entry. -/
noncomputable def walkForwardOnStack :
    RawProc (encOption (encWalkForward (K := K))) (encCall eq K) (encStackReply eb K)
      (encWalkAnswer K) :=
  (walkForwardProc (m := m) p N capacity rowCall hcall rowReply hreply expose).raw

private theorem walkEnterProc_run {C : Type} (a : WalkForward K) (route : Option (ℕ ⊕ ℕ))
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : Query K → ℕ → Answer K × ℕ) (word x : ℕ) (memory : C)
    (hmotion : ∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := Q) (B := B) oracle (.inr (.inl q)) live) :
    let prepared := ((prepareActiveSourceProc m K).script
      (routeFrame a.lag route, a.ready.records)).run oracle x
    ((walkEnterProc (m := m) (K := K) (eq := eq) (eb := eb)).script (a, route)).run reply
      (word, x, memory) = (walkFinish a route prepared.1, word, prepared.2, memory) := by
  dsimp only [walkEnterProc]
  rw [Proc.script_map, Script.run_bind]
  rw [Proc.run_mapAns _ _
    (oracle := fun q live => (reply q live).map decodeMotion id) (fun _ _ => rfl)]
  change Script.run reply (Script.ret _) _ = _
  have mapped := Proc.run_mapAsk (sourceCall (Q := Q) (K := K))
    (oracle' := fun q live => (reply q live).map decodeMotion id)
    (oracle := cursorOracle C oracle)
    ((prepareActiveSourceProc m K).script (routeFrame a.lag route, a.ready.records))
    (fun q live => by
      change ((reply (.inr (.inl q)) live).map decodeMotion id) = _
      rw [hmotion q live]
      rcases live with ⟨w, y, mem⟩
      rcases oracle q y with ⟨b, y'⟩
      rfl) (word, x, memory)
  dsimp only [Proc.mapAsk, Proc.script_comap, Function.comp_apply]
  rw [mapped, run_cursorOracle]
  rfl

private theorem walkForwardProc_run {S : Type} (a : WalkForward K)
    (reply : Call Q K → S → StackReply B K × S) (s : S) :
    ((walkForwardProc (m := m) p N capacity rowCall hcall rowReply hreply expose).script
        (some a)).run reply s =
      if a.position.isSome then
        ((Proc.seq ((walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity
          N).comap WalkForward.scan walkForwardScan_space)
          ((walkExposeProc rowCall hcall rowReply hreply expose).seq
            (walkGatedEnterProc (m := m) (K := K) (eq := eq) (eb := eb)) (sourceCall .nop))
          (sourceCall .nop)).script a).run reply s
      else ((a.query.map KeptVisitInput.ordinal).map fun o => .inr (.walk a.ready 0 o), s) := by
  dsimp only [walkForwardProc]
  rw [Proc.run_guard]
  simp only [Option.isSome_some, ↓reduceIte, Proc.script_comap, Option.getD_some]
  rw [Proc.run_cond]
  split
  · rfl
  · exact pureProc_run _ _ reply a s

/-- The exposure stage runs the port check exactly when the step selects a descriptor at a root
port, and passes otherwise. -/
private theorem walkExposeProc_run {S : Type} (a : WalkForward K) (route : Option (ℕ ⊕ ℕ))
    (reply : Call Q K → S → StackReply B K × S) (s : S) :
    ((walkExposeProc rowCall hcall rowReply hreply expose).script (a, route)).run reply s =
      if needsExposure a.ready.records route then
        (expose.script (readyPort a.query)).run (walkExposureOracle rowCall rowReply reply) s
      else (true, s) := by
  dsimp only [walkExposeProc]
  rw [Proc.run_guard]
  split
  · rw [Proc.script_comap]
    exact exposeOnStack_run rowCall hcall rowReply hreply expose reply _ s
  · rfl

/-- After the exposure stage, the gated entry enters only on a passed test. -/
private theorem walkGatedEnterProc_run {S : Type} (a : WalkForward K) (route : Option (ℕ ⊕ ℕ))
    (pass : Bool) (reply : Call Q K → S → StackReply B K × S) (s : S) :
    ((walkGatedEnterProc (m := m) (K := K) (eq := eq) (eb := eb)).script ((a, route), pass)).run
        reply s =
      if pass then ((walkEnterProc (m := m) (K := K) (eq := eq) (eb := eb)).script (a, route)).run
        reply s
      else (none, s) := by
  dsimp only [walkGatedEnterProc]
  rw [Proc.run_guard]
  rfl

/-- At a root port, the port exposure check of the replayed row query, whose ordinal is the
port, returns `exposed` at the live cursor and restores all shared registers. -/
def WalkExposure {C : Type} (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (k : State K) (word cursor : ℕ) (memory : C) : Prop :=
  ∀ port, k = .start port → ∀ q, k.selectionQuery p rounds N root = some q →
    expose.raw.RunsTo (q, q.ordinal) (walkExposureOracle rowCall rowReply reply)
      (expose.start (q, q.ordinal), none) (word, cursor, memory)
      (exposed cursor port, word, cursor, memory)

/-- Under the exposure replies, a needed exposure stage returns `startExposed`. -/
private theorem walkExpose_run {C : Type}
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (k : State K) (route : Option (ℕ ⊕ ℕ)) (position : Option (ℕ × ℕ)) (word x : ℕ) (memory : C)
    (h : WalkExposure p rounds N root exposed rowCall rowReply expose reply k word x memory)
    (hquery : needsExposure k.records route = true →
      ∃ q, k.selectionQuery p rounds N root = some q) :
    ((walkExposeProc rowCall hcall rowReply hreply expose).script
        (⟨k, k.selectionQuery p rounds N root, position⟩, route)).run reply (word, x, memory) =
      (!needsExposure k.records route || startExposed exposed k x, word, x, memory) := by
  rw [walkExposeProc_run]
  by_cases hn : needsExposure k.records route = true
  · obtain ⟨q, hq⟩ := hquery hn
    rcases k with port | ⟨r, older⟩
    · have runs := expose.runsTo_raw (q, q.ordinal) (walkExposureOracle rowCall rowReply reply)
        (word, x, memory)
      have hpass := (h port rfl q hq).unique runs
      simp only [hn, ↓reduceIte, readyPort, hq, Option.getD_some, Bool.not_true, Bool.false_or,
        startExposed]
      exact hpass.symm
    · simp [needsExposure, State.records] at hn
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or]

/-- The motion replies of the guarded source graph preserve the registers on the empty query. -/
private theorem walkNoop {C : Type} (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (oracle : Query K → ℕ → Answer K × ℕ) (hnop : ∀ x, (oracle .nop x).2 = x)
    (hmotion : ∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := Q) (B := B) oracle (.inr (.inl q)) live) (word x : ℕ) (memory : C) :
    (reply (sourceCall (.nop : Query K)) (word, x, memory)).2 = (word, x, memory) := by
  change (reply (.inr (.inl .nop)) (word, x, memory)).2 = _
  rw [hmotion]
  simp [sourceStackOracle, cursorOracle, hnop]

/-- A selection starts its walk at the ordinal its replayed row resolves, without a call. -/
theorem walkForwardOnStack_select_runsTo {C : Type} (k : State K)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C) (word x : ℕ) (memory : C) :
    let proc := walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose
    let par := walkForwardAt p rounds N root (.step (.node (.select k)))
    let out := walkResult x
      ((walkGraph p rounds N root capacity keep exposed motion F input).step (x, .node (.select k)))
    proc.RunsTo par reply (proc.start par, none) (word, x, memory)
      (out.1, word, out.2, memory) := by
  intro proc par out
  have runs := (walkForwardProc (m := m) p N capacity rowCall hcall rowReply hreply
    expose).runsTo_raw
    par reply (word, x, memory)
  suffices hs : ((walkForwardProc (m := m) p N capacity rowCall hcall rowReply hreply expose).script
      par).run reply (word, x, memory) = (out.1, word, out.2, memory) by
    rw [hs] at runs
    exact runs
  rw [show par = some ⟨k, k.selectionQuery p rounds N root, none⟩ from rfl, walkForwardProc_run]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  have hs : startOrdinal p rounds N root k =
      (k.selectionQuery p rounds N root).map KeptVisitInput.ordinal := by
    simp only [startOrdinal, trailOwner, State.selectionQuery, Option.map_bind]; rfl
  simp only [out, walkResult, walkGraph, walkStep, hs]
  cases (k.selectionQuery p rounds N root).map KeptVisitInput.ordinal <;> rfl

/-- A successful walk step has a replayed selection query. -/
private theorem selectionQuery_of_walkRoute {k : State K} {lag o x : ℕ} {r : ℕ ⊕ ℕ}
    (h : walkRoute p rounds N root capacity keep k lag o x = some r) :
    ∃ q, k.selectionQuery p rounds N root = some q := by
  obtain ⟨owner, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨q, ?_⟩
  change (trailOwner p rounds N root k.records).bind _ = _
  rw [hr, Option.bind_some, hq]

/-- A needed exposure comes from a successful walk step. -/
private theorem selectionQuery_of_needsExposure {k : State K} {lag o x : ℕ}
    (h : needsExposure k.records (walkRoute p rounds N root capacity keep k lag o x) =
      true) :
    ∃ q, k.selectionQuery p rounds N root = some q := by
  rcases hr : walkRoute p rounds N root capacity keep k lag o x with _ | r
  · simp [needsExposure, hr, routeDescriptor] at h
  · exact selectionQuery_of_walkRoute p rounds N root capacity keep hr

/-- A walk state runs one stack walk step at the live cursor: an old-list position continues
the walk, and a selected descriptor, after the exposure check of a root port, becomes a leaf if
exact or is entered through the scoped entry if recursive. A rejected step, test or entry
preserves the cursor, word and memory. -/
theorem walkForwardOnStack_walk_runsTo {C : Type} (k : State K) (lag o : ℕ)
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C) (word x : ℕ) (memory : C)
    (hlookup : WalkLookup p rounds N root capacity keep rowCall rowReply reply k lag word x memory)
    (hexpose : WalkExposure p rounds N root exposed rowCall rowReply expose reply k word x memory)
    (hmotion : ∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := Q) (B := B)
        (transitionReply (SourceTour.graph p rounds N root motion.left motion.back F input))
        (.inr (.inl q)) live) :
    let proc := walkForwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose
    let par := walkForwardAt p rounds N root (.step (.walk k lag o))
    let out := walkResult x
      ((walkGraph p rounds N root capacity keep exposed motion F input).step (x, .walk k lag o))
    proc.RunsTo par reply (proc.start par, none) (word, x, memory)
      (out.1, word, out.2, memory) := by
  intro proc par out
  let motionOracle := transitionReply
    ((SourceTour.graph p rounds N root motion.left motion.back F input).guardSteps fun _ => true)
  have hmotion' : ∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := Q) (B := B) motionOracle (.inr (.inl q)) live := by
    simpa only [motionOracle, Tour.guardSteps_true] using hmotion
  have runs := (walkForwardProc (m := m) p N capacity rowCall hcall rowReply hreply
    expose).runsTo_raw par reply (word, x, memory)
  suffices hs : ((walkForwardProc (m := m) p N capacity rowCall hcall rowReply hreply
      expose).script par).run reply (word, x, memory) = (out.1, word, out.2, memory) by
    rw [hs] at runs
    exact runs
  have noop := walkNoop reply motionOracle (fun x => by simp [motionOracle, transitionReply_def])
    hmotion' word x memory
  have scan := walkScan_run p rounds N root capacity keep rowCall hcall rowReply hreply reply k lag
    o word x memory hlookup
  have stage := walkExpose_run p rounds N root exposed rowCall hcall rowReply hreply expose reply k
    (walkRoute p rounds N root capacity keep k lag o x) (some (lag, o)) word x memory hexpose
    (selectionQuery_of_needsExposure p rounds N root capacity keep)
  rw [show par = some ⟨k, k.selectionQuery p rounds N root, some (lag, o)⟩ from rfl,
    walkForwardProc_run]
  simp only [Option.isSome_some, ↓reduceIte]
  rw [Proc.script_seq, Proc.script_comap]
  change Script.run reply (Proc.seqScript _ ((walkScanProc (m := m) rowCall hcall rowReply hreply
    p.walk capacity N).script (k.selectionQuery p rounds N root, lag, o)) _) _ = _
  rw [Proc.run_seqScript _ _ scan noop, Proc.script_seq, Proc.run_seqScript _ _ stage noop,
    walkGatedEnterProc_run]
  rcases hr : walkRoute p rounds N root capacity keep k lag o x with _ | (c | i)
  · simp [out, walkResult, walkGraph, walkStep, hr, needsExposure, routeDescriptor,
      walkEnterProc_run (m := m) _ _ reply motionOracle word x memory hmotion',
      prepareActiveSourceProc_run, walkFinish, routeFrame, finishSelection]
  · simp [out, walkResult, walkGraph, walkStep, hr, needsExposure, routeDescriptor,
      walkEnterProc_run (m := m) _ _ reply motionOracle word x memory hmotion',
      prepareActiveSourceProc_run, walkFinish, routeFrame, WalkForward.lag]
  · have valid := walkRoute_validCompletion p rounds N root capacity keep hr
    have pass : (!needsExposure k.records (some (.inr i)) ||
        startExposed exposed k x) = startExposed exposed k x := by
      rcases k with port | ⟨r, older⟩ <;>
        simp [needsExposure, routeDescriptor, State.records, startExposed]
    rw [pass]
    by_cases hg : startExposed exposed k x = true
    swap
    · simp only [Bool.not_eq_true] at hg
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      simp [out, walkResult, walkGraph, walkStep, hr, enterLeaf, hg]
    simp only [hg, ↓reduceIte]
    cases hk : DescriptorTerminal.kindAt m i with
    | none =>
      simp [out, walkResult, walkGraph, walkStep, hr, hk, hg,
        walkEnterProc_run (m := m) _ _ reply motionOracle word x memory hmotion',
        prepareActiveSourceProc_run, walkFinish, routeFrame, WalkForward.lag, enterLeaf,
        exactLeaf, valid, finishSelection]
    | some kind =>
      have entry := run_scopedSelectedEntry p rounds N root motion.left motion.back F input
        (fun _ => true) ⟨lag, i⟩ (k.records.map SourceRecord.terminal) x
      rw [Tour.guardSteps_true] at entry
      rw [walkEnterProc_run (m := m) _ _ reply motionOracle word x memory hmotion',
        prepareActiveSourceProc_run]
      rcases hrep : TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal)
        with _ | owner
      · simp only [hrep, Option.bind_none, Option.filter_none, Option.elim_none] at entry
        simp [out, walkResult, walkGraph, walkStep, hr, walkFinish, WalkForward.lag, enterLeaf,
          exactLeaf, hk, trailOwner, hrep, motionOracle, entry, finishSelection, routeFrame]
      · simp only [hrep, Option.bind_some] at entry
        rcases hm : TerminalFrame.sourceEntry p rounds N ⟨lag, i⟩ owner motion.left x
          with _ | ⟨token, y⟩
        · simp [out, walkResult, walkGraph, walkStep, hr, walkFinish, WalkForward.lag, enterLeaf,
            exactLeaf, hk, trailOwner, hrep, hm, motionOracle, entry, finishSelection, routeFrame]
        · simp [out, walkResult, walkGraph, walkStep, hr, walkFinish, WalkForward.lag,
            enterLeaf, exactLeaf, hk, trailOwner, hrep, hm, motionOracle, entry,
            finishSelection, hg, Option.filter_some, routeFrame]

/-- An inverse walk probe: the proposed ready state with its replayed query, the scanned lag and
guessed walk ordinal, the result the scan must reproduce (none for a guess of the selection
itself), and the entered record to return through before the scan. -/
structure WalkInverse (K : ℕ) where
  /-- The proposed ready state. -/
  ready : State K
  /-- The query of the proposed ready state's replayed row. -/
  query : Option KeptVisitInput
  /-- The group lag of the scanned list. -/
  lag : ℕ
  /-- The guessed walk ordinal, or the observed one for a guess of the selection. -/
  ordinal : ℕ
  /-- The walk step the guess must reproduce, or none for a guess of the selection. -/
  expected : Option (ℕ ⊕ ℕ)
  /-- The entered record whose source move is undone first. -/
  record : Option (SourceRecord K)

/-- Frame the ready state and query, the binary lag and ordinal, the expected step and the
optional record. -/
enc_structure encWalkInverse : WalkInverse K where
  ready : (encState K), query : (encOption encKeptVisitInput), lag : encNat, ordinal : encNat,
  expected : encKeptRoute, record : (encOption (encSourceRecord (K := K)))

private def inverseTrialOf : WalkState K →
    Option (List (SourceRecord K) × TerminalFrame × Option (SourceRecord K))
  | .node (.select (.entered r older)) => some (older, r.terminal, some r)
  | .node (.exact records leaf) => some (records, leaf, none)
  | _ => none

private def walkInverseSite : WalkRequest K →
    Option (State K × ℕ × ℕ × Option (ℕ ⊕ ℕ) × Option (SourceRecord K))
  | .back (.walk k 0 o) (.node (.select t)) =>
    if t = index k then some (k, 0, o, none, none) else none
  | .back (.walk k (lag + 1) c) (.walk t o) =>
    if t = index k then some (k, lag, o, some (.inl c), none) else none
  | .back node (.walk t o) => (inverseTrialOf node).bind fun (older, f, r) =>
    (predecessor older t).map fun k => (k, f.groupLag, o, some (.inr f.descriptor), r)
  | _ => none

/-- The inverse walk probe of a backward request at a walk state or a selected record. -/
def walkInverseAt (request : WalkRequest K) : Option (WalkInverse K) :=
  (walkInverseSite request).map fun (k, lag, o, expected, r) =>
    ⟨k, k.selectionQuery p rounds N root, lag, o, expected, r⟩

private abbrev encInverseTrial (K : ℕ) :=
  encOption (encPair (encPendingSource K) (encPair encTerminalFrame
    (encOption (encSourceRecord (K := K)))))

private theorem inverseTrialOf_space (K : ℕ) :
    ComputableInSpace (inverseTrialOf (K := K)) (encWalkState K) (encInverseTrial K)
      fun n => (encWalkState K n).length := by
  have nd := encWalkState_node_field0?_inSpace K
  have sel := budget_comp_linear (optionElim none (encTerminalState_select_field0?_inSpace K)) nd
  have r := budget_comp_linear (optionElim none (encState_entered_field0?_inSpace K)) sel
  have older := budget_comp_linear (optionElim none (encState_entered_field1?_inSpace K)) sel
  have exRecs := budget_comp_linear (optionElim none (encTerminalState_exact_field0?_inSpace K)) nd
  have exLeaf := budget_comp_linear (optionElim none (encTerminalState_exact_field1?_inSpace K)) nd
  have head := budget_optionGetD (⟨⟨0, 0⟩, none⟩ : SourceRecord K) r
  have entered := budget_optionSome (budget_prod (budget_optionGetD [] older)
    (budget_prod (encSourceRecord_terminal_budget head) (budget_optionSome head)))
  have exact := budget_optionSome (budget_prod (budget_optionGetD [] exRecs)
    (budget_prod (budget_optionGetD ⟨0, 0⟩ exLeaf)
      (budget_const (encB := encOption (encSourceRecord (K := K))) none)))
  refine (budget_ite (budget_optionIsSome r) entered
    (budget_ite (budget_optionIsSome exLeaf) exact (budget_const none))).of_enc_eq ?_
  rintro (_ | ((_ | _) | _ | _ | _)) <;> rfl

private abbrev encInverseSite (K : ℕ) :=
  encOption (encPair (encState K) (encPair encNat (encPair encNat (encPair encKeptRoute
    (encOption (encSourceRecord (K := K)))))))

private theorem walkInverseSite_space (K : ℕ) :
    ComputableInSpace (walkInverseSite (K := K)) (encWalkRequest K) (encInverseSite K)
      fun q => (encWalkRequest K q).length := by
  let fallback : State K := .entered ⟨⟨0, 0⟩, none⟩ []
  have nd := encWalkRequest_back_field0?_inSpace K
  have cand := encWalkRequest_back_field1?_inSpace K
  have kW := budget_comp_linear (optionElim none (encWalkState_walk_field0?_inSpace K)) nd
  have lagW := budget_optionGetD 0
    (budget_comp_linear (optionElim none (encWalkState_walk_field1?_inSpace K)) nd)
  have oW := budget_optionGetD 0
    (budget_comp_linear (optionElim none (encWalkState_walk_field2?_inSpace K)) nd)
  have k := budget_optionGetD fallback kW
  have idx := budget_comp_linear (encState_start_field0?_inSpace K) k
  have candSel := budget_comp_linear (optionElim none (budget_comp_linear
    (optionElim none (encTerminalIndex_select_field0?_inSpace K))
    (encWalkIndex_node_field0?_inSpace K))) cand
  have candTok := budget_comp_linear (optionElim none (encWalkIndex_walk_field0?_inSpace K)) cand
  have candO := budget_optionGetD 0
    (budget_comp_linear (optionElim none (encWalkIndex_walk_field1?_inSpace K)) cand)
  have noRoute := budget_const (encIn := encWalkRequest K) (encB := encKeptRoute)
    (Bs := fun q => (encWalkRequest K q).length) none
  have noRec := budget_const (encIn := encWalkRequest K)
    (encB := encOption (encSourceRecord (K := K)))
    (Bs := fun q => (encWalkRequest K q).length) none
  have siteA := budget_optionSome (budget_prod k (budget_prod
    (budget_const (encB := encNat) (Bs := fun q => (encWalkRequest K q).length) 0)
    (budget_prod oW (budget_prod noRoute noRec))))
  have siteB := budget_optionSome (budget_prod k (budget_prod (budget_natSub lagW (budget_const 1))
    (budget_prod candO (budget_prod (budget_optionSome (budget_sumInl (encC := encNat) oW))
      noRec))))
  have sameA := budget_decideEq candSel (budget_optionSome idx)
  have sameB := budget_decideEq candTok (budget_optionSome idx)
  have walkPart := budget_ite (budget_natIsZero lagW)
    (budget_ite sameA siteA (budget_const none)) (budget_ite sameB siteB (budget_const none))
  have trial := budget_comp_linear (optionElim none (inverseTrialOf_space K)) nd
  have tr := budget_optionGetD ([], ⟨0, 0⟩, none) trial
  have pred := budget_comp_linear (predecessor_inSpace K)
    (budget_prod tr.fst' (budget_optionGetD none candTok))
  have f := tr.snd'.fst'
  have siteC := budget_optionSome (budget_prod (budget_optionGetD fallback pred)
    (budget_prod (encTerminalFrame_groupLag_budget f) (budget_prod candO
      (budget_prod (budget_optionSome (budget_sumInr (encB := encNat)
        (encTerminalFrame_descriptor_budget f))) tr.snd'.snd'))))
  have recordPart := budget_ite (budget_boolAnd (budget_optionIsSome trial)
    (budget_boolAnd (budget_optionIsSome candTok) (budget_optionIsSome pred)))
    siteC (budget_const none)
  refine (budget_ite (budget_optionIsSome kW) walkPart recordPart).of_enc_eq ?_
  intro q
  refine congrArg (encInverseSite K) ?_
  rcases q with _ | _ | ⟨node, i⟩
  · rfl
  · rfl
  · rcases node with ⟨k, _ | lag, o⟩ | (k | ⟨records, leaf⟩ | _ | _)
    · have e : encState_start_field0? K k = index k := by cases k <;> rfl
      rcases i with ⟨t, o'⟩ | (t | _)
      · rfl
      · by_cases h : t = index k <;>
          simp [walkInverseSite, e, h, encWalkRequest_back_field0?, encWalkRequest_back_field1?,
            encWalkState_walk_field0?, encWalkState_walk_field1?, encWalkState_walk_field2?,
            encWalkIndex_node_field0?, encTerminalIndex_select_field0?]
      · rfl
    · have e : encState_start_field0? K k = index k := by cases k <;> rfl
      rcases i with ⟨t, o'⟩ | i
      · by_cases h : t = index k <;>
          simp [walkInverseSite, e, h, encWalkRequest_back_field0?, encWalkRequest_back_field1?,
            encWalkState_walk_field0?, encWalkState_walk_field1?, encWalkState_walk_field2?,
            encWalkIndex_walk_field0?, encWalkIndex_walk_field1?]
      · rfl
    · rcases i with ⟨t, o'⟩ | i
      · rcases k with _ | ⟨r, older⟩
        · rfl
        · cases hp : predecessor older t <;>
            simp [walkInverseSite, inverseTrialOf, hp, encWalkRequest_back_field0?,
              encWalkRequest_back_field1?, encWalkState_walk_field0?, encWalkIndex_walk_field0?,
              encWalkIndex_walk_field1?]
      · rcases k with _ | _ <;> rcases i with _ | ⟨_, _⟩ <;> rfl
    · rcases i with ⟨t, o'⟩ | i
      · cases hp : predecessor records t <;>
          simp [walkInverseSite, inverseTrialOf, hp, encWalkRequest_back_field0?,
            encWalkRequest_back_field1?, encWalkState_walk_field0?, encWalkIndex_walk_field0?,
            encWalkIndex_walk_field1?]
      · rfl
    · rcases i <;> rfl
    · rcases i <;> rfl

/-- Decode a backward walk request, replaying the proposed ready state's query, in the workspace
of the root and the request. -/
theorem budget_walkInverseAt {X : Type} {eX : X ↪ List Bool} {B : X → ℕ}
    (depth : ℕ) {init : X → Context m} {request : X → WalkRequest K}
    (hc : ComputableInSpace init eX encContext B)
    (hq : ComputableInSpace request eX (encWalkRequest K) B)
    (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ row ∈ (init a).row, row.task.kind.depth rounds ≤ depth) :
    ComputableInSpace (fun x => walkInverseAt p rounds N (init x) (request x)) eX
      (encOption encWalkInverse) B := by
  have site := budget_comp_linear (walkInverseSite_space K) hq
  have args := budget_optionGetD ((.entered ⟨⟨0, 0⟩, none⟩ [] : State K), 0, 0, none, none) site
  have query := budget_selectionQuery p rounds N depth hc args.fst' hN hdepth henv hgroup hkind
  have out := encWalkInverse_mk_budget args.fst' query args.snd'.fst' args.snd'.snd'.fst'
    args.snd'.snd'.snd'.fst' args.snd'.snd'.snd'.snd'
  refine (budget_ite (budget_optionIsSome site) (budget_optionSome out)
    (budget_const none)).of_enc_eq ?_
  intro x
  unfold walkInverseAt
  rcases walkInverseSite (request x) with _ | ⟨k, lag, o, expected, r⟩ <;> rfl

private def WalkInverse.entered (a : WalkInverse K) : SourceRecord K :=
  a.record.getD ⟨⟨0, 0⟩, none⟩

/-- Return through the entered record's saved port. -/
private def WalkInverse.returnQuery (a : WalkInverse K) : Query K :=
  returnStackQuery a.entered a.ready.records

/-- Replay the entered record's guarded scoped entry. -/
private def WalkInverse.entryQuery (a : WalkInverse K) : Query K :=
  scopedEntryQuery a.entered.terminal (a.ready.records.map SourceRecord.terminal)
    a.entered.incoming

private theorem walkInverseEntered_space :
    ComputableInSpace (WalkInverse.entered (K := K)) encWalkInverse (encSourceRecord (K := K))
      fun a => (encWalkInverse a).length :=
  budget_optionGetD _ (encWalkInverse_record_budget (budget_id (.refl _)))

private theorem walkInverseHistory_space :
    ComputableInSpace (fun a : WalkInverse K => a.ready.records) encWalkInverse
      (encPendingSource K) fun a => (encWalkInverse a).length :=
  budget_comp_linear (stateRecords_inSpace K) (encWalkInverse_ready_budget (budget_id (.refl _)))

private theorem walkReturnQuery_space :
    ComputableInSpace (WalkInverse.returnQuery (K := K)) encWalkInverse (encQuery K)
      fun a => (encWalkInverse a).length :=
  (budget_comp_linear (returnStackQuery_inSpace K)
    (budget_prod walkInverseEntered_space walkInverseHistory_space)).of_enc_eq fun _ => rfl

private theorem walkEntryQuery_space :
    ComputableInSpace (WalkInverse.entryQuery (K := K)) encWalkInverse (encQuery K)
      fun a => (encWalkInverse a).length :=
  (budget_comp_linear (scopedEntryQuery_inSpace K)
    (budget_prod (budget_prod (encSourceRecord_terminal_budget walkInverseEntered_space)
      (budget_listMap (encSourceRecord_terminal_budget (budget_id (.refl _)))
        walkInverseHistory_space))
      (encSourceRecord_incoming_budget walkInverseEntered_space))).of_enc_eq fun _ => rfl

/-- An inverse walk guess is accepted if the scan reproduces the expected step, and a selected
descriptor is recursive exactly when an entered record is undone. -/
private def walkChecks (a : WalkInverse K) (route : Option (ℕ ⊕ ℕ)) : Bool :=
  decide (route = a.expected) &&
    match a.expected with
    | some (.inr d) => decide ((DescriptorTerminal.kindAt m d).isSome = a.record.isSome)
    | _ => true

private theorem walkChecks_space (m K : ℕ) :
    let e := encPair (encWalkInverse (K := K)) encKeptRoute
    ComputableInSpace (fun x => walkChecks (m := m) x.1 x.2) e encBool fun x => (e x).length := by
  intro e
  have a := fst (encWalkInverse (K := K)) encKeptRoute
  have expected := encWalkInverse_expected_budget a
  have same := budget_decideEq (snd (encWalkInverse (K := K)) encKeptRoute) expected
  have d := budget_comp_linear (optionElim none (sumElim (budget_const none)
    (budget_optionSome (budget_id (enc := encNat) (.refl _))))) expected
  have kind := budget_optionIsSome (budget_comp_linear (DescriptorTerminal.kindAt_inSpace m)
    (budget_optionGetD 0 d))
  have agree := budget_decideEq kind
    (budget_optionIsSome (encWalkInverse_record_budget a))
  refine (budget_boolAnd same (budget_ite (budget_optionIsSome d) agree
    (budget_const true))).of_enc_eq ?_
  rintro ⟨⟨k, q, lag, o, _ | (c | i), r⟩, route⟩ <;> rfl

private noncomputable def walkRecoverProc :
    Proc (encWalkInverse (K := K)) (encCall eq K) (encStackReply eb K) encBool :=
  let enI := encWalkInverse (K := K)
  let ea := encStackReply eb K
  let read := budget_comp_linear (decodeMotion_inSpace (eb := eb) (K := K)) (snd enI ea)
  let success := budget_optionIsSome (budget_comp_linear (Tour.answerNode_inSpace (encNode K))
    (budget_optionSome read))
  let call : Proc enI (encCall eq K) ea encBool :=
    Proc.ask (fun a => sourceCall a.returnQuery)
      (fun x => (Tour.answerNode (some (decodeMotion x.2))).isSome)
      (budget_sumInr (budget_sumInl walkReturnQuery_space)) success
  call.guard true (budget_optionIsSome (encWalkInverse_record_budget (budget_id (.refl _))))

private noncomputable def walkFinishInverseProc :
    Proc (encPair (encWalkInverse (K := K)) encBool) (encCall eq K) (encStackReply eb K)
      (encWalkAnswer K) :=
  let enI := encWalkInverse (K := K)
  let par := encPair enI encBool
  let rollback := budget_boolAnd
    (budget_optionIsSome (encWalkInverse_record_budget (fst enI encBool)))
    (budget_boolNot (snd enI encBool))
  let ask := budget_sumInr (budget_sumInl (budget_comp_linear walkEntryQuery_space
    (fst enI encBool)))
  let restore : Proc par (encCall eq K) (encStackReply eb K) encUnit :=
    (Proc.ask (fun x => sourceCall x.1.entryQuery) (fun _ => ()) ask (budget_const ())).guard ()
      rollback
  let saved := (fst par encUnit).fst'
  let walk := walkState_walk_space (encWalkInverse_ready_budget saved)
    (encWalkInverse_lag_budget saved) (encWalkInverse_ordinal_budget saved)
  let answer := budget_ite (fst par encUnit).snd'
    (budget_optionSome (budget_sumInr (encB := encNat) walk)) (budget_const none)
  restore.map (fun x => if x.1.2 then
    some (.inr (.walk x.1.1.ready x.1.1.lag x.1.1.ordinal)) else none) answer

private theorem walkStartCheck_space (K : ℕ) :
    ComputableInSpace (fun a : WalkInverse K =>
        if a.query.map KeptVisitInput.ordinal = some a.ordinal then
          (some (.inr (.node (.select a.ready))) : Option (ℕ ⊕ WalkState K)) else none)
      encWalkInverse (encWalkAnswer K) fun a => (encWalkInverse a).length := by
  let h := budget_id (enc := encWalkInverse (K := K)) (.refl _)
  have query := encWalkInverse_query_budget h
  have o := encKeptVisitInput_ordinal_budget (budget_optionGetD ⟨0, 0, 0⟩ query)
  have same := budget_boolAnd (budget_optionIsSome query)
    (budget_decideEq o (encWalkInverse_ordinal_budget h))
  have select := (encTerminalState_select_inSpace K (encWalkInverse_ready_budget h)).weaken
    (show _ ≼ fun a => (encWalkInverse a).length from ⟨4, fun _ => by dsimp only; omega⟩)
  have node := (encWalkState_node_inSpace K select).weaken
    (show _ ≼ fun a => (encWalkInverse a).length from ⟨4, fun _ => by dsimp only; omega⟩)
  refine (budget_ite same (budget_optionSome (budget_sumInr (encB := encNat) node))
    (budget_const none)).of_enc_eq ?_
  rintro ⟨k, _ | q, lag, o, expected, r⟩
  · rfl
  · by_cases h : q.ordinal = o <;> simp [h]

/-- An inverse probe needs the start exposure after a passed check of a descriptor selected at a
root port, exact or entered, whose proposed ready state has no records. -/
def inverseNeedsExposure (a : WalkInverse K) (ok : Bool) : Bool :=
  ok && ((routeDescriptor a.expected).isSome && a.ready.records.isEmpty)

/-- Test the exposure of a root port after a passed check of the descriptor selected at it; the
result is the check and the test. Any other probe keeps its check without a call. -/
private noncomputable def walkExposeInverseProc :
    Proc (encPair (encWalkInverse (K := K)) encBool) (encCall eq K) (encStackReply eb K)
      encBool :=
  let ea := encPair (encWalkInverse (K := K)) encBool
  let site : ComputableInSpace (fun x : WalkInverse K × Bool => readyPort x.1.query)
      ea encRetainedPortInput fun x => (ea x).length :=
    budget_comp_linear readyPort_space (encWalkInverse_query_budget (fst _ _))
  let records := budget_comp_linear (stateRecords_inSpace K)
    (encWalkInverse_ready_budget (fst (encWalkInverse (K := K)) encBool))
  let needs : ComputableInSpace (fun x : WalkInverse K × Bool => inverseNeedsExposure x.1 x.2)
      ea encBool fun x => (ea x).length :=
    budget_boolAnd (snd _ _) (budget_boolAnd (budget_optionIsSome (budget_comp_linear
      routeDescriptor_space (encWalkInverse_expected_budget (fst _ _)))) (budget_isEmpty records))
  (((exposeOnStack rowCall hcall rowReply hreply expose).comap _ site).guard true needs).map
    (fun x => x.1.2 && x.2) (budget_boolAnd (fst ea encBool).snd' (snd ea encBool))

private noncomputable def walkVerifyProc :
    Proc (encWalkInverse (K := K)) (encCall eq K) (encStackReply eb K) (encWalkAnswer K) :=
  let h := budget_id (enc := encWalkInverse (K := K)) (.refl _)
  let site : ComputableInSpace (fun a : WalkInverse K => (a.query, a.lag, a.ordinal))
      encWalkInverse encWalkScan fun a => (encWalkInverse a).length :=
    budget_prod (encWalkInverse_query_budget h)
      (budget_prod (encWalkInverse_lag_budget h) (encWalkInverse_ordinal_budget h))
  let scan := (walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity N).comap _ site
  let ei := encPair (encWalkInverse (K := K)) encBool
  let finish := (walkFinishInverseProc (K := K) (eq := eq) (eb := eb)).comap
    (fun x : (WalkInverse K × Bool) × Bool => (x.1.1, x.2))
    (budget_prod (fst ei encBool).fst' (snd ei encBool))
  (scan.map (fun x => walkChecks (m := m) x.1 x.2) (walkChecks_space m K)).seq
    ((walkExposeInverseProc rowCall hcall rowReply hreply expose).seq finish (sourceCall .nop))
    (sourceCall .nop)

private noncomputable def walkBackwardProc :
    Proc (encOption (encWalkInverse (K := K))) (encCall eq K) (encStackReply eb K)
      (encWalkAnswer K) :=
  let enI := encWalkInverse (K := K)
  let branch := (walkVerifyProc (m := m) p N capacity rowCall hcall rowReply hreply expose).comap
    Prod.fst (fst enI encBool)
  let checked := (walkRecoverProc (K := K) (eq := eq) (eb := eb)).seq
    (branch.guard none (snd enI encBool)) (sourceCall .nop)
  let start := pureProc (eq := eq) (eb := eb) _ (walkStartCheck_space K)
  let h := budget_id (enc := enI) (.refl _)
  let walk := Proc.cond (fun a => a.expected.isSome)
    (budget_optionIsSome (encWalkInverse_expected_budget h)) checked start
  let site := budget_id (enc := encOption enI) (.refl _)
  let empty : WalkInverse K := ⟨.entered ⟨⟨0, 0⟩, none⟩ [], none, 0, 0, none, none⟩
  (walk.comap (·.getD empty) (budget_optionGetD empty site)).guard none (budget_optionIsSome site)

/-- The backward walk selector on the common stack. A guess of the selection is checked against
the replayed start ordinal without a call. Any other guess first returns through the entered
record's saved port, if any, then reruns the walk step at the live cursor; if the step does
not reproduce the observed state, replaying the guarded entry restores the queried cursor. -/
noncomputable def walkBackwardOnStack :
    RawProc (encOption (encWalkInverse (K := K))) (encCall eq K) (encStackReply eb K)
      (encWalkAnswer K) :=
  (walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply expose).raw

private theorem walkRecoverProc_run {S : Type} (a : WalkInverse K)
    (reply : Call Q K → S → StackReply B K × S) (s : S) :
    ((walkRecoverProc (K := K) (eq := eq) (eb := eb)).script a).run reply s =
      if a.record.isSome then
        let result := reply (sourceCall a.returnQuery) s
        ((Tour.answerNode (some (decodeMotion result.1))).isSome, result.2)
      else (true, s) := by
  dsimp only [walkRecoverProc]
  rw [Proc.run_guard]
  split <;> rfl

private theorem walkFinishInverseProc_run {S : Type} (a : WalkInverse K) (ok : Bool)
    (reply : Call Q K → S → StackReply B K × S) (s : S) :
    ((walkFinishInverseProc (K := K) (eq := eq) (eb := eb)).script (a, ok)).run reply s =
      (if ok then some (.inr (.walk a.ready a.lag a.ordinal)) else none,
        if a.record.isSome && !ok then (reply (sourceCall a.entryQuery) s).2 else s) := by
  dsimp only [walkFinishInverseProc]
  rw [Proc.script_map, Script.run_bind, Proc.run_guard]
  split <;> rfl

private theorem walkBackwardProc_start_run {S : Type} (a : WalkInverse K)
    (reply : Call Q K → S → StackReply B K × S) (s : S) (h : a.expected = none) :
    ((walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply expose).script
        (some a)).run
        reply s =
      (if a.query.map KeptVisitInput.ordinal = some a.ordinal then
        some (.inr (.node (.select a.ready))) else none, s) := by
  dsimp only [walkBackwardProc]
  rw [Proc.run_guard]
  simp only [Option.isSome_some, ↓reduceIte, Proc.script_comap, Option.getD_some]
  rw [Proc.run_cond]
  simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact pureProc_run _ _ reply a s

private theorem walkBackwardProc_run {S : Type} (a : WalkInverse K)
    (reply : Call Q K → S → StackReply B K × S) (s : S) (h : a.expected.isSome)
    (recovered : Bool) (atSource : S)
    (hrecover : ((walkRecoverProc (K := K) (eq := eq) (eb := eb)).script a).run reply s =
      (recovered, atSource))
    (hnoop : (reply (sourceCall (.nop : Query K)) atSource).2 = atSource) :
    ((walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply expose).script
        (some a)).run
        reply s =
      if recovered then
        let found := ((walkScanProc (m := m) rowCall hcall rowReply hreply p.walk capacity
          N).script (a.query, a.lag, a.ordinal)).run reply atSource
        let tested := ((walkExposeInverseProc rowCall hcall rowReply hreply expose).script
          (a, walkChecks (m := m) a found.1)).run reply (reply (sourceCall .nop) found.2).2
        ((walkFinishInverseProc (K := K) (eq := eq) (eb := eb)).script
          (a, tested.1)).run reply (reply (sourceCall .nop) tested.2).2
      else (none, atSource) := by
  dsimp only [walkBackwardProc]
  rw [Proc.run_guard]
  simp only [Option.isSome_some, ↓reduceIte, Proc.script_comap, Option.getD_some]
  rw [Proc.run_cond]
  simp only [h, ↓reduceIte, Proc.script_seq, Proc.run_seqScript _ _ hrecover hnoop,
    Proc.run_guard]
  cases recovered
  · rfl
  · simp only [↓reduceIte, Proc.script_comap]
    dsimp only [walkVerifyProc]
    rw [Proc.script_seq, Proc.seqScript, Script.run_bind, Proc.script_map, Script.run_bind,
      Proc.script_comap, Script.run_ret, Script.run_ask, Proc.script_seq, Proc.seqScript,
      Script.run_bind, Script.run_ask, Proc.script_comap]

/-- The start ordinal is the ordinal of the replayed selection query. -/
private theorem startOrdinal_eq (k : State K) :
    startOrdinal p rounds N root k =
      (k.selectionQuery p rounds N root).map KeptVisitInput.ordinal := by
  simp only [startOrdinal, trailOwner, State.selectionQuery, Option.map_bind]
  rfl

/-- The inverse exposure stage runs the port check exactly when it is needed, and keeps the
check otherwise. -/
private theorem walkExposeInverseProc_run {S : Type} (a : WalkInverse K) (ok : Bool)
    (reply : Call Q K → S → StackReply B K × S) (s : S) :
    ((walkExposeInverseProc rowCall hcall rowReply hreply expose).script (a, ok)).run reply s =
      if inverseNeedsExposure a ok then
        (expose.script (readyPort a.query)).run (walkExposureOracle rowCall rowReply reply) s
      else (ok, s) := by
  dsimp only [walkExposeInverseProc]
  rw [Proc.script_map, Script.run_bind, Script.run_ret]
  dsimp only [Proc.guard, Proc.comap]
  split
  · rename_i hn
    obtain rfl : ok = true := by
      simp only [inverseNeedsExposure, Bool.and_eq_true] at hn
      exact hn.1
    rw [exposeOnStack_run]
    simp
  · simp [Script.run_ret]

/-- Under the exposure replies, the inverse exposure stage keeps the check and adds the start
exposure of a selected descriptor. -/
private theorem walkExposeInverse_run {C : Type}
    (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
    (a : WalkInverse K) (ok : Bool) (word x : ℕ) (memory : C)
    (hq : a.query = a.ready.selectionQuery p rounds N root)
    (h : WalkExposure p rounds N root exposed rowCall rowReply expose reply a.ready word x memory)
    (hquery : inverseNeedsExposure a ok = true →
      ∃ q, a.ready.selectionQuery p rounds N root = some q) :
    ((walkExposeInverseProc rowCall hcall rowReply hreply expose).script (a, ok)).run reply
        (word, x, memory) =
      (ok && (!(routeDescriptor a.expected).isSome || startExposed exposed a.ready x), word, x,
        memory) := by
  rw [walkExposeInverseProc_run]
  by_cases hn : inverseNeedsExposure a ok = true
  · obtain ⟨q, hq'⟩ := hquery hn
    simp only [inverseNeedsExposure, Bool.and_eq_true, List.isEmpty_iff] at hn
    obtain ⟨rfl, hr, hempty⟩ := hn
    rcases hk : a.ready with port | ⟨r, older⟩
    · have hq'' := hq'
      rw [hk] at hq''
      have runs := expose.runsTo_raw (q, q.ordinal) (walkExposureOracle rowCall rowReply reply)
        (word, x, memory)
      have hpass := (h port hk q hq').unique runs
      simp only [inverseNeedsExposure, hr, hk, State.records, List.isEmpty_nil, Bool.and_self,
        ↓reduceIte, readyPort, hq, hq'', Option.getD_some, Bool.not_true, Bool.false_or,
        startExposed, Bool.true_and]
      exact hpass.symm
    · rw [hk] at hempty
      simp [State.records] at hempty
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    rcases ok with _ | _
    · rfl
    · cases hr : (routeDescriptor a.expected).isSome
      · simp
      · rcases hk : a.ready with port | ⟨r', older⟩
        · simp [inverseNeedsExposure, hr, hk, State.records] at hn
        · simp [startExposed]

section InverseWalkRun

variable {C : Type} (reply : Call Q K → (ℕ × ℕ × C) → StackReply B K × ℕ × ℕ × C)
  (word : ℕ) (memory : C)
  (hmotion : ∀ q live, reply (.inr (.inl q)) live =
    sourceStackOracle (Q := Q) (B := B)
      (transitionReply (SourceTour.graph p rounds N root motion.left motion.back F input))
      (.inr (.inl q)) live)

include hmotion in
/-- The plain motion replies are the replies of the unrestricted guard. -/
private theorem walkMotionTrue (q : Query K) (live : ℕ × ℕ × C) :
    reply (.inr (.inl q)) live = sourceStackOracle (Q := Q) (B := B)
      (transitionReply ((SourceTour.graph p rounds N root motion.left motion.back F
        input).guardSteps fun _ => true)) (.inr (.inl q)) live := by
  rw [Tour.guardSteps_true]
  exact hmotion q live

include hmotion in
private theorem walkInverseNoop (x : ℕ) :
    (reply (sourceCall (.nop : Query K)) (word, x, memory)).2 = (word, x, memory) :=
  walkNoop reply _ (fun x => by simp [transitionReply_def]) hmotion word x memory

include hmotion in
private theorem walkRecover_entered (a : WalkInverse K) (r : SourceRecord K)
    (hr : a.record = some r) (y : ℕ) :
    ((walkRecoverProc (K := K) (eq := eq) (eb := eb)).script a).run reply (word, y, memory) =
      (recoverEntry p rounds N root (fun _ => true) motion a.ready r y).elim
        (false, word, y, memory) (fun x => (true, word, x, memory)) := by
  rw [walkRecoverProc_run]
  simp only [hr, Option.isSome_some, ↓reduceIte, WalkInverse.returnQuery, WalkInverse.entered,
    Option.getD_some]
  change ((Tour.answerNode (some (decodeMotion (reply
    (.inr (.inl (returnStackQuery r a.ready.records))) (word, y, memory)).1))).isSome,
    (reply (.inr (.inl (returnStackQuery r a.ready.records))) (word, y, memory)).2) = _
  rw [walkMotionTrue p rounds N root motion F input reply hmotion]
  simp only [sourceStackOracle, cursorOracle]
  rw [returnStack_reply p rounds N root motion.left motion.back F input (fun _ => true)]
  change (let result := recoverEntry p rounds N root (fun _ => true) motion a.ready r y
          let motion := result.elim (none, y) (fun x =>
            (some (.inr (source r a.ready.records)), x))
          let tagged := motion.map motionReply (word, ·, memory)
          ((Tour.answerNode (some (decodeMotion tagged.1))).isSome, tagged.2)) = _
  cases recoverEntry p rounds N root (fun _ => true) motion a.ready r y <;> rfl

include hmotion in
private theorem walkReplayEntry (a : WalkInverse K) (r : SourceRecord K)
    (hr : a.record = some r) (x y : ℕ)
    (h : recoverEntry p rounds N root (fun _ => true) motion a.ready r y = some x) :
    (reply (sourceCall a.entryQuery) (word, x, memory)).2 = (word, y, memory) := by
  obtain ⟨hmove, -⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨owner, hrep, hback⟩ := Option.bind_eq_some_iff.mp hmove
  have hfwd := (TerminalFrame.sourceEntry_eq_some_iff p rounds N r.terminal owner
    motion.left motion.back motion.left_eq_some_iff).mpr hback
  have entry := scopedEntry_reply p rounds N root motion.left motion.back F input (fun _ => true)
    r.terminal (a.ready.records.map SourceRecord.terminal) r.incoming x
  simp only [hrep, Option.bind_some, hfwd, Option.filter_some, ↓reduceIte,
    Option.any_some, beq_self_eq_true, Option.getD_some] at entry
  simp only [WalkInverse.entryQuery, WalkInverse.entered, hr, Option.getD_some]
  change (reply (.inr (.inl (scopedEntryQuery r.terminal
    (a.ready.records.map SourceRecord.terminal) r.incoming))) (word, x, memory)).2 = _
  rw [walkMotionTrue p rounds N root motion F input reply hmotion]
  change (word, (transitionReply ((SourceTour.graph p rounds N root motion.left motion.back
    F input).guardSteps fun _ => true)
    (scopedEntryQuery r.terminal (a.ready.records.map SourceRecord.terminal) r.incoming) x).2,
    memory) = _
  rw [congrArg Prod.snd entry]

private theorem walkBackwardProc_none_run {S : Type} (reply : Call Q K → S → StackReply B K × S)
    (s : S) :
    ((walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply expose).script none).run
      reply s = (none, s) := by
  dsimp only [walkBackwardProc]
  rw [Proc.run_guard]
  rfl

include hmotion in
/-- The inverse of a walk state: a guess of the selection is checked against the replayed start
ordinal without a call, and a guessed previous ordinal is accepted if the walk step at the live
cursor reproduces the observed position. No call moves the cursor. -/
theorem walkBackwardOnStack_walk_runsTo (k : State K) (lag o : ℕ) (i : WalkIndex K) (y : ℕ)
    (hlookup : ∀ a, walkInverseAt p rounds N root (.back (.walk k lag o) i) = some a →
      WalkLookup p rounds N root capacity keep rowCall rowReply reply a.ready a.lag word y
        memory) :
    let proc := walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose
    let par := walkInverseAt p rounds N root (.back (.walk k lag o) i)
    let out := walkResult y
      ((walkGraph p rounds N root capacity keep exposed motion F input).pre (y, .walk k lag o) i)
    proc.RunsTo par reply (proc.start par, none) (word, y, memory)
      (out.1, word, out.2, memory) := by
  intro proc par out
  have runs := (walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply
    expose).runsTo_raw
    par reply (word, y, memory)
  suffices hs : ((walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply
      expose).script par).run reply (word, y, memory) = (out.1, word, out.2, memory) by
    rw [hs] at runs
    exact runs
  rcases lag with _ | lag
  · rcases i with ⟨t, o'⟩ | (t | ⟨c, tok⟩)
    · rw [show par = none from rfl, walkBackwardProc_none_run]
      rfl
    · by_cases ht : t = index k
      · have hpar : par = some ⟨k, k.selectionQuery p rounds N root, 0, o, none, none⟩ := by
          simp [par, walkInverseAt, walkInverseSite, ht]
        rw [hpar, walkBackwardProc_start_run (m := m) p N capacity rowCall hcall rowReply hreply
          expose _ reply _ rfl]
        by_cases hq : (k.selectionQuery p rounds N root).map KeptVisitInput.ordinal = some o <;>
          simp [out, walkResult, walkGraph, walkPre, ht, startOrdinal_eq, hq]
      · have hpar : par = none := by simp [par, walkInverseAt, walkInverseSite, ht]
        rw [hpar, walkBackwardProc_none_run]
        simp [out, walkResult, walkGraph, walkPre, ht]
    · rw [show par = none from rfl, walkBackwardProc_none_run]
      rfl
  · rcases i with ⟨t, o'⟩ | i
    · by_cases ht : t = index k
      · let a : WalkInverse K :=
          ⟨k, k.selectionQuery p rounds N root, lag, o', some (.inl o), none⟩
        have hpar : par = some a := by simp [par, a, walkInverseAt, walkInverseSite, ht]
        have scan := walkScan_run p rounds N root capacity keep rowCall hcall rowReply hreply
          reply k lag o' word y memory (hlookup a hpar)
        have hrec : ((walkRecoverProc (K := K) (eq := eq) (eb := eb)).script a).run reply
            (word, y, memory) = (true, word, y, memory) := by
          rw [walkRecoverProc_run]
          rfl
        have noop := walkInverseNoop p rounds N root motion F input reply word memory
          hmotion y
        rw [hpar, walkBackwardProc_run (m := m) p N capacity rowCall hcall rowReply hreply expose a
          reply
          _ rfl true _ hrec noop]
        simp only [↓reduceIte]
        rw [show (a.query, a.lag, a.ordinal) = (k.selectionQuery p rounds N root, lag, o') from rfl,
          scan, noop, walkExposeInverseProc_run]
        have hn : ∀ ok, inverseNeedsExposure a ok = false := fun ok => by
          simp [inverseNeedsExposure, a, routeDescriptor]
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        rw [noop, walkFinishInverseProc_run]
        by_cases hr : walkRoute p rounds N root capacity keep k lag o' y = some (.inl o) <;>
          simp [a, out, walkResult, walkGraph, walkPre, ht, hr, walkChecks]
      · have hpar : par = none := by simp [par, walkInverseAt, walkInverseSite, ht]
        rw [hpar, walkBackwardProc_none_run]
        simp [out, walkResult, walkGraph, walkPre, ht]
    · rw [show par = none from rfl, walkBackwardProc_none_run]
      rfl

/-- The inverse of an entered selection: return through the saved port, then rerun the walk step
and the start exposure test at the recovered cursor. -/
private theorem walkGraph_pre_entered (k : State K) (r : SourceRecord K) (o y : ℕ) :
    (walkGraph p rounds N root capacity keep exposed motion F input).pre
      (y, .node (.select (.entered r k.records))) (.walk (index k) o) =
      (recoverEntry p rounds N root (fun _ => true) motion k r y).bind fun x =>
        if walkRoute p rounds N root capacity keep k r.terminal.groupLag o x =
              some (.inr r.terminal.descriptor) ∧
            exactLeaf p rounds N root k.records r.terminal = false ∧
            startExposed exposed k x = true
          then some (x, .walk k r.terminal.groupLag o) else none := by
  have hp : predecessor k.records (index k) = some k :=
    predecessor_eq_some_iff.mpr ⟨rfl, rfl⟩
  simp only [walkGraph, walkPre, hp, Option.bind_some, recoverEntry, trailOwner]
  cases hr : TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) with
  | none => rfl
  | some owner =>
    cases hback : r.terminal.sourceReturn p rounds N owner motion.back r.incoming y with
    | none => simp [hback]
    | some x => simp [hback, Option.filter_some]

include hmotion in
/-- The inverse of a selected record: undo the source move through the saved port, then rerun the
walk step at the recovered cursor; it must select the record's descriptor, which must be
recursive, and a record entered from a root port must pass that port's exposure test. A rejected
check replays the entry, restoring the queried cursor. -/
theorem walkBackwardOnStack_select_runsTo (s : State K) (i : WalkIndex K) (y : ℕ)
    (hlookup : ∀ a, walkInverseAt p rounds N root (.back (.node (.select s)) i) = some a →
      ∀ cursor, WalkLookup p rounds N root capacity keep rowCall rowReply reply a.ready a.lag word
        cursor memory)
    (hexpose : ∀ a, walkInverseAt p rounds N root (.back (.node (.select s)) i) = some a →
      ∀ cursor, WalkExposure p rounds N root exposed rowCall rowReply expose reply a.ready word
        cursor memory) :
    let proc := walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose
    let par := walkInverseAt p rounds N root (.back (.node (.select s)) i)
    let out := walkResult y
      ((walkGraph p rounds N root capacity keep exposed motion F input).pre
        (y, .node (.select s)) i)
    proc.RunsTo par reply (proc.start par, none) (word, y, memory)
      (out.1, word, out.2, memory) := by
  intro proc par out
  have runs := (walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply
    expose).runsTo_raw
    par reply (word, y, memory)
  suffices hs : ((walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply
      expose).script par).run reply (word, y, memory) = (out.1, word, out.2, memory) by
    rw [hs] at runs
    exact runs
  rcases s with port | ⟨r, older⟩
  · rw [show par = none by rcases i with ⟨_, _⟩ | _ <;> rfl, walkBackwardProc_none_run]
    rcases i with ⟨_, _⟩ | _ <;> rfl
  rcases i with ⟨t, o⟩ | i
  swap
  · rw [show par = none from rfl, walkBackwardProc_none_run]
    rfl
  cases hp : predecessor older t with
  | none =>
    have hpar : par = none := by simp [par, walkInverseAt, walkInverseSite, inverseTrialOf, hp]
    rw [hpar, walkBackwardProc_none_run]
    simp [out, walkResult, walkGraph, walkPre, hp]
  | some k =>
    obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
    let a : WalkInverse K := ⟨k, k.selectionQuery p rounds N root, r.terminal.groupLag, o,
      some (.inr r.terminal.descriptor), some r⟩
    have hpar : par = some a := by
      simp [par, a, walkInverseAt, walkInverseSite, inverseTrialOf, hp]
    have recover := walkRecover_entered (eq := eq) (eb := eb) p rounds N root motion F input
      reply word memory hmotion a r rfl y
    have edge := walkGraph_pre_entered p rounds N root capacity keep exposed motion F input k r o y
    rw [hpar]
    rcases hx : recoverEntry p rounds N root (fun _ => true) motion k r y with _ | x
    · have hrec : ((walkRecoverProc (K := K) (eq := eq) (eb := eb)).script a).run reply
          (word, y, memory) = (false, word, y, memory) := by
        simpa only [a, hx, Option.elim_none] using recover
      rw [walkBackwardProc_run (m := m) p N capacity rowCall hcall rowReply hreply expose a
        reply _ rfl
        false _ hrec (walkInverseNoop p rounds N root motion F input reply word memory
          hmotion y)]
      simp [out, edge, hx, walkResult]
    · have hrec : ((walkRecoverProc (K := K) (eq := eq) (eb := eb)).script a).run reply
          (word, y, memory) = (true, word, x, memory) := by
        simpa only [a, hx, Option.elim_some] using recover
      have noop := walkInverseNoop p rounds N root motion F input reply word memory
        hmotion x
      have scan := walkScan_run p rounds N root capacity keep rowCall hcall rowReply hreply
        reply k r.terminal.groupLag o word x memory (hlookup a hpar x)
      have replay := walkReplayEntry p rounds N root motion F input reply word memory
        hmotion a r rfl x y hx
      rw [walkBackwardProc_run (m := m) p N capacity rowCall hcall rowReply hreply expose a
        reply _ rfl
        true _ hrec noop]
      simp only [↓reduceIte]
      rw [show (a.query, a.lag, a.ordinal) =
          (k.selectionQuery p rounds N root, r.terminal.groupLag, o) from rfl, scan, noop]
      set route := walkRoute p rounds N root capacity keep k r.terminal.groupLag o x with hroute'
      have hquery : inverseNeedsExposure a (walkChecks (m := m) a route) = true →
          ∃ q, a.ready.selectionQuery p rounds N root = some q := fun hn => by
        have hc : walkChecks (m := m) a route = true := by
          simp only [inverseNeedsExposure, Bool.and_eq_true] at hn
          exact hn.1
        have hr : route = some (.inr r.terminal.descriptor) := by
          simp only [walkChecks, a, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1
        exact selectionQuery_of_walkRoute p rounds N root capacity keep hr
      have stage := walkExposeInverse_run p rounds N root exposed rowCall hcall rowReply hreply
        expose reply a (walkChecks (m := m) a route) word x memory rfl (hexpose a hpar x) hquery
      rw [stage, noop, walkFinishInverseProc_run]
      have hrec : a.record.isSome = true := rfl
      have hd : (routeDescriptor a.expected).isSome = true := rfl
      simp only [hrec, hd, Bool.not_true, Bool.false_or]
      by_cases hroute : route = some (.inr r.terminal.descriptor)
      · have valid := walkRoute_validCompletion p rounds N root capacity keep hroute
        cases hk : DescriptorTerminal.kindAt m r.terminal.descriptor with
        | none =>
          have hc : walkChecks (m := m) a (some (.inr r.terminal.descriptor)) = false := by
            simp [walkChecks, a, hk]
          rw [hroute, hc]
          simp only [a, Bool.false_and, Bool.not_false, Bool.and_self,
            ↓reduceIte] at replay ⊢
          rw [replay]
          simp [out, edge, hx, walkResult, exactLeaf, hk, valid]
        | some kind =>
          have hc : walkChecks (m := m) a (some (.inr r.terminal.descriptor)) = true := by
            simp [walkChecks, a, hk]
          rw [hroute, hc]
          by_cases hg : startExposed exposed k x = true
          · have hg' : startExposed exposed a.ready x = true := hg
            simp only [hg', Bool.and_self, ↓reduceIte]
            simp [a, out, edge, hx, walkResult, hroute, exactLeaf, hk, hg, route]
          · have hg' : startExposed exposed a.ready x = false := by simpa using hg
            simp only [hg', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            simp only [a] at replay
            simp only [a, Bool.not_false, Bool.and_self, ↓reduceIte]
            rw [replay]
            simp [out, edge, hx, walkResult, hroute, exactLeaf, hk, hg, route]
      · have hc : walkChecks (m := m) a route = false := by
          simp [walkChecks, a, hroute]
        rw [hc]
        simp only [a, Bool.false_and, Bool.not_false, Bool.and_self,
          ↓reduceIte] at replay ⊢
        rw [replay]
        simp [out, edge, hx, walkResult, hroute, route]

include hmotion in
/-- The inverse of an exact leaf: rerun the walk step at the live cursor; it must select the
leaf, which must be exact, and a leaf selected at a root port must pass that port's exposure
test. No call moves the cursor. -/
theorem walkBackwardOnStack_exact_runsTo (records : List (SourceRecord K)) (leaf : TerminalFrame)
    (i : WalkIndex K) (y : ℕ)
    (hlookup : ∀ a, walkInverseAt p rounds N root (.back (.node (.exact records leaf)) i) =
        some a →
      WalkLookup p rounds N root capacity keep rowCall rowReply reply a.ready a.lag word y
        memory)
    (hexpose : ∀ a, walkInverseAt p rounds N root (.back (.node (.exact records leaf)) i) =
        some a →
      WalkExposure p rounds N root exposed rowCall rowReply expose reply a.ready word y memory) :
    let proc := walkBackwardOnStack (m := m) (K := K) p N capacity rowCall hcall rowReply hreply
      expose
    let par := walkInverseAt p rounds N root (.back (.node (.exact records leaf)) i)
    let out := walkResult y
      ((walkGraph p rounds N root capacity keep exposed motion F input).pre
        (y, .node (.exact records leaf)) i)
    proc.RunsTo par reply (proc.start par, none) (word, y, memory)
      (out.1, word, out.2, memory) := by
  intro proc par out
  have runs := (walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply
    expose).runsTo_raw
    par reply (word, y, memory)
  suffices hs : ((walkBackwardProc (m := m) p N capacity rowCall hcall rowReply hreply
      expose).script par).run reply (word, y, memory) = (out.1, word, out.2, memory) by
    rw [hs] at runs
    exact runs
  rcases i with ⟨t, o⟩ | i
  swap
  · rw [show par = none from rfl, walkBackwardProc_none_run]
    rfl
  cases hp : predecessor records t with
  | none =>
    have hpar : par = none := by simp [par, walkInverseAt, walkInverseSite, inverseTrialOf, hp]
    rw [hpar, walkBackwardProc_none_run]
    simp [out, walkResult, walkGraph, walkPre, hp]
  | some k =>
    have hpk := hp
    obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
    let a : WalkInverse K := ⟨k, k.selectionQuery p rounds N root, leaf.groupLag, o,
      some (.inr leaf.descriptor), none⟩
    have hpar : par = some a := by
      simp [par, a, walkInverseAt, walkInverseSite, inverseTrialOf, hpk]
    have hrec : ((walkRecoverProc (K := K) (eq := eq) (eb := eb)).script a).run reply
        (word, y, memory) = (true, word, y, memory) := by
      rw [walkRecoverProc_run]
      rfl
    have noop := walkInverseNoop p rounds N root motion F input reply word memory
      hmotion y
    have scan := walkScan_run p rounds N root capacity keep rowCall hcall rowReply hreply
      reply k leaf.groupLag o word y memory (hlookup a hpar)
    rw [hpar, walkBackwardProc_run (m := m) p N capacity rowCall hcall rowReply hreply expose a
        reply _ rfl
      true _ hrec noop]
    simp only [↓reduceIte]
    rw [show (a.query, a.lag, a.ordinal) = (k.selectionQuery p rounds N root, leaf.groupLag, o)
        from rfl, scan, noop]
    set route := walkRoute p rounds N root capacity keep k leaf.groupLag o y with hroute'
    have hquery : inverseNeedsExposure a (walkChecks (m := m) a route) = true →
        ∃ q, a.ready.selectionQuery p rounds N root = some q := fun hn => by
      have hc : walkChecks (m := m) a route = true := by
        simp only [inverseNeedsExposure, Bool.and_eq_true] at hn
        exact hn.1
      have hr : route = some (.inr leaf.descriptor) := by
        simp only [walkChecks, a, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1
      exact selectionQuery_of_walkRoute p rounds N root capacity keep hr
    have stage := walkExposeInverse_run p rounds N root exposed rowCall hcall rowReply hreply
      expose reply a (walkChecks (m := m) a route) word y memory rfl (hexpose a hpar) hquery
    rw [stage, noop, walkFinishInverseProc_run]
    have hd : (routeDescriptor a.expected).isSome = true := rfl
    have hrec : a.record.isSome = false := rfl
    simp only [hd, hrec, Bool.not_true, Bool.false_or, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    by_cases hroute : route = some (.inr leaf.descriptor)
    · have valid := walkRoute_validCompletion p rounds N root capacity keep hroute
      cases hk : DescriptorTerminal.kindAt m leaf.descriptor with
      | none =>
        have hc : walkChecks (m := m) a (some (.inr leaf.descriptor)) = true := by
          simp [walkChecks, a, hk]
        rw [hroute, hc]
        by_cases hg : startExposed exposed k y = true
        · have hg' : startExposed exposed a.ready y = true := hg
          simp [hg', a, out, walkResult, walkGraph, walkPre, hpk, hroute, exactLeaf, hk, valid,
            route]
        · have hg' : startExposed exposed a.ready y = false := by simpa using hg
          simp [hg', a, out, walkResult, walkGraph, walkPre, hpk, hroute, exactLeaf, hk, valid,
            route]
      | some kind =>
        have hc : walkChecks (m := m) a (some (.inr leaf.descriptor)) = false := by
          simp [walkChecks, a, hk]
        rw [hroute, hc]
        simp [a, out, walkResult, walkGraph, walkPre, hpk, exactLeaf, hk]
    · have hc : walkChecks (m := m) a route = false := by
        simp [walkChecks, a, hroute]
      rw [hc]
      simp [a, out, walkResult, walkGraph, walkPre, hpk, hroute, route]

end InverseWalkRun

end WalkScan

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
