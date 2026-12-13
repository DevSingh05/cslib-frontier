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
of `terminalGraph`.

## Main results

* `walkGraph_sound`: the walk contour is a sound predecessor tour on legal states.
* `walkGraph_complete_below`: an explicit predecessor height of every completion state.
* `walkGraph_hasBelow`: every state has a finite predecessor height.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
namespace ActiveTrail

open Cslib.Complexity Cslib.RowCompression Turing.MultiTapeTM

variable {m K : ℕ}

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

variable (p : EstimatorParams) (rounds N : ℕ) (root : Context m) (capacity : ℕ)
  (keep : Context m → ℕ → ℕ → ℕ → Bool) (accept : ℕ × Node K → Bool)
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

/-- All walk guesses at relative group `lag` for a ready state with these records. -/
private def walkTokens (records : List (SourceRecord K)) (lag : ℕ) : List (WalkIndex K) :=
  (selectCandidates records).flatMap fun t =>
    (List.range (walkBound p rounds N root capacity records lag)).map (.walk t)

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
  terminalGraph p rounds N root (fun _ _ => none) accept motion F input

/-- The record resolved by the walk becomes an exact leaf, or is entered through the guarded
source move from the replayed owner. -/
def enterLeaf (k : State K) (f : TerminalFrame) (x : ℕ) : Option (ℕ × WalkState K) :=
  if exactLeaf p rounds N root k.records f then some (x, .node (.exact k.records f)) else
    (trailOwner p rounds N root k.records).bind fun owner =>
      (f.sourceEntry p rounds N owner motion.left x).bind fun moved =>
        if accept (x, source ⟨f, moved.1⟩ k.records) then
          some (moved.2, .node (.select (.entered ⟨f, moved.1⟩ k.records)))
        else none

/-- The forward edges. A selection starts the walk, a walk state takes one single-group step,
and the remaining states move as in the terminal contour. -/
def walkStep : ℕ × WalkState K → Option (ℕ × WalkState K)
  | (x, .walk k lag o) =>
    (walkRoute p rounds N root capacity keep k lag o x).bind fun r =>
      r.elim (fun c => some (x, .walk k (lag + 1) c))
        (fun i => enterLeaf p rounds N root accept motion k ⟨lag, i⟩ x)
  | (x, .node (.select k)) =>
    (startOrdinal p rounds N root k).map fun o => (x, .walk k 0 o)
  | (x, .node k) =>
    ((baseGraph p rounds N root accept motion F input).step (x, k)).map (Prod.map id .node)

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
            exactLeaf p rounds N root older r.terminal = false ∧ accept (x, source r older) = true
          then some (x, .walk k r.terminal.groupLag o)
        else none
  | (y, .node (.exact records leaf)), .walk t o =>
    (predecessor records t).bind fun k =>
      if walkRoute p rounds N root capacity keep k leaf.groupLag o y =
            some (.inr leaf.descriptor) ∧ exactLeaf p rounds N root records leaf = true
        then some (y, .walk k leaf.groupLag o)
      else none
  | (y, .node (.arrived records leaf q)), .node i =>
    ((baseGraph p rounds N root accept motion F input).pre (y, .arrived records leaf q) i).map
      (Prod.map id .node)
  | (y, .node (.complete records)), .node i =>
    ((baseGraph p rounds N root accept motion F input).pre (y, .complete records) i).map
      (Prod.map id .node)
  | _, _ => none

/-- The terminal contour with the group walk. -/
def walkGraph :
    Tour ℕ (WalkState K) (WalkIndex K) (WalkRequest K) (Option (ℕ ⊕ WalkState K)) where
  toControl := walkControl p rounds N root capacity F.dIn
  step := walkStep p rounds N root capacity keep accept motion F input
  pre := walkPre p rounds N root capacity keep accept motion F input

/-- Walk states replay their ready state's trail; the other states are legal as in the terminal
contour. -/
def WalkLegal (ports : ℕ) : WalkState K → Prop
  | .walk k _ _ => TerminalFrame.Replays p rounds N root (k.records.map SourceRecord.terminal)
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

private theorem index_mem_select (k : State K) : index k ∈ selectCandidates k.records := by
  cases k <;> simp [index, selectCandidates, State.records]

private theorem mem_walkTokens {records : List (SourceRecord K)} {lag : ℕ}
    {t : Option (Fin K)} {o : ℕ} :
    WalkIndex.walk t o ∈ walkTokens p rounds N root capacity records lag ↔
      t ∈ selectCandidates records ∧ o < walkBound p rounds N root capacity records lag := by
  simp [walkTokens, List.mem_flatMap]

private theorem walk_of_mem_walkTokens {records : List (SourceRecord K)} {lag : ℕ}
    {i : WalkIndex K} (h : i ∈ walkTokens p rounds N root capacity records lag) :
    ∃ t o, i = .walk t o := by
  obtain ⟨t, _, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hi
  exact ⟨t, o, rfl⟩

private theorem walkTokens_nodup (records : List (SourceRecord K)) (lag : ℕ) :
    (walkTokens p rounds N root capacity records lag).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun t _ =>
    List.nodup_range.map (fun _ _ h => (WalkIndex.walk.inj h).2), ?_⟩
  apply (selectCandidates_nodup records).imp
  intro a b hab i ha hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, he⟩ := List.mem_map.mp hb
  exact hab (WalkIndex.walk.inj he).1.symm

/-- The terminal edges below a selection are those of the base contour. -/
private theorem walkStep_node {x : ℕ} {k : TerminalState K} (hk : ∀ s, k ≠ .select s) :
    walkStep p rounds N root capacity keep accept motion F input (x, .node k) =
      ((baseGraph p rounds N root accept motion F input).step (x, k)).map
        (Prod.map id .node) := by
  cases k with
  | select s => exact (hk s rfl).elim
  | _ => rfl

/-- A base step from an exact, arrived or completion state reaches an arrival or completion. -/
private theorem baseStep_shape {x : ℕ} {k : TerminalState K} {y : ℕ × TerminalState K}
    (hk : ∀ s, k ≠ .select s)
    (h : (baseGraph p rounds N root accept motion F input).step (x, k) = some y) :
    (∃ records, y.2 = .complete records) ∨ ∃ records leaf q, y.2 = .arrived records leaf q := by
  rcases k with s | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records
  · exact (hk s rfl).elim
  · obtain ⟨q, _, he⟩ := exact_step_shape p rounds N root (fun _ _ => none) accept motion F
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
    (h : (baseGraph p rounds N root accept motion F input).pre (y, k) i = some x) :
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
    (h : walkStep p rounds N root capacity keep accept motion F input (x, .node s) = some y) :
    WalkIndex.node (terminalIndex s) ∈ walkCandidates p rounds N root capacity F.dIn y.2 ∧
      walkPre p rounds N root capacity keep accept motion F input y (.node (terminalIndex s)) =
        some (x, .node s) := by
  rw [walkStep_node p rounds N root capacity keep accept motion F input hns] at h
  obtain ⟨⟨y1, y2⟩, hy', rfl⟩ := Option.map_eq_some_iff.mp h
  have old := terminal_pre_eq p rounds N root (fun _ _ => none) accept motion F input
    (x := (x, s)) (y := (y1, y2)) hx hy'
  have old1 : terminalIndex s ∈ terminalCandidates p rounds N root F.dIn y2 := old.1
  have old2 : (baseGraph p rounds N root accept motion F input).pre (y1, y2) (terminalIndex s) =
      some (x, s) := old.2
  rcases baseStep_shape p rounds N root accept motion F input hns hy' with
    ⟨records', he⟩ | ⟨records', leaf', q', he⟩
  · change y2 = _ at he
    subst he
    refine ⟨List.mem_map_of_mem old1, ?_⟩
    change Option.map (Prod.map id WalkState.node) ((baseGraph p rounds N root accept motion F
      input).pre (y1, .complete records') (terminalIndex s)) = some (x, .node s)
    rw [old2]
    rfl
  · change y2 = _ at he
    subst he
    refine ⟨List.mem_map_of_mem old1, ?_⟩
    change Option.map (Prod.map id WalkState.node) ((baseGraph p rounds N root accept motion F
      input).pre (y1, .arrived records' leaf' q') (terminalIndex s)) = some (x, .node s)
    rw [old2]
    rfl

private theorem walk_pre_eq {x y : ℕ × WalkState K}
    (hx : WalkLegal p rounds N root F.dIn x.2)
    (h : (walkGraph p rounds N root capacity keep accept motion F input).step x = some y) :
    let t := walkGraph p rounds N root capacity keep accept motion F input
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
    · change enterLeaf p rounds N root accept motion k ⟨lag, i⟩ x = some y at h
      unfold enterLeaf at h
      split at h
      · rename_i hexact
        cases h
        refine ⟨(mem_walkTokens p rounds N root capacity).mpr ⟨index_mem_select k, hlt⟩, ?_⟩
        have hp := (predecessor_eq_some_iff (k := k) (older := k.records)
          (i := index k)).mpr ⟨rfl, rfl⟩
        simp [t, walkGraph, walkControl, walkPre, walkIndex, hp, hr, hexact]
      · rename_i hexact
        obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨token, z⟩, hmove, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · rename_i hguard
          cases h
          refine ⟨(mem_walkTokens p rounds N root capacity).mpr
            ⟨index_mem_select k, hlt⟩, ?_⟩
          have hp := (predecessor_eq_some_iff (k := k) (older := k.records)
            (i := index k)).mpr ⟨rfl, rfl⟩
          have hback := (TerminalFrame.sourceEntry_eq_some_iff p rounds N ⟨lag, i⟩ owner
            motion.left motion.back motion.left_eq_some_iff).mp hmove
          simp only [Bool.not_eq_true] at hexact
          simp [t, walkGraph, walkControl, walkPre, walkIndex, hp, hown, hback, hr, hexact, hguard]
        · cases h
  · have hs : walkStep p rounds N root capacity keep accept motion F input (x, .node s) =
        some y := h
    cases s with
    | select k =>
      change (startOrdinal p rounds N root k).map _ = some y at h
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨List.mem_singleton_self _, by simp [t, walkGraph, walkControl, walkPre, walkIndex,
        terminalIndex, ho]⟩
    | exact records leaf | arrived records leaf q | complete records =>
      exact walk_pre_eq_node p rounds N root capacity keep accept motion F input
        (fun s h => by cases h) hx hs

/-- Below a selection, a predecessor of an arrival or completion is a base predecessor. -/
private theorem walkPre_node_eq {y : ℕ} {s : TerminalState K} {i : WalkIndex K}
    {x : ℕ × WalkState K}
    (hs : (∃ records, s = .complete records) ∨ ∃ records leaf q, s = .arrived records leaf q)
    (h : (walkGraph p rounds N root capacity keep accept motion F input).pre (y, .node s) i =
      some x) :
    ∃ i' x' s', i = .node i' ∧ x = (x', .node s') ∧
      (baseGraph p rounds N root accept motion F input).pre (y, s) i' = some (x', s') := by
  have h : walkPre p rounds N root capacity keep accept motion F input (y, .node s) i =
      some x := h
  rcases i with ⟨t, o⟩ | i'
  · rcases hs with ⟨records, rfl⟩ | ⟨records, leaf, q, rfl⟩ <;> cases h
  · have hm : ((baseGraph p rounds N root accept motion F input).pre (y, s) i').map
        (Prod.map id WalkState.node) = some x := by
      rcases hs with ⟨records, rfl⟩ | ⟨records, leaf, q, rfl⟩ <;> exact h
    obtain ⟨⟨x', s'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨i', x', s', rfl, rfl, hp⟩

private theorem walk_step_eq {x y : ℕ × WalkState K} {i : WalkIndex K}
    (hi : i ∈ (walkGraph p rounds N root capacity keep accept motion F input).cands y.2)
    (h : (walkGraph p rounds N root capacity keep accept motion F input).pre y i = some x) :
    let t := walkGraph p rounds N root capacity keep accept motion F input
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
        change enterLeaf p rounds N root accept motion k ⟨lag, d⟩ x' = _
        simp only [enterLeaf] at hexact ⊢
        simp [hexact, hown, hmove, hguard]
      · cases h
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor records t').bind _ = some x at h
      obtain ⟨k, hp, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hc
        obtain ⟨hroute, hexact⟩ := hc
        cases h
        obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
        refine ⟨?_, rfl⟩
        change (walkRoute p rounds N root capacity keep k lag o y).bind _ = _
        rw [hroute]
        change enterLeaf p rounds N root accept motion k ⟨lag, d⟩ y = _
        simp [enterLeaf, hexact]
      · cases h
    all_goals
      obtain ⟨i', hmem, rfl⟩ := List.mem_map.mp hi
      obtain ⟨_, x', s', he, rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep accept
        motion F input (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩) h
      cases he
      have old := terminal_step_eq p rounds N root (fun _ _ => none) accept motion F input
        (x := (x', s')) hmem hp
      have hns := basePre_shape p rounds N root accept motion F input
        (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩) hp
      refine ⟨?_, congrArg WalkIndex.node old.2⟩
      change walkStep p rounds N root capacity keep accept motion F input (x', .node s') = _
      rw [walkStep_node p rounds N root capacity keep accept motion F input hns]
      change ((baseGraph p rounds N root accept motion F input).step (x', s')).map _ = _
      rw [old.1]
      rfl

private theorem walk_pre_legal {x y : ℕ × WalkState K} {i : WalkIndex K}
    (hy : WalkLegal p rounds N root F.dIn y.2)
    (hi : i ∈ (walkGraph p rounds N root capacity keep accept motion F input).cands y.2)
    (h : (walkGraph p rounds N root capacity keep accept motion F input).pre y i = some x) :
    WalkLegal p rounds N root F.dIn x.2 := by
  have edge := walk_step_eq p rounds N root capacity keep accept motion F input hi h
  rcases y with ⟨y, ⟨k, _ | lag, c⟩ | s⟩
  · change i ∈ [WalkIndex.node (.select (index k))] at hi
    obtain rfl := List.mem_singleton.mp hi
    change (if index k = index k ∧ startOrdinal p rounds N root k = some c then
      some (y, WalkState.node (.select k)) else none) = some x at h
    split at h
    · cases h
      exact hy
    · cases h
  · change i ∈ (List.range _).map (WalkIndex.walk (index k)) at hi
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hi
    change (if index k = index k ∧ walkRoute p rounds N root capacity keep k lag o y =
      some (.inl c) then some (y, WalkState.walk k lag o) else none) = some x at h
    split at h
    · cases h
      exact hy
    · cases h
  · rcases s with (port | ⟨r, older⟩) | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records
    · cases hi
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor older t').bind _ = some x at h
      obtain ⟨k, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x', -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
        exact ⟨owner, hown⟩
      · cases h
    · obtain ⟨t', o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
      change (predecessor records t').bind _ = some x at h
      obtain ⟨k, hp, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        obtain ⟨rfl, rfl⟩ := predecessor_eq_some_iff.mp hp
        exact TerminalTour.replays_of_legal p rounds N root F.dIn
          (k := .source (origin k.records leaf)) hy
      · cases h
    all_goals
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
      obtain ⟨_, x', s', he, rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep accept
        motion F input (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩) h
      cases he
      exact ((terminalGraph_sound p rounds N root (fun _ _ => none) accept motion F input).pre_legal
        (y := (y, _)) (x := (x', s')) (by exact hy) trivial hi' hp).1

private theorem walk_step_legal {x y : ℕ × WalkState K}
    (hx : WalkLegal p rounds N root F.dIn x.2)
    (h : (walkGraph p rounds N root capacity keep accept motion F input).step x = some y) :
    WalkLegal p rounds N root F.dIn y.2 := by
  rcases x with ⟨x, ⟨k, lag, o⟩ | s⟩
  · change (walkRoute p rounds N root capacity keep k lag o x).bind _ = some y at h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    rcases r with c | i
    · cases h
      exact hx
    · change enterLeaf p rounds N root accept motion k ⟨lag, i⟩ x = some y at h
      unfold enterLeaf at h
      split at h
      · rename_i hexact
        cases h
        exact (TerminalTour.legal_source_iff_validCompletion p rounds N root F.dIn _).mpr
          (Bool.and_eq_true_iff.mp hexact).2
      · obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨token, z⟩, hmove, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
          obtain ⟨_, call, _, _, read, _⟩ := TerminalFrame.sourceEntry_child p rounds N hmove
          exact ⟨_, TerminalFrame.replay_cons_of_read p rounds N root hown read⟩
        · cases h
  · have hs : walkStep p rounds N root capacity keep accept motion F input (x, .node s) =
        some y := h
    cases s with
    | select k =>
      change (startOrdinal p rounds N root k).map _ = some y at hs
      obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact hx
    | exact | arrived | complete =>
      rw [walkStep_node p rounds N root capacity keep accept motion F input
        (fun s h => by cases h)] at hs
      obtain ⟨⟨y1, y2⟩, hy', rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ((terminalGraph_sound p rounds N root (fun _ _ => none) accept motion F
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
    (walkGraph p rounds N root capacity keep accept motion F input).Sound
      (WalkLegal p rounds N root F.dIn) (fun _ => True) where
  step_eq _ _ hi h := walk_step_eq p rounds N root capacity keep accept motion F input hi h
  pre_eq hx _ h := walk_pre_eq p rounds N root capacity keep accept motion F input hx h
  pre_legal hy _ hi h :=
    ⟨walk_pre_legal p rounds N root capacity keep accept motion F input hy hi h, trivial⟩
  step_legal hx _ h :=
    ⟨walk_step_legal p rounds N root capacity keep accept motion F input hx h, trivial⟩
  nodup := walkCandidates_nodup p rounds N root capacity F.dIn
  mark_cands := by
    rintro (_ | (⟨port⟩ | ⟨r, older⟩) | _ | _ | _) h <;> first | rfl | cases h

end Sound


section Below

/-- A bound on every group lag that a walk step accepts: the root clock, or the root row's
producing group. Child rows produce at most at the logarithm of their clock. -/
def walkLagBound : ℕ :=
  max (TerminalFrame.stackClock p rounds N root []) (root.query.getD ⟨0, 0, 0⟩).producingGroup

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

/-- Walk states unwind to their selection one group at a time. -/
private theorem walk_below_le {k : State K} {B : ℕ}
    (hk : ∀ x, (walkGraph p rounds N root capacity keep accept motion F input).Below B
      (x, .node (.select k))) (lag x o : ℕ) :
    (walkGraph p rounds N root capacity keep accept motion F input).Below (B + lag + 1)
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
    (walkGraph p rounds N root capacity keep accept motion F input).Below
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
        refine (walk_below_le p rounds N root capacity keep accept motion F input
          (fun x => ih k x hlen) _ _ _).mono _ ?_
        rw [Nat.mul_succ]
        omega
      · cases hz

/-- An exact leaf over `d` records has a predecessor height certificate of at most
`(walkLagBound + 2) * (d + 1) + 1`. -/
private theorem exact_below_le (x : ℕ) (records : List (SourceRecord K)) (leaf : TerminalFrame) :
    (walkGraph p rounds N root capacity keep accept motion F input).Below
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
    refine (walk_below_le p rounds N root capacity keep accept motion F input
      (fun x => select_below_le p rounds N root capacity keep accept motion F input k x)
      _ _ _).mono _ ?_
    rw [hrec, Nat.mul_succ]
    omega
  · cases hz

private theorem arrived_below_le (x : ℕ) (records : List (SourceRecord K)) (leaf : TerminalFrame)
    (q : ℕ) :
    (walkGraph p rounds N root capacity keep accept motion F input).Below
      ((walkLagBound p rounds N root + 2) * (records.length + 1) + 2)
      (x, .node (.arrived records leaf q)) := by
  refine Or.inr fun i hi z hz => ?_
  obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
  change i' ∈ [TerminalIndex.terminal .source none] at hi'
  obtain rfl := List.mem_singleton.mp hi'
  obtain ⟨_, x', s', he, rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep accept
    motion F input (.inr ⟨_, _, _, rfl⟩) hz
  cases he
  simp only [baseGraph, terminalGraph, terminalPre, Option.map_eq_some_iff] at hp
  obtain ⟨_, _, he⟩ := hp
  cases he
  exact exact_below_le p rounds N root capacity keep accept motion F input _ _ _

/-- An explicit predecessor height of a completion state. A completion inverse adds a record
only by spending row clock; an arrival inverts to an exact leaf over at most `stackClock []`
records, and each record unwinds through a group walk of at most `walkLagBound + 1` states. The
bound also covers isolated completion states. -/
theorem walkGraph_complete_below (x : ℕ) (records : List (SourceRecord K)) :
    (walkGraph p rounds N root capacity keep accept motion F input).Below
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
    obtain ⟨_, x', s', he', rfl, hp⟩ := walkPre_node_eq p rounds N root capacity keep accept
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
        refine (arrived_below_le p rounds N root capacity keep accept motion F input
          x records leaf q).mono _ ?_
        rw [hW]
        have := Nat.mul_le_mul_left W (Nat.add_le_add_right length 1)
        omega
      · cases hp

/-- Every node of the walk contour has a predecessor height certificate: inverse completions
spend row clock, an arrival inverts to an exact leaf, a selected record unwinds through its
group walk, and each such walk ends in a selection with one record fewer. -/
theorem walkGraph_hasBelow (node : ℕ × WalkState K) :
    ∃ h, (walkGraph p rounds N root capacity keep accept motion F input).Below h node := by
  rcases node with ⟨x, ⟨k, lag, o⟩ | (k | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records)⟩
  · exact ⟨_, walk_below_le p rounds N root capacity keep accept motion F input
      (fun x => select_below_le p rounds N root capacity keep accept motion F input k x) lag x o⟩
  · exact ⟨_, select_below_le p rounds N root capacity keep accept motion F input k x⟩
  · exact ⟨_, exact_below_le p rounds N root capacity keep accept motion F input x records leaf⟩
  · exact ⟨_, arrived_below_le p rounds N root capacity keep accept motion F input x records
      leaf q⟩
  · exact ⟨_, walkGraph_complete_below p rounds N root capacity keep accept motion F input x
      records⟩

end Below

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
