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
of `terminalGraph`.

## Main results

* `walkGraph_sound`: the walk contour is a sound predecessor tour on legal states.
* `walkGraph_complete_below`: an explicit predecessor height of every completion state.
* `walkGraph_hasBelow`: every state has a finite predecessor height.
* `walkAct_inSpace`, `walkAct_eq`: the native view of the walk contour enumerates its numbered
  candidates in linear workspace and agrees with the tour controller; `walkRawProc` is the
  resulting contour procedure.
* `walkScanProc_run`, `walkScanProc_saves`: one walk step on the common stack returns the
  scanned group's `keptRouteAt` and suspends within that group's slack.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
namespace ActiveTrail

open Cslib.Complexity Cslib.RowCompression Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ContributionStack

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

section View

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
      (walkGraph p rounds N root capacity keep accept motion F input).toControl.act cap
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

end WalkScan

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
