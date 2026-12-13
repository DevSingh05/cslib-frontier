/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour
-- The bounds unfold the private walk steps, owners and lag lemmas of the walk contour.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour
-- The bounds reuse the private terminal heights, register charges and local leaf of the tour.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The bounds read the private replay charges of the forward stack.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

/-!
# Termination and frame bounds of the walk contour

Every walk-contour state reaches a halt: a selection's walk climbs at most `walkLagBound`
groups before it enters a record, which spends row clock. A legal walk-contour frame fits in the
root clock: a walk ordinal and every walk guess is a candidate position of a replayed row, whose
binary width is linear in the slack of its group and so in the row's clock.

## Main results

* `walkGraph_halts`: every state of the walk contour reaches a halted state.
* `walkRegister_charge`: a legal walk-contour state and its candidates fit in the root clock.
* `walkFrame_charge`, `walkSaved_charge`: the same for a suspended contour frame and its request.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
namespace ActiveTrail

open Cslib.Complexity Cslib.RowCompression Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ContributionStack

variable {m K : ℕ}

variable (p : EstimatorParams) (rounds N : ℕ) (root : Context m) (capacity : ℕ)
  (keep : Context m → ℕ → ℕ → ℕ → Bool) (accept : ℕ × Node K → Bool)
  (motion : PairedRowMotion m K) {α : Type} {e : α ↪ List Bool}
  (F : PairedTimeLayerFamily e) (input : α)

section Halts

/-- A height that every walk-contour edge lowers: terminal heights scaled by the walk length,
with a walk state just below its selection by its lag. -/
private def walkHeight : WalkState K → ℕ
  | .walk k lag _ =>
    (walkLagBound p rounds N root + 2) * terminalHeight p rounds N root (.select k) - 1 - lag
  | .node s => (walkLagBound p rounds N root + 2) * terminalHeight p rounds N root s

private theorem walkHeight_drop {start next : ℕ × WalkState K}
    (edge : (walkGraph p rounds N root capacity keep accept motion F input).step start =
      some next) :
    walkHeight p rounds N root next.2 < walkHeight p rounds N root start.2 := by
  let L := walkLagBound p rounds N root
  rcases start with ⟨x, ⟨k, lag, o⟩ | s⟩
  · let T := terminalHeight p rounds N root (.select k)
    have hT : 3 ≤ T := by simp only [T, terminalHeight]; omega
    have hLT : (L + 2) * 3 ≤ (L + 2) * T := Nat.mul_le_mul_left _ hT
    change (walkRoute p rounds N root capacity keep k lag o x).bind _ = some next at edge
    obtain ⟨r, hr, edge⟩ := Option.bind_eq_some_iff.mp edge
    have hlag := walkRoute_lag_le p rounds N root capacity keep hr
    change _ < (L + 2) * T - 1 - lag
    rcases r with c | i
    · cases edge
      have hl := (walkRoute_old p rounds N root capacity keep hr).1
      change (L + 2) * T - 1 - (lag + 1) < _
      omega
    · change enterLeaf p rounds N root accept motion k ⟨lag, i⟩ x = some next at edge
      unfold enterLeaf at edge
      split at edge
      · cases edge
        have split : (L + 2) * T = (L + 2) * (2 * k.records.length + 2) + (L + 2) *
            (4 * TerminalFrame.stackClock p rounds N root (k.records.map SourceRecord.terminal)
              + 1) := by
          simp only [T, terminalHeight, ← Nat.mul_add]
          congr 1
          omega
        have extra : L + 2 ≤ (L + 2) *
            (4 * TerminalFrame.stackClock p rounds N root (k.records.map SourceRecord.terminal)
              + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        change (L + 2) * (2 * k.records.length + 2) < _
        omega
      · obtain ⟨owner, hown, edge⟩ := Option.bind_eq_some_iff.mp edge
        obtain ⟨⟨token, z⟩, hmove, edge⟩ := Option.bind_eq_some_iff.mp edge
        split at edge
        · cases edge
          obtain ⟨_, call, _, _, read, _⟩ := TerminalFrame.sourceEntry_child p rounds N hmove
          have drop := TerminalFrame.stackClock_cons_lt p rounds N root hown read
          let T' := terminalHeight p rounds N root
            (.select (.entered ⟨⟨lag, i⟩, token⟩ k.records))
          have hT' : T' + 2 ≤ T := by
            simp only [T', T, terminalHeight, State.records, List.map_cons, List.length_cons]
              at drop ⊢
            omega
          have pay := Nat.mul_le_mul_left (L + 2) hT'
          rw [Nat.mul_add] at pay
          change (L + 2) * T' < _
          omega
        · cases edge
  · by_cases hsel : ∃ k, s = .select k
    · obtain ⟨k, rfl⟩ := hsel
      change (startOrdinal p rounds N root k).map _ = some next at edge
      obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp edge
      have hT : 3 ≤ terminalHeight p rounds N root (.select k) := by
        simp only [terminalHeight]; omega
      have hLT := Nat.mul_le_mul_left (L + 2) hT
      change (L + 2) * _ - 1 - 0 < (L + 2) * _
      omega
    · have hs : walkStep p rounds N root capacity keep accept motion F input (x, .node s) =
          some next := edge
      rw [walkStep_node p rounds N root capacity keep accept motion F input
        (fun t h => hsel ⟨t, h⟩)] at hs
      obtain ⟨⟨y, t⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp hs
      have drop := terminalHeight_drop p rounds N root (fun _ _ => none) accept motion F input hy
      exact Nat.mul_lt_mul_of_pos_left drop (Nat.succ_pos _)

/-- Every walk-contour state reaches a halt. A walk climbs boundedly many groups, recursive
entry spends row clock, and later phases consume the saved trail. -/
theorem walkGraph_halts (start : ℕ × WalkState K) :
    let g := walkGraph p rounds N root capacity keep accept motion F input
    ∃ sink, g.Reach start sink ∧ g.step sink = none := by
  intro g
  generalize he : walkHeight p rounds N root start.2 = n
  induction n using Nat.strong_induction_on generalizing start with
  | ind n ih =>
    cases h : g.step start with
    | none => exact ⟨start, .refl, h⟩
    | some next =>
      have drop := walkHeight_drop p rounds N root capacity keep accept motion F input h
      rw [he] at drop
      obtain ⟨sink, reaches, halt⟩ := ih _ drop next rfl
      exact ⟨sink, Relation.ReflTransGen.head h reaches, halt⟩

/-- Root selections are legal starts. -/
theorem walkLegal_start (ports : ℕ) (port : Fin K) :
    WalkLegal p rounds N root capacity ports (.node (.select (.start port))) :=
  terminalLegal_start p rounds N root ports port

/-- The empty completion stack is the legal sink. -/
theorem walkLegal_complete_nil (ports : ℕ) :
    WalkLegal (K := K) p rounds N root capacity ports (.node (.complete [])) :=
  terminalLegal_complete_nil p rounds N root ports

end Halts

section Charge

/-- The root clock is the root row's budget. -/
private theorem stackClock_nil_eq :
    TerminalFrame.stackClock p rounds N root [] = (root.query.getD ⟨0, 0, 0⟩).budget := by
  unfold TerminalFrame.stackClock TerminalFrame.stackQuery
  change ((root.query.map KeptVisitInput.budget).getD 0) = _
  cases root.query <;> rfl

/-- A position at most the candidate count of a list of a replayed row has binary width linear
in the root clock. -/
private theorem walkBound_bits : ∃ C : ℕ, ∀ {root : Context m}
    {records : List (SourceRecord K)} {lag o : ℕ}, root.ValidGroup →
    TerminalFrame.Replays p rounds N root (records.map SourceRecord.terminal) →
    o ≤ walkBound p rounds N root capacity records lag →
    (encNat o).length ≤ C * (TerminalFrame.stackClock p rounds N root [] + 1) := by
  obtain ⟨C, hC⟩ := length_encNat_le_of_le_descriptorCandidateCount m p.walk capacity N
  obtain ⟨R, hR⟩ := TerminalFrame.replay_charge (m := m) p rounds N
  refine ⟨C + 1, fun {root records lag o} hg ⟨owner, hown⟩ ho => ?_⟩
  obtain ⟨hgroup, hle, -⟩ := hR hg hown
  rw [stackClock_nil_eq]
  unfold walkBound trailOwner at ho
  rw [hown, Option.bind_some] at ho
  cases hq : owner.query with
  | none =>
    rw [hq, Option.elim_none, Nat.le_zero] at ho
    subst o
    have : (encNat 0).length ≤ 1 := by simp [encNat]
    have : 1 ≤ (C + 1) * ((root.query.getD ⟨0, 0, 0⟩).budget + 1) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    omega
  | some q =>
    rw [hq, Option.elim_some] at ho
    obtain ⟨row, hrow, rfl⟩ := Context.row_of_query hq
    have hj : row.query.producingGroup - lag < groups row.query.budget :=
      lt_of_le_of_lt (Nat.sub_le _ _) ((Context.validGroup_iff_of_row hrow).mp hgroup)
    have bits := hC hj ho
    have slack := dyadicSlack_groups_le row.query.budget (row.query.producingGroup - lag)
    rw [hq, Option.getD_some] at hle
    have step : C * dyadicSlack (groups row.query.budget) (row.query.producingGroup - lag) ≤
        C * ((root.query.getD ⟨0, 0, 0⟩).budget + 1) :=
      Nat.mul_le_mul_left C (slack.trans (Nat.add_le_add_right hle 1))
    have grow : C * ((root.query.getD ⟨0, 0, 0⟩).budget + 1) ≤
        (C + 1) * ((root.query.getD ⟨0, 0, 0⟩).budget + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ C)
    omega

/-- The ordinal a selection starts from is a root port or the ordinal of an entered row. -/
private theorem startOrdinal_le (hN : 0 < N) {k : State K} {o : ℕ}
    (h : startOrdinal p rounds N root k = some o) : o ≤ max K N := by
  obtain ⟨owner, hown, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  cases k with
  | start port =>
    rw [State.selectionContext, Context.query_withOrdinal] at hq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact port.isLt.le.trans (Nat.le_max_left ..)
  | entered r older =>
    exact (TerminalFrame.replay_ordinal_lt p rounds N hN hown hq).le.trans (Nat.le_max_right ..)

/-- A replayed trail replays without its innermost record. -/
private theorem replays_tail {r : SourceRecord K} {older : List (SourceRecord K)}
    (h : TerminalFrame.Replays p rounds N root ((r :: older).map SourceRecord.terminal)) :
    TerminalFrame.Replays p rounds N root (older.map SourceRecord.terminal) := by
  obtain ⟨owner, h⟩ := h
  change TerminalFrame.replayStep p rounds N r.terminal
    (TerminalFrame.replay p rounds N root (older.map SourceRecord.terminal)) = some owner at h
  obtain ⟨parent, hp, -⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨parent, hp⟩

/-- A lag within `walkLagBound` has binary width at most the root clock plus two. -/
private theorem walkLag_bits {lag : ℕ} (hg : root.ValidGroup)
    (h : lag ≤ walkLagBound p rounds N root) :
    (encNat lag).length ≤ TerminalFrame.stackClock p rounds N root [] + 2 := by
  refine (length_encNat_le_self lag).trans (h.trans ?_)
  unfold walkLagBound
  rw [stackClock_nil_eq]
  cases hq : root.query with
  | none => simp
  | some q =>
    obtain ⟨row, hrow, rfl⟩ := Context.row_of_query hq
    have hgroup := (Context.validGroup_iff_of_row hrow).mp hg
    have hlog : groups row.query.budget ≤ row.query.budget + 1 := by
      simpa [groups] using Nat.log_le_self 2 row.query.budget
    simp only [Option.getD_some]
    omega

/-- A legal walk-contour state and each of its candidates fit in the root clock: walk ordinals
and guesses are candidate positions of the replayed row, and the other states are bounded as in
the terminal contour. -/
theorem walkRegister_charge (K ports : ℕ) (hN : 0 < N) :
    ∃ C : ℕ, ∀ {root : Context m} {s : WalkState K}, root.ValidGroup →
      WalkLegal p rounds N root capacity ports s →
      let cap := C * (TerminalFrame.stackClock p rounds N root [] + 1)
      (encWalkState K s).length ≤ cap ∧
        ∀ i ∈ (walkControl p rounds N root capacity ports).cands s,
          (encWalkIndex K i).length ≤ cap := by
  obtain ⟨A, hA⟩ := terminalRegister_charge (m := m) p rounds N K ports
  obtain ⟨B, hB⟩ := walkBound_bits (K := K) p rounds N capacity
  let fixed := 4 * (encNat (max K N)).length + 8 * K + 40
  refine ⟨4 * A + 4 * B + fixed + 8, fun {root s} hg hs => ?_⟩
  generalize hW : TerminalFrame.stackClock p rounds N root [] + 1 = W
  have one : 1 ≤ W := hW ▸ Nat.succ_pos _
  have hfix : fixed ≤ fixed * W := Nat.le_mul_of_pos_right _ one
  have split : (4 * A + 4 * B + fixed + 8) * W = 4 * (A * W) + 4 * (B * W) + fixed * W + 8 * W :=
    by ring
  have bitsAt {records : List (SourceRecord K)} {lag o : ℕ}
      (hr : TerminalFrame.Replays p rounds N root (records.map SourceRecord.terminal))
      (ho : o ≤ walkBound p rounds N root capacity records lag) : (encNat o).length ≤ B * W :=
    hW ▸ hB hg hr ho
  change (encWalkState K s).length ≤ (4 * A + 4 * B + fixed + 8) * W ∧
    ∀ i ∈ walkCandidates p rounds N root capacity ports s,
      (encWalkIndex K i).length ≤ (4 * A + 4 * B + fixed + 8) * W
  rw [split]
  have guess {records : List (SourceRecord K)} {lag : ℕ} (hr : TerminalFrame.Replays p rounds N
      root (records.map SourceRecord.terminal)) {i : WalkIndex K}
      (hi : i ∈ walkTokens p rounds N root capacity records lag) :
      (encWalkIndex K i).length ≤ 4 * (B * W) + fixed := by
    obtain ⟨tok, o, rfl⟩ := walk_of_mem_walkTokens p rounds N root capacity hi
    have bits := bitsAt hr ((mem_walkTokens p rounds N root capacity).mp hi).2.le
    have ht := length_terminalToken_le tok
    simp only [encWalkIndex_length, encWalkIndex_tokens, encWalkIndexTokenEncoding,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
      Sum.elim_inl, length_encPair]
    omega
  rcases s with ⟨k, lag, o⟩ | s
  · obtain ⟨hr, hlag, hord⟩ := hs
    obtain ⟨hk, -⟩ := hA hg (show TerminalLegal p rounds N root ports (.select k) from hr)
    rw [hW] at hk
    have hstate : (encState K k).length ≤ (encTerminalState K (.select k)).length := by
      simp only [encTerminalState_length, encTerminalState_tokens,
        encTerminalStateTokenEncoding, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, length_encSum, Sum.elim_inl]
      omega
    have hl := walkLag_bits p rounds N root hg hlag
    rw [← Nat.add_sub_cancel (n := TerminalFrame.stackClock p rounds N root []) (m := 1), hW]
      at hl
    have ho : (encNat o).length ≤ B * W + (encNat (max K N)).length := by
      rcases hord with hs | hlt | ⟨l, -, hlt⟩
      · have := length_encNat_mono (startOrdinal_le p rounds N root hN hs)
        omega
      · have := bitsAt hr hlt.le
        omega
      · have := bitsAt hr hlt.le
        omega
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [encWalkState_length, encWalkState_tokens, encWalkStateTokenEncoding,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
        Sum.elim_inl, length_encPair]
      omega
    · rcases lag with _ | l
      · obtain rfl := List.mem_singleton.mp hi
        have hb := length_terminalIndex_select (index k)
        simp only [encWalkIndex_length, encWalkIndex_tokens, encWalkIndexTokenEncoding,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
          Sum.elim_inr]
        omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
        have bits := bitsAt hr (List.mem_range.mp hc).le
        have ht := length_terminalToken_le (index k)
        simp only [encWalkIndex_length, encWalkIndex_tokens, encWalkIndexTokenEncoding,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
          Sum.elim_inl, length_encPair]
        omega
  · obtain ⟨hk, hi⟩ := hA hg (show TerminalLegal p rounds N root ports s from hs)
    rw [hW] at hk hi
    refine ⟨?_, fun i hm => ?_⟩
    · simp only [encWalkState_length, encWalkState_tokens, encWalkStateTokenEncoding,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
        Sum.elim_inr]
      omega
    · rcases s with (port | ⟨r, older⟩) | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records
      · cases hm
      · have := guess (replays_tail p rounds N root hs) hm
        omega
      · have := guess (TerminalTour.replays_of_legal p rounds N root ports
          (k := .source (origin records leaf)) hs) hm
        omega
      all_goals
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        have hb := hi j hj
        simp only [encWalkIndex_length, encWalkIndex_tokens, encWalkIndexTokenEncoding,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
          Sum.elim_inr]
        omega

/-- A legal suspended walk-contour frame fits in the root clock and the binary counters for its
saturation cap. -/
theorem walkFrame_charge (K ports : ℕ) (hN : 0 < N) :
    ∃ C : ℕ, ∀ {root : Context m} {cap : ℕ} {f : Tour.Frame (WalkState K) (WalkIndex K)},
      root.ValidGroup →
      (walkControl p rounds N root capacity ports).Legal
        (WalkLegal p rounds N root capacity ports) cap f →
      (encWalkContour K f).length ≤ 22 + 4 * (encNat (cap + 1)).length +
        C * (TerminalFrame.stackClock p rounds N root [] + 1) := by
  obtain ⟨C, hC⟩ := walkRegister_charge p rounds N capacity K ports hN
  refine ⟨3 * C, fun {root cap f} hg hf => ?_⟩
  obtain ⟨hn, hi⟩ := hC hg hf.node
  have h := hf.length_encFrame_le (encWalkState K) (encWalkIndex K) _ _ hn hi
  change (encWalkContour K f).length ≤ _ at h
  rw [Nat.mul_assoc]
  omega

private theorem walkRequest_saved_length {ports cap W : ℕ}
    {f : Tour.Frame (WalkState K) (WalkIndex K)} {q : WalkRequest K}
    (h : (walkControl p rounds N root capacity ports).Saves
      (WalkLegal p rounds N root capacity ports) cap f q)
    (hn : (encWalkState K f.node).length ≤ W)
    (hi : ∀ i ∈ (walkControl p rounds N root capacity ports).cands f.node,
      (encWalkIndex K i).length ≤ W) :
    (encWalkRequest K q).length ≤ 6 * W + 7 := by
  rcases h.2 with he | ⟨i, hs, he⟩ | ⟨hs, he⟩
  · change q = .idle at he
    subst q
    simp only [encWalkRequest_length, encWalkRequest_tokens, encWalkRequestTokenEncoding,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
      Sum.elim_inl, encUnit, Cslib.Encoding.encSubsingleton_apply, List.length_nil]
    omega
  · change q = .back f.node i at he
    subst q
    have hb := hi i (h.1.sub i (.inr hs))
    simp only [encWalkRequest_length, encWalkRequest_tokens, encWalkRequestTokenEncoding,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
      Sum.elim_inr, length_encPair]
    omega
  · change q = .step f.node at he
    subst q
    simp only [encWalkRequest_length, encWalkRequest_tokens, encWalkRequestTokenEncoding,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_encSum,
      Sum.elim_inl, Sum.elim_inr]
    omega

/-- Charge a saved walk-contour frame and its outgoing request together. The backward case
carries both the active state and the current candidate. -/
theorem walkSaved_charge (K ports : ℕ) (hN : 0 < N) :
    ∃ C : ℕ, ∀ {root : Context m} {cap : ℕ}
      {f : Tour.Frame (WalkState K) (WalkIndex K)} {q : WalkRequest K},
      root.ValidGroup →
      (walkControl p rounds N root capacity ports).Saves
        (WalkLegal p rounds N root capacity ports) cap f q →
      (encWalkContour K f).length + (encWalkRequest K q).length ≤
        29 + 4 * (encNat (cap + 1)).length + C * (TerminalFrame.stackClock p rounds N root [] + 1)
      := by
  obtain ⟨C, hC⟩ := walkRegister_charge p rounds N capacity K ports hN
  refine ⟨9 * C, fun {root cap f q} hg h => ?_⟩
  obtain ⟨hn, hi⟩ := hC hg h.1.node
  have hf := h.1.length_encFrame_le (encWalkState K) (encWalkIndex K) _ _ hn hi
  change (encWalkContour K f).length ≤ _ at hf
  have hq := walkRequest_saved_length p rounds N root capacity h hn hi
  rw [Nat.mul_assoc]
  omega

end Charge

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
