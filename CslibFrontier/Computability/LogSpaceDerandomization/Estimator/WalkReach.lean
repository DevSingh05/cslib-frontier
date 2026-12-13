/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkCharge
-- The simulation unfolds the private walk steps and trail owners of the walk contour.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour
-- The simulation unfolds the private terminal steps and exact selection of the source stack.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack

/-!
# Runs of the walk contour

The walk contour replaces the one-edge kept lookup of a selection by a walk of single-group
steps. Between terminal states its runs are those of the terminal contour whose selections
resolve with `keptResolve`: a walk reproduces `TerminalFrame.resolveKept` one group at a time,
and enters the resolved record as the terminal selection edge does, provided the kept contour's
source guard agrees with the walk's port exposure on every resolved entry (`EntryAgrees`).

## Main results

* `walkGraph_reach_node_iff`: the walk contour reaches one terminal state from another exactly
  when the kept terminal contour does.
* `walkGraph_resolvesOrigin_of_reach`, `walkGraph_reach_of_resolvesOrigin`: a completed walk
  contour from a root port is a kept descriptor descent, and conversely.
* `walkGraph_marks_accept`: the counted starts of the walk contour passed the outer guard.
* `retainedOrdinal_of_keptResolve_start`: the record a root port selects has that port as its
  retained ordinal.
* `entryAgrees_exposedSourceGuard`: the exposed-source guard agrees with a port exposure that
  matches it at the retained ordinal, when retention does not depend on the row's ordinal.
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
  (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K) {α : Type} {e : α ↪ List Bool}
  (F : PairedTimeLayerFamily e) (input : α)

/-- The kept lookup of a selection scope at a cursor, read with the scope's retention tests. -/
def keptResolve (scope : Context m) (x : ℕ) : Option TerminalFrame :=
  scope.query.bind fun q =>
    TerminalFrame.resolveKept m p.walk capacity N q.budget (keep scope x) q.producingGroup
      q.ordinal

/-- The terminal contour whose selections resolve with the kept lookup in a single edge. -/
abbrev keptGraph :=
  terminalGraph p rounds N root (keptResolve p N capacity keep) accept motion F input

/-- The guard of the kept contour agrees with the walk's start exposure at every entry that the
kept lookup selects: at a root port it is the exposure test of that port, and at a nested source
it passes. -/
def EntryAgrees : Prop :=
  ∀ (k : State K) (owner : Context m) (x : ℕ) (f : TerminalFrame) (t : Option (Fin K)),
    TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
    keptResolve p N capacity keep (k.selectionContext owner) x = some f →
    accept (x, atSource ⟨f :: k.records.map SourceRecord.terminal, ⟨0, 0⟩⟩ [t]) =
      startExposed exposed k x

section Simulation

/-- The kept lookup still pending at a walk state, with its group lag added. -/
private def walkResolve (k : State K) (lag o x : ℕ) : Option TerminalFrame :=
  (trailOwner p rounds N root k.records).bind fun owner =>
    let scope := k.selectionContext owner
    scope.query.bind fun q =>
      if lag ≤ q.producingGroup then
        (TerminalFrame.resolveKept m p.walk capacity N q.budget (keep scope x)
          (q.producingGroup - lag) o).map fun f => ⟨f.groupLag + lag, f.descriptor⟩
      else none

private theorem walkRoute_of_owner {k : State K} {owner : Context m} {q : KeptVisitInput}
    (ho : trailOwner p rounds N root k.records = some owner)
    (hq : (k.selectionContext owner).query = some q) (lag o x : ℕ) :
    walkRoute p rounds N root capacity keep k lag o x =
      if lag ≤ q.producingGroup then
        TerminalFrame.keptRouteAt m p.walk capacity N q.budget
          (keep (k.selectionContext owner) x) (q.producingGroup - lag) o
      else none := by
  simp only [walkRoute, ho, hq, Option.bind_some]

private theorem walkResolve_of_owner {k : State K} {owner : Context m} {q : KeptVisitInput}
    (ho : trailOwner p rounds N root k.records = some owner)
    (hq : (k.selectionContext owner).query = some q) (lag o x : ℕ) :
    walkResolve p rounds N root capacity keep k lag o x =
      if lag ≤ q.producingGroup then
        (TerminalFrame.resolveKept m p.walk capacity N q.budget
          (keep (k.selectionContext owner) x) (q.producingGroup - lag) o).map
            fun f => ⟨f.groupLag + lag, f.descriptor⟩
      else none := by
  simp only [walkResolve, ho, hq, Option.bind_some]

/-- The walk starts with the whole kept lookup of its selection pending. -/
private theorem walkResolve_start {k : State K} {o x : ℕ}
    (ho : startOrdinal p rounds N root k = some o) :
    walkResolve p rounds N root capacity keep k 0 o x =
      (trailOwner p rounds N root k.records).bind fun owner =>
        keptResolve p N capacity keep (k.selectionContext owner) x := by
  obtain ⟨owner, hown, hmap⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hmap
  rw [walkResolve_of_owner p rounds N root capacity keep hown hq]
  simp only [zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero, hown, Option.bind_some,
    keptResolve, hq]
  cases TerminalFrame.resolveKept m p.walk capacity N q.budget
    (keep (k.selectionContext owner) x) q.producingGroup q.ordinal <;> rfl

/-- An old position of group zero has no kept descriptor. -/
private theorem resolveKept_zero_old {M : ℕ} {test : ℕ → ℕ → Bool} {o c : ℕ}
    (h : TerminalFrame.keptRouteAt m p.walk capacity N M test 0 o = some (.inl c)) :
    TerminalFrame.resolveKept m p.walk capacity N M test 0 o = none := by
  rw [TerminalFrame.resolveKept, h]
  rfl

/-- An old position of a later group resolves one group earlier, one lag further back. -/
private theorem resolveKept_succ_old {M : ℕ} {test : ℕ → ℕ → Bool} {j o c : ℕ}
    (h : TerminalFrame.keptRouteAt m p.walk capacity N M test (j + 1) o = some (.inl c)) :
    TerminalFrame.resolveKept m p.walk capacity N M test (j + 1) o =
      (TerminalFrame.resolveKept m p.walk capacity N M test j c).map
        fun f => ⟨f.groupLag + 1, f.descriptor⟩ := by
  rw [TerminalFrame.resolveKept, h]
  rfl

/-- A descriptor position resolves to that descriptor of the group. -/
private theorem resolveKept_new {M : ℕ} {test : ℕ → ℕ → Bool} {j o i : ℕ}
    (h : TerminalFrame.keptRouteAt m p.walk capacity N M test j o = some (.inr i)) :
    TerminalFrame.resolveKept m p.walk capacity N M test j o = some ⟨0, i⟩ := by
  cases j <;> (rw [TerminalFrame.resolveKept, h]; rfl)

/-- A walk step on an old position leaves the pending lookup unchanged. -/
private theorem walkResolve_old {k : State K} {lag o c x : ℕ}
    (hr : walkRoute p rounds N root capacity keep k lag o x = some (.inl c)) :
    walkResolve p rounds N root capacity keep k (lag + 1) c x =
      walkResolve p rounds N root capacity keep k lag o x := by
  obtain ⟨owner, hown, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp hr
  rw [walkResolve_of_owner p rounds N root capacity keep hown hq,
    walkResolve_of_owner p rounds N root capacity keep hown hq]
  by_cases hlag : lag ≤ q.producingGroup
  · rw [ite_eq_left hlag] at hr
    rw [ite_eq_left hlag]
    obtain ⟨j, hj⟩ : ∃ j, q.producingGroup - lag = j := ⟨_, rfl⟩
    rw [hj] at hr ⊢
    cases j with
    | zero =>
      have hgt : ¬ lag + 1 ≤ q.producingGroup := by omega
      rw [ite_eq_right hgt, resolveKept_zero_old p N capacity hr]
      rfl
    | succ j =>
      have hle : lag + 1 ≤ q.producingGroup := by omega
      have hsub : q.producingGroup - (lag + 1) = j := by omega
      rw [ite_eq_left hle, hsub, resolveKept_succ_old p N capacity hr, Option.map_map]
      congr 1
      funext f
      simp only [Function.comp_apply, TerminalFrame.mk.injEq, and_true]
      omega
  · rw [ite_eq_right hlag] at hr
    cases hr

/-- A walk step on a descriptor resolves the pending lookup to that descriptor. -/
private theorem walkResolve_new {k : State K} {lag o i x : ℕ}
    (hr : walkRoute p rounds N root capacity keep k lag o x = some (.inr i)) :
    walkResolve p rounds N root capacity keep k lag o x = some ⟨lag, i⟩ := by
  obtain ⟨owner, hown, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp hr
  rw [walkResolve_of_owner p rounds N root capacity keep hown hq]
  by_cases hlag : lag ≤ q.producingGroup
  · rw [ite_eq_left hlag] at hr
    rw [ite_eq_left hlag, resolveKept_new p N capacity hr]
    simp only [Option.map_some, Nat.zero_add]
  · rw [ite_eq_right hlag] at hr
    cases hr

/-- A pending lookup that resolves is carried out by the walk: its steps reach the walk state
whose single-group step stops at the resolved descriptor. -/
private theorem walk_chain {k : State K} {owner : Context m} {q : KeptVisitInput} {x : ℕ}
    (ho : trailOwner p rounds N root k.records = some owner)
    (hq : (k.selectionContext owner).query = some q) :
    ∀ (j lag o : ℕ) (g : TerminalFrame), lag + j = q.producingGroup →
      TerminalFrame.resolveKept m p.walk capacity N q.budget (keep (k.selectionContext owner) x)
        j o = some g →
      ∃ o', (walkGraph p rounds N root capacity keep exposed motion F input).Reach
          (x, .walk k lag o) (x, .walk k (g.groupLag + lag) o') ∧
        walkRoute p rounds N root capacity keep k (g.groupLag + lag) o' x =
          some (.inr g.descriptor) := by
  intro j
  induction j with
  | zero =>
    intro lag o g hlag hg
    have hle : lag ≤ q.producingGroup := by omega
    have hsub : q.producingGroup - lag = 0 := by omega
    obtain ⟨r, hr, hg⟩ := Option.bind_eq_some_iff.mp hg
    rcases r with c | i
    · cases hg
    · cases hg
      refine ⟨o, ?_, ?_⟩
      · rw [Nat.zero_add]
        exact .refl
      · rw [Nat.zero_add, walkRoute_of_owner p rounds N root capacity keep ho hq, ite_eq_left hle,
          hsub, hr]
  | succ j ih =>
    intro lag o g hlag hg
    have hle : lag ≤ q.producingGroup := by omega
    have hsub : q.producingGroup - lag = j + 1 := by omega
    have route : walkRoute p rounds N root capacity keep k lag o x =
        TerminalFrame.keptRouteAt m p.walk capacity N q.budget
          (keep (k.selectionContext owner) x) (j + 1) o := by
      rw [walkRoute_of_owner p rounds N root capacity keep ho hq, ite_eq_left hle, hsub]
    obtain ⟨r, hr, hg⟩ := Option.bind_eq_some_iff.mp hg
    rcases r with c | i
    · obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨o', reach, stop⟩ := ih (lag + 1) c g' (by omega) hg'
      have edge : (walkGraph p rounds N root capacity keep exposed motion F input).step
          (x, .walk k lag o) = some (x, .walk k (lag + 1) c) := by
        change (walkRoute p rounds N root capacity keep k lag o x).bind _ = _
        rw [route, hr]
        rfl
      refine ⟨o', ?_, ?_⟩
      · rw [show g'.groupLag + 1 + lag = g'.groupLag + (lag + 1) by omega]
        exact Relation.ReflTransGen.head edge reach
      · rw [show g'.groupLag + 1 + lag = g'.groupLag + (lag + 1) by omega]
        exact stop
    · cases hg
      refine ⟨o, ?_, ?_⟩
      · rw [Nat.zero_add]
        exact .refl
      · rw [Nat.zero_add, route, hr]

/-- The terminal edges of the kept contour away from selections are those of the base contour. -/
private theorem keptStep_node {x : ℕ} {s : TerminalState K} (hs : ∀ t, s ≠ .select t) :
    (keptGraph p rounds N root capacity keep accept motion F input).step (x, s) =
      (baseGraph p rounds N root motion F input).step (x, s) := by
  rcases s with t | _ | _ | records
  · exact (hs t rfl).elim
  · rfl
  · rfl
  · cases records <;> rfl

/-- A kept selection that resolves to `f` takes the walk's entry edge at `f`. -/
private theorem keptStep_select
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    {x : ℕ} {k : State K} {f : TerminalFrame}
    (hf : (trailOwner p rounds N root k.records).bind
      (fun owner => keptResolve p N capacity keep (k.selectionContext owner) x) = some f) :
    ((keptGraph p rounds N root capacity keep accept motion F input).step (x, .select k)).map
        (Prod.map id .node) =
      enterLeaf p rounds N root exposed motion k f x := by
  obtain ⟨owner, hown, hsel⟩ := Option.bind_eq_some_iff.mp hf
  have hex : exactSelection p rounds N root (keptResolve p N capacity keep) k x =
      if exactLeaf p rounds N root k.records f then some f else none := by
    simp only [exactSelection, bind, hown, Option.bind_some, selected, hsel,
      exactLeaf]
    rfl
  unfold enterLeaf
  by_cases hleaf : exactLeaf p rounds N root k.records f = true
  · simp only [terminalGraph, terminalStep, hex, hleaf, ↓reduceIte, Option.elim_some,
      Option.map_some, Prod.map_apply, id_eq]
  · simp only [terminalGraph, terminalStep, hex, hleaf, Bool.false_eq_true, ↓reduceIte,
      Option.elim_none, Option.map_map, hown, Option.bind_some]
    change (step p rounds N root (keptResolve p N capacity keep) accept motion.left
      (x, k)).map _ = _
    simp only [step, bind, hown, Option.bind_some, selected, hsel]
    cases f.sourceEntry p rounds N owner motion.left x with
    | none => rfl
    | some moved =>
      have hag := agree k owner x f moved.1 hown hsel
      simp only [Option.bind_some, source, hag]
      split <;> rfl

/-- A kept selection that does not resolve has no edge. -/
private theorem keptStep_select_none {x : ℕ} {k : State K}
    (hf : (trailOwner p rounds N root k.records).bind
      (fun owner => keptResolve p N capacity keep (k.selectionContext owner) x) = none) :
    (keptGraph p rounds N root capacity keep accept motion F input).step (x, .select k) =
      none := by
  have hex : exactSelection p rounds N root (keptResolve p N capacity keep) k x = none := by
    cases hown : trailOwner p rounds N root k.records with
    | none =>
      simp only [exactSelection, bind]
      rw [show TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) =
        none from hown]
      rfl
    | some owner =>
      rw [hown, Option.bind_some] at hf
      simp only [exactSelection, bind]
      rw [show TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) =
        some owner from hown]
      simp only [Option.bind_some, selected, hf, Option.bind_none]
  simp only [terminalGraph, terminalStep, hex, Option.elim_none, Option.map_eq_none_iff]
  change step p rounds N root (keptResolve p N capacity keep) accept motion.left (x, k) = none
  simp only [step, bind]
  cases hown : TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) with
  | none => rfl
  | some owner =>
    have hf' : keptResolve p N capacity keep (k.selectionContext owner) x = none := by
      rw [show trailOwner p rounds N root k.records = some owner from hown,
        Option.bind_some] at hf
      exact hf
    simp only [Option.bind_some, selected, hf', Option.bind_none]

/-- A resolving kept lookup has a start ordinal. -/
private theorem startOrdinal_of_resolve {x : ℕ} {k : State K} {f : TerminalFrame}
    (hf : (trailOwner p rounds N root k.records).bind
      (fun owner => keptResolve p N capacity keep (k.selectionContext owner) x) = some f) :
    ∃ o, startOrdinal p rounds N root k = some o := by
  obtain ⟨owner, hown, hsel⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨q, hq, _⟩ := Option.bind_eq_some_iff.mp hsel
  exact ⟨q.ordinal, by simp only [startOrdinal, hown, Option.bind_some, hq, Option.map_some]⟩

/-- Each edge of the kept contour is a run of the walk contour between the same states. -/
private theorem walk_reach_of_keptStep
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    {u v : ℕ × TerminalState K}
    (edge : (keptGraph p rounds N root capacity keep accept motion F input).step u = some v) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (u.1, .node u.2) (v.1, .node v.2) := by
  rcases u with ⟨x, s⟩
  by_cases hs : ∃ t, s = .select t
  · obtain ⟨k, rfl⟩ := hs
    cases hf : (trailOwner p rounds N root k.records).bind
        (fun owner => keptResolve p N capacity keep (k.selectionContext owner) x) with
    | none =>
      rw [keptStep_select_none p rounds N root capacity keep accept motion F input hf] at edge
      cases edge
    | some f =>
      obtain ⟨o, ho⟩ := startOrdinal_of_resolve p rounds N root capacity keep hf
      obtain ⟨owner, hown, hsel⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨q, hq, hres⟩ := Option.bind_eq_some_iff.mp hsel
      have ho' : o = q.ordinal := by
        simp only [startOrdinal, hown, Option.bind_some, hq, Option.map_some,
          Option.some.injEq] at ho
        exact ho.symm
      subst ho'
      obtain ⟨o', walkTo, stop⟩ := walk_chain p rounds N root capacity keep exposed motion F input
        hown hq q.producingGroup 0 q.ordinal f (Nat.zero_add _) hres
      have enter := keptStep_select p rounds N root capacity keep accept exposed motion F input
        agree hf
      rw [edge] at enter
      have first : (walkGraph p rounds N root capacity keep exposed motion F input).step
          (x, .node (.select k)) = some (x, .walk k 0 q.ordinal) := by
        change (startOrdinal p rounds N root k).map _ = _
        rw [ho]
        rfl
      have last : (walkGraph p rounds N root capacity keep exposed motion F input).step
          (x, .walk k f.groupLag o') = some (v.1, .node v.2) := by
        rw [Nat.add_zero] at stop
        change (walkRoute p rounds N root capacity keep k f.groupLag o' x).bind _ = _
        rw [stop]
        exact enter.symm
      rw [Nat.add_zero] at walkTo
      exact Relation.ReflTransGen.head first (walkTo.tail last)
  · have hs' : ∀ t, s ≠ .select t := fun t h => hs ⟨t, h⟩
    rw [keptStep_node p rounds N root capacity keep accept motion F input hs'] at edge
    refine Relation.ReflTransGen.single ?_
    rw [show (walkGraph p rounds N root capacity keep exposed motion F input).step (x, .node s) =
      _ from walkStep_node p rounds N root capacity keep exposed motion F input hs', edge]
    rfl

/-- The walk contour simulates the kept contour on terminal states. -/
theorem walkGraph_reach_of_kept
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    {u v : ℕ × TerminalState K}
    (reaches : (keptGraph p rounds N root capacity keep accept motion F input).Reach u v) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (u.1, .node u.2) (v.1, .node v.2) := by
  induction reaches with
  | refl => exact .refl
  | tail _ edge ih =>
    exact ih.trans (walk_reach_of_keptStep p rounds N root capacity keep accept exposed motion F
      input agree edge)

/-- The projection of a walk-contour state reached from a terminal state: a walk state stands
for its selection, whose kept lookup is still pending. -/
private def Simulates (u : ℕ × TerminalState K) : ℕ × WalkState K → Prop
  | (y, .node t) => (keptGraph p rounds N root capacity keep accept motion F input).Reach u (y, t)
  | (y, .walk k lag o) =>
    (keptGraph p rounds N root capacity keep accept motion F input).Reach u (y, .select k) ∧
      ∃ o₀, startOrdinal p rounds N root k = some o₀ ∧
        walkResolve p rounds N root capacity keep k lag o y =
          walkResolve p rounds N root capacity keep k 0 o₀ y

private theorem simulates_step
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    {u : ℕ × TerminalState K} {v w : ℕ × WalkState K}
    (hv : Simulates p rounds N root capacity keep accept motion F input u v)
    (edge : (walkGraph p rounds N root capacity keep exposed motion F input).step v = some w) :
    Simulates p rounds N root capacity keep accept motion F input u w := by
  rcases v with ⟨y, ⟨k, lag, o⟩ | s⟩
  · obtain ⟨reach, o₀, ho₀, pending⟩ := hv
    change (walkRoute p rounds N root capacity keep k lag o y).bind _ = some w at edge
    obtain ⟨r, hr, edge⟩ := Option.bind_eq_some_iff.mp edge
    rcases r with c | i
    · cases edge
      refine ⟨reach, o₀, ho₀, ?_⟩
      rw [walkResolve_old p rounds N root capacity keep hr, pending]
    · have resolved := walkResolve_new p rounds N root capacity keep hr
      rw [pending, walkResolve_start p rounds N root capacity keep ho₀] at resolved
      have enter := keptStep_select p rounds N root capacity keep accept exposed motion F input
        agree (x := y) resolved
      change enterLeaf p rounds N root exposed motion k ⟨lag, i⟩ y = some w at edge
      rw [edge] at enter
      obtain ⟨⟨z, t⟩, step, rfl⟩ := Option.map_eq_some_iff.mp enter
      exact reach.tail step
  · by_cases hs : ∃ t, s = .select t
    · obtain ⟨k, rfl⟩ := hs
      change (startOrdinal p rounds N root k).map _ = some w at edge
      obtain ⟨o₀, ho₀, rfl⟩ := Option.map_eq_some_iff.mp edge
      exact ⟨hv, o₀, ho₀, rfl⟩
    · have hs' : ∀ t, s ≠ .select t := fun t h => hs ⟨t, h⟩
      rw [show (walkGraph p rounds N root capacity keep exposed motion F input).step (y, .node s) =
        _ from walkStep_node p rounds N root capacity keep exposed motion F input hs'] at edge
      obtain ⟨⟨z, t⟩, step, rfl⟩ := Option.map_eq_some_iff.mp edge
      rw [← keptStep_node p rounds N root capacity keep accept motion F input hs'] at step
      exact Relation.ReflTransGen.tail hv step

/-- The kept contour simulates the walk contour on terminal states. -/
theorem kept_reach_of_walkGraph
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    {x y : ℕ} {s t : TerminalState K}
    (reaches : (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node s) (y, .node t)) :
    (keptGraph p rounds N root capacity keep accept motion F input).Reach (x, s) (y, t) := by
  have sim : ∀ w, (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node s) w → Simulates p rounds N root capacity keep accept motion F input (x, s) w := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ edge ih =>
      exact simulates_step p rounds N root capacity keep accept exposed motion F input agree ih edge
  exact sim _ reaches

/-- **The walk contour runs as the kept contour.** Between terminal states the walk contour
reaches exactly what the terminal contour with kept selection reaches. -/
theorem walkGraph_reach_node_iff
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    {x y : ℕ} {s t : TerminalState K} :
    (walkGraph p rounds N root capacity keep exposed motion F input).Reach
        (x, .node s) (y, .node t) ↔
      (keptGraph p rounds N root capacity keep accept motion F input).Reach (x, s) (y, t) :=
  ⟨kept_reach_of_walkGraph p rounds N root capacity keep accept exposed motion F input agree,
    walkGraph_reach_of_kept p rounds N root capacity keep accept exposed motion F input agree⟩

end Simulation

section Ports

/-- A completed walk contour from a root port reconstructs the kept descriptor descent selected at
that port. Its exact move and terminal maps produce the contour's endpoint. -/
theorem walkGraph_resolvesOrigin_of_reach
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    (x y : ℕ) (port : Fin K)
    (reaches : (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node (.select (.start port))) (y, .node (.complete []))) :
    ∃ o u v incoming,
      ResolvesOrigin F input p rounds N motion.left (keptResolve p N capacity keep)
        (root.withOrdinal port.val) x o u v incoming ∧
      TerminalFrame.completionEndpoint p rounds N (root.withOrdinal port.val) o.stack v =
        some y :=
  terminalGraph_resolvesOrigin_of_reach p rounds N root (keptResolve p N capacity keep) accept
    motion F input x y port
    ((walkGraph_reach_node_iff p rounds N root capacity keep accept exposed motion F input
      agree).mp reaches)

/-- A kept descriptor descent gives a completed walk contour when its recursive entries pass the
guard. -/
theorem walkGraph_reach_of_resolvesOrigin
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    (x y : ℕ) (port : Fin K)
    {o : ExactOrigin} {u v incoming : ℕ}
    (descends : ResolvesOrigin F input p rounds N motion.left (keptResolve p N capacity keep)
      (root.withOrdinal port.val) x o u v incoming)
    (endpoint : TerminalFrame.completionEndpoint p rounds N (root.withOrdinal port.val)
      o.stack v = some y)
    (admitted : ContourEntriesAdmitted p rounds N root (keptResolve p N capacity keep) accept
      motion F input x port) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node (.select (.start port))) (y, .node (.complete [])) :=
  (walkGraph_reach_node_iff p rounds N root capacity keep accept exposed motion F input agree).mpr
    (terminalGraph_reach_of_resolvesOrigin p rounds N root (keptResolve p N capacity keep) accept
      motion F input x y port descends endpoint admitted)

/-- With the exposed source guard, the recursive entries of the kept contour are admitted when
the outermost resolved source is exposed. -/
theorem keptEntriesAdmitted_of_exposed (exposed : ℕ × Node K → Bool) (x : ℕ) (port : Fin K)
    (outer : ∀ (f : TerminalFrame) (incoming : Option (Fin K)) (z : ℕ),
      keptResolve p N capacity keep (root.withOrdinal port.val) x = some f →
      f.sourceEntry p rounds N root motion.left x = some (incoming, z) →
      exposed (x, atSource ⟨[f], ⟨0, 0⟩⟩ [incoming]) = true) :
    ContourEntriesAdmitted p rounds N root (keptResolve p N capacity keep)
      (exposedSourceGuard p rounds N root (scopedKeptOrdinal p.walk capacity N keep) exposed)
      motion F input x port :=
  contourEntriesAdmitted_of_exposed p rounds N root motion F input p.walk capacity keep exposed
    x port outer

/-- **Counted walk-contour starts passed the outer guard.** Suppose no root port selects an exact
descriptor at the cursor of a start that the walk contour counts at its sink. Then that start is
a root port whose kept record passed `accept` on entry. -/
theorem walkGraph_marks_accept
    (agree : EntryAgrees p rounds N root capacity keep accept exposed)
    {b : Bool} {h y : ℕ} {s : ℕ × WalkState K}
    (recursive : ∀ (port : Fin K) f,
      keptResolve p N capacity keep (root.withOrdinal port.val) s.1 = some f →
      (DescriptorTerminal.kindAt m f.descriptor).isSome = true)
    (counted : s ∈ (walkGraph p rounds N root capacity keep exposed motion F input).marks b h
      (y, .node (.complete []))) :
    ∃ (port : Fin K) (r : SourceRecord K) (z : ℕ), s.2 = .node (.select (.start port)) ∧
      keptResolve p N capacity keep (root.withOrdinal port.val) s.1 = some r.terminal ∧
      r.terminal.sourceEntry p rounds N root motion.left s.1 = some (r.incoming, z) ∧
      accept (s.1, atSource ⟨[r.terminal], ⟨0, 0⟩⟩ [r.incoming]) = true := by
  obtain ⟨marked, _, _, reaches⟩ := (walkGraph_sound p rounds N root capacity keep exposed motion
    F input).mem_marks (walkLegal_complete_nil p rounds N root capacity F.dIn) trivial counted
  rcases s with ⟨x, ⟨_, _, _⟩ | ⟨k | _ | _ | _⟩⟩
  · cases marked
  · cases k with
    | start port =>
      obtain ⟨r, z, chosen, entry, guard⟩ := terminalGraph_start_accept p rounds N root
        (keptResolve p N capacity keep) accept motion F input (recursive port)
        ((walkGraph_reach_node_iff p rounds N root capacity keep accept exposed motion F input
          agree).mp reaches)
      exact ⟨port, r, z, rfl, chosen, entry, guard⟩
    | entered => cases marked
  all_goals cases marked

/-- **A root port is the retained ordinal of the record it selects.** If the kept lookup at a
root port selects `f`, with the same retention tests as the root row at that cursor, then the
outer source of `f` has that port as its retained ordinal. So an exposure test at an outer
source of the walk contour is the test at the walk's start port. -/
theorem retainedOrdinal_of_keptResolve_start {q : KeptVisitInput} (query : root.query = some q)
    (group : q.producingGroup < groups q.budget) (port : Fin K) (x : ℕ)
    (same : keep (root.withOrdinal port.val) x = keep root x) {f : TerminalFrame}
    (selected : keptResolve p N capacity keep (root.withOrdinal port.val) x = some f)
    (incoming : Option (Fin K)) :
    retainedOrdinal m p.walk capacity N q (atSource ⟨[f], ⟨0, 0⟩⟩ [incoming]) (keep root x) =
      some port.val := by
  rw [retainedOrdinal_eq_some_iff m p.walk capacity N q _ _ _ group rfl, ← same]
  simpa [keptResolve, Context.query_withOrdinal, query] using selected

/-- **The exposed source guard agrees with the port exposure.** Suppose every root port has the
root row's retention tests, and the record-based exposure test at a source with retained ordinal
`port` is the port test `exposed _ port`. Then the exposed source guard of the kept contour
agrees with the walk's start exposure: at a root port the selected record's retained ordinal is
that port, and a nested record selected by the kept lookup passes the child check. -/
theorem entryAgrees_exposedSourceGuard {q : KeptVisitInput} (query : root.query = some q)
    (group : q.producingGroup < groups q.budget)
    (same : ∀ (port : Fin K) x, keep (root.withOrdinal port.val) x = keep root x)
    (exposedAt : ℕ × Node K → Bool)
    (ported : ∀ x (k : Node K) (port : Fin K),
      retainedOrdinal m p.walk capacity N q k (keep root x) = some port.val →
        exposedAt (x, k) = exposed x port) :
    EntryAgrees p rounds N root capacity keep
      (exposedSourceGuard p rounds N root (scopedKeptOrdinal p.walk capacity N keep) exposedAt)
      exposed := by
  intro k owner x f t hown hsel
  rcases k with port | ⟨r, older⟩
  · have hroot : owner = root := (Option.some.inj hown).symm
    subst owner
    have hord := retainedOrdinal_of_keptResolve_start p N root capacity keep query group port x
      (same port x) hsel t
    simp only [State.records, List.map_nil, startExposed]
    rw [show (atSource ⟨[f], ⟨0, 0⟩⟩ [t] : Node K) = .source ⟨[f], ⟨0, 0⟩⟩ [t] from rfl,
      exposedSourceGuard_outer]
    exact ported x _ port hord
  · simp only [State.records, List.map_cons, startExposed]
    rw [show (atSource ⟨f :: r.terminal :: older.map SourceRecord.terminal, ⟨0, 0⟩⟩ [t] :
        Node K) = .source ⟨f :: r.terminal :: older.map SourceRecord.terminal, ⟨0, 0⟩⟩ [t]
        from rfl, exposedSourceGuard_inner p rounds N root _ exposedAt x f r.terminal ⟨0, 0⟩
        (older.map SourceRecord.terminal) t hown]
    change (owner.query.bind fun q => TerminalFrame.resolveKept m p.walk capacity N q.budget
      (keep owner x) q.producingGroup q.ordinal) = some f at hsel
    obtain ⟨q', hq', hres⟩ := Option.bind_eq_some_iff.mp hsel
    have hord := (TerminalFrame.resolveKept_eq_some_iff m p.walk capacity N q'.budget
      (keep owner x)).mp hres
    simp [hq', scopedKeptOrdinal, hord]

end Ports

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
