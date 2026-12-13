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
steps. Between terminal states its runs are those of the unguarded terminal contour whose
selections resolve with `keptResolve`: a walk reproduces `TerminalFrame.resolveKept` one group at
a time, and makes an exact leaf or enters the resolved record as the terminal selection edge
does. The only difference is the walk's exposure test, which sees the walk state: a record
selected at a root port passes only if `exposed` admits that port at the cursor
(`startExposed`). Nested entries are not tested, and the cursor does not move before the first
entry, so a walk from a root port completes exactly when the port is exposed and the unguarded
terminal contour completes from it.

## Main results

* `walkGraph_reach_iff_resolvesOrigin`: a walk from a root port completes exactly when the port
  is exposed at the cursor and the kept descriptor descent selected at that port reaches the
  endpoint.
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
  (motion : PairedRowMotion m K) {α : Type} {e : α ↪ List Bool} (F : PairedTimeLayerFamily e)
  (input : α)

/-- The kept lookup of a selection scope at a cursor, read with the scope's retention tests. -/
def keptResolve (scope : Context m) (x : ℕ) : Option TerminalFrame :=
  scope.query.bind fun q =>
    TerminalFrame.resolveKept m p.walk capacity N q.budget (keep scope x) q.producingGroup
      q.ordinal

/-- The terminal contour whose selections resolve with the kept lookup in a single edge, with no
source guard. -/
private abbrev keptGraph :=
  terminalGraph p rounds N root (keptResolve p N capacity keep) (fun _ => true) motion F input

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
    (keptGraph p rounds N root capacity keep motion F input).step (x, s) =
      (baseGraph p rounds N root motion F input).step (x, s) := by
  rcases s with t | _ | _ | records
  · exact (hs t rfl).elim
  · rfl
  · rfl
  · cases records <;> rfl

/-- A kept selection that resolves to `f` takes the walk's entry edge at `f` when the walk's
exposure test passes. -/
private theorem keptStep_select {x : ℕ} {k : State K} {f : TerminalFrame}
    (gate : startExposed exposed k x = true)
    (hf : (trailOwner p rounds N root k.records).bind
      (fun owner => keptResolve p N capacity keep (k.selectionContext owner) x) = some f) :
    ((keptGraph p rounds N root capacity keep motion F input).step (x, .select k)).map
        (Prod.map id .node) =
      enterLeaf p rounds N root exposed motion k f x := by
  obtain ⟨owner, hown, hsel⟩ := Option.bind_eq_some_iff.mp hf
  have hex : exactSelection p rounds N root (keptResolve p N capacity keep) k x =
      if exactLeaf p rounds N root k.records f then some f else none := by
    simp only [exactSelection, bind, hown, Option.bind_some, selected, hsel,
      exactLeaf]
    rfl
  unfold enterLeaf
  simp only [gate, ↓reduceIte]
  by_cases hleaf : exactLeaf p rounds N root k.records f = true
  · simp only [terminalGraph, terminalStep, hex, hleaf, ↓reduceIte, Option.elim_some,
      Option.map_some, Prod.map_apply, id_eq]
  · simp only [terminalGraph, terminalStep, hex, hleaf, Bool.false_eq_true, ↓reduceIte,
      Option.elim_none, Option.map_map, hown, Option.bind_some]
    change (step p rounds N root (keptResolve p N capacity keep) (fun _ => true) motion.left
      (x, k)).map _ = _
    simp only [step, bind, hown, Option.bind_some, selected, hsel]
    cases f.sourceEntry p rounds N owner motion.left x with
    | none => rfl
    | some moved => rfl

/-- A kept selection that does not resolve has no edge. -/
private theorem keptStep_select_none {x : ℕ} {k : State K}
    (hf : (trailOwner p rounds N root k.records).bind
      (fun owner => keptResolve p N capacity keep (k.selectionContext owner) x) = none) :
    (keptGraph p rounds N root capacity keep motion F input).step (x, .select k) = none := by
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
  change step p rounds N root (keptResolve p N capacity keep) (fun _ => true) motion.left
    (x, k) = none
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

/-- Each edge of the kept contour whose selection passes the walk's exposure test is a run of the
walk contour between the same states. -/
private theorem walk_reach_of_keptStep {u v : ℕ × TerminalState K}
    (gate : ∀ k, u.2 = .select k → startExposed exposed k u.1 = true)
    (edge : (keptGraph p rounds N root capacity keep motion F input).step u = some v) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (u.1, .node u.2) (v.1, .node v.2) := by
  rcases u with ⟨x, s⟩
  by_cases hs : ∃ t, s = .select t
  · obtain ⟨k, rfl⟩ := hs
    cases hf : (trailOwner p rounds N root k.records).bind
        (fun owner => keptResolve p N capacity keep (k.selectionContext owner) x) with
    | none =>
      rw [keptStep_select_none p rounds N root capacity keep motion F input hf] at edge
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
      have enter := keptStep_select p rounds N root capacity keep exposed motion F input
        (gate k rfl) hf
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
    rw [keptStep_node p rounds N root capacity keep motion F input hs'] at edge
    refine Relation.ReflTransGen.single ?_
    rw [show (walkGraph p rounds N root capacity keep exposed motion F input).step (x, .node s) =
      _ from walkStep_node p rounds N root capacity keep exposed motion F input hs', edge]
    rfl

/-- From an exposed root port, the walk contour simulates the kept contour on terminal states:
a root selection is reached only at the start, so every selection passes the exposure test. -/
private theorem walkGraph_reach_of_kept {x : ℕ} {port : Fin K}
    (exposure : exposed x port = true) {v : ℕ × TerminalState K}
    (reaches : (keptGraph p rounds N root capacity keep motion F input).Reach
      (x, .select (.start port)) v) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node (.select (.start port))) (v.1, .node v.2) := by
  induction reaches with
  | refl => exact .refl
  | @tail w v toW edge ih =>
    refine ih.trans (walk_reach_of_keptStep p rounds N root capacity keep exposed motion F input
      ?_ edge)
    rintro (port' | ⟨r, older⟩) hw
    · obtain ⟨w1, w2⟩ := w
      change w2 = _ at hw
      subst hw
      obtain ⟨rfl, rfl⟩ := terminalGraph_reach_start p rounds N root _ _ motion F input toW
      exact exposure
    · rfl

/-- The projection of a walk-contour state reached from a terminal state: a walk state stands
for its selection, whose kept lookup is still pending. -/
private def Simulates (u : ℕ × TerminalState K) : ℕ × WalkState K → Prop
  | (y, .node t) => (keptGraph p rounds N root capacity keep motion F input).Reach u (y, t)
  | (y, .walk k lag o) =>
    (keptGraph p rounds N root capacity keep motion F input).Reach u (y, .select k) ∧
      ∃ o₀, startOrdinal p rounds N root k = some o₀ ∧
        walkResolve p rounds N root capacity keep k lag o y =
          walkResolve p rounds N root capacity keep k 0 o₀ y

private theorem simulates_step {u : ℕ × TerminalState K} {v w : ℕ × WalkState K}
    (hv : Simulates p rounds N root capacity keep motion F input u v)
    (edge : (walkGraph p rounds N root capacity keep exposed motion F input).step v = some w) :
    Simulates p rounds N root capacity keep motion F input u w := by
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
      change enterLeaf p rounds N root exposed motion k ⟨lag, i⟩ y = some w at edge
      have gate : startExposed exposed k y = true := by
        by_contra hg
        simp [enterLeaf, hg] at edge
      have enter := keptStep_select p rounds N root capacity keep exposed motion F input
        gate resolved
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
      rw [← keptStep_node p rounds N root capacity keep motion F input hs'] at step
      exact Relation.ReflTransGen.tail hv step

/-- The kept contour simulates the walk contour on terminal states. -/
private theorem kept_reach_of_walkGraph {x y : ℕ} {s t : TerminalState K}
    (reaches : (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node s) (y, .node t)) :
    (keptGraph p rounds N root capacity keep motion F input).Reach (x, s) (y, t) := by
  have sim : ∀ w, (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node s) w → Simulates p rounds N root capacity keep motion F input (x, s) w := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ edge ih =>
      exact simulates_step p rounds N root capacity keep exposed motion F input ih edge
  exact sim _ reaches

end Simulation

section Ports

/-- The root port whose walk a state still belongs to: a root selection, and the walk states of
its ready state. Every other state lies past the first resolved record. -/
private def startPort : WalkState K → Option (Fin K)
  | .node (.select (.start port)) => some port
  | .walk (.start port) _ _ => some port
  | _ => none

/-- A walk edge stays at the cursor of a root port's walk, or leaves it only past the port's
exposure test. -/
private theorem startPort_step {w w' : ℕ × WalkState K}
    (edge : (walkGraph p rounds N root capacity keep exposed motion F input).step w = some w') :
    (∀ port, startPort w'.2 = some port → startPort w.2 = some port ∧ w'.1 = w.1) ∧
      ∀ port, startPort w.2 = some port → startPort w'.2 = none → exposed w.1 port = true := by
  rcases w with ⟨x, ⟨k, lag, o⟩ | s⟩
  · change (walkRoute p rounds N root capacity keep k lag o x).bind _ = some w' at edge
    obtain ⟨r, -, edge⟩ := Option.bind_eq_some_iff.mp edge
    rcases r with c | i
    · cases edge
      constructor
      · intro port h
        exact ⟨by rcases k <;> exact h, rfl⟩
      · intro port h h'
        rcases k with port' | ⟨r, older⟩ <;> simp_all [startPort]
    · change enterLeaf p rounds N root exposed motion k ⟨lag, i⟩ x = some w' at edge
      unfold enterLeaf at edge
      split at edge
      swap
      · cases edge
      rename_i gate
      have leaves : startPort w'.2 = none := by
        split at edge
        · cases edge
          rfl
        · obtain ⟨owner, -, edge⟩ := Option.bind_eq_some_iff.mp edge
          obtain ⟨moved, -, edge⟩ := Option.bind_eq_some_iff.mp edge
          cases edge
          rfl
      refine ⟨fun port h => by simp [leaves] at h, fun port h _ => ?_⟩
      rcases k with port' | ⟨r, older⟩
      · simp only [startPort, Option.some.injEq] at h
        subst h
        exact gate
      · simp [startPort] at h
  · by_cases hs : ∃ t, s = .select t
    · obtain ⟨k, rfl⟩ := hs
      change (startOrdinal p rounds N root k).map _ = some w' at edge
      obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp edge
      constructor
      · intro port h
        refine ⟨?_, rfl⟩
        rcases k with port' | ⟨r, older⟩ <;> simp_all [startPort]
      · intro port h h'
        rcases k with port' | ⟨r, older⟩ <;> simp_all [startPort]
    · have hs' : ∀ t, s ≠ .select t := fun t h => hs ⟨t, h⟩
      have hstep : walkStep p rounds N root capacity keep exposed motion F input (x, .node s) =
          some w' := edge
      rw [walkStep_node p rounds N root capacity keep exposed motion F input hs'] at hstep
      obtain ⟨⟨z, t⟩, base, rfl⟩ := Option.map_eq_some_iff.mp hstep
      have start : startPort (WalkState.node (K := K) s) = none := by
        rcases s with k | _ | _ | _
        · exact (hs' k rfl).elim
        all_goals rfl
      refine ⟨fun port h => ?_, fun port h => by simp [start] at h⟩
      rcases baseStep_shape p rounds N root motion F input hs' base with
        ⟨records, he⟩ | ⟨records, leaf, q, he⟩ <;>
        · change t = _ at he
          subst he
          simp [startPort] at h

/-- Every state reached from a root port either still walks that port at the start cursor, or
lies past a passed exposure test of the port at that cursor. -/
private theorem startPort_of_reach {x : ℕ} {port : Fin K} {w : ℕ × WalkState K}
    (reaches : (walkGraph p rounds N root capacity keep exposed motion F input).Reach
      (x, .node (.select (.start port))) w) :
    (startPort w.2 = some port ∧ w.1 = x) ∨ (startPort w.2 = none ∧ exposed x port = true) := by
  induction reaches with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @tail w w' _ edge ih =>
    obtain ⟨stays, leaves⟩ := startPort_step p rounds N root capacity keep exposed motion F input
      edge
    rcases hw' : startPort w'.2 with _ | port'
    · rcases ih with ⟨hw, rfl⟩ | ⟨_, exposure⟩
      · exact .inr ⟨rfl, leaves port hw hw'⟩
      · exact .inr ⟨rfl, exposure⟩
    · obtain ⟨hw, cursor⟩ := stays port' hw'
      rcases ih with ⟨hw₀, rfl⟩ | ⟨hw₀, _⟩
      · rw [hw] at hw₀
        obtain rfl := Option.some.inj hw₀
        exact .inl ⟨rfl, cursor⟩
      · rw [hw] at hw₀
        cases hw₀

/-- **A walk from a root port completes exactly when the port is exposed and its kept descent
does.** The walk contour reaches the sink with endpoint `y` from the root selection of `port` at
cursor `x` if and only if the exposure test admits `port` at `x` and the kept descriptor descent
selected at that port reconstructs an exact move whose terminal maps produce `y`. -/
theorem walkGraph_reach_iff_resolvesOrigin (x y : ℕ) (port : Fin K) :
    (walkGraph p rounds N root capacity keep exposed motion F input).Reach
        (x, .node (.select (.start port))) (y, .node (.complete [])) ↔
      exposed x port = true ∧ ∃ o u v incoming,
        ResolvesOrigin F input p rounds N motion.left (keptResolve p N capacity keep)
          (root.withOrdinal port.val) x o u v incoming ∧
        TerminalFrame.completionEndpoint p rounds N (root.withOrdinal port.val) o.stack v =
          some y := by
  constructor
  · intro reaches
    refine ⟨?_, terminalGraph_resolvesOrigin_of_reach p rounds N root
      (keptResolve p N capacity keep) (fun _ => true) motion F input x y port
      (kept_reach_of_walkGraph p rounds N root capacity keep exposed motion F input reaches)⟩
    rcases startPort_of_reach p rounds N root capacity keep exposed motion F input reaches with
      ⟨h, -⟩ | ⟨-, exposure⟩
    · cases h
    · exact exposure
  · rintro ⟨exposure, o, u, v, incoming, descends, endpoint⟩
    exact walkGraph_reach_of_kept p rounds N root capacity keep exposed motion F input exposure
      (terminalGraph_reach_of_resolvesOrigin p rounds N root (keptResolve p N capacity keep)
        (fun _ => true) motion F input x y port descends endpoint
        (by unfold ContourEntriesAdmitted; intros; rfl))

end Ports

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
