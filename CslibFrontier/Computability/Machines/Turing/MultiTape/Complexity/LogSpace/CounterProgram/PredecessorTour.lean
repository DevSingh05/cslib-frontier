/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Tours of the predecessors of a state

A deterministic program on states `σ × κ`, a shared part and a node, of which some are *starts*.
The states from which the program reaches a state `y` form a tree, which a search traverses with
one state and one candidate index, since a state determines its successor and its index among the
predecessors of the successor. A start is identified by its position among the starts of the tree
of its last state. So a run of the program is undone without a copy of the start, and a move from
a start to the last state that keeps only starts with at most `K` starts in their tree is undone
from a token below `K`. Searching a tree in this way is from [Cook and McKenzie][CookMcKenzie1987].

This file has the combinatorics of the search, without programs: the starts of a tree in search
order, the steps of the search, and the capped move as a partial bijection of shared parts
(`Turing.CounterProgram.WithCalls.Tour.capMove`), so that tours nest: the move of one tour is a
step of the next. The search as a procedure of a counter program with calls is
`Turing.CounterProgram.WithCalls.Tour.moveBody`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Tour`: the program and its numbered predecessors.
* `Turing.CounterProgram.WithCalls.Tour.marks`: the starts in the tree of a state, in search order.
* `Turing.CounterProgram.WithCalls.Tour.Run`: the steps of the search.
* `Turing.CounterProgram.WithCalls.Tour.Up`, `Turing.CounterProgram.WithCalls.Tour.Down`: the
  capped move and its inverse.
* `Turing.CounterProgram.WithCalls.Move`: moves of cursors by ports and tokens.
* `Turing.CounterProgram.WithCalls.Tour.Hyp`: the facts about a tour that the search uses.
* `Turing.CounterProgram.WithCalls.Tour.capMove`: the capped move as a move of shared parts.
* `Turing.CounterProgram.WithCalls.Lift.lift`, `Turing.CounterProgram.WithCalls.Lift.lev`: the
  tour that reads a word of moves of the level below, and the levels it nests.

## Main results

* `Turing.CounterProgram.WithCalls.Tour.Sound.run_marks`: the search meets the starts in order.
* `Turing.CounterProgram.WithCalls.Tour.Sound.nodup_marks`: the starts in a tree are distinct.
* `Turing.CounterProgram.WithCalls.Tour.Sound.up_unique`: the capped move is a function.
* `Turing.CounterProgram.WithCalls.Tour.capMove_valid`: the capped move is a partial bijection.
* `Turing.CounterProgram.WithCalls.Lift.lev_valid`: every level is a partial bijection.

## References

* [S. A. Cook, P. McKenzie, *Problems complete for deterministic logarithmic
  space*][CookMcKenzie1987]
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls

/-- A deterministic program on states with a shared part `σ` and a node `κ`, whose predecessors
are numbered by candidates below `nc`. -/
structure Tour (σ κ : Type) where
  /-- The next state. -/
  step : σ × κ → Option (σ × κ)
  /-- The predecessor with a given candidate. -/
  pre : σ × κ → ℕ → Option (σ × κ)
  /-- The number of candidates at a node. -/
  nc : κ → ℕ
  /-- The candidate of a state among the predecessors of the next one. -/
  idx : κ → ℕ
  /-- The starts. -/
  mark : κ → Bool
  /-- The nodes at which a run may end. -/
  final : κ → Bool

namespace Tour

variable {σ κ : Type} (t : Tour σ κ)

/-! ### Trees of predecessors -/

/-- The control of the search at a node: entered, a candidate asked, or left. -/
inductive Ctl
  | enter
  | ask (i : ℕ)
  | exit

/-- The first control point at a node with `n` candidates, in direction `b`. -/
def first (b : Bool) (n : ℕ) : Ctl :=
  if n = 0 then .exit else .ask (if b then 0 else n - 1)

/-- The control point after candidate `i` of `n`, in direction `b`. -/
def adv (b : Bool) (n i : ℕ) : Ctl :=
  if b then (if i + 1 < n then .ask (i + 1) else .exit) else if 0 < i then .ask (i - 1) else .exit

/-- The candidates below `n` in direction `b`. -/
def order (b : Bool) (n : ℕ) : List ℕ :=
  if b then List.range n else (List.range n).reverse

/-- The starts in the tree of a state of height below `h`, in the order of direction `b`. -/
def marks (b : Bool) : ℕ → σ × κ → List (σ × κ)
  | 0, _ => []
  | h + 1, y => if t.mark y.2 then [y] else
      (order b (t.nc y.2)).flatMap fun i => (t.pre y i).elim [] (marks b h)

/-- The tree of a state has height below `h`. -/
def Below : ℕ → σ × κ → Prop
  | 0, _ => False
  | h + 1, y => t.mark y.2 = true ∨ ∀ i < t.nc y.2, ∀ x, t.pre y i = some x → Below h x

/-- `n` steps. -/
def stepN : ℕ → σ × κ → Option (σ × κ)
  | 0, x => some x
  | n + 1, x => (stepN n x).bind t.step

/-- The program is deterministic, with the candidates as indices of the predecessors, on the
legal states `L`. Legal states need not occur in any run from a start. -/
structure Sound (L : σ × κ → Prop) : Prop where
  step_eq {y x : σ × κ} {i : ℕ} : L y → i < t.nc y.2 → t.pre y i = some x →
    t.step x = some y ∧ t.idx x.2 = i
  pre_eq {x y : σ × κ} : L x → t.step x = some y →
    t.idx x.2 < t.nc y.2 ∧ t.pre y (t.idx x.2) = some x
  pre_legal {y x : σ × κ} {i : ℕ} : L y → i < t.nc y.2 → t.pre y i = some x → L x
  step_legal {x y : σ × κ} : L x → t.step x = some y → L y
  mark_nc {k : κ} : t.mark k = true → t.nc k = 0

variable {t} {L : σ × κ → Prop}

theorem stepN_add (a b : ℕ) (x : σ × κ) : t.stepN (a + b) x = (t.stepN a x).bind (t.stepN b) := by
  induction b with
  | zero => cases t.stepN a x <;> rfl
  | succ b ih => rw [← Nat.add_assoc, stepN, ih, Option.bind_assoc]; rfl

theorem stepN_succ' (n : ℕ) (x : σ × κ) : t.stepN (n + 1) x = (t.step x).bind (t.stepN n) := by
  rw [Nat.add_comm, stepN_add]; rfl

theorem Sound.legal_stepN (hs : t.Sound L) {n : ℕ} {x y : σ × κ} (hx : L x)
    (h : t.stepN n x = some y) : L y := by
  induction n generalizing y with
  | zero => cases h; exact hx
  | succ n ih =>
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
    exact hs.step_legal (ih hz) hy

/-- A run ends in at most one state without a successor. -/
theorem stepN_end_unique {a b : ℕ} {x y y' : σ × κ} (h : t.stepN a x = some y)
    (hy : t.step y = none) (h' : t.stepN b x = some y') (hy' : t.step y' = none) : y = y' := by
  wlog hab : a ≤ b generalizing a b y y'
  · exact (this h' hy' h hy (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [stepN_add, h, Option.bind_some] at h'
  cases k with
  | zero => cases h'; rfl
  | succ k => rw [Tour.stepN_succ', hy] at h'; cases h'

theorem Sound.lt_of_stepN (hs : t.Sound L) {n h : ℕ} {x y : σ × κ} (hx : L x)
    (hb : t.Below h y) (hn : t.stepN n x = some y) : n < h := by
  induction n generalizing y h with
  | zero => cases h <;> simp_all [Below]
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨hi, hp⟩ := hs.pre_eq (hs.legal_stepN hx hz) hzy
    cases h with
    | zero => exact hb.elim
    | succ h =>
      rcases hb with hm | hb
      · rw [hs.mark_nc hm] at hi; omega
      · have := ih (hb _ hi _ hp) hz; omega

/-- The number of steps from a legal state to a state with a tree of bounded height. -/
theorem Sound.stepN_inj (hs : t.Sound L) {a b h : ℕ} {x y : σ × κ} (hx : L x)
    (hb : t.Below h y) (ha : t.stepN a x = some y) (hb' : t.stepN b x = some y) : a = b := by
  wlog hab : a < b generalizing a b
  · rcases Nat.lt_or_ge b a with h' | h'
    · exact (this hb' ha h').symm
    · omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [show a + k + 1 = a + (k + 1) by omega, stepN_add, ha, Option.bind_some] at hb'
  have hy := hs.legal_stepN hx ha
  have hcyc : ∀ c, t.stepN (c * (k + 1)) y = some y := by
    intro c
    induction c with
    | zero => rw [Nat.zero_mul]; rfl
    | succ c ih => rw [Nat.succ_mul, stepN_add, ih, Option.bind_some, hb']
  have := hs.lt_of_stepN hy hb (hcyc h)
  nlinarith

theorem mem_order {b : Bool} {n i : ℕ} : i ∈ order b n ↔ i < n := by
  cases b <;> simp [order]

/-- The starts in the tree of a legal state are legal starts that reach it. -/
theorem Sound.mem_marks (hs : t.Sound L) {b : Bool} {h : ℕ} {x y : σ × κ} (hy : L y)
    (hm : x ∈ t.marks b h y) : t.mark x.2 = true ∧ L x ∧ ∃ n < h, t.stepN n x = some y := by
  induction h generalizing y with
  | zero => simp [marks] at hm
  | succ h ih =>
    simp only [marks] at hm
    split at hm
    · next hmy => simp only [List.mem_singleton] at hm; subst hm; exact ⟨hmy, hy, 0, by omega, rfl⟩
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hm
      rcases hc : t.pre y i with _ | c
      · simp [hc] at hx
      · rw [hc, Option.elim_some] at hx
        have hi := mem_order.1 hi
        obtain ⟨hmx, hlx, n, hn, hxc⟩ := ih (hs.pre_legal hy hi hc) hx
        refine ⟨hmx, hlx, n + 1, by omega, ?_⟩
        rw [stepN, hxc, Option.bind_some, (hs.step_eq hy hi hc).1]

/-- A legal start that reaches a state is among the starts of its tree. -/
theorem Sound.mem_marks_of_stepN (hs : t.Sound L) (b : Bool) {n h : ℕ} {x y : σ × κ} (hx : L x)
    (hm : t.mark x.2 = true) (hn : t.stepN n x = some y) (hb : t.Below h y) :
    x ∈ t.marks b h y := by
  induction n generalizing y h with
  | zero =>
    cases hn
    cases h with
    | zero => exact hb.elim
    | succ h => simp [marks, hm]
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨hi, hp⟩ := hs.pre_eq (hs.legal_stepN hx hz) hzy
    cases h with
    | zero => exact hb.elim
    | succ h =>
      rcases hb with hmy | hb
      · rw [hs.mark_nc hmy] at hi; omega
      · have hmy : t.mark y.2 = false := by
          by_contra hc; rw [hs.mark_nc (by simpa using hc)] at hi; omega
        simp only [marks, hmy, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_flatMap.2 ⟨_, mem_order.2 hi, by rw [hp]; exact ih hz (hb _ hi _ hp)⟩

/-- The starts in the tree of a legal state are distinct. -/
theorem Sound.nodup_marks (hs : t.Sound L) (b : Bool) {h : ℕ} {y : σ × κ} (hy : L y)
    (hb : t.Below h y) : (t.marks b h y).Nodup := by
  induction h generalizing y with
  | zero => exact hb.elim
  | succ h ih =>
    simp only [marks]
    split
    · simp
    · next hmy =>
      have hb : ∀ i < t.nc y.2, ∀ x, t.pre y i = some x → t.Below h x := by
        rcases hb with hm | hb
        · exact absurd hm hmy
        · exact hb
      have hnd : (order b (t.nc y.2)).Nodup := by
        cases b <;> simp only [order] <;> simp [List.nodup_range]
      refine List.nodup_flatMap.2 ⟨fun i hi => ?_, hnd.pairwise_of_forall_ne fun i hi j hj hij =>
          ?_⟩
      · have hi := mem_order.1 hi
        rcases hc : t.pre y i with _ | c
        · simp
        · exact ih (hs.pre_legal hy hi hc) (hb i hi c hc)
      · intro x hxi hxj
        have hi := mem_order.1 hi
        have hj := mem_order.1 hj
        rcases hci : t.pre y i with _ | ci
        · simp [hci] at hxi
        rcases hcj : t.pre y j with _ | cj
        · simp [hcj] at hxj
        simp only [hci, hcj, Option.elim_some] at hxi hxj
        obtain ⟨-, hx, a, -, ha⟩ := hs.mem_marks (hs.pre_legal hy hi hci) hxi
        obtain ⟨-, -, a', -, ha'⟩ := hs.mem_marks (hs.pre_legal hy hj hcj) hxj
        obtain ⟨hsi, hii⟩ := hs.step_eq hy hi hci
        obtain ⟨hsj, hij'⟩ := hs.step_eq hy hj hcj
        have e1 : t.stepN (a + 1) x = some y := by rw [stepN, ha, Option.bind_some, hsi]
        have e2 : t.stepN (a' + 1) x = some y := by rw [stepN, ha', Option.bind_some, hsj]
        have := hs.stepN_inj (h := h + 1) hx (Or.inr hb) e1 e2
        obtain rfl : a = a' := by omega
        rw [ha] at ha'
        cases ha'
        exact hij (hii.symm.trans hij')

theorem marks_false (h : ℕ) (y : σ × κ) : t.marks false h y = (t.marks true h y).reverse := by
  induction h generalizing y with
  | zero => rfl
  | succ h ih =>
    by_cases hm : t.mark y.2
    · simp [marks, hm]
    · simp only [marks, hm, Bool.false_eq_true, ↓reduceIte, order, List.reverse_flatMap]
      congr 1
      funext i
      rcases hp : t.pre y i with _ | x <;> simp [hp, ih]

/-! ### The search -/

/-- One step of the search in direction `b`, which meets a start or nothing. -/
inductive Step (b : Bool) : (σ × κ) × Ctl → Option (σ × κ) → (σ × κ) × Ctl → Prop
  | mark {z : σ × κ} : t.mark z.2 = true → Step b (z, .enter) (some z) (z, .exit)
  | expand {z : σ × κ} : t.mark z.2 = false → Step b (z, .enter) none (z, first b (t.nc z.2))
  | down {z x : σ × κ} {i : ℕ} : t.pre z i = some x → Step b (z, .ask i) none (x, .enter)
  | skip {z : σ × κ} {i : ℕ} : t.pre z i = none →
    Step b (z, .ask i) none (z, adv b (t.nc z.2) i)
  | up {z y : σ × κ} : t.step z = some y →
    Step b (z, .exit) none (y, adv b (t.nc y.2) (t.idx z.2))

/-- Steps of the search and the starts that they meet. -/
inductive Run (b : Bool) : (σ × κ) × Ctl → List (σ × κ) → (σ × κ) × Ctl → Prop
  | refl (c : (σ × κ) × Ctl) : Run b c [] c
  | cons {c c' c'' : (σ × κ) × Ctl} {e : Option (σ × κ)} {l : List (σ × κ)} :
    t.Step b c e c' → Run b c' l c'' → Run b c (e.toList ++ l) c''

variable (t) in
/-- Legal points of the search: a legal state and a candidate below the number of candidates. -/
def LegalCtl (L : σ × κ → Prop) : (σ × κ) × Ctl → Prop
  | (z, ctl) => L z ∧ ∀ i, ctl = .ask i → i < t.nc z.2

theorem Run.trans {b : Bool} {c c' c'' : (σ × κ) × Ctl} {l l' : List (σ × κ)}
    (h : t.Run b c l c') (h' : t.Run b c' l' c'') : t.Run b c (l ++ l') c'' := by
  induction h with
  | refl => exact h'
  | cons hs _ ih => rw [List.append_assoc]; exact .cons hs (ih h')

/-- A run splits at a start that it meets. -/
theorem Run.split {b : Bool} {c c' : (σ × κ) × Ctl} {u v : List (σ × κ)} {m : σ × κ}
    (h : t.Run b c (u ++ m :: v) c') : t.Run b c u (m, .enter) ∧ t.Run b (m, .exit) v c' := by
  generalize hl : u ++ m :: v = l at h
  induction h generalizing u with
  | refl => simp at hl
  | @cons c c₁ _ e l hs hr ih =>
    rcases e with _ | z
    · obtain ⟨h₁, h₂⟩ := ih (by simpa using hl)
      exact ⟨by simpa using Run.cons hs h₁, h₂⟩
    · cases hs with
      | mark hm =>
        rcases u with _ | ⟨a, u⟩
        · simp only [List.nil_append, Option.toList_some, List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact ⟨.refl _, hr⟩
        · simp only [List.cons_append, Option.toList_some, List.cons.injEq] at hl
          obtain ⟨rfl, hl⟩ := hl
          obtain ⟨h₁, h₂⟩ := ih hl
          exact ⟨by simpa using Run.cons (.mark hm) h₁, h₂⟩

theorem first_eq (b : Bool) (n : ℕ) :
    ∀ i, first b n = .ask i → i < n := by
  intro i h
  unfold first at h
  split at h
  · cases h
  · cases h; cases b <;> simp <;> omega

theorem adv_eq {b : Bool} {n i : ℕ} (hi : i < n) : ∀ j, adv b n i = .ask j → j < n := by
  intro j h
  unfold adv at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> split at h <;> cases h <;> omega

theorem Sound.step_legal_ctl (hs : t.Sound L) {b : Bool} {c c' : (σ × κ) × Ctl}
    {e : Option (σ × κ)} (h : t.Step b c e c') (hc : t.LegalCtl L c) : t.LegalCtl L c' := by
  cases h with
  | mark => exact ⟨hc.1, by simp⟩
  | expand => exact ⟨hc.1, first_eq _ _⟩
  | down hp => exact ⟨hs.pre_legal hc.1 (hc.2 _ rfl) hp, by simp⟩
  | skip => exact ⟨hc.1, adv_eq (hc.2 _ rfl)⟩
  | up hy => exact ⟨hs.step_legal hc.1 hy, adv_eq (hs.pre_eq hc.1 hy).1⟩

theorem Sound.run_legal (hs : t.Sound L) {b : Bool} {c c' : (σ × κ) × Ctl} {l : List (σ × κ)}
    (h : t.Run b c l c') (hc : t.LegalCtl L c) : (∀ z ∈ l, L z) ∧ t.LegalCtl L c' := by
  induction h with
  | refl => exact ⟨by simp, hc⟩
  | cons hst _ ih =>
    obtain ⟨h₁, h₂⟩ := ih (hs.step_legal_ctl hst hc)
    refine ⟨fun z hz => ?_, h₂⟩
    rcases List.mem_append.1 hz with hz | hz
    · cases hst <;> simp only [Option.toList_some, Option.toList_none, List.mem_cons,
        List.not_mem_nil, or_false] at hz; subst hz; exact hc.1
    · exact h₁ z hz

/-- The candidates from a control point on, in the order of the search. -/
private def rest (b : Bool) (n : ℕ) : Ctl → List ℕ
  | .ask i => if b then List.range' i (n - i) else (List.range (i + 1)).reverse
  | _ => []

private theorem rest_ask (b : Bool) {n i : ℕ} (hi : i < n) :
    rest b n (.ask i) = i :: rest b n (adv b n i) := by
  cases b
  · by_cases h0 : 0 < i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [rest, adv, List.range_succ]
    · obtain rfl : i = 0 := by omega
      simp [rest, adv]
  · by_cases h1 : i + 1 < n
    · simp [rest, adv, h1, show n - i = n - (i + 1) + 1 by omega, List.range'_succ]
    · simp [rest, adv, h1, show n - i = 1 by omega]

private theorem rest_first (b : Bool) (n : ℕ) : rest b n (first b n) = order b n := by
  unfold first
  split
  · subst n; cases b <;> simp [rest, order]
  · cases b
    · simp [rest, order, show n - 1 + 1 = n by omega]
    · simp [rest, order, List.range_eq_range']

/-- The search of the tree of a legal state meets its starts in order. -/
theorem Sound.run_marks (hs : t.Sound L) (b : Bool) {h : ℕ} {z : σ × κ} (hz : L z)
    (hb : t.Below h z) : t.Run b (z, .enter) (t.marks b h z) (z, .exit) := by
  induction h generalizing z with
  | zero => exact hb.elim
  | succ h ih =>
    by_cases hm : t.mark z.2
    · simpa [marks, hm] using Run.cons (.mark hm) (.refl _)
    · have hm : t.mark z.2 = false := by simpa using hm
      have hb : ∀ i < t.nc z.2, ∀ x, t.pre z i = some x → t.Below h x := by
        rcases hb with hb | hb
        · rw [hm] at hb; cases hb
        · exact hb
      simp only [marks, hm, Bool.false_eq_true, ↓reduceIte]
      have key : ∀ c : Ctl, (∀ i, c = .ask i → i < t.nc z.2) → c ≠ .enter →
          t.Run b (z, c) ((rest b (t.nc z.2) c).flatMap
            fun i => (t.pre z i).elim [] (marks t b h)) (z, .exit) := by
        intro c hc hce
        obtain ⟨k, hk⟩ : ∃ k, (match c with
            | .ask i => if b then t.nc z.2 - i else i + 1 | _ => 0) ≤ k := ⟨_, le_rfl⟩
        induction k generalizing c with
        | zero =>
          rcases c with _ | i | _
          · exact absurd rfl hce
          · have := hc i rfl; cases b <;> simp at hk; omega
          · exact .refl _
        | succ k ihk =>
          rcases c with _ | i | _
          · exact absurd rfl hce
          · have hi := hc i rfl
            have hadv := adv_eq (b := b) hi
            have hk' : (match adv b (t.nc z.2) i with
                | .ask i => if b then t.nc z.2 - i else i + 1 | _ => 0) ≤ k := by
              cases b
              · by_cases h0 : 0 < i
                · have := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 h0))
                  simp [adv, h0, this] at hk ⊢; omega
                · simp [adv, h0] at hk ⊢
              · by_cases h1 : i + 1 < t.nc z.2 <;> simp [adv, h1] at hk ⊢; omega
            have hrest := ihk _ hadv (by unfold adv; split <;> split <;> simp) hk'
            rw [rest_ask b hi, List.flatMap_cons]
            rcases hp : t.pre z i with _ | x
            · simpa using Run.cons (.skip hp) hrest
            · obtain ⟨hsx, hix⟩ := hs.step_eq hz hi hp
              have hup : t.Step b (x, .exit) none (z, adv b (t.nc z.2) i) := by
                rw [← hix]; exact .up hsx
              have := (Run.cons (.down hp) (ih (hs.pre_legal hz hi hp) (hb i hi x hp))).trans
                (Run.cons hup hrest)
              simpa using this
          · exact .refl _
      simpa [Run.cons (.expand hm), rest_first] using
        Run.cons (.expand hm) (key _ (first_eq b _) (by unfold first; split <;> simp))

/-! ### The capped move -/

/-- The move from the start `x` to the last state `y` of its run, with token `q`: `y` is final,
and the starts of the tree of `y` are at most `K`, of which `q` follow `x`. -/
def Up (t : Tour σ κ) (h K : ℕ) (x y : σ × κ) (q : ℕ) : Prop :=
  (∃ n, t.stepN n x = some y) ∧ t.step y = none ∧ t.final y.2 = true ∧
    ∃ u v, t.marks true h y = u ++ x :: v ∧ v.length = q ∧ u.length + 1 + v.length ≤ K

/-- The inverse move, from the last state `y` and the token `q` to the start `x`. -/
def Down (t : Tour σ κ) (h K : ℕ) (y x : σ × κ) (q : ℕ) : Prop :=
  ∃ u v, t.marks true h y = u ++ x :: v ∧ v.length = q ∧ u.length + 1 + v.length ≤ K

theorem split_unique {X : Type} {u v u' v' : List X} {x x' : X}
    (h : u ++ x :: v = u' ++ x' :: v') (hv : v.length = v'.length) : u = u' ∧ x = x' ∧ v = v' := by
  have h' := List.append_inj' h (by simp [hv])
  simp only [List.cons.injEq] at h'
  exact ⟨h'.1, h'.2.1, h'.2.2⟩

theorem split_unique' {X : Type} {u v u' v' : List X} {x : X}
    (h : u ++ x :: v = u' ++ x :: v') (hn : (u ++ x :: v).Nodup) : v.length = v'.length := by
  classical
  have hx : x ∉ u := fun hx => (List.nodup_append.1 hn).2.2 x hx x (by simp) rfl
  have hx' : x ∉ u' := fun hx => (List.nodup_append.1 (h ▸ hn)).2.2 x hx x (by simp) rfl
  have h₁ := congrArg (List.dropWhile (· ≠ x)) h
  rw [List.dropWhile_append_of_pos (by intro a ha; simpa using fun e : a = x => hx (e ▸ ha)),
    List.dropWhile_append_of_pos (by intro a ha; simpa using fun e : a = x => hx' (e ▸ ha))] at h₁
  simp only [List.dropWhile_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
    ↓reduceIte, List.cons.injEq, true_and] at h₁
  rw [h₁]

/-- The move is a function. -/
theorem Sound.up_unique (hs : t.Sound L) {h K q q' : ℕ} {x y y' : σ × κ} (hx : L x)
    (hb : ∀ y, L y → t.step y = none → t.Below h y) (hu : t.Up h K x y q)
    (hu' : t.Up h K x y' q') : y = y' ∧ q = q' := by
  obtain ⟨⟨n, hn⟩, hy, -, u, v, hl, rfl, -⟩ := hu
  obtain ⟨⟨n', hn'⟩, hy', -, u', v', hl', rfl, -⟩ := hu'
  obtain rfl := stepN_end_unique hn hy hn' hy'
  have hly := hs.legal_stepN hx hn
  have hnd := hs.nodup_marks true hly (hb y hly hy)
  rw [hl] at hnd
  exact ⟨rfl, split_unique' (hl.symm.trans hl') hnd⟩

end Tour

/-! ### Moves of cursors -/

/-- A move of cursors in `σ`: a port moves a cursor to another one with a token, and the token
moves it back. -/
structure Move (σ : Type) where
  /-- The forward move, from a port. -/
  up : ℕ → σ → Option (ℕ × σ)
  /-- The inverse move, from a token. -/
  down : ℕ → σ → Option (ℕ × σ)

namespace Move

variable {σ : Type}

/-- A partial bijection with ports and tokens below `K` on cursors satisfying `Q`. -/
structure Valid (M : Move σ) (K : ℕ) (Q : σ → Prop) : Prop where
  up_eq {p q : ℕ} {x y : σ} : p < K → Q x → M.up p x = some (q, y) →
    q < K ∧ Q y ∧ M.down q y = some (p, x)
  down_eq {p q : ℕ} {x y : σ} : q < K → Q y → M.down q y = some (p, x) →
    p < K ∧ Q x ∧ M.up p x = some (q, y)

/-- The move in direction `d`: forward for `0`, inverse otherwise. -/
def go (M : Move σ) (d a : ℕ) (x : σ) : Option (ℕ × σ) :=
  if d = 0 then M.up a x else M.down a x

/-- One more than the token or port of a move, or `0` if there is none. -/
def tok : Option (ℕ × σ) → ℕ
  | none => 0
  | some (q, _) => q + 1

/-- The cursor after a move, or `x` if there is none. -/
def cur (x : σ) : Option (ℕ × σ) → σ
  | none => x
  | some (_, y) => y

/-- A valid move keeps the cursors satisfying `Q`, with a token at most `K`. -/
theorem Valid.go {M : Move σ} {K : ℕ} {Q : σ → Prop} (hM : M.Valid K Q) {d a : ℕ} {x : σ}
    (ha : a < K) (hx : Q x) : tok (M.go d a x) ≤ K ∧ Q (cur x (M.go d a x)) := by
  unfold Move.go
  split
  · rcases h : M.up a x with _ | ⟨q, y⟩
    · exact ⟨Nat.zero_le _, hx⟩
    · have := hM.up_eq ha hx h; exact ⟨this.1, this.2.1⟩
  · rcases h : M.down a x with _ | ⟨p, y⟩
    · exact ⟨Nat.zero_le _, hx⟩
    · have := hM.down_eq ha hx h; exact ⟨this.1, this.2.1⟩

end Move

namespace Tour

variable {σ κ : Type}

/-! ### The facts that the search uses -/

/-- The facts about the tour that the search uses: legal states `L`, legal shared parts `Lb`,
at most `Nc` candidates, starts `start p` for ports `p < K`, and a final `sink`. -/
structure Hyp (t : Tour σ κ) (L : σ × κ → Prop) (Lb : σ → Prop) (start : ℕ → κ) (sink : κ)
    (port : κ → ℕ) (K Nc h : ℕ) : Prop where
  sound : t.Sound L
  nc_le {z : σ × κ} : L z → t.nc z.2 ≤ Nc
  idx_le {z : σ × κ} : L z → t.idx z.2 ≤ Nc
  base {z : σ × κ} : L z → Lb z.1
  start_legal {x : σ} {p : ℕ} : Lb x → p < K → L (x, start p)
  start_mark (p : ℕ) : t.mark (start p) = true
  port_start {z : σ × κ} : L z → t.mark z.2 = true → z.2 = start (port z.2) ∧ port z.2 < K
  sink_legal {x : σ} : Lb x → L (x, sink)
  sink_step (x : σ) : t.step (x, sink) = none
  sink_final : t.final sink = true
  final_sink {y : σ × κ} : L y → t.final y.2 = true → y.2 = sink
  port_eq (p : ℕ) : port (start p) = p
  below {y : σ × κ} : L y → t.step y = none → t.Below h y
  ends {x : σ × κ} : L x → ∃ n y, t.stepN n x = some y ∧ t.step y = none

/-- The forward move ends with the token plus one and the last shared part, or fails and
restores the shared part. -/
def UpPost (t : Tour σ κ) (h K : ℕ) (Rb : List ℕ → σ → Prop) (start : ℕ → κ) (x : σ)
    (p : ℕ) (g' : List ℕ) (v : ℕ) : Prop :=
  (∃ y q, t.Up h K (x, start p) y q ∧ v = q + 1 ∧ Rb g' y.1) ∨
    ((¬∃ y q, t.Up h K (x, start p) y q) ∧ v = 0 ∧ Rb g' x)

/-- The inverse move ends with the port plus one and the shared part of the start, or fails and
restores the shared part. -/
def DownPost (t : Tour σ κ) (h K : ℕ) (Rb : List ℕ → σ → Prop) (sink : κ) (port : κ → ℕ)
    (y : σ) (q : ℕ) (g' : List ℕ) (v : ℕ) : Prop :=
  (∃ z, t.Down h K (y, sink) z q ∧ v = port z.2 + 1 ∧ Rb g' z.1) ∨
    ((¬∃ z, t.Down h K (y, sink) z q) ∧ v = 0 ∧ Rb g' y)

/-! ### The capped move as a move of cursors -/

/-- The capped move of the tour as a move of shared parts: the port `p` moves `x` to the shared
part of the last state of the run from `(x, start p)`, which is at the `sink`, with its token;
the token moves back. -/
noncomputable def capMove (t : Tour σ κ) (h K : ℕ) (start : ℕ → κ) (sink : κ) : Move σ where
  up p x := open Classical in
    if hx : ∃ r : ℕ × σ, t.Up h K (x, start p) (r.2, sink) r.1 then some hx.choose else none
  down q y := open Classical in
    if hy : ∃ r : ℕ × σ, t.Down h K (y, sink) (r.2, start r.1) q then some hy.choose else none

section CapMove

variable {t : Tour σ κ} {L : σ × κ → Prop} {Lb : σ → Prop} {start : ℕ → κ} {sink : κ}
  {port : κ → ℕ} {K Nc h : ℕ} (hT : t.Hyp L Lb start sink port K Nc h)
include hT

theorem capMove_up_of {p q : ℕ} {x : σ} {y : σ × κ} (hx : Lb x) (hp : p < K)
    (hu : t.Up h K (x, start p) y q) : (t.capMove h K start sink).up p x = some (q, y.1) := by
  have hy : y.2 = sink := hT.final_sink
    (hT.sound.legal_stepN (hT.start_legal hx hp) hu.1.choose_spec) hu.2.2.1
  have hex : ∃ r : ℕ × σ, t.Up h K (x, start p) (r.2, sink) r.1 :=
    ⟨(q, y.1), by rw [← hy]; exact hu⟩
  simp only [capMove, hex, dite_true]
  obtain ⟨h₁, h₂⟩ := hT.sound.up_unique (hT.start_legal hx hp) (fun _ hy' hs => hT.below hy' hs)
    hex.choose_spec hu
  rw [← h₂, ← h₁]

theorem capMove_down_of {q : ℕ} {y : σ} {z : σ × κ} (hy : Lb y)
    (hd : t.Down h K (y, sink) z q) :
    (t.capMove h K start sink).down q y = some (port z.2, z.1) := by
  obtain ⟨u, v, hl, hv, hK⟩ := hd
  have hz := hT.sound.mem_marks (x := z) (hT.sink_legal hy) (by rw [hl]; simp)
  have hzs := (hT.port_start hz.2.1 hz.1).1
  have hex : ∃ r : ℕ × σ, t.Down h K (y, sink) (r.2, start r.1) q :=
    ⟨(port z.2, z.1), by rw [← hzs]; exact ⟨u, v, hl, hv, hK⟩⟩
  simp only [capMove, hex, dite_true]
  obtain ⟨u', v', hl', hv', -⟩ := hex.choose_spec
  rw [← (split_unique (hl'.symm.trans hl) (hv'.trans hv.symm)).2.1]
  simp [hT.port_eq]

/-- The capped move is a partial bijection on the legal shared parts. -/
theorem capMove_valid : (t.capMove h K start sink).Valid K Lb where
  up_eq {p q x y} hp hx hu := by
    simp only [capMove] at hu
    split at hu
    · next hex =>
      have hs := hex.choose_spec
      rw [Option.some_injective _ hu] at hs
      obtain ⟨⟨n, hn⟩, -, -, u, v, hl, hv, hK⟩ := hs
      have hyl := hT.sound.legal_stepN (hT.start_legal hx hp) hn
      refine ⟨by omega, hT.base hyl, ?_⟩
      simpa [hT.port_eq] using capMove_down_of hT (hT.base hyl) ⟨u, v, hl, hv, hK⟩
    · cases hu
  down_eq {p q x y} hq hy hd := by
    simp only [capMove] at hd
    split at hd
    · next hex =>
      have hs := hex.choose_spec
      rw [Option.some_injective _ hd] at hs
      obtain ⟨u, v, hl, hv, hK⟩ := hs
      obtain ⟨-, hz, n, -, hn⟩ := hT.sound.mem_marks (b := true) (h := h) (x := (x, start p))
        (hT.sink_legal hy) (by rw [hl]; simp)
      have hp := (hT.port_start hz (hT.start_mark p)).2
      rw [hT.port_eq] at hp
      exact ⟨hp, hT.base hz, capMove_up_of hT (hT.base hz) hp
        ⟨⟨n, hn⟩, hT.sink_step y, hT.sink_final, u, v, hl, hv, hK⟩⟩
    · cases hd

/-- The postcondition of the forward move is that of the capped move. -/
theorem UpPost.go {Rb : List ℕ → σ → Prop} {x : σ} {p v : ℕ} {g' : List ℕ} (hx : Lb x)
    (hp : p < K) (h' : UpPost t h K Rb start x p g' v) :
    Rb g' (Move.cur x ((t.capMove h K start sink).go 0 p x)) ∧
      v = Move.tok ((t.capMove h K start sink).go 0 p x) := by
  simp only [Move.go, ↓reduceIte]
  rcases h' with ⟨y, q, hu, rfl, hRb⟩ | ⟨hn, rfl, hRb⟩
  · simp only [capMove_up_of hT hx hp hu, Move.cur, Move.tok]; exact ⟨hRb, trivial⟩
  · have : (t.capMove h K start sink).up p x = none := by
      simp only [capMove]; rw [dite_eq_right]; rintro ⟨r, hr⟩; exact hn ⟨_, _, hr⟩
    simp only [this, Move.cur, Move.tok]; exact ⟨hRb, trivial⟩

/-- The postcondition of the inverse move is that of the capped move. -/
theorem DownPost.go {Rb : List ℕ → σ → Prop} {y : σ} {q v : ℕ} {g' : List ℕ} (hy : Lb y)
    (h' : DownPost t h K Rb sink port y q g' v) :
    Rb g' (Move.cur y ((t.capMove h K start sink).go 1 q y)) ∧
      v = Move.tok ((t.capMove h K start sink).go 1 q y) := by
  simp only [Move.go, one_ne_zero, ↓reduceIte]
  rcases h' with ⟨z, hd, rfl, hRb⟩ | ⟨hn, rfl, hRb⟩
  · simp only [capMove_down_of hT hy hd, Move.cur, Move.tok]; exact ⟨hRb, trivial⟩
  · have : (t.capMove h K start sink).down q y = none := by
      simp only [capMove]; rw [dite_eq_right]; rintro ⟨r, hr⟩; exact hn ⟨_, hr⟩
    simp only [this, Move.cur, Move.tok]; exact ⟨hRb, trivial⟩

end CapMove

end Tour

/-! ### Lifting a move along words

The tour of one level of a nested construction: from a start with port `p`, read the word
`word p` letter by letter, moving the cursor up by the move of the level below at each
letter. Its capped move `lift` is the move of the next level, and `lev` iterates this. -/

namespace Lift

variable {σ : Type}

/-- A start with a port, a node with the letters that remain, and a node after a move of the
level below, with its token. -/
inductive Node
  | start (p : ℕ)
  | rdy (w : List ℕ)
  | got (q : ℕ) (w : List ℕ)

/-- The tour of a level, with words of length at most `m` and the move `M` of the level below.
Candidates below `K` name starts, the next `K` name a move with a token. -/
def tour (K m : ℕ) (word : ℕ → List ℕ) (M : Move σ) : Tour σ Node where
  step
    | (x, .start p) => some (x, .rdy (word p))
    | (_, .rdy []) => none
    | (x, .rdy (c :: w)) => (M.up c x).map fun r => (r.2, .got r.1 w)
    | (x, .got _ w) => some (x, .rdy w)
  pre
    | (_, .start _), _ => none
    | (y, .rdy w), i => if i < K then (if word i = w then some (y, .start i) else none)
        else some (y, .got (i - K) w)
    | (y, .got q w), _ => (M.down q y).map fun r => (r.2, .rdy (r.1 :: w))
  nc
    | .start _ => 0
    | .rdy w => if w.length < m then 2 * K else K
    | .got _ _ => 1
  idx
    | .start p => p
    | .rdy _ => 0
    | .got q _ => K + q
  mark
    | .start _ => true
    | _ => false
  final
    | .rdy [] => true
    | _ => false

/-- The port of a start. -/
def port : Node → ℕ
  | .start p => p
  | .rdy w => w.headD 0
  | .got q _ => q

/-- The nodes that occur, also in no run from a start. -/
def NodeOK (K m : ℕ) : Node → Prop
  | .start p => p < K
  | .rdy w => w.length ≤ m ∧ ∀ c ∈ w, c < K
  | .got q w => q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K

/-- Legal states: a cursor satisfying `Q` and a node that occurs. -/
def Legal (K m : ℕ) (Q : σ → Prop) (z : σ × Node) : Prop := Q z.1 ∧ NodeOK K m z.2

/-- The words of ports. -/
def WordOK (K m : ℕ) (word : ℕ → List ℕ) : Prop :=
  ∀ p < K, (word p).length ≤ m ∧ ∀ c ∈ word p, c < K

variable {K m : ℕ} {word wd : ℕ → List ℕ} {M : Move σ} {Q : σ → Prop}

theorem sound (hM : M.Valid K Q) (hw : WordOK K m word) : (tour K m word M).Sound (Legal K m
    Q) where
  step_eq := by
    rintro ⟨y, p | w | ⟨q, w⟩⟩ ⟨x, k⟩ i ⟨hQ, hP⟩ hi hx
    · simp [tour] at hi
    · simp only [tour] at hx
      split at hx
      · split at hx
        · next h₁ h₂ => cases hx; simp [tour, h₂]
        · simp at hx
      · next h => cases hx; simp [tour]; omega
    · obtain rfl : i = 0 := by simpa [tour] using hi
      simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      simp [tour, (hM.down_eq hP.1 hQ hd).2.2]
  pre_eq := by
    rintro ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ ⟨y, k⟩ ⟨hQ, hP⟩ hs
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hp : p < K := hP
      simp only [tour, hp, ↓reduceIte, and_true]
      split <;> omega
    · simp [tour] at hs
    · simp only [tour, Option.map_eq_some_iff] at hs
      obtain ⟨⟨q, y'⟩, hu, hs⟩ := hs
      cases hs
      simp [tour, (hM.up_eq (hP.2 c (by simp)) hQ hu).2.2]
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨hq, hw', -⟩ := hP
      simp [tour, hw']
      omega
  pre_legal := by
    rintro ⟨y, p | w | ⟨q, w⟩⟩ ⟨x, k⟩ i ⟨hQ, hP⟩ hi hx
    · simp [tour] at hi
    · simp only [tour] at hx hi
      split at hx
      · split at hx
        · cases hx; exact ⟨hQ, by simpa [NodeOK]⟩
        · simp at hx
      · next hK =>
        cases hx
        split at hi
        · next h => exact ⟨hQ, show i - K < K by omega, h, hP.2⟩
        · omega
    · simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      obtain ⟨hp, hQ', -⟩ := hM.down_eq hP.1 hQ hd
      refine ⟨hQ', hP.2.1, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hp
      · exact hP.2.2 c hc
  step_legal := by
    rintro ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ ⟨y, k⟩ ⟨hQ, hP⟩ hs
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨hQ, hw p hP⟩
    · simp [tour] at hs
    · simp only [tour, Option.map_eq_some_iff] at hs
      obtain ⟨⟨q, y'⟩, hu, hs⟩ := hs
      cases hs
      obtain ⟨hq, hQ', -⟩ := hM.up_eq (hP.2 c (by simp)) hQ hu
      exact ⟨hQ', hq,
        by have := hP.1; simp only [List.length_cons] at this; omega,
        fun e he => hP.2 e (by simp [he])⟩
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨hQ, hP.2.1.le, hP.2.2⟩
  mark_nc := by
    rintro (p | w | ⟨q, w⟩) h <;> simp [tour] at h ⊢

/-- The height of the tree of a node. -/
def height (m : ℕ) : Node → ℕ
  | .start _ => 1
  | .rdy w => 2 * (m - w.length) + 2
  | .got _ w => 2 * (m - w.length) + 1

theorem below (hM : M.Valid K Q) {h : ℕ} {y : σ × Node} (hy : Legal K m Q y)
    (hh : height m y.2 ≤ h) : (tour K m word M).Below h y := by
  induction h generalizing y with
  | zero => obtain ⟨y, p | w | ⟨q, w⟩⟩ := y <;> simp [height] at hh
  | succ h ih =>
    obtain ⟨y, p | w | ⟨q, w⟩⟩ := y
    · exact .inl rfl
    · refine .inr fun i hi x hx => ?_
      simp only [tour] at hx hi
      split at hx
      · split at hx
        · cases hx; exact ih ⟨hy.1, by simpa [NodeOK]⟩ (by simp only [height] at hh ⊢; omega)
        · simp at hx
      · next hK =>
        cases hx
        split at hi
        · next hw =>
          exact ih ⟨hy.1, show NodeOK K m (.got _ w) from ⟨by omega, hw, hy.2.2⟩⟩
            (by simp only [height] at hh ⊢; omega)
        · omega
    · refine .inr fun i hi x hx => ?_
      simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      obtain ⟨hp, hQ', -⟩ := hM.down_eq hy.2.1 hy.1 hd
      refine ih ⟨hQ', hy.2.2.1, fun c hc => ?_⟩ ?_
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact hp
        · exact hy.2.2.2 c hc
      · have := hy.2.2.1
        simp only [height, List.length_cons] at hh ⊢
        omega

theorem ends (hM : M.Valid K Q) (hw : WordOK K m word) {z : σ × Node} (hz : Legal K m Q z) :
    ∃ n y, (tour K m word M).stepN n z = some y ∧ (tour K m word M).step y = none := by
  have key : ∀ (w : List ℕ) (x : σ), Q x → (∀ c ∈ w, c < K) →
      ∃ n y, (tour K m word M).stepN n (x, .rdy w) = some y ∧
        (tour K m word M).step y = none := by
    intro w
    induction w with
    | nil => exact fun x _ _ => ⟨0, _, rfl, rfl⟩
    | cons c w ih =>
      intro x hQ hw
      rcases hu : M.up c x with _ | ⟨q, y⟩
      · exact ⟨0, _, rfl, by simp [tour, hu]⟩
      · obtain ⟨n, z, hz, hz'⟩ := ih y (hM.up_eq (hw c (by simp)) hQ hu).2.1
          fun e he => hw e (by simp [he])
        refine ⟨n + 2, z, ?_, hz'⟩
        rw [Tour.stepN_succ', show (tour K m word M).step (x, .rdy (c :: w)) = some (y, .got q w) by
          simp [tour, hu], Option.bind_some, Tour.stepN_succ']
        exact hz
  obtain ⟨x, p | w | ⟨q, w⟩⟩ := z
  · obtain ⟨n, y, h, h'⟩ := key _ x hz.1 (hw p hz.2).2
    exact ⟨n + 1, y, by rw [Tour.stepN_succ']; exact h, h'⟩
  · exact key w x hz.1 hz.2.2
  · obtain ⟨n, y, h, h'⟩ := key w x hz.1 hz.2.2.2
    exact ⟨n + 1, y, by rw [Tour.stepN_succ']; exact h, h'⟩

theorem hyp (hM : M.Valid K Q) (hw : WordOK K m word) :
    (tour K m word M).Hyp (Legal K m Q) Q .start (.rdy []) port K (2 * K + 1) (2 * m + 2) where
  sound := sound hM hw
  nc_le := by rintro ⟨x, p | w | ⟨q, w⟩⟩ _ <;> simp only [tour] <;> (try split) <;> omega
  idx_le := by
    rintro ⟨x, p | w | ⟨q, w⟩⟩ ⟨-, h⟩ <;> simp only [tour, NodeOK] at h ⊢ <;> omega
  base h := h.1
  start_legal hx hp := ⟨hx, hp⟩
  start_mark _ := rfl
  port_start := by
    rintro ⟨x, p | w | ⟨q, w⟩⟩ ⟨-, h⟩ hm <;> simp [tour] at hm
    exact ⟨rfl, h⟩
  sink_legal hx := ⟨hx, by simp [NodeOK]⟩
  sink_step _ := rfl
  sink_final := rfl
  final_sink := by rintro ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ - h <;> simp [tour] at h ⊢
  port_eq _ := rfl
  below {y} hy _ := below hM hy (by obtain ⟨x, p | w | ⟨q, w⟩⟩ := y <;> simp [height]; omega)
  ends hz := ends hM hw hz

/-- The move of the next level: the capped move of the tour. -/
noncomputable def lift (K m : ℕ) (word : ℕ → List ℕ) (M : Move σ) : Move σ :=
  (tour K m word M).capMove (2 * m + 2) K .start (.rdy [])

theorem lift_valid (hM : M.Valid K Q) (hw : WordOK K m word) : (lift K m word M).Valid K Q :=
  Tour.capMove_valid (hyp hM hw)

/-- The moves of the levels: level `0` is `M₀`, level `j + 1` lifts level `j` with the words
`word (j + 1)`. -/
noncomputable def lev (K m : ℕ) (word : ℕ → ℕ → List ℕ) (M₀ : Move σ) : ℕ → Move σ
  | 0 => M₀
  | j + 1 => lift K m (word (j + 1)) (lev K m word M₀ j)

theorem lev_valid {word : ℕ → ℕ → List ℕ} {M₀ : Move σ} (hM : M₀.Valid K Q)
    (hw : ∀ j, WordOK K m (word j)) (j : ℕ) : (lev K m word M₀ j).Valid K Q := by
  induction j with
  | zero => exact hM
  | succ j ih => exact lift_valid ih (hw _)


end Lift

end Turing.CounterProgram.WithCalls
