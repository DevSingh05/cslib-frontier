/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

/-!
# Allowance potential for scored-contour frames

A suspended frame of the scored contour lives in a row with table clock `n` and works on one
producing group `k` of that row, whose slack is `s_k = dyadicSlack (groups n) k`. Its
*allowance* is

  `w(n, k) = b · (n + 1) - a · s_k`,

for a slack rate `a` and a clock rate `b ≥ a`. This allowance pays for two classes of descent by
a multiple of the caller's slack:

* a call to an earlier group `j < k` of the same row lowers it by at least `a · s_k`, since
  earlier groups have at least twice the slack;
* a call to a lower row whose clock is below `n` by at least `s_k` lowers it by at least
  `(b - a) · s_k`, whatever group the callee works on.

For a chain from clock `n` to clock `n'`, the allowance drop is the clock term
`b * (n - n')` plus the difference between the final and initial slack deductions.
The slack term can pay for earlier-group calls at the same clock. The absolute bound is
`b * (n + 1)` at the outermost frame. A single extra digit-place charge at the root
can be added using `sum_add_le_root`. Same-clock calls within one group use the evaluation tiers
in `CallBudget.lean`.

## Main results

* `allowance_add`: with `a ≤ b` the subtraction in the allowance is exact.
* `allowance_earlier_charge`: an earlier-group call pays a frame of size `S · s_k` and leaves
  `(a - S) · s_k` of the allowance decrease.
* `allowance_child_charge`: a lower-row call with clock drop `s_k` pays its frame and leaves
  `(b - a - S) · s_k`.
* `TerminalFrame.allowance_read_charge`: a present terminal record, together with its stack
  delimiter, is paid by the allowance decrease into the row it reads (via `read_charge`).
* `sum_add_le`, `sum_add_le_root`: telescoping a chain of frames along the allowance, with an
  additive extra charge per frame, or a single root charge.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib.RowCompression

/-- The allowance of a frame working on group `k` of a row with table clock `n`, at slack rate
`a` and clock rate `b`. With `a ≤ b` it is never truncated (`allowance_add`). -/
@[expose] def allowance (a b n k : ℕ) : ℕ :=
  b * (n + 1) - a * dyadicSlack (groups n) k

/-- An earlier producing group has at least twice the slack of a later actual group. -/
private theorem two_mul_dyadicSlack_le {m j k : ℕ} (hjk : j < k) (hk : k < m) :
    2 * dyadicSlack m k ≤ dyadicSlack m j := by
  unfold dyadicSlack
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- With a slack rate at most the clock rate, the slack term never exceeds the clock term. -/
theorem allowance_add {a b : ℕ} (hab : a ≤ b) (n k : ℕ) :
    allowance a b n k + a * dyadicSlack (groups n) k = b * (n + 1) := by
  have h : a * dyadicSlack (groups n) k ≤ b * (n + 1) :=
    Nat.mul_le_mul hab (dyadicSlack_groups_le n k)
  unfold allowance
  omega

/-- The allowance is at most the clock term. -/
theorem allowance_le (a b n k : ℕ) : allowance a b n k ≤ b * (n + 1) :=
  Nat.sub_le _ _

/-- Moving to an earlier actual group of the same row lowers the allowance by at least the
slack rate times the current group's slack. -/
theorem allowance_earlier {a b n j k : ℕ} (hab : a ≤ b) (hjk : j < k) (hk : k < groups n) :
    allowance a b n j + a * dyadicSlack (groups n) k ≤ allowance a b n k := by
  have hj := allowance_add hab n j
  have hk' := allowance_add hab n k
  have h2 : a * (2 * dyadicSlack (groups n) k) ≤ a * dyadicSlack (groups n) j :=
    Nat.mul_le_mul_left a (two_mul_dyadicSlack_le hjk hk)
  rw [Nat.mul_left_comm] at h2
  omega

/-- A frame of at most `S · s_k` bits suspended on an earlier group is paid by the allowance
decrease, which leaves `(a - S) · s_k` for the callee. -/
theorem allowance_earlier_charge {a b n j k S frame : ℕ} (hab : a ≤ b) (hS : S ≤ a)
    (hjk : j < k) (hk : k < groups n) (hframe : frame ≤ S * dyadicSlack (groups n) k) :
    frame + allowance a b n j + (a - S) * dyadicSlack (groups n) k ≤ allowance a b n k := by
  have h := allowance_earlier hab hjk hk
  have hsplit : a * dyadicSlack (groups n) k =
      S * dyadicSlack (groups n) k + (a - S) * dyadicSlack (groups n) k := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hS]
  omega

/-- A call into a lower row whose clock is smaller by at least the caller's slack lowers the
allowance by at least `(b - a)` times that slack, for any group of the callee. -/
theorem allowance_child {a b n k n' k' : ℕ} (hab : a ≤ b)
    (hdrop : n' + dyadicSlack (groups n) k ≤ n) :
    allowance a b n' k' + (b - a) * dyadicSlack (groups n) k ≤ allowance a b n k := by
  have hk := allowance_add hab n k
  have hle := allowance_le a b n' k'
  have hclock : b * (n' + 1) + b * dyadicSlack (groups n) k ≤ b * (n + 1) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left b (by omega)
  have hsplit : b * dyadicSlack (groups n) k =
      (b - a) * dyadicSlack (groups n) k + a * dyadicSlack (groups n) k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  omega

/-- A frame of at most `S · s_k` bits suspended on a lower row is paid by the allowance
decrease, which leaves `(b - a - S) · s_k` for the callee. -/
theorem allowance_child_charge {a b n k n' k' S frame : ℕ} (hab : a ≤ b) (hS : S ≤ b - a)
    (hdrop : n' + dyadicSlack (groups n) k ≤ n)
    (hframe : frame ≤ S * dyadicSlack (groups n) k) :
    frame + allowance a b n' k' + (b - a - S) * dyadicSlack (groups n) k ≤ allowance a b n k := by
  have h := allowance_child (k' := k') hab hdrop
  have hsplit : (b - a) * dyadicSlack (groups n) k =
      S * dyadicSlack (groups n) k + (b - a - S) * dyadicSlack (groups n) k := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hS]
  omega

variable {m : ℕ}

/-- A present terminal record suspended at its producing group is paid, together with its stack
delimiter, by the allowance decrease into the row it reads, for any group of that row. The
clock rate must exceed the slack rate by the record constant `C` of `read_charge`. -/
theorem TerminalFrame.allowance_read_charge (p : EstimatorParams) (rounds N : ℕ) :
    ∃ C : ℕ, ∀ {a b : ℕ} {f : TerminalFrame} {c : Context m} {r : Row m}
      {t : Desc.TerminalReadCall m} (k' : ℕ), a ≤ b → C ≤ b - a →
      c.row = some r → c.ValidGroup → f.read p rounds N c = some t →
      (encTerminalFrame f).length + 1 + allowance a b t.row.clock k' +
          (b - a - C) * f.slack r.query ≤
        allowance a b r.query.budget (r.query.producingGroup - f.groupLag) := by
  obtain ⟨C, hC⟩ := read_charge (m := m) p rounds N
  refine ⟨C, fun {a b f c r t} k' hab hS hr hg ht => ?_⟩
  obtain ⟨hdrop, hrecord⟩ := hC hr hg ht
  exact allowance_child_charge hab hS hdrop hrecord

/-- Telescoping along an allowance: if each frame's cost is paid by the decrease of the
potential `w` up to an extra charge, the total cost is the initial potential plus the extra
charges. -/
theorem sum_add_le (cost w extra : ℕ → ℕ) (l : ℕ)
    (h : ∀ i < l, cost i + w (i + 1) ≤ w i + extra i) :
    (∑ i ∈ Finset.range l, cost i) + w l ≤ w 0 + ∑ i ∈ Finset.range l, extra i := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hl := h l (Nat.lt_succ_self l)
    have hprev := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega

/-- The single-root-charge form: only the outermost frame pays an extra `place` (the digit place
of its arithmetic request), every other frame is paid by the allowance decrease alone. -/
theorem sum_add_le_root (cost w : ℕ → ℕ) (l place : ℕ)
    (root : 0 < l → cost 0 + w 1 ≤ w 0 + place)
    (h : ∀ i, 0 < i → i < l → cost i + w (i + 1) ≤ w i) :
    (∑ i ∈ Finset.range l, cost i) + w l ≤ w 0 + place := by
  have hsum := sum_add_le cost w (fun i => if i = 0 then place else 0) l fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa using root hi
    · simpa [hpos.ne'] using h i hpos hi
  have hextra : (∑ i ∈ Finset.range l, if i = 0 then place else 0) ≤ place := by
    rw [Finset.sum_ite_eq']
    split <;> simp
  omega

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
