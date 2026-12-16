/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep

/-!
# The need of the step of the descent tour

The step procedure of the descent tour (`PositionDescent.stepBody`) calls a row procedure with a
frame of the digits of the node, a token and constants (`PositionDescent.sCall`). With the budgets
of the rows (`PositionDescent.Budgeted`), the digits of a legal node are at most a multiple of the
budget spent since the root and of the slack of the group of the call
(`PositionDescent.bits_le`), and the encoding of its numbers is linear in them
(`Turing.CounterProgram.WithCalls.Nums.len_enc_le`). So if the row procedure at a row needs at
most `A` times its budget, plus a multiple of the budget spent since the root, less `β` times the
slack of its group, the step needs at most `A` times the budget of the root plus a constant: the
need form `α·M − β·d` of the position procedures carries over to the tour.

## Main results

* `PositionDescent.len_pk_le`, `PositionDescent.len_enc_nums_le`: the digits of a packed node.
* `PositionDescent.need_data`: the row and group of the call at a legal node, and the size of the
  node by the budgets.
* `PositionDescent.step_need_le`: the need of the step, by the budget of the root.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}
variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- The digits of the packing of a node: those of its encoded numbers, and three digits of `B`. -/
theorem len_pk_le {B : ℕ} (hB : 7 ≤ B) (k : Node) :
    Nums.len (D.pk root B k) ≤ Nums.len (Nums.enc k.nums) + 3 * Nums.len B + 1 := by
  refine Nums.len_le_of_lt_two_pow (lt_of_lt_of_le (pk_lt hB k) ?_)
  have hE := Nums.lt_two_pow_len (Nums.enc k.nums)
  have hBl := Nums.lt_two_pow_len B
  have h1 : B * B * B ≤ (2 ^ Nums.len B) ^ 3 := by
    rw [pow_three, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hBl.le hBl.le) hBl.le
  calc 2 * B * B * B * (Nums.enc k.nums + 1)
      = 2 * (B * B * B) * (Nums.enc k.nums + 1) := by ring
    _ ≤ 2 * (2 ^ Nums.len B) ^ 3 * 2 ^ Nums.len (Nums.enc k.nums) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) (Nat.succ_le_of_lt hE)
    _ = 2 ^ (Nums.len (Nums.enc k.nums) + 3 * Nums.len B + 1) := by ring

theorem sum_len_recNums (rs : List Record) :
    ((recNums rs).map Nums.len).sum = (rs.map Record.bits).sum ∧
      (recNums rs).length = 3 * rs.length := by
  induction rs with
  | nil => simp [recNums]
  | cons r rs ih =>
    simp only [recNums, List.map_cons, List.sum_cons, List.length_cons, Record.bits,
      Nums.len_eq_size] at ih ⊢
    omega

/-- The digits of the numbers of a node: its binary digits and those of its tag. -/
theorem len_enc_nums_le (k : Node) :
    Nums.len (Nums.enc k.nums) ≤ 2 * k.bits + 9 * k.records.length + 18 := by
  refine (Nums.len_enc_le _).trans ?_
  have tag : ∀ t ≤ 5, Nums.len t ≤ 3 := fun t ht => Nums.len_le_of_lt_two_pow (by omega)
  cases k with
  | start i => simp [Node.nums, Node.bits, Node.own, Node.records, Nums.len_eq_size]
  | walk rs ℓ o | chosen rs ℓ o | pop rs ℓ o =>
    obtain ⟨h1, h2⟩ := sum_len_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own, Nums.len_eq_size] at tag ⊢
    have := tag 1; have := tag 2; have := tag 5
    omega
  | arrived rs r =>
    obtain ⟨h1, h2⟩ := sum_len_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own, Record.bits, Nums.len_eq_size] at tag ⊢
    have := tag 3
    omega
  | done rs =>
    obtain ⟨h1, h2⟩ := sum_len_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own, Nums.len_eq_size] at tag ⊢
    have := tag 4
    omega


/-- The row and the group code of the row procedure that the step calls at a legal node (or of
the row of its records), with the size of the node by the budget spent since the root and the
slack of that group. -/
theorem need_data (hBud : D.Budgeted budget slack α) {nRow : List Record → ℕ → ℕ} {k : Node}
    (hk : D.NodeLegal root k) :
    ∃ rs c ℓ, D.row root rs = some c ∧ (stepNeed nRow k = nRow rs ℓ ∨ stepNeed nRow k = 0) ∧
      k.bits ≤ α * (budget root - budget c) + α * slack c ℓ + Nat.size D.ports ∧
      k.records.length ≤ budget root - budget c + 1 ∧ budget c ≤ budget root := by
  have gen : ∀ {c}, D.row root k.records = some c →
      (stepNeed nRow k = nRow k.records k.code ∨ stepNeed nRow k = 0) →
      ∃ rs c ℓ, D.row root rs = some c ∧ (stepNeed nRow k = nRow rs ℓ ∨ stepNeed nRow k = 0) ∧
        k.bits ≤ α * (budget root - budget c) + α * slack c ℓ + Nat.size D.ports ∧
        k.records.length ≤ budget root - budget c + 1 ∧ budget c ≤ budget root := by
    intro c hc hs
    have := length_add_budget_le (D := D) (root := root) hBud hc
    exact ⟨k.records, c, k.code, hc, hs, bits_le (D := D) (root := root) hBud hk hc, by omega,
      by omega⟩
  cases k with
  | start i => exact gen rfl (Or.inl rfl)
  | walk rs ℓ o => obtain ⟨-, c, hc, -⟩ := hk; exact gen hc (Or.inl rfl)
  | chosen rs ℓ e => obtain ⟨-, c, hc, -⟩ := hk; exact gen hc (Or.inl rfl)
  | arrived rs r => obtain ⟨-, c, hc, -⟩ := hk; exact gen hc (Or.inl rfl)
  | pop rs ℓ n => obtain ⟨-, c, hc, -⟩ := hk; exact gen hc (Or.inr rfl)
  | done rs =>
    cases rs with
    | nil => exact gen rfl (Or.inr rfl)
    | cons r rs =>
      obtain ⟨hs, hrow'⟩ := hk
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hrow'
      obtain ⟨l, hl, -⟩ := row_cons_eq_some.mp hc'
      obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
      have h1 := stack_bits_le (D := D) (root := root) hBud hs.1 hc
      have h2 := hBud.record_le (hs.2 c hc)
      have h3 := length_add_budget_le (D := D) (root := root) hBud hc
      refine ⟨rs, c, r.code, hc, Or.inl rfl, ?_, ?_, by omega⟩
      · simp only [Node.bits, Node.records, Node.own, List.map_cons, List.sum_cons]
        rw [Nat.mul_sub]
        omega
      · simp only [Node.records, List.length_cons]
        omega

/-- **The need of the step procedure**: if the row procedure at a row `c` and group code `ℓ` needs
at most `A` times the budget of `c`, plus `γ` times the budget spent since the root (for the
records that it gets), less `β` times the slack of `ℓ`, then the step at every legal node needs at
most `A` times the budget of the root, plus a constant in the digits of the ports, the tokens and
`B`. The frame of the step is linear in the digits of the node, which are paid by the budget spent
since the root and the slack of the group. -/
theorem step_need_le (hBud : D.Budgeted budget slack α) {nRow : List Record → ℕ → ℕ}
    {β γ A cR : ℕ} (hnRow : ∀ {rs c ℓ}, D.row root rs = some c →
      nRow rs ℓ + β * slack c ℓ ≤ A * budget c + γ * (budget root - budget c) + cR)
    (hβ : 64 * α ≤ β) (hA : 64 * α + 288 + γ ≤ A) {B : ℕ} (hB : 7 ≤ B) {k : Node}
    (hk : D.NodeLegal root k) :
    16 * (2 * D.sCall root B k + 1) + 1 + stepNeed nRow k ≤
      A * budget root + cR + 64 * Nat.size D.ports + 512 * Nums.len D.tokens +
        224 * Nums.len B + 3000 := by
  obtain ⟨rs, c, ℓ, hc, hst, hbits, hlen, hMc⟩ := need_data (nRow := nRow) hBud hk
  have hrow := hnRow (ℓ := ℓ) hc
  have h1 := len_pk_le (D := D) (root := root) hB k
  have h2 := len_enc_nums_le k
  set X := budget root - budget c
  have hX : (64 * α + 288 + γ) * X ≤ A * X := Nat.mul_le_mul_right X hA
  have hS : 64 * α * slack c ℓ ≤ β * slack c ℓ := Nat.mul_le_mul_right _ hβ
  have hAX : A * X + A * budget c = A * budget root := by
    rw [← mul_add]
    congr 1
    omega
  have e1 : (64 * α + 288 + γ) * X = 64 * (α * X) + 288 * X + γ * X := by ring
  have e2 : 64 * α * slack c ℓ = 64 * (α * slack c ℓ) := by ring
  simp only [sCall]
  rcases hst with h | h <;> rw [h] <;> omega

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
