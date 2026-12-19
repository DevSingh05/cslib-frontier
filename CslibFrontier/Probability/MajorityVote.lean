/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority votes over uniform and finite weighted sample spaces

Generalizes `Cslib.card_filter_card_filter_le_le` (the `(8 / 9) ^ r` bound for advantage `2 / 3`)
to any error fraction `ε < 1 / 2` over uniform spaces (`card_filter_card_filter_le_of_err_lt_half`,
derived from `Cslib.Probability.PMF.iid_card_ge_le`), and supplies the odd-trial exponential Markov
bound (`odd_majority_error_le`) for arbitrary finite weighted distributions with single-trial error
at most `1 / 3`.

## Main results

* `Cslib.card_filter_card_filter_le_of_err_lt_half`: if at least `(1 - ε) * |Ω|` elements of `Ω`
  lie in `G` (`0 ≤ ε < 1 / 2`), at most a `(4 * ε * (1 - ε)) ^ r` fraction of `2 r`-tuples over `Ω`
  have at most `r` entries in `G`.
* `Cslib.odd_majority_error_le`: if a single trial from a finite weighted distribution errs with
  probability at most `1 / 3`, then across `2 * m + 1` independent trials at least `m + 1` trials
  err with probability at most `(2 / 3) * (8 / 9) ^ m`.

## References

* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.4][AroraBarak09]
-/

public section

namespace Cslib

/-- **Majority-vote counting bound for any advantage `ε < 1 / 2`.** If at least `(1 - ε) * |Ω|`
elements of `Ω` lie in `G` (`0 ≤ ε < 1 / 2`), then among the `2 r`-tuples over `Ω`, those with at
most `r` entries in `G` make up at most a `(4 * ε * (1 - ε)) ^ r` fraction. -/
theorem card_filter_card_filter_le_of_err_lt_half {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Finset Ω) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2)
    (hG : (1 - ε) * (Fintype.card Ω : ℝ) ≤ G.card) (r : ℕ) :
    ((Finset.univ.filter fun ω : Fin (2 * r) → Ω =>
      (Finset.univ.filter fun i => ω i ∈ G).card ≤ r).card : ℝ) ≤
      (4 * ε * (1 - ε)) ^ r * (Fintype.card Ω : ℝ) ^ (2 * r) := by
  rcases r.eq_zero_or_pos with rfl | hr_pos
  · simp only [Nat.mul_zero, pow_zero, mul_one]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  rcases isEmpty_or_nonempty Ω with hEmpty | hNonempty
  · have : IsEmpty (Fin (2 * r) → Ω) := ⟨fun f => hEmpty.false (f ⟨0, by lia⟩)⟩
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (by nlinarith) r) (by positivity)
  classical
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let bad : Ω → Bool := fun x => decide (x ∉ G)
  have hq_le : (((Probability.PMF.uniformOfFintype Ω).map bad) true).toReal ≤ ε := by
    have hbad : (Finset.univ.filter fun x => bad x = true) = Gᶜ := by
      ext x
      simp [bad]
    rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true, hbad, Finset.dens_eq_card_div_card,
      NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, Finset.card_compl,
      Nat.cast_sub (Finset.card_le_univ G), div_le_iff₀ hN]
    linarith
  have hiid := Probability.PMF.iid_card_ge_le hq_le hε₁.le r
  rw [Probability.PMF.iid_map, Probability.PMF.iid_uniformOfFintype,
    PMF.toOuterMeasure_map_apply] at hiid
  have hpre : (fun (ω : Fin (2 * r) → Ω) i => bad (ω i)) ⁻¹'
      {v : Fin (2 * r) → Bool | r ≤ (Finset.univ.filter fun i => v i = true).card} =
      {ω | (Finset.univ.filter fun i => ω i ∈ G).card ≤ r} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad, decide_eq_true_eq]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * r)))) (fun i => ω i ∈ G)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    lia
  rw [hpre] at hiid
  have hcount := Probability.PMF.card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le
    (fun (ω : Fin (2 * r) → Ω) => (Finset.univ.filter fun i => ω i ∈ G).card ≤ r) hiid
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hcount
  exact hcount.trans_eq (mul_comm _ _)

/-- **Odd-trial majority amplification for finite weighted distributions**: if a single trial errs
(`P a`) with probability at most `1 / 3` under nonnegative weights `w` summing to `1`, then across
`2 * m + 1` independent trials at least `m + 1` trials err with probability at most
`(2 / 3) * (8 / 9) ^ m`. -/
theorem odd_majority_error_le {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : α, w a = 1) (P : α → Prop) [DecidablePred P]
    (hp : ∑ a : α, w a * (if P a then (1 : ℝ) else 0) ≤ 1 / 3) (m : ℕ) :
    ∑ τ : Fin (2 * m + 1) → α, (∏ j : Fin (2 * m + 1), w (τ j)) *
        (if m + 1 ≤ (Finset.univ.filter fun j : Fin (2 * m + 1) => P (τ j)).card
          then (1 : ℝ) else 0) ≤
      (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ m := by
  have hsingle : ∑ a : α, w a * (if P a then (2 : ℝ) else 1) ≤ 4 / 3 := by
    have hsplit : ∀ a : α, w a * (if P a then (2 : ℝ) else 1) =
        w a + w a * (if P a then (1 : ℝ) else 0) := fun a => by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, hw1]
    linarith
  have hterm : ∀ τ : Fin (2 * m + 1) → α,
      (2 : ℝ) ^ (m + 1) * ((∏ j : Fin (2 * m + 1), w (τ j)) *
        (if m + 1 ≤ (Finset.univ.filter fun j : Fin (2 * m + 1) => P (τ j)).card
          then (1 : ℝ) else 0)) ≤
      ∏ j : Fin (2 * m + 1), w (τ j) * (if P (τ j) then (2 : ℝ) else 1) := fun τ => by
    have hpeq : ∏ j : Fin (2 * m + 1), w (τ j) * (if P (τ j) then (2 : ℝ) else 1) =
        (∏ j : Fin (2 * m + 1), w (τ j)) *
          (2 : ℝ) ^ (Finset.univ.filter fun j : Fin (2 * m + 1) => P (τ j)).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
        mul_one]
    rw [hpeq]
    have hw_nn : 0 ≤ ∏ j : Fin (2 * m + 1), w (τ j) := Finset.prod_nonneg fun j _ => hw0 (τ j)
    by_cases hmaj : m + 1 ≤ (Finset.univ.filter fun j : Fin (2 * m + 1) => P (τ j)).card
    · rw [ite_eq_left hmaj, mul_one, mul_comm ((2 : ℝ) ^ (m + 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmaj) hw_nn
    · rw [ite_eq_right hmaj, mul_zero, mul_zero]
      exact mul_nonneg hw_nn (by positivity)
  have hsum_le :
      (2 : ℝ) ^ (m + 1) * ∑ τ : Fin (2 * m + 1) → α, (∏ j : Fin (2 * m + 1), w (τ j)) *
          (if m + 1 ≤ (Finset.univ.filter fun j : Fin (2 * m + 1) => P (τ j)).card
            then (1 : ℝ) else 0) ≤
        (4 / 3 : ℝ) ^ (2 * m + 1) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ τ : Fin (2 * m + 1) → α,
              ∏ j : Fin (2 * m + 1), w (τ j) * (if P (τ j) then (2 : ℝ) else 1) :=
            Finset.sum_le_sum fun τ _ => hterm τ
      _ = (∑ a : α, w a * (if P a then (2 : ℝ) else 1)) ^ (2 * m + 1) := by
            rw [← Fintype.prod_sum (fun (_ : Fin (2 * m + 1)) (a : α) =>
                w a * (if P a then (2 : ℝ) else 1)),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3 : ℝ) ^ (2 * m + 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun a _ =>
              mul_nonneg (hw0 a) (by split_ifs <;> norm_num)) hsingle _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [← le_div_iff₀' h2pos] at hsum_le
  refine hsum_le.trans_eq ?_
  have hpow : (4 / 3 : ℝ) ^ (2 * m + 1) = (4 / 3 : ℝ) * ((16 / 9 : ℝ) ^ m) := by
    rw [pow_succ', pow_mul]; norm_num
  rw [hpow, pow_succ', show (8 / 9 : ℝ) ^ m = (16 / 9 : ℝ) ^ m / (2 : ℝ) ^ m by
    rw [← div_pow]; norm_num]
  field_simp
  ring

end Cslib
