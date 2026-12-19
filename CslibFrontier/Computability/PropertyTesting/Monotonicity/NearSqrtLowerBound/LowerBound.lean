/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.PCP.LocalTest.DecisionTree
import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distance
import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Indistinguishability
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Two-Sided `Ω(n ^ (1 / 2 - c))` Monotonicity Testing Lower Bound (`arXiv:2511.04558`)

This module closes the proof of Chen, Chen, Cui, Pires, and Stockwell
[ChenChenCuiPiresStockwell2025] (STOC 2026 Best Paper), combining the constant-distance NO
distribution (`Distance.lean`) with the closed-form adaptive indistinguishability bound
(`Indistinguishability.lean`) via majority amplification (`DecisionTree.seqFin`), Yao averaging
(`StdSimplex.exists_mem_support_le_sum_mul`), and asymptotic growth dominance
(`Real.eventually_mul_log_add_le_rpow`):

1. **Fixed-level adaptive lower bound (`adaptive_monotonicity_lower_fixedLevel`, Theorem 17):**
   For every `ℓ ≥ 1`, there exist constants `ε, C > 0` and `N₀ : ℕ` such that every two-sided
   adaptive `RandomizedDecisionTree (BitString n) Bool` distinguishing monotone functions from
   `ε`-far functions satisfies
   `C * n ^ (1 / 2 - 1 / (4 * ℓ + 2)) / (Nat.log 2 n + 1) ≤ μ.depth`.
2. **Main adaptive `Ω(n ^ (1 / 2 - c))` lower bound (`adaptive_monotonicity_nearSqrt_lower`,
   Theorem 1) and non-adaptive `PCP.LocalTest` corollary
   (`nonadaptive_localTest_monotonicity_nearSqrt_lower`):**
   For every `c > 0`, choosing `ℓ = ⌈1 / (2 * c)⌉₊ + 1` yields `ε > 0` and `N₀` such that every
   two-sided adaptive monotonicity tester (and every non-adaptive `PCP.LocalTest`) makes at least
   `n ^ (1 / 2 - c)` queries for all `n ≥ N₀`.

## Main results

* `Cslib.BitString.NearSqrtMono.adaptive_monotonicity_lower_fixedLevel`: **Theorem 17** of
  [ChenChenCuiPiresStockwell2025].
* `Cslib.BitString.NearSqrtMono.adaptive_monotonicity_nearSqrt_lower`: **Theorem 1** of
  [ChenChenCuiPiresStockwell2025].
* `Cslib.BitString.NearSqrtMono.nonadaptive_localTest_monotonicity_nearSqrt_lower`: non-adaptive
  `PCP.LocalTest` corollary.

## References

* [M. Chen, X. Chen, H. Cui, W. Pires, and J. Stockwell, *Boolean Function Monotonicity Testing
  Requires (Almost) `n ^ (1 / 2)` Queries*][ChenChenCuiPiresStockwell2025]
-/

public section

namespace Cslib.BitString.NearSqrtMono

open Finset Function Convexity
open scoped BigOperators

/-! ### Part 1: Majority vote tree via `DecisionTree.seqFin` -/

/-- Deterministic majority decision tree running `K` trees sequentially via `DecisionTree.seqFin`
and accepting iff at least `K / 2 + 1` of them output `true`. -/
private def majorityTree {ι : Type*} {K : ℕ} (ts : Fin K → DecisionTree ι Bool) :
    DecisionTree ι Bool :=
  (DecisionTree.seqFin ts).map fun bs => decide (K / 2 + 1 ≤ #{j : Fin K | bs j = true})

/-- Evaluation of `majorityTree ts` returns `decide (K / 2 + 1 ≤ #{j | (ts j).eval f = true})`. -/
private theorem eval_majorityTree {ι : Type*} {K : ℕ} (ts : Fin K → DecisionTree ι Bool)
    (f : ι → Bool) :
    (majorityTree ts).eval f = decide (K / 2 + 1 ≤ #{j : Fin K | (ts j).eval f = true}) := by
  simp [majorityTree]

/-- If every component tree has depth at most `d`, then `(majorityTree ts).depth ≤ K * d`. -/
private theorem depth_majorityTree_le {ι : Type*} {K d : ℕ} (ts : Fin K → DecisionTree ι Bool)
    (hd : ∀ j : Fin K, (ts j).depth ≤ d) :
    (majorityTree ts).depth ≤ K * d := by
  simpa [majorityTree] using DecisionTree.depth_seqFin_le ts hd

/-! ### Part 2: Majority amplification and Yao averaging -/

/-- Explicit half-amplification parameter `m = 6 * (144 * ℓ + 6)` sufficient to drive two-sided
error below `noDistConst ℓ / 4`. -/
private def ampHalf (ℓ : ℕ) : ℕ := 6 * (144 * ℓ + 6)

/-- Number of independent majority trials `2 * ampHalf ℓ + 1`. -/
private def ampTrials (ℓ : ℕ) : ℕ := 2 * ampHalf ℓ + 1

/-- At `m = ampHalf ℓ`, the amplified error is at most `noDistConst ℓ / 4`. -/
private theorem amp_error_le_noDistConst_div_four (ℓ : ℕ) :
    (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (ampHalf ℓ) ≤ noDistConst ℓ / 4 := by
  have h89 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
  have hpow : (8 / 9 : ℝ) ^ (ampHalf ℓ) ≤ (1 / 2 : ℝ) ^ (144 * ℓ + 6) := by
    rw [ampHalf, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h89 _
  calc (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (ampHalf ℓ)
      ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (144 * ℓ + 6) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = noDistConst ℓ / 4 := by
        unfold noDistConst
        rw [pow_add, one_div_pow, one_div_pow]
        norm_num
        ring

/-- Majority amplification of a two-sided `RandomizedDecisionTree (BitString n) Bool` over
`ampTrials ℓ` independent draws: produces a product distribution over deterministic trees of depth
at most `ampTrials ℓ * μ.depth` accepting every monotone function with probability at least
`1 - noDistConst ℓ / 4` and accepting every `noDistConst ℓ`-far function with probability at most
`noDistConst ℓ / 4`. -/
private theorem majority_amplified_bounds {n ℓ : ℕ} (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool, noDistConst ℓ ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    let Supp := {t : DecisionTree (BitString n) Bool // t ∈ μ.weights.support}
    let W : (Fin (ampTrials ℓ) → Supp) → ℝ := fun τ => ∏ j : Fin (ampTrials ℓ), μ.weights (τ j).val
    let treeOf : (Fin (ampTrials ℓ) → Supp) → DecisionTree (BitString n) Bool :=
      fun τ => majorityTree fun j => (τ j).val
    (∀ τ, 0 ≤ W τ) ∧ (∑ τ, W τ = 1) ∧ (∀ τ, (treeOf τ).depth ≤ ampTrials ℓ * μ.depth) ∧
    (∀ g : BitString n → Bool, Monotone g →
      1 - noDistConst ℓ / 4 ≤ ∑ τ, W τ * (if (treeOf τ).eval g = true then (1 : ℝ) else 0)) ∧
    (∀ f : BitString n → Bool, noDistConst ℓ ≤ relDistMonotone f →
      ∑ τ, W τ * (if (treeOf τ).eval f = true then (1 : ℝ) else 0) ≤ noDistConst ℓ / 4) := by
  classical
  dsimp only
  let Supp := {t : DecisionTree (BitString n) Bool // t ∈ μ.weights.support}
  let w : Supp → ℝ := fun t => μ.weights t.val
  have hw0 : ∀ t : Supp, 0 ≤ w t := fun t => μ.weights_nonneg t.val
  have hw1 : ∑ t : Supp, w t = 1 := Cslib.ForMathlib.Convexity.StdSimplex.sum_support_weights μ
  let m := ampHalf ℓ
  let K := ampTrials ℓ
  let W : (Fin K → Supp) → ℝ := fun τ => ∏ j : Fin K, w (τ j)
  have hW1 : ∑ τ : Fin K → Supp, W τ = 1 := by
    simp only [W]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (t : Supp) => w t),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw1, one_pow]
  have hKhalf : K / 2 + 1 = m + 1 := by
    simp only [K, ampTrials, m]
    omega
  have hbound (b : Bool) (h : BitString n → Bool) (hb : μ.errorProb (fun _ => !b) h ≤ 1 / 3) :
      ∑ τ : Fin K → Supp, W τ *
        (if (majorityTree fun j => (τ j).val).eval h = b then (1 : ℝ) else 0) ≤
        noDistConst ℓ / 4 := by
    have hfail := odd_majority_error_le w hw0 hw1 (fun t : Supp => t.val.eval h = b)
      ((μ.sum_support_weights_mul_ite_eval_eq b h).le.trans hb) m
    have hiff (τ : Fin K → Supp) :
        ((majorityTree fun j => (τ j).val).eval h = b) ↔
          m + 1 ≤ #{j : Fin K | (τ j).val.eval h = b} := by
      cases b
      · simp only [eval_majorityTree, decide_eq_false_iff_not, hKhalf]
        have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
          (fun j => (τ j).val.eval h = true)
        have hfl : (univ.filter fun j : Fin K => ¬ (τ j).val.eval h = true) =
            univ.filter fun j : Fin K => (τ j).val.eval h = false := by
          ext j
          cases (τ j).val.eval h <;> simp
        rw [hfl, card_univ, Fintype.card_fin] at hsum
        have hK : K = 2 * m + 1 := rfl
        omega
      · simp only [eval_majorityTree, hKhalf, decide_eq_true_eq]
    refine (Finset.sum_congr rfl fun τ _ =>
      congrArg (W τ * ·) (if_congr (hiff τ) rfl rfl)).trans_le
      (hfail.trans (amp_error_le_noDistConst_div_four ℓ))
  refine ⟨fun τ => Finset.prod_nonneg fun j _ => hw0 (τ j), hW1, fun τ =>
    depth_majorityTree_le (fun j => (τ j).val) fun j =>
      RandomizedDecisionTree.depth_le_depth (τ j).property, fun g hg => ?_,
    fun f hf => hbound true f (hsound f hf)⟩
  have hcomp : (∑ τ : Fin K → Supp,
        W τ * (if (majorityTree fun j => (τ j).val).eval g = true then (1 : ℝ) else 0)) +
      (∑ τ : Fin K → Supp,
        W τ * (if (majorityTree fun j => (τ j).val).eval g = false then (1 : ℝ) else 0)) = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun τ _ => by
      cases (majorityTree fun j => (τ j).val).eval g <;> simp).trans hW1
  linarith [hbound false g (hcomplete g hg)]

/-- Yao averaging after majority amplification: any bounded-error two-sided adaptive
`RandomizedDecisionTree (BitString n) Bool` distinguishing monotone functions from
`noDistConst ℓ`-far functions yields a single deterministic `DecisionTree (BitString n) Bool` of
depth at most `ampTrials ℓ * μ.depth` achieving distinguishing advantage at least
`noDistConst ℓ / 2` between `D_yes` and `D_no`. -/
private theorem exists_det_tree_advantage_ge {n ℓ : ℕ} (hn : 36 ≤ n)
    (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool, noDistConst ℓ ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    let r := Nat.sqrt n
    ∃ T : DecisionTree (BitString n) Bool, T.depth ≤ ampTrials ℓ * μ.depth ∧
      noDistConst ℓ / 2 ≤
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
            if T.eval (yesInstance M c) = true then (1 : ℝ) else 0) -
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
            if T.eval (noInstance M s b) = true then (1 : ℝ) else 0) := by
  classical
  dsimp only
  let r := Nat.sqrt n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Supp := {t : DecisionTree (BitString n) Bool // t ∈ μ.weights.support}
  let K := ampTrials ℓ
  let W : (Fin K → Supp) → ℝ := fun τ => ∏ j : Fin K, μ.weights (τ j).val
  let treeOf (τ : Fin K → Supp) : DecisionTree (BitString n) Bool :=
    majorityTree fun j => (τ j).val
  have ⟨hW0, hW1, hdepth, hmono_acc, hfar_acc⟩ := majority_amplified_bounds μ hcomplete hsound
  dsimp only at hW0 hW1 hdepth hmono_acc hfar_acc
  have hyes_avg : 1 - noDistConst ℓ / 4 ≤
      ∑ τ : Fin K → Supp, W τ *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if (treeOf τ).eval (yesInstance M c) = true then (1 : ℝ) else 0) := by
    simp_rw [Finset.mul_expect, ← Finset.expect_sum_comm]
    exact (by simp : 1 - noDistConst ℓ / 4 =
        𝔼 _M : MultiplexerTree n r ℓ, 𝔼 _c : LeafBits (2 ^ r) ℓ, (1 - noDistConst ℓ / 4)).trans_le
      (Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ =>
        hmono_acc (yesInstance M c) (monotone_yesInstance M c))
  have hno_avg :
      (∑ τ : Fin K → Supp, W τ *
          (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
            if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0)) ≤
        1 - 3 * noDistConst ℓ / 4 := by
    simp_rw [Finset.mul_expect, ← Finset.expect_sum_comm]
    have hpt (M : MultiplexerTree n r ℓ) (s : Fin n) (b : LeafBits (2 ^ r) ℓ) :
        (∑ τ : Fin K → Supp, W τ *
            (if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0)) ≤
          1 + noDistConst ℓ / 4 -
            if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
      by_cases hf : noDistConst ℓ ≤ relDistMonotone (noInstance M s b)
      · rw [ite_eq_left hf]
        linarith [hfar_acc (noInstance M s b) hf]
      · rw [ite_eq_right hf, sub_zero]
        have hle1 : ∑ τ : Fin K → Supp, W τ *
            (if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0) ≤ 1 :=
          (Finset.sum_le_sum fun τ _ => by split_ifs <;> linarith [hW0 τ]).trans_eq hW1
        linarith [noDistConst_pos ℓ]
    have hfar := prob_far_noInstance_ge (ℓ := ℓ) hn
    dsimp only at hfar
    calc _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
              (1 + noDistConst ℓ / 4 -
                if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0) :=
            Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun s _ =>
              Finset.expect_le_expect fun b _ => hpt M s b
      _ = 1 + noDistConst ℓ / 4 -
            𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
              if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
            simp_rw [Finset.expect_sub_distrib, Fintype.expect_const]
      _ ≤ 1 - 3 * noDistConst ℓ / 4 := by linarith
  let adv (τ : Fin K → Supp) : ℝ :=
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if (treeOf τ).eval (yesInstance M c) = true then (1 : ℝ) else 0) -
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if (treeOf τ).eval (noInstance M s b) = true then (1 : ℝ) else 0)
  have havg : noDistConst ℓ / 2 ≤ ∑ τ : Fin K → Supp, W τ * adv τ := by
    simp_rw [adv, mul_sub, Finset.sum_sub_distrib]
    linarith
  let μW : StdSimplex ℝ (Fin K → Supp) := StdSimplex.ofFintype W hW0 hW1
  obtain ⟨τ, -, hτ⟩ := μW.exists_mem_support_le_sum_mul fun τ => -adv τ
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hτ
  simp only [μW, StdSimplex.weights_ofFintype, mul_neg, Finset.sum_neg_distrib] at hτ
  exact ⟨treeOf τ, hdepth τ, by linarith⟩

/-! ### Part 3: Polylog-vs-polynomial dominance via `GrowthDominance` -/

/-- For any positive real `C` and `δ`, eventually `(Nat.log 2 n + 1 : ℝ) ≤ C * n ^ δ`. -/
private theorem exists_log_le_mul_rpow {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (Nat.log 2 n + 1 : ℝ) ≤ C * (n : ℝ) ^ δ := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
    (Real.eventually_mul_log_add_le_rpow (C * Real.log 2)⁻¹ C⁻¹ hδ)
  refine ⟨max 1 (Nat.ceil X), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hXn : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hbound := hX (n : ℝ) hXn
  have hnatlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).2 hnatlog
  have hmul : C * ((C * Real.log 2)⁻¹ * Real.log (n : ℝ) + C⁻¹) ≤ C * (n : ℝ) ^ δ :=
    mul_le_mul_of_nonneg_left hbound hC.le
  have hsimp : C * ((C * Real.log 2)⁻¹ * Real.log (n : ℝ) + C⁻¹) =
      Real.log (n : ℝ) / Real.log 2 + 1 := by
    field_simp
  linarith

/-! ### Part 4: Main adaptive and non-adaptive lower bounds -/

/-- **Theorem 17** ([Chen et al., Section 4][ChenChenCuiPiresStockwell2025]): for every fixed level
`ℓ ≥ 1`, there exist `ε, C > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every two-sided adaptive
`RandomizedDecisionTree (BitString n) Bool` distinguishing monotone functions from `ε`-far
functions makes at least `C * n ^ (1 / 2 - 1 / (4 * ℓ + 2)) / (Nat.log 2 n + 1)` queries. -/
theorem adaptive_monotonicity_lower_fixedLevel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (ε C : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ n ≥ N₀, ∀ μ : RandomizedDecisionTree (BitString n) Bool,
        (∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3) →
        (∀ f : BitString n → Bool, ε ≤ relDistMonotone f →
          μ.errorProb (fun _ => false) f ≤ 1 / 3) →
        C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ) ≤
          (μ.depth : ℝ) := by
  let ε := noDistConst ℓ
  have hε : 0 < ε := noDistConst_pos ℓ
  let C' : ℝ := ε / ((4 : ℝ) ^ (2 * ℓ - 1) * 4096)
  have hC'4 : C' ≤ 1 / 4 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (144 * ℓ) * (4 : ℝ) ^ (2 * ℓ - 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have hC'eq : C' = 1 / (98304 * ((2 : ℝ) ^ (144 * ℓ) * (4 : ℝ) ^ (2 * ℓ - 1))) := by
      dsimp only [C', ε, noDistConst]
      ring
    rw [hC'eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let K := ampTrials ℓ
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  let C : ℝ := C' / (K : ℝ)
  let N₂ := Nat.ceil ((4 * (2 * ℓ + 1 : ℝ)) / ε) + 36
  refine ⟨ε, C, max N₂ 64, hε, by positivity, fun n hn μ hcomplete hsound => ?_⟩
  have hn64 : 64 ≤ n := (le_max_right _ _).trans hn
  have hnN2 : N₂ ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTd, hadv⟩ := exists_det_tree_advantage_ge (ℓ := ℓ) (by omega) μ hcomplete hsound
  let r := Nat.sqrt n
  let q := K * μ.depth
  let t := 4 * (Nat.log 2 n + 1)
  let L : ℝ := Nat.log 2 n + 1
  let α : ℝ := 1 / 2 - 1 / (4 * (ℓ : ℝ) + 2)
  have hq_real : (q : ℝ) ≤ C' * (n : ℝ) ^ α / L :=
    (Nat.cast_mul K μ.depth).trans_le <| (mul_le_mul_of_nonneg_left hlt.le hKpos.le).trans_eq <| by
      dsimp only [C, L, α]
      rw [← mul_div_assoc, ← mul_assoc, mul_div_cancel₀ _ hKpos.ne']
  have h1log : (1 : ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hq_le_r : q ≤ r / 2 := by
    have hr_ge : (n : ℝ) ^ (1 / 2 : ℝ) < (r : ℝ) + 1 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by positivity)).2
        (by exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt n : n < (r + 1) ^ 2))
    have h1 : (q : ℝ) ≤ C' * (n : ℝ) ^ (1 / 2 : ℝ) / 1 := hq_real.trans
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
          (sub_le_self _ (by positivity))) (by positivity)) zero_lt_one h1log)
    have : 4 * q ≤ r + 1 := by
      exact_mod_cast (show (4 * q : ℝ) ≤ (r : ℝ) + 1 by
        nlinarith [Real.rpow_nonneg hnpos.le (1 / 2 : ℝ)])
    omega
  have hub := adaptive_tree_advantage_le (n := n) (ℓ := ℓ) (t := t) (q := q)
    (by omega) hℓ (by omega) hq_le_r T hTd
  have hterm1 : ((4 : ℝ) ^ (2 * ℓ - 1) * ((64 * r * t : ℕ) : ℝ) *
      (2 * (q : ℝ)) ^ (1 + 1 / (2 * (ℓ : ℝ)))) / (n : ℝ) ≤ ε / 8 := by
    set β : ℝ := 1 + 1 / (2 * (ℓ : ℝ))
    have hβ1 : 1 ≤ β := le_add_of_nonneg_right (by positivity)
    have hexp : α * β = 1 / 2 := by
      have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
      dsimp only [α, β]
      field_simp
      ring
    have h2q : (2 * (q : ℝ)) ^ β ≤ (2 * C') * (n : ℝ) ^ (1 / 2 : ℝ) / L :=
      calc (2 * (q : ℝ)) ^ β
          ≤ ((2 * C') * (n : ℝ) ^ α / L) ^ β := Real.rpow_le_rpow (by positivity)
              ((mul_le_mul_of_nonneg_left hq_real (by norm_num)).trans_eq (by ring)) (by positivity)
        _ = (2 * C') ^ β * (n : ℝ) ^ (1 / 2 : ℝ) / L ^ β := by
            rw [Real.div_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hexp]
        _ ≤ (2 * C') * (n : ℝ) ^ (1 / 2 : ℝ) / L := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hβ1) (by positivity))
            (by positivity)
            (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1log hβ1)
    have hrn_half : (r : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_right
        (Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : r ^ 2 ≤ n)))
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hnpos.le)
    have h64 : ((64 * r * t : ℕ) : ℝ) = 256 * (r : ℝ) * L := by
      push_cast [t, L]
      ring
    calc _ ≤ ((4 : ℝ) ^ (2 * ℓ - 1) * (256 * (r : ℝ) * L) *
            ((2 * C') * (n : ℝ) ^ (1 / 2 : ℝ) / L)) / (n : ℝ) := by
            rw [h64]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2q (by positivity))
              (by positivity)
      _ = (ε / 8) * ((r : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)) := by
            have : L ≠ 0 := by positivity
            dsimp only [C']
            field_simp
            ring
      _ ≤ ε / 8 := mul_le_of_le_one_right (by positivity) ((div_le_one hnpos).2 hrn_half)
  have hterm2 : (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t ≤ ε / 4 := by
    have hn4 : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ t := by
      exact_mod_cast (show n ^ 4 ≤ 2 ^ t by
        rw [show t = (Nat.log 2 n + 1) * 4 by omega, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le 4)
    have hN2b : 4 * (2 * ℓ + 1 : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 <| (Nat.le_ceil _).trans
      (show (Nat.ceil ((4 * (2 * ℓ + 1 : ℝ)) / ε) : ℝ) ≤ (n : ℝ) by
        exact_mod_cast (by omega : Nat.ceil ((4 * (2 * ℓ + 1 : ℝ)) / ε) ≤ n))
    calc (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t
        ≤ ((2 * ℓ + 1 : ℝ) * (n : ℝ)) / (n : ℝ) ^ 4 := by
          push_cast
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
            (show (q : ℝ) ^ 2 ≤ (n : ℝ) by
              exact_mod_cast (Nat.pow_le_pow_left (by omega : q ≤ r) 2).trans
                (by simpa [sq] using Nat.sqrt_le n))
            (by positivity)) (by positivity) hn4
      _ = (2 * ℓ + 1 : ℝ) / (n : ℝ) ^ 3 := by field_simp
      _ ≤ (2 * ℓ + 1 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hnpos
            (by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) n)
      _ ≤ ε / 4 := (div_le_iff₀ hnpos).2 (by linarith)
  dsimp only at hadv hub
  linarith

/-- **Theorem 1** ([Chen et al., Section 1][ChenChenCuiPiresStockwell2025]): for every `c > 0`,
there exist a constant distance parameter `ε > 0` and threshold `N₀ : ℕ` such that for all
`n ≥ N₀`, every adaptive two-sided `RandomizedDecisionTree (BitString n) Bool` accepting monotone
functions with probability `≥ 2 / 3` and rejecting `ε`-far functions with probability `≥ 2 / 3`
has query complexity at least `n ^ (1 / 2 - c)`. -/
theorem adaptive_monotonicity_nearSqrt_lower {c : ℝ} (hc : 0 < c) :
    ∃ (ε : ℝ) (N₀ : ℕ), 0 < ε ∧
      ∀ n ≥ N₀, ∀ μ : RandomizedDecisionTree (BitString n) Bool,
        (∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3) →
        (∀ f : BitString n → Bool, ε ≤ relDistMonotone f →
          μ.errorProb (fun _ => false) f ≤ 1 / 3) →
        (n : ℝ) ^ ((1 / 2 : ℝ) - c) ≤ (μ.depth : ℝ) := by
  let ℓ : ℕ := Nat.ceil (1 / (2 * c)) + 1
  have hℓ : 1 ≤ ℓ := by omega
  have hgap : 0 < c - 1 / (4 * (ℓ : ℝ) + 2) := by
    have hc1 : 1 / (2 * c) ≤ (Nat.ceil (1 / (2 * c)) : ℝ) := Nat.le_ceil _
    have hℓ_gt : 1 / (2 * c) < (ℓ : ℝ) := by push_cast [ℓ]; linarith
    have h1 : 1 < 2 * c * (ℓ : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hℓ_gt
      linarith
    have h2 : 1 / (4 * (ℓ : ℝ) + 2) < c := by
      rw [div_lt_iff₀ (by positivity)]
      have : 0 < 2 * c := by positivity
      nlinarith
    linarith
  obtain ⟨ε, C, N₁, hε, hC, hfixed⟩ := adaptive_monotonicity_lower_fixedLevel hℓ
  obtain ⟨N₂, hN₂⟩ := exists_log_le_mul_rpow hC hgap
  refine ⟨ε, max (max N₁ N₂) 1, hε, fun n hn μ hcomplete hsound => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnN1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnN2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hlb := hfixed n hnN1 μ hcomplete hsound
  have hlog := hN₂ n hnN2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hstep : (n : ℝ) ^ ((1 / 2 : ℝ) - c) ≤
      C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) / (Nat.log 2 n + 1 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ ((1 / 2 : ℝ) - c) * (Nat.log 2 n + 1 : ℝ)
        ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - c) * (C * (n : ℝ) ^ (c - 1 / (4 * (ℓ : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C * ((n : ℝ) ^ ((1 / 2 : ℝ) - c) * (n : ℝ) ^ (c - 1 / (4 * (ℓ : ℝ) + 2))) := by ring
      _ = C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / (4 * (ℓ : ℝ) + 2)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  exact hstep.trans hlb

/-- **Non-adaptive `PCP.LocalTest` corollary**: for every `c > 0`, there exist `ε > 0` and `N₀ : ℕ`
such that for all `n ≥ N₀`, every non-adaptive Boolean `PCP.LocalTest` on `BitString n` accepting
monotone functions with probability `≥ 2 / 3` and `ε`-far functions with probability `≤ 1 / 3`
has query complexity `(n : ℝ) ^ (1 / 2 - c) ≤ Fintype.card Q`. -/
theorem nonadaptive_localTest_monotonicity_nearSqrt_lower {c : ℝ} (hc : 0 < c) :
    ∃ (ε : ℝ) (N₀ : ℕ), 0 < ε ∧
      ∀ n ≥ N₀, ∀ {R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
        (T : PCP.LocalTest (BitString n) R Q Bool),
        (∀ g : BitString n → Bool, Monotone g → (2 / 3 : ℝ) ≤ T.acceptProb g) →
        (∀ f : BitString n → Bool, ε ≤ relDistMonotone f → T.acceptProb f ≤ 1 / 3) →
        (n : ℝ) ^ ((1 / 2 : ℝ) - c) ≤ (Fintype.card Q : ℝ) := by
  classical
  obtain ⟨ε, N₀, hε, hadapt⟩ := adaptive_monotonicity_nearSqrt_lower hc
  refine ⟨ε, N₀, hε, fun n hn R Q _ _ _ T hcomplete hsound => ?_⟩
  let _ : FinEnum Q := FinEnum.ofEquiv (Fin (Fintype.card Q)) (Fintype.equivFin Q)
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  let μR : StdSimplex ℝ R := StdSimplex.ofFintype (fun _ => (Fintype.card R : ℝ)⁻¹)
    (fun _ => by positivity) (by simp [hRpos.ne'])
  let μ : RandomizedDecisionTree (BitString n) Bool :=
    StdSimplex.map (fun r => T.decisionTree r) μR
  have hdepth : μ.depth ≤ Fintype.card Q := by
    rw [RandomizedDecisionTree.depth_le_iff]
    intro t ht
    obtain ⟨r, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact (T.depth_decisionTree_le r).trans_eq FinEnum.card_eq_fintypeCard
  have herr_true : ∀ g : BitString n → Bool,
      μ.errorProb (fun _ => true) g ≤ 1 - T.acceptProb g := fun g => by
    have hmap := StdSimplex.errorProb_map_le (fun r : R => (T.decisionTree r).eval g = true)
      (fun t : DecisionTree (BitString n) Bool => t.eval g = true) (fun r => T.decisionTree r) μR
      (fun _ h => h)
    refine hmap.trans_eq ?_
    rw [StdSimplex.errorProb_eq_sum, T.acceptProb_eq_expect_decisionTree g,
      Fintype.expect_eq_sum_div_card, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp only [μR, StdSimplex.weights_ofFintype]
    have hsum : (∑ r : R, (Fintype.card R : ℝ)⁻¹ *
          if (T.decisionTree r).eval g = true then (0 : ℝ) else 1) +
        (∑ r : R, if (T.decisionTree r).eval g = true then (1 : ℝ) else 0) /
          (Fintype.card R : ℝ) = 1 := by
      rw [div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hpt : ∀ r : R,
          (Fintype.card R : ℝ)⁻¹ * (if (T.decisionTree r).eval g = true then (0 : ℝ) else 1) +
            (Fintype.card R : ℝ)⁻¹ * (if (T.decisionTree r).eval g = true then (1 : ℝ) else 0) =
          (Fintype.card R : ℝ)⁻¹ := fun r => by split_ifs <;> ring
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hRpos.ne']
    linarith
  have herr_false : ∀ f : BitString n → Bool,
      μ.errorProb (fun _ => false) f ≤ T.acceptProb f := fun f => by
    have hmap := StdSimplex.errorProb_map_le (fun r : R => (T.decisionTree r).eval f = false)
      (fun t : DecisionTree (BitString n) Bool => t.eval f = false) (fun r => T.decisionTree r) μR
      (fun _ h => h)
    refine hmap.trans_eq ?_
    rw [StdSimplex.errorProb_eq_sum, T.acceptProb_eq_expect_decisionTree f,
      Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum,
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp only [μR, StdSimplex.weights_ofFintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases (T.decisionTree r).eval f <;> simp
  have hlb := hadapt n hn μ (fun g hg => (herr_true g).trans (by linarith [hcomplete g hg]))
    (fun f hf => (herr_false f).trans (hsound f hf))
  exact hlb.trans (by exact_mod_cast hdepth)

/-! ### Inline executable check and non-vacuity witness -/

private example :
    let ts : Fin 3 → DecisionTree (BitString 2) Bool :=
      ![.node ![false, false] (.leaf false) (.leaf true),
        .node ![true, false] (.leaf false) (.leaf true),
        .node ![true, true] (.leaf false) (.leaf true)]
    (majorityTree ts).eval (fun x => x 0) = true ∧
    (majorityTree ts).eval (fun _ => false) = false ∧
    (majorityTree ts).depth ≤ 3 := by
  decide

private example (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandomizedDecisionTree (BitString n) Bool,
      (∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3) ∧
      (∀ f : BitString n → Bool, ε ≤ relDistMonotone f →
        μ.errorProb (fun _ => false) f ≤ 1 / 3) := by
  classical
  let allPts : List (BitString n) := (Finset.univ : Finset (BitString n)).toList
  let T : DecisionTree (BitString n) Bool :=
    DecisionTree.queryAll (fun f => decide (Monotone f)) allPts fun _ => false
  have heval : ∀ f : BitString n → Bool, T.eval f = decide (Monotone f) := fun f => by
    have hfun : (fun x => if x ∈ allPts then f x else false) = f :=
      funext fun x => by simp [allPts]
    dsimp only [T]
    rw [DecisionTree.eval_queryAll, hfun]
  let μ : RandomizedDecisionTree (BitString n) Bool := StdSimplex.single T
  refine ⟨μ, fun g hg => ?_, fun f hf => ?_⟩
  · have h0 : μ.errorProb (fun _ => true) g = 0 :=
      StdSimplex.errorProb_single_of_pos (by simp [heval g, hg])
    linarith
  · have hnot : ¬ Monotone f := fun hm => by
      have h0 : relDistMonotone f = 0 := relDistMonotone_of_monotone hm
      linarith
    have h0 : μ.errorProb (fun _ => false) f = 0 :=
      StdSimplex.errorProb_single_of_pos (by simp [heval f, hnot])
    linarith

end Cslib.BitString.NearSqrtMono
