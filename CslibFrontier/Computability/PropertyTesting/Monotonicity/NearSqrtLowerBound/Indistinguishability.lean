/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Outcome
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Indistinguishability for Multilevel Talagrand Functions (`arXiv:2511.04558`)

This module formalizes Section 4.2 and the main adaptive indistinguishability bound of Chen, Chen,
Cui, Pires, and Stockwell [ChenChenCuiPiresStockwell2025], building on the stronger-oracle outcomes,
dangerous-set bounds, and safe likelihood ratios in `Outcome.lean`.

## Proof overview

1. **Bipartite double-counting ratio bound (Section 4.2, Claim 28):**
   A pure-`ℕ` double-counting argument (`card_avoid_delta_le`) shows that avoiding a subset
   `Δ ⊆ A` of size `≥ 16 * r * t` while still falsifying all `R` (`|R| ≤ r / 2`) shrinks the number
   of valid `r`-tuples by at least `2 ^ t`.
2. **Middle-band pruning and prefix execution (`DecisionTree.restrict`):**
   Any deterministic `DecisionTree (BitString n) Bool` can be restricted via `DecisionTree.restrict`
   to middle-band queries without increasing depth or changing evaluation on any multilevel
   Talagrand function.
3. **Single-step and multi-step bad-outcome probability (Lemma 27 and Boolean-answer `DecisionTree`
   specialization of Lemma 20):**
   At each step `k < q`, turning bad from a good outcome forces activation of some edge in a
   candidate set of size at most `(2 * ℓ + 1) * |Q|`, each of probability at most `2 ^ (-t)` via
   Claim 28, giving `step_bad_prob_le` (Lemma 27) and `prob_not_good_finalOutcome_le` (the
   Boolean-answer `DecisionTree` specialization of Lemma 20, sufficient for Theorems 1 and 17).
4. **Main adaptive indistinguishability bound (`adaptive_tree_advantage_le`):**
   Combining the good-accepting outcome partition, Lemma 15 (`yes_sub_no_consistent_le`), Lemma 19
   (`card_totalDangerousSet_le_of_good`), and `prob_not_good_finalOutcome_le` yields a closed-form
   non-asymptotic upper bound on the distinguishing advantage of any adaptive deterministic
   `DecisionTree (BitString n) Bool` of depth at most `q`.

## Main results

* `Cslib.BitString.NearSqrtMono.card_avoid_delta_le`: Claim 28 bipartite double-counting ratio.
* `Cslib.BitString.NearSqrtMono.step_bad_prob_le`: Lemma 27 single-step bad-outcome bound.
* `Cslib.BitString.NearSqrtMono.prob_not_good_finalOutcome_le`: Boolean-answer `DecisionTree`
  specialization of Lemma 20.
* `Cslib.BitString.NearSqrtMono.adaptive_tree_advantage_le`: closed-form adaptive distinguishing
  advantage bound between `D_yes` and `D_no`.

## References

* [M. Chen, X. Chen, H. Cui, W. Pires, and J. Stockwell, *Boolean Function Monotonicity Testing
  Requires (Almost) `n ^ (1 / 2)` Queries*][ChenChenCuiPiresStockwell2025]
-/

public section

namespace Cslib.BitString.NearSqrtMono

open Finset Function
open scoped BigOperators

/-! ### Part 1: Bipartite double-counting ratio bound (Section 4.2, Claim 28) -/

/-- Lower degree bound in the Claim 28 bipartite graph: each tuple `v ∈ V` avoiding `Δ` has at least
`(r / 2).choose t * #Δ ^ t` neighbors in `U'` obtained by overwriting `t` non-witness slots with
coordinates from `Δ`. -/
private theorem card_avoid_delta_deg_lower {n r t : ℕ} (hr : 1 ≤ r) (b : Bool)
    (A Δ : Finset (Fin n)) (hΔA : Δ ⊆ A) (R : Finset (BitString n)) (hR : #R ≤ r / 2)
    {v : Fin r → Fin n} (hvA : ∀ m, v m ∈ A \ Δ) (hvR : ∀ z ∈ R, ∃ m, z (v m) ≠ b) :
    let U' : Finset (Fin r → Fin n) := univ.filter fun u =>
      ((∀ m, u m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (u m) ≠ b) ∧ #{m : Fin r | u m ∈ Δ} = t
    (r / 2).choose t * #Δ ^ t ≤ #{v' ∈ U' | ∀ m : Fin r, v' m ∉ Δ → v' m = v m} := by
  classical
  dsimp only
  let wit : BitString n → Fin r := fun z => if hz : z ∈ R then (hvR z hz).choose else ⟨0, hr⟩
  let free : Finset (Fin r) := univ \ R.image wit
  have hfree_card : r / 2 ≤ #free := by
    have := card_image_le (f := wit) (s := R)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let Pairs := (free.powersetCard t).sigma fun T => (univ : Finset (T → {i : Fin n // i ∈ Δ}))
  let build : (Σ T : Finset (Fin r), T → {i : Fin n // i ∈ Δ}) → (Fin r → Fin n) :=
    fun p m => if hm : m ∈ p.1 then (p.2 ⟨m, hm⟩).val else v m
  have hdom_of (T : Finset (Fin r)) (g : T → {i : Fin n // i ∈ Δ}) :
      univ.filter (fun m : Fin r => build ⟨T, g⟩ m ∈ Δ) = T := by
    ext m
    by_cases hm : m ∈ T
    · simp [build, hm, (g ⟨m, hm⟩).property]
    · simp [build, hm, (mem_sdiff.1 (hvA m)).2]
  have hmap : ∀ p ∈ Pairs, build p ∈
      (univ.filter fun u : Fin r → Fin n =>
        ((∀ m, u m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (u m) ≠ b) ∧ #{m : Fin r | u m ∈ Δ} = t).filter
        fun v' => ∀ m : Fin r, v' m ∉ Δ → v' m = v m := by
    intro ⟨T, g⟩ hp
    obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 (mem_sigma.1 hp).1
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨⟨fun m => ?_, fun z hz => ⟨wit z, ?_⟩⟩,
      by rw [hdom_of T g, hTcard]⟩⟩, fun m hm => ?_⟩
    · dsimp only [build]
      split_ifs with h
      · exact hΔA (g ⟨m, h⟩).property
      · exact (mem_sdiff.1 (hvA m)).1
    · have hwT : wit z ∉ T := fun ht => (mem_sdiff.1 (hTsub ht)).2 (mem_image.2 ⟨z, hz, rfl⟩)
      dsimp only [build]
      rw [dite_eq_right hwT]
      simpa [wit, dite_eq_left hz] using (hvR z hz).choose_spec
    · by_cases h : m ∈ T
      · exact absurd (by simp [build, h, (g ⟨m, h⟩).property]) hm
      · simp [build, h]
  have hinj : Set.InjOn build Pairs := by
    intro ⟨T₁, g₁⟩ _ ⟨T₂, g₂⟩ _ heq
    obtain rfl : T₁ = T₂ := by rw [← hdom_of T₁ g₁, ← hdom_of T₂ g₂, heq]
    congr 1
    funext ⟨m, hm⟩
    exact Subtype.ext (by simpa [build, hm] using congrFun heq m)
  calc (r / 2).choose t * #Δ ^ t
      ≤ (#free).choose t * #Δ ^ t := Nat.mul_le_mul_right _ (Nat.choose_le_choose t hfree_card)
    _ = #Pairs := by
        rw [card_sigma, Finset.sum_const_nat (m := #Δ ^ t) fun T hT => by
          simp [Fintype.card_coe, (mem_powersetCard.1 hT).2], card_powersetCard]
    _ ≤ _ := card_le_card_of_injOn build (fun p hp => hmap p (mem_coe.1 hp)) hinj

/-- **Claim 28** ([Chen et al., Section 4.2][ChenChenCuiPiresStockwell2025]): avoiding a subset
`Δ ⊆ A` of size `≥ 16 * r * t` while falsifying every string in `R` (`#R ≤ r / 2`) shrinks the
number of valid `r`-tuples by a factor of at least `2 ^ t`. -/
theorem card_avoid_delta_le {n r t : ℕ} (hr : 1 ≤ r) (hrn : n < (r + 1) ^ 2)
    (b : Bool) (A Δ : Finset (Fin n)) (hΔA : Δ ⊆ A) (hΔ : 16 * r * t ≤ #Δ)
    (R : Finset (BitString n)) (hR : #R ≤ r / 2) :
    2 ^ t * #{v : Fin r → Fin n | (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b} ≤
      #{v : Fin r → Fin n | (∀ m, v m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b} := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simpa using card_le_card fun v hv =>
      let ⟨hA, hR'⟩ := (mem_filter.1 hv).2
      mem_filter.2 ⟨mem_univ v, fun m => (hA m).1, hR'⟩
  have hΔn : #Δ ≤ n := (card_le_univ Δ).trans_eq (Fintype.card_fin n)
  have hr14 : 14 ≤ r := by nlinarith
  have htr : t ≤ r / 2 := by
    have : 4 * t < r := by nlinarith
    omega
  let U := univ.filter fun v : Fin r → Fin n => (∀ m, v m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b
  let V := univ.filter fun v : Fin r → Fin n => (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ R, ∃ m, z (v m) ≠ b
  let U' := univ.filter fun u : Fin r → Fin n =>
    ((∀ m, u m ∈ A) ∧ ∀ z ∈ R, ∃ m, z (u m) ≠ b) ∧ #{m : Fin r | u m ∈ Δ} = t
  have hdouble : #V * ((r / 2).choose t * #Δ ^ t) ≤ #U * n ^ t := by
    refine (Finset.card_mul_le_card_mul (r := fun v v' => ∀ m : Fin r, v' m ∉ Δ → v' m = v m)
        (s := V) (t := U') (fun v hv => ?_) (fun v' hv' => ?_)).trans
      (Nat.mul_le_mul_right _ (card_le_card fun u hu =>
        mem_filter.2 ⟨mem_univ u, (mem_filter.1 hu).2.1⟩))
    · obtain ⟨hvA, hvR⟩ := (mem_filter.1 hv).2
      simpa [Finset.bipartiteAbove] using card_avoid_delta_deg_lower hr b A Δ hΔA R hR hvA hvR
    · set S : Finset (Fin r) := univ.filter fun m => v' m ∈ Δ
      refine (card_le_card_of_injOn (fun (v : Fin r → Fin n) (m : S) => v m.val)
        (fun _ _ => mem_univ _) fun v₁ hv₁ v₂ hv₂ heq => funext fun m => ?_).trans_eq (by
          rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          exact congrArg (n ^ ·) (mem_filter.1 hv').2.2)
      by_cases hm : v' m ∈ Δ
      · exact congrFun heq ⟨m, mem_filter.2 ⟨mem_univ m, hm⟩⟩
      · exact ((mem_filter.1 (mem_coe.1 hv₁)).2 m hm).symm.trans
          ((mem_filter.1 (mem_coe.1 hv₂)).2 m hm)
  have h2n_le : 2 * n ≤ (r / 2) * (16 * r) := by
    have : r ≤ 2 * (r / 2) + 1 := by omega
    nlinarith
  have hmain : (2 * n) ^ t * t ^ t * #V ≤ n ^ t * t ^ t * #U :=
    calc (2 * n) ^ t * t ^ t * #V
        ≤ ((r / 2) * (16 * r)) ^ t * t ^ t * #V :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2n_le t))
      _ = (r / 2) ^ t * (16 * r * t) ^ t * #V := by ring
      _ ≤ (t ^ t * (r / 2).choose t) * #Δ ^ t * #V :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (by simpa [Nat.choose_self, Nat.mul_comm] using Nat.choose_mul_pow_le htr t)
            (Nat.pow_le_pow_left hΔ t))
      _ = t ^ t * (#V * ((r / 2).choose t * #Δ ^ t)) := by ring
      _ ≤ t ^ t * (#U * n ^ t) := Nat.mul_le_mul_left _ hdouble
      _ = n ^ t * t ^ t * #U := by ring
  refine Nat.le_of_mul_le_mul_right ?_
    (Nat.mul_pos (Nat.pow_pos (n := t) (by nlinarith : 0 < n)) (Nat.pow_pos (n := t) ht1))
  calc 2 ^ t * #V * (n ^ t * t ^ t) = (2 * n) ^ t * t ^ t * #V := by rw [mul_pow]; ring
    _ ≤ n ^ t * t ^ t * #U := hmain
    _ = #U * (n ^ t * t ^ t) := by ring

/-! ### Part 2: Middle-band restriction and prefix traces -/

/-- Partial assignment fixing all points outside the middle band `[n / 2 - r, n / 2 + r]` to their
forced multilevel Talagrand outputs (`true` above, `false` below). -/
private def outsideMiddleBandAssign (n r : ℕ) : PartialAssignment (BitString n) := fun x =>
  if n / 2 + r < weight x then some true
  else if weight x < n / 2 - r then some false
  else none

/-- Every multilevel Talagrand function agrees with `outsideMiddleBandAssign n r`. -/
private theorem outsideMiddleBandAssign_fill_eq {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) :
    (outsideMiddleBandAssign n r).fill (multilevelTalagrand M H) = multilevelTalagrand M H := by
  funext x
  simp only [PartialAssignment.fill, outsideMiddleBandAssign]
  split_ifs with h1 h2
  · exact (multilevelTalagrand_of_gt M H h1).symm
  · exact (multilevelTalagrand_of_lt M H h2).symm
  · rfl

/-- Restricting by `outsideMiddleBandAssign n r` leaves only middle-band queries in `allQueries`. -/
private theorem inMiddleBand_of_mem_allQueries_restrict (n r : ℕ)
    (T : DecisionTree (BitString n) Bool) :
    ∀ x ∈ (T.restrict (outsideMiddleBandAssign n r)).allQueries, inMiddleBand n r x := by
  induction T with
  | leaf _ => simp [DecisionTree.restrict, DecisionTree.allQueries]
  | node y t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.restrict]
    cases h : outsideMiddleBandAssign n r y with
    | some b => cases b <;> simpa using ‹_›
    | none =>
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp only [outsideMiddleBandAssign] at h
        split_ifs at h
        exact ⟨by omega, by omega⟩
      · exact (mem_union.1 hx).elim (ih₀ x) (ih₁ x)

/-- Run `k` steps of a deterministic decision tree `T` on oracle `f`, returning the set of queried
points so far together with the remaining subtree. -/
private def runPrefix {n : ℕ} : ℕ → DecisionTree (BitString n) Bool → (BitString n → Bool) →
    Finset (BitString n) × DecisionTree (BitString n) Bool
  | 0, T, _ => (∅, T)
  | _ + 1, .leaf b, _ => (∅, .leaf b)
  | k + 1, .node x t₀ t₁, f =>
    let res := runPrefix k (cond (f x) t₁ t₀) f
    (insert x res.1, res.2)

/-- All queries visited or remaining in `runPrefix k T f` belong to `T.allQueries`. -/
private theorem runPrefix_subset_allQueries {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      (runPrefix k T f).1 ⊆ T.allQueries ∧ (runPrefix k T f).2.allQueries ⊆ T.allQueries
  | 0, _, _ => ⟨empty_subset _, subset_rfl⟩
  | _ + 1, .leaf _, _ => ⟨empty_subset _, subset_rfl⟩
  | k + 1, .node x t₀ t₁, f => by
    simp only [runPrefix, DecisionTree.allQueries]
    cases f x <;> simp only [Bool.cond_false, Bool.cond_true]
    · have ih := runPrefix_subset_allQueries k t₀ f
      exact ⟨insert_subset_insert x (ih.1.trans subset_union_left),
        ih.2.trans (subset_union_left.trans (subset_insert x _))⟩
    · have ih := runPrefix_subset_allQueries k t₁ f
      exact ⟨insert_subset_insert x (ih.1.trans subset_union_right),
        ih.2.trans (subset_union_right.trans (subset_insert x _))⟩

/-- `runPrefix k T f` makes at most `min k T.depth` queries. -/
private theorem card_runPrefix_le {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      #(runPrefix k T f).1 ≤ k ∧ #(runPrefix k T f).1 ≤ T.depth
  | 0, _, _ => ⟨le_rfl, Nat.zero_le _⟩
  | _ + 1, .leaf _, _ => ⟨Nat.zero_le _, le_rfl⟩
  | k + 1, .node x t₀ t₁, f => by
    simp only [runPrefix, DecisionTree.depth_node]
    cases f x <;> simp only [Bool.cond_false, Bool.cond_true]
    · have ih := card_runPrefix_le k t₀ f
      exact ⟨(card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1),
        (card_insert_le _ _).trans (Nat.add_le_add_right (ih.2.trans (le_max_left _ _)) 1)⟩
    · have ih := card_runPrefix_le k t₁ f
      exact ⟨(card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1),
        (card_insert_le _ _).trans (Nat.add_le_add_right (ih.2.trans (le_max_right _ _)) 1)⟩

/-- Agreement on the first `k` queries implies identical `runPrefix k` trace and subtree. -/
private theorem runPrefix_eq_of_agree {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) {f g : BitString n → Bool},
      (∀ x ∈ (runPrefix k T f).1, g x = f x) → runPrefix k T g = runPrefix k T f
  | 0, _, _, _, _ => rfl
  | _ + 1, .leaf _, _, _, _ => rfl
  | k + 1, .node x t₀ t₁, f, g, h => by
    simp only [runPrefix] at h ⊢
    have hx : g x = f x := h x (mem_insert_self x _)
    rw [hx]
    have hrest : ∀ y ∈ (runPrefix k (cond (f x) t₁ t₀) f).1, g y = f y :=
      fun y hy => h y (mem_insert_of_mem hy)
    rw [runPrefix_eq_of_agree k (cond (f x) t₁ t₀) hrest]

/-- Running at least `T.depth` steps visits all of `T.queries f` and reaches `.leaf (T.eval f)`. -/
private theorem runPrefix_of_depth_le {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      T.depth ≤ k → (runPrefix k T f).1 = T.queries f ∧ (runPrefix k T f).2 = .leaf (T.eval f)
  | k, .leaf b, _, _ => by cases k <;> simp [runPrefix, DecisionTree.queries, DecisionTree.eval]
  | 0, .node _ _ _, _, h => by simp [DecisionTree.depth_node] at h
  | k + 1, .node x t₀ t₁, f, h => by
    simp only [DecisionTree.depth_node] at h
    simp only [runPrefix, DecisionTree.queries_node, DecisionTree.eval_node]
    cases hfx : f x <;> simp only [Bool.cond_false, Bool.cond_true]
    · have ih := runPrefix_of_depth_le k t₀ f
        (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ h))
      exact ⟨congrArg (insert x) ih.1, ih.2⟩
    · have ih := runPrefix_of_depth_le k t₁ f
        (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ h))
      exact ⟨congrArg (insert x) ih.1, ih.2⟩

/-- One-step query update for `runPrefix`: at step `k + 1`, either the remaining subtree is a leaf
(no new query) or a node `x` (inserting `x`). -/
private theorem runPrefix_succ_queries {n : ℕ} :
    ∀ (k : ℕ) (T : DecisionTree (BitString n) Bool) (f : BitString n → Bool),
      (runPrefix (k + 1) T f).1 =
        match (runPrefix k T f).2 with
        | .leaf _ => (runPrefix k T f).1
        | .node x _ _ => insert x (runPrefix k T f).1
  | 0, .leaf _, _ => rfl
  | 0, .node _ _ _, _ => rfl
  | _ + 1, .leaf _, _ => rfl
  | k + 1, .node y t₀ t₁, f => by
    simp only [runPrefix]
    have ih := runPrefix_succ_queries k (cond (f y) t₁ t₀) f
    rw [ih]
    cases (runPrefix k (cond (f y) t₁ t₀) f).2 with
    | leaf b => rfl
    | node x s₀ s₁ => exact insert_comm y x _

/-! ### Part 3: Single-step and multi-step bad-outcome bounds (Lemmas 27 and 20) -/

/-- Deterministic necessity for Lemma 27: if `(M, yesLeafFn c)` is consistent with a good outcome
`O` on `Q` (`r ≤ K'`) and inserting middle-band query `x` makes the outcome bad, then `x` activates
some edge `e` with nonempty `O.posSet e` where `x` eliminates at least `K'` common coordinates. -/
private theorem exists_activated_cand_of_not_good {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ) (hrK : r ≤ K')
    {M M₀ : MultiplexerTree n r ℓ} {c c₀ : LeafBits (2 ^ r) ℓ} {Q : Finset (BitString n)}
    (hgood : IsGoodOutcome hℓ K' (outcomeOf hℓ M₀ (yesLeafFn c₀) Q))
    {x : BitString n} (hx_mid : inMiddleBand n r x)
    (hcon : outcomeConsistent hℓ M (yesLeafFn c) (outcomeOf hℓ M₀ (yesLeafFn c₀) Q))
    (hbad : ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))) :
    let O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
    ∃ e : EdgeId (2 ^ r) ℓ, (O.posSet e).Nonempty ∧
      K' ≤ #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) | x i ≠ targetBit e.1.val} ∧
      edgeActivated M e x := by
  classical
  dsimp only
  set O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
  set O' := outcomeOf hℓ M (yesLeafFn c) (insert x Q)
  have hOeq : outcomeOf hℓ M (yesLeafFn c) Q = O :=
    (outcomeOf_eq_iff_consistent hℓ M M₀ (yesLeafFn c) (yesLeafFn c₀) Q).2 hcon
  have ⟨e, hne', hlt⟩ : ∃ e : EdgeId (2 ^ r) ℓ, (O'.posSet e).Nonempty ∧
      #(commonCoords (O'.posSet e) (targetBit e.1.val)) + #(O'.posSet e) * K' < n / 2 := by
    by_contra h
    push Not at h
    exact hbad ⟨h, fun u a ha b hb => by
      simp only [O', outcomeOf, (mem_filter.1 ha).1, (mem_filter.1 ha).2,
        (mem_filter.1 hb).1, (mem_filter.1 hb).2, and_self, ↓reduceIte, yesLeafFn_apply]⟩
  have hpos_ins : O'.posSet e = if pointPos M x e then insert x (O.posSet e) else O.posSet e := by
    rw [← congrFun (congrArg QueryOutcome.posSet hOeq) e]
    simp [O', outcomeOf, Finset.filter_insert]
  by_cases hpx : pointPos M x e
  · rw [ite_eq_left hpx] at hpos_ins
    by_cases hneO : (O.posSet e).Nonempty
    · by_cases hxO : x ∈ O.posSet e
      · rw [hpos_ins, insert_eq_of_mem hxO] at hlt
        exact absurd (hgood.1 e hneO) (not_le_of_gt hlt)
      · refine ⟨e, hneO, ?_, (pointPos_neg_sound M x).1 e hpx⟩
        have hgeO := hgood.1 e hneO
        have hA_eq : commonCoords (insert x (O.posSet e)) (targetBit e.1.val) =
            (commonCoords (O.posSet e) (targetBit e.1.val)).filter
              (fun i => x i = targetBit e.1.val) := by
          ext i
          simp [commonCoords, and_comm]
        have hcard_A : #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) |
              x i = targetBit e.1.val} +
            #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) | x i ≠ targetBit e.1.val} =
            #(commonCoords (O.posSet e) (targetBit e.1.val)) :=
          card_filter_add_card_filter_not (s := commonCoords (O.posSet e) (targetBit e.1.val))
            (fun i => x i = targetBit e.1.val)
        rw [hpos_ins, hA_eq, card_insert_of_notMem hxO, add_mul, one_mul] at hlt
        linarith
    · rw [not_nonempty_iff_eq_empty] at hneO
      rw [hpos_ins, hneO, insert_empty_eq, card_singleton, one_mul] at hlt
      have hcount : n / 2 - r ≤ #(commonCoords {x} (targetBit e.1.val)) := by
        simpa [commonCoords] using (card_filter_eq_of_inMiddleBand hx_mid (targetBit e.1.val)).1
      omega
  · rw [ite_eq_right hpx] at hpos_ins
    rw [hpos_ins] at hne' hlt
    exact absurd (hgood.1 e hne') (not_le_of_gt hlt)

open scoped Classical in
/-- Per-edge conditional probability bound from Claim 28 (`card_avoid_delta_le`) and product
factorization of `MultiplexerTree`: if `x` eliminates at least `16 * r * t` coordinates from
`commonCoords (O.posSet e) (targetBit e.1)`, then
`Pr_yes[consistent O ∧ edgeActivated M e x] ≤ (1 / 2 ^ t) * Pr_yes[consistent O]`. -/
private theorem prob_consistent_and_edgeActivated_le {n r ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrn : n < (r + 1) ^ 2) (ht1 : 1 ≤ t)
    (O : QueryOutcome n r ℓ) (e : EdgeId (2 ^ r) ℓ) (hR : #(O.negSet e) ≤ r / 2)
    {x : BitString n}
    (hΔcard : 16 * r * t ≤
      #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) | x i ≠ targetBit e.1.val}) :
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x then (1 : ℝ) else 0) ≤
      (1 / (2 : ℝ) ^ t) *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := by
  let fE : EdgeId (2 ^ r) ℓ → (Fin r → Fin n) → ℝ :=
    fun e' v => if edgeLabelConsistent e' v O then 1 else 0
  let fE' : EdgeId (2 ^ r) ℓ → (Fin r → Fin n) → ℝ := fun e' v =>
    if edgeLabelConsistent e' v O ∧ (e' = e → ∀ m, x (v m) = targetBit e'.1.val) then 1 else 0
  have hratio_e : (𝔼 v : Fin r → Fin n, fE' e v) ≤
      (1 / (2 : ℝ) ^ t) * (𝔼 v : Fin r → Fin n, fE e v) := by
    let A := commonCoords (O.posSet e) (targetBit e.1.val)
    let Δ := A.filter fun i => x i ≠ targetBit e.1.val
    have hU (v : Fin r → Fin n) : edgeLabelConsistent e v O ↔
        (∀ m, v m ∈ A) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val := by
      simp only [edgeLabelConsistent, A, commonCoords, mem_filter, mem_univ, true_and, not_forall]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun m y hy => h1 y hy m, h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun y hy m => h1 m y hy, h2⟩⟩
    have hV (v : Fin r → Fin n) :
        (edgeLabelConsistent e v O ∧ ∀ m, x (v m) = targetBit e.1.val) ↔
        (∀ m, v m ∈ A \ Δ) ∧ ∀ z ∈ O.negSet e, ∃ m, z (v m) ≠ targetBit e.1.val := by
      rw [hU v]
      simp only [mem_sdiff, Δ, mem_filter]
      grind
    have : Nonempty (Fin n) := ⟨⟨0, by
      have := (card_le_univ Δ).trans_eq (Fintype.card_fin n)
      nlinarith⟩⟩
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin r → Fin n) := by exact_mod_cast Fintype.card_pos
    have hreal : (2 : ℝ) ^ t *
        (#{v : Fin r → Fin n | edgeLabelConsistent e v O ∧ ∀ m, x (v m) = targetBit e.1.val} : ℝ) ≤
        (#{v : Fin r → Fin n | edgeLabelConsistent e v O} : ℝ) := by
      exact_mod_cast (by
        simp_rw [hV, hU]
        exact card_avoid_delta_le hr hrn (targetBit e.1.val) A Δ (filter_subset _ _)
          hΔcard (O.negSet e) hR)
    simp only [fE', fE, true_imp_iff]
    simp_rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ hcard_pos (by positivity)]
    nlinarith
  have hfactor (f : EdgeId (2 ^ r) ℓ → (Fin r → Fin n) → ℝ)
      (q : MultiplexerTree n r ℓ → LeafBits (2 ^ r) ℓ → ℝ)
      (hq : ∀ M c, q M c = (∏ e', f e' (M.label e')) *
        if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0) :
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ, q M c) =
        (∏ e' : EdgeId (2 ^ r) ℓ, 𝔼 v : Fin r → Fin n, f e' v) *
          (𝔼 c : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0) := by
    rw [← expect_prod_multiplexerTree (f := f), Finset.expect_mul]
    exact Finset.expect_congr rfl fun M _ => by
      rw [Finset.mul_expect]
      exact Finset.expect_congr rfl fun c _ => hq M c
  have hL := hfactor fE'
    (fun M c => if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x then 1 else 0)
    fun M c => by
      rw [Fintype.prod_boole]
      have hiff : (∀ e', edgeLabelConsistent e' (M.label e') O ∧
            (e' = e → ∀ m, x (M.label e' m) = targetBit e'.1.val)) ↔
          (∀ e', edgeLabelConsistent e' (M.label e') O) ∧ edgeActivated M e x :=
        ⟨fun h => ⟨fun e' => (h e').1, (h e).2 rfl⟩,
          fun ⟨h1, h2⟩ e' => ⟨h1 e', fun he' => he' ▸ h2⟩⟩
      by_cases h2 : leafConsistent hℓ (yesLeafFn c) O <;> simp [outcomeConsistent, hiff, h2]
  have hR_eq := hfactor fE (fun M c => if outcomeConsistent hℓ M (yesLeafFn c) O then 1 else 0)
    fun M c => by
      rw [Fintype.prod_boole]
      by_cases h2 : leafConsistent hℓ (yesLeafFn c) O <;> simp [outcomeConsistent, h2]
  rw [hL, hR_eq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hsame : ∏ e' ∈ univ.erase e, (𝔼 v : Fin r → Fin n, fE' e' v) =
      ∏ e' ∈ univ.erase e, (𝔼 v : Fin r → Fin n, fE e' v) :=
    Finset.prod_congr rfl fun e' he' => by simp [fE', fE, (mem_erase.1 he').1]
  rw [← Finset.mul_prod_erase univ (fun e' => 𝔼 v : Fin r → Fin n, fE' e' v) (mem_univ e),
    ← Finset.mul_prod_erase univ (fun e' => 𝔼 v : Fin r → Fin n, fE e' v) (mem_univ e),
    hsame, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hratio_e
    (Finset.prod_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
      dsimp only [fE]
      split_ifs <;> norm_num)

open scoped Classical in
/-- Single-step bad probability bound (**Lemma 27** of [ChenChenCuiPiresStockwell2025]): given a
good outcome `O` on `Q` (`#Q ≤ r / 2`) and next middle-band query `x`, the probability under `D_yes`
of being consistent with `O` and becoming bad after inserting `x` is at most
`((2 * ℓ + 1) * #Q / 2 ^ t) * Pr_yes[O]`. -/
theorem step_bad_prob_le {n r ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hrn : n < (r + 1) ^ 2)
    (ht1 : 1 ≤ t) (M₀ : MultiplexerTree n r ℓ) (c₀ : LeafBits (2 ^ r) ℓ)
    {Q : Finset (BitString n)} (hQr : #Q ≤ r / 2)
    (hgood : IsGoodOutcome hℓ (16 * r * t) (outcomeOf hℓ M₀ (yesLeafFn c₀) Q))
    {x : BitString n} (hx_mid : inMiddleBand n r x) :
    let K' := 16 * r * t
    let O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O ∧
            ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * #Q : ℕ) : ℝ) / (2 : ℝ) ^ t *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := by
  dsimp only
  let K' := 16 * r * t
  let O := outcomeOf hℓ M₀ (yesLeafFn c₀) Q
  let Cand := univ.filter fun e : EdgeId (2 ^ r) ℓ =>
    (O.posSet e).Nonempty ∧ K' ≤ #{i ∈ commonCoords (O.posSet e) (targetBit e.1.val) |
      x i ≠ targetBit e.1.val}
  let pO := 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
    if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0
  let fAct (e : EdgeId (2 ^ r) ℓ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : ℝ :=
    if outcomeConsistent hℓ M (yesLeafFn c) O ∧ edgeActivated M e x then 1 else 0
  have hCand_card : #Cand ≤ (2 * ℓ + 1) * #Q :=
    (card_le_card fun e he => mem_filter.2 ⟨mem_univ e, (mem_filter.1 he).2.1⟩).trans
      (card_nonempty_posSet_le hℓ M₀ (yesLeafFn c₀) Q)
  have hunion (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :
      (if outcomeConsistent hℓ M (yesLeafFn c) O ∧
          ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))
        then (1 : ℝ) else 0) ≤ ∑ e ∈ Cand, fAct e M c := by
    by_cases h : outcomeConsistent hℓ M (yesLeafFn c) O ∧
        ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (insert x Q))
    · obtain ⟨e, hne, hΔ, hact⟩ := exists_activated_cand_of_not_good hℓ
        (by nlinarith : r ≤ 16 * r * t) hgood hx_mid h.1 h.2
      rw [ite_eq_left h]
      exact (le_of_eq (ite_eq_left (And.intro h.1 hact)).symm).trans
        (single_le_sum (f := fun e' => fAct e' M c)
          (fun _ _ => by dsimp only [fAct]; split_ifs <;> norm_num)
          (mem_filter.2 ⟨mem_univ e, hne, hΔ⟩))
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => by dsimp only [fAct]; split_ifs <;> norm_num
  calc _ ≤ 𝔼 M, 𝔼 c, ∑ e ∈ Cand, fAct e M c :=
          Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => hunion M c
    _ = ∑ e ∈ Cand, 𝔼 M, 𝔼 c, fAct e M c := by simp_rw [Finset.expect_sum_comm]
    _ ≤ ∑ _e ∈ Cand, (1 / (2 : ℝ) ^ t) * pO := Finset.sum_le_sum fun e he =>
          prob_consistent_and_edgeActivated_le hℓ hr hrn ht1 O e
            ((card_filter_le _ _).trans hQr) (mem_filter.1 he).2.2
    _ = (#Cand : ℝ) / (2 : ℝ) ^ t * pO := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast hCand_card) (by positivity))
          (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
            split_ifs <;> norm_num)

open scoped Classical in
/-- Per-outcome single-step bad-transition bound: conditioned on reaching a realized step-`k`
outcome `O = stepO k M₀ c₀`, the probability of transitioning from good to bad at step `k + 1` is
at most `((2 * ℓ + 1) * q / 2 ^ t) * Pr_yes[stepO k = O]`. -/
private theorem prob_step_becomes_bad_given_outcome_le {n r ℓ t q : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrn : n < (r + 1) ^ 2) (ht1 : 1 ≤ t) (hq : q ≤ r / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q)
    (hTmid : ∀ x ∈ T.allQueries, inMiddleBand n r x) (k : ℕ)
    (M₀ : MultiplexerTree n r ℓ) (c₀ : LeafBits (2 ^ r) ℓ) :
    let K' := 16 * r * t
    let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :=
      outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
    let O := stepO k M₀ c₀
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if stepO k M c = O then (1 : ℝ) else 0) := by
  dsimp only
  let K' := 16 * r * t
  let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : QueryOutcome n r ℓ :=
    outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
  let O := stepO k M₀ c₀
  have hnonneg : 0 ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
      if stepO k M c = O then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hgO : IsGoodOutcome hℓ K' O
  swap
  · simpa [O, stepO, K', hgO] using mul_nonneg (by positivity) hnonneg
  have hpre (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ)
      (hcon : outcomeConsistent hℓ M (yesLeafFn c) O) :
      runPrefix k T (yesInstance M c) = runPrefix k T (yesInstance M₀ c₀) :=
    runPrefix_eq_of_agree k T fun y hy =>
      multilevelTalagrand_eq_of_outcomeConsistent hℓ hcon hy
  have hiff (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :
      stepO k M c = O ↔ outcomeConsistent hℓ M (yesLeafFn c) O := by
    refine ⟨fun heq => ?_, fun hcon => ?_⟩
    · have hQeq : (runPrefix k T (yesInstance M c)).1 = (runPrefix k T (yesInstance M₀ c₀)).1 :=
        congrArg QueryOutcome.queries heq
      dsimp only [O, stepO] at heq
      rw [hQeq] at heq
      exact (outcomeOf_eq_iff_consistent hℓ M M₀ (yesLeafFn c) (yesLeafFn c₀) _).1 heq
    · dsimp only [O, stepO]
      rw [hpre M c hcon]
      exact (outcomeOf_eq_iff_consistent hℓ M M₀ (yesLeafFn c) (yesLeafFn c₀) _).2 hcon
  cases ht : (runPrefix k T (yesInstance M₀ c₀)).2 with
  | leaf b =>
    have h0 (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :
        ¬ (stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)) :=
      fun ⟨heq, hg, hnb⟩ => by
        have hp := hpre M c ((hiff M c).1 heq)
        have hq1 := runPrefix_succ_queries k T (yesInstance M c)
        rw [hp, ht] at hq1
        have hsame : stepO (k + 1) M c = stepO k M c := by
          dsimp only [stepO]
          rw [hq1, hp]
        rw [hsame, heq] at hnb
        exact hnb hg
    simpa [O, stepO, K', h0] using mul_nonneg (by positivity) hnonneg
  | node x s₀ s₁ =>
    have hx_mid : inMiddleBand n r x := hTmid x ((runPrefix_subset_allQueries k T _).2
      (by rw [ht]; exact mem_insert_self x _))
    have hQ_le : #(runPrefix k T (yesInstance M₀ c₀)).1 ≤ q :=
      (card_runPrefix_le k T _).2.trans hTd
    have hstep := step_bad_prob_le hℓ hr hrn ht1 M₀ c₀ (hQ_le.trans hq) hgO hx_mid
    have hL_le : (𝔼 M, 𝔼 c, if stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧
          ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c) then (1 : ℝ) else 0) ≤
        𝔼 M, 𝔼 c, if outcomeConsistent hℓ M (yesLeafFn c) O ∧ ¬ IsGoodOutcome hℓ K'
          (outcomeOf hℓ M (yesLeafFn c) (insert x (runPrefix k T (yesInstance M₀ c₀)).1))
          then (1 : ℝ) else 0 :=
      Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => by
        by_cases h : stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧
            ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
        · have hcon := (hiff M c).1 h.1
          have hp := hpre M c hcon
          have hq1 := runPrefix_succ_queries k T (yesInstance M c)
          rw [hp, ht] at hq1
          simp [h, hcon, show ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c)
            (insert x (runPrefix k T (yesInstance M₀ c₀)).1)) by simpa [stepO, hq1, hp] using h.2.2]
        · rw [ite_eq_right h]
          split_ifs <;> norm_num
    refine hL_le.trans (hstep.trans ?_)
    rw [Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ =>
      if_congr (hiff M c).symm rfl rfl]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left (2 * ℓ + 1) hQ_le)
        (by positivity)) hnonneg

open scoped Classical in
/-- Single-step bad-transition probability at step `k` of a middle-band decision tree `T` of depth
at most `q ≤ r / 2`. -/
private theorem prob_step_becomes_bad_le {n r ℓ t q : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrn : n < (r + 1) ^ 2) (hn : 0 < n) (ht1 : 1 ≤ t) (hq : q ≤ r / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q)
    (hTmid : ∀ x ∈ T.allQueries, inMiddleBand n r x) (k : ℕ) :
    let K' := 16 * r * t
    let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :=
      outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t := by
  dsimp only
  let K' := 16 * r * t
  let stepO (j : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : QueryOutcome n r ℓ :=
    outcomeOf hℓ M (yesLeafFn c) (runPrefix j T (yesInstance M c)).1
  let Realized : Finset (QueryOutcome n r ℓ) :=
    (univ : Finset (MultiplexerTree n r ℓ × LeafBits (2 ^ r) ℓ)).image fun p => stepO k p.1 p.2
  have hsingle (P : QueryOutcome n r ℓ → Prop) (M : MultiplexerTree n r ℓ)
      (c : LeafBits (2 ^ r) ℓ) :
      (∑ O ∈ Realized, if stepO k M c = O ∧ P O then (1 : ℝ) else 0) =
        if P (stepO k M c) then 1 else 0 := by
    rw [Finset.sum_eq_single (stepO k M c) (fun _ _ hne => by simp [hne.symm])
      (fun hmem => absurd (mem_image.2 ⟨(M, c), mem_univ _, rfl⟩) hmem)]
    simp
  calc _ = ∑ O ∈ Realized, 𝔼 M, 𝔼 c,
            if stepO k M c = O ∧ IsGoodOutcome hℓ K' O ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)
            then (1 : ℝ) else 0 := by
          simp_rw [← Finset.expect_sum_comm]
          exact Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ => by
            convert (hsingle (fun O => IsGoodOutcome hℓ K' O ∧
              ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c)) M c).symm
    _ ≤ ∑ O ∈ Realized, (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t *
          (𝔼 M, 𝔼 c, if stepO k M c = O then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun O hO => by
            obtain ⟨⟨M₀, c₀⟩, -, rfl⟩ := mem_image.1 hO
            exact prob_step_becomes_bad_given_outcome_le hℓ hr hrn ht1 hq T hTd hTmid k M₀ c₀
    _ = (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t *
          (𝔼 M, 𝔼 c, ∑ O ∈ Realized, if stepO k M c = O then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum]
          simp_rw [← Finset.expect_sum_comm]
    _ = (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t := by
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          simp_rw [show ∀ M c, (∑ O ∈ Realized, if stepO k M c = O then (1 : ℝ) else 0) = 1 from
            fun M c => by simpa using hsingle (fun _ => True) M c, Fintype.expect_const, mul_one]

open scoped Classical in
/-- Boolean-answer `DecisionTree` specialization of **Lemma 20**
([Chen et al., Section 4.2][ChenChenCuiPiresStockwell2025]): for a positive dimension `n > 0`
(guaranteeing a nonempty `MultiplexerTree` sample space), running an adaptive middle-band
`DecisionTree (BitString n) Bool` `T` of depth `≤ q ≤ r / 2` on `D_yes` fails to end in a good
outcome with probability at most `(2 * ℓ + 1) * q ^ 2 / 2 ^ t`. Unlike the paper's stronger-oracle
algorithm class (which adapts on full stopping records), `T` adapts only to prior Boolean oracle
values `yesInstance M c`; this specialization suffices for Theorems 1 and 17. -/
theorem prob_not_good_finalOutcome_le {n r ℓ t q : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrn : n < (r + 1) ^ 2) (hn : 0 < n) (ht1 : 1 ≤ t) (hq : q ≤ r / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q)
    (hTmid : ∀ x ∈ T.allQueries, inMiddleBand n r x) :
    let K' := 16 * r * t
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (T.queries (yesInstance M c)))
        then (1 : ℝ) else 0) ≤
      (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
  dsimp only
  let K' := 16 * r * t
  let stepO (k : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : QueryOutcome n r ℓ :=
    outcomeOf hℓ M (yesLeafFn c) (runPrefix k T (yesInstance M c)).1
  let trans (k : ℕ) (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) : ℝ :=
    if IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c) then 1 else 0
  have hfirst (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ) :
      (if ¬ IsGoodOutcome hℓ K' (stepO q M c) then (1 : ℝ) else 0) ≤
        ∑ k ∈ range q, trans k M c := by
    by_cases hbad : ¬ IsGoodOutcome hℓ K' (stepO q M c)
    · rw [ite_eq_left hbad]
      have hex : ∃ k ∈ range q,
          IsGoodOutcome hℓ K' (stepO k M c) ∧ ¬ IsGoodOutcome hℓ K' (stepO (k + 1) M c) := by
        by_contra hnone
        push Not at hnone
        have hall : ∀ m ≤ q, IsGoodOutcome hℓ K' (stepO m M c) := fun m => by
          induction m with
          | zero =>
            intro _
            exact ⟨fun _ he => by simp [stepO, runPrefix, outcomeOf] at he,
              fun _ _ hx => by simp [stepO, runPrefix, outcomeOf] at hx⟩
          | succ m ih =>
            intro hm
            exact hnone m (mem_range.2 (by omega)) (ih (by omega))
        exact hbad (hall q le_rfl)
      obtain ⟨k, hk, hkb⟩ := hex
      exact (le_of_eq (ite_eq_left hkb).symm).trans (single_le_sum (f := fun j => trans j M c)
        (fun _ _ => by dsimp only [trans]; split_ifs <;> norm_num) hk)
    · rw [ite_eq_right hbad]
      exact Finset.sum_nonneg fun _ _ => by dsimp only [trans]; split_ifs <;> norm_num
  calc _ = 𝔼 M, 𝔼 c, if ¬ IsGoodOutcome hℓ K' (stepO q M c) then (1 : ℝ) else 0 :=
          Finset.expect_congr rfl fun M _ => Finset.expect_congr rfl fun c _ => by
            dsimp only [stepO, K']
            simp only [(runPrefix_of_depth_le q T (yesInstance M c) hTd).1]
    _ ≤ 𝔼 M, 𝔼 c, ∑ k ∈ range q, trans k M c :=
          Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => hfirst M c
    _ = ∑ k ∈ range q, 𝔼 M, 𝔼 c, trans k M c := by simp_rw [Finset.expect_sum_comm]
    _ ≤ ∑ _k ∈ range q, (((2 * ℓ + 1) * q : ℕ) : ℝ) / (2 : ℝ) ^ t :=
          Finset.sum_le_sum fun k _ =>
            prob_step_becomes_bad_le hℓ hr hrn hn ht1 hq T hTd hTmid k
    _ = (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_div_assoc']
          push_cast
          ring

/-! ### Part 4: Main adaptive indistinguishability bound -/

/-- Final decision-tree outcome consistency characterization: `(M, H)` generates the same final
stronger-oracle outcome on `T` as `(M₀, H₀)` iff `(M, H)` is `outcomeConsistent` with it. -/
private theorem finalOutcome_eq_iff_consistent {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (T : DecisionTree (BitString n) Bool)
    (M M₀ : MultiplexerTree n r ℓ) (H H₀ : LeafId (2 ^ r) ℓ → BitString n → Bool) :
    outcomeOf hℓ M H (T.queries (multilevelTalagrand M H)) =
        outcomeOf hℓ M₀ H₀ (T.queries (multilevelTalagrand M₀ H₀)) ↔
      outcomeConsistent hℓ M H (outcomeOf hℓ M₀ H₀ (T.queries (multilevelTalagrand M₀ H₀))) := by
  constructor
  · intro heq
    have hQeq : T.queries (multilevelTalagrand M H) = T.queries (multilevelTalagrand M₀ H₀) :=
      congrArg QueryOutcome.queries heq
    rw [hQeq] at heq
    exact (outcomeOf_eq_iff_consistent hℓ M M₀ H H₀ _).1 heq
  · intro hcon
    have hagree : ∀ y ∈ T.queries (multilevelTalagrand M₀ H₀),
        multilevelTalagrand M H y = multilevelTalagrand M₀ H₀ y :=
      fun y hy => multilevelTalagrand_eq_of_outcomeConsistent hℓ hcon hy
    rw [T.queries_eq_of_forall_mem_queries hagree]
    exact (outcomeOf_eq_iff_consistent hℓ M M₀ H H₀ _).2 hcon

open scoped Classical in
/-- The finite set of good accepting outcomes realized by decision tree `T` over `D_yes`. -/
private noncomputable def goodAccOutcomes {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (K' : ℕ)
    (T : DecisionTree (BitString n) Bool) : Finset (QueryOutcome n r ℓ) :=
  ((univ : Finset (MultiplexerTree n r ℓ × LeafBits (2 ^ r) ℓ)).filter fun p =>
      T.eval (yesInstance p.1 p.2) = true ∧
        IsGoodOutcome hℓ K'
          (outcomeOf hℓ p.1 (yesLeafFn p.2) (T.queries (yesInstance p.1 p.2)))).image
    fun p => outcomeOf hℓ p.1 (yesLeafFn p.2) (T.queries (yesInstance p.1 p.2))

open scoped Classical in
/-- Indicator-sum collapse over `goodAccOutcomes hℓ K' T`: for any `(M, H)`, at most one realized
good accepting outcome is consistent with `(M, H)`, namely its own final outcome when it lies in
`goodAccOutcomes hℓ K' T`. -/
private theorem sum_outcomeConsistent_goodAcc_eq {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ)
    (T : DecisionTree (BitString n) Bool) (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) :
    (∑ O ∈ goodAccOutcomes hℓ K' T, if outcomeConsistent hℓ M H O then (1 : ℝ) else 0) =
      if outcomeOf hℓ M H (T.queries (multilevelTalagrand M H)) ∈ goodAccOutcomes hℓ K' T
      then 1 else 0 := by
  let fO := outcomeOf hℓ M H (T.queries (multilevelTalagrand M H))
  have hcongr :
      (∑ O ∈ goodAccOutcomes hℓ K' T, if outcomeConsistent hℓ M H O then (1 : ℝ) else 0) =
        ∑ O ∈ goodAccOutcomes hℓ K' T, if fO = O then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun O hO => by
      obtain ⟨⟨M₀, c₀⟩, _, rfl⟩ := mem_image.1 hO
      exact if_congr (finalOutcome_eq_iff_consistent hℓ T M M₀ H (yesLeafFn c₀)).symm rfl rfl
  rw [hcongr]
  by_cases hm : fO ∈ goodAccOutcomes hℓ K' T
  · rw [ite_eq_left hm, Finset.sum_eq_single fO (fun _ _ hne => by simp [hne.symm])
      (fun h => absurd hm h), ite_eq_left rfl]
  · rw [ite_eq_right hm, Finset.sum_eq_zero fun O hO =>
      ite_eq_right fun h : fO = O => hm (h ▸ hO)]

open scoped Classical in
/-- **Main adaptive indistinguishability bound** ([Chen et al., §4][ChenChenCuiPiresStockwell2025]):
for any `n ≥ 16` (`r = Nat.sqrt n`), `ℓ ≥ 1`, `1 ≤ t`, `q ≤ r / 2`, and any deterministic
adaptive `DecisionTree (BitString n) Bool` of depth at most `q`, the distinguishing advantage
between `D_yes` and `D_no` is bounded explicitly by the dangerous-set fraction plus the bad-outcome
probability `(2 * ℓ + 1) * q ^ 2 / 2 ^ t`. -/
theorem adaptive_tree_advantage_le {n ℓ t q : ℕ} (hn : 16 ≤ n) (hℓ : 1 ≤ ℓ)
    (ht1 : 1 ≤ t) (hq : q ≤ Nat.sqrt n / 2)
    (T : DecisionTree (BitString n) Bool) (hTd : T.depth ≤ q) :
    let r := Nat.sqrt n
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if T.eval (yesInstance M c) = true then (1 : ℝ) else 0) -
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if T.eval (noInstance M s b) = true then (1 : ℝ) else 0) ≤
      ((4 : ℝ) ^ (2 * ℓ - 1) * ((64 * r * t : ℕ) : ℝ) *
          (2 * (q : ℝ)) ^ (1 + 1 / (2 * (ℓ : ℝ)))) / (n : ℝ) +
        (((2 * ℓ + 1) * q ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
  dsimp only
  set r := Nat.sqrt n
  have hr1 : 1 ≤ r := Nat.le_sqrt.2 (by omega)
  have hrn : n < (r + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  let T' := T.restrict (outsideMiddleBandAssign n r)
  have hT'd : T'.depth ≤ q := (DecisionTree.depth_restrict_le _ T).trans hTd
  have hT'mid : ∀ x ∈ T'.allQueries, inMiddleBand n r x :=
    inMiddleBand_of_mem_allQueries_restrict n r T
  have heval (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool) :
      T.eval (multilevelTalagrand M H) = T'.eval (multilevelTalagrand M H) := by
    simp only [T', DecisionTree.eval_restrict, outsideMiddleBandAssign_fill_eq]
  simp_rw [show ∀ (M : MultiplexerTree n r ℓ) (c : LeafBits (2 ^ r) ℓ),
      T.eval (yesInstance M c) = T'.eval (yesInstance M c) from fun M c => heval M (yesLeafFn c),
    show ∀ (M : MultiplexerTree n r ℓ) (s : Fin n) (b : LeafBits (2 ^ r) ℓ),
      T.eval (noInstance M s b) = T'.eval (noInstance M s b) from
      fun M s b => heval M (noLeafFn s b)]
  let K' := 16 * r * t
  let GoodAcc := goodAccOutcomes (r := r) hℓ K' T'
  let δ : ℝ := ((4 : ℝ) ^ (2 * ℓ - 1) * ((64 * r * t : ℕ) : ℝ) *
      (2 * (q : ℝ)) ^ (1 + 1 / (2 * (ℓ : ℝ)))) / (n : ℝ)
  let pYes (O : QueryOutcome n r ℓ) : ℝ :=
    𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
      if outcomeConsistent hℓ M (yesLeafFn c) O then 1 else 0
  let pNo (O : QueryOutcome n r ℓ) : ℝ :=
    𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
      if outcomeConsistent hℓ M (noLeafFn s b) O then 1 else 0
  have hyes_split : (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if T'.eval (yesInstance M c) = true then (1 : ℝ) else 0) ≤
      (∑ O ∈ GoodAcc, pYes O) + 𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if ¬ IsGoodOutcome hℓ K' (outcomeOf hℓ M (yesLeafFn c) (T'.queries (yesInstance M c)))
        then (1 : ℝ) else 0 := by
    dsimp only [pYes]
    simp_rw [← Finset.expect_sum_comm, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun c _ => ?_
    dsimp only [GoodAcc]
    rw [sum_outcomeConsistent_goodAcc_eq]
    change _ ≤ (if outcomeOf hℓ M (yesLeafFn c) (T'.queries (yesInstance M c)) ∈ GoodAcc
      then (1 : ℝ) else 0) + _
    by_cases hacc : T'.eval (yesInstance M c) = true
    · by_cases hgd : IsGoodOutcome hℓ K'
          (outcomeOf hℓ M (yesLeafFn c) (T'.queries (yesInstance M c)))
      · have hmem : outcomeOf hℓ M (yesLeafFn c) (T'.queries (yesInstance M c)) ∈ GoodAcc :=
          mem_image.2 ⟨(M, c), mem_filter.2 ⟨mem_univ _, hacc, hgd⟩, rfl⟩
        rw [ite_eq_left hacc, ite_eq_left hmem, ite_eq_right (not_not.2 hgd), add_zero]
      · rw [ite_eq_left hacc, ite_eq_left hgd]
        linarith [show (0 : ℝ) ≤ if outcomeOf hℓ M (yesLeafFn c) (T'.queries (yesInstance M c)) ∈
            GoodAcc then (1 : ℝ) else 0 by split_ifs <;> norm_num]
    · rw [ite_eq_right hacc]
      refine add_nonneg ?_ ?_ <;> (split_ifs <;> norm_num)
  have hsum_yes_le : ∑ O ∈ GoodAcc, pYes O ≤ 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    dsimp only [pYes, GoodAcc]
    simp_rw [← Finset.expect_sum_comm, sum_outcomeConsistent_goodAcc_eq]
    calc _ ≤ 𝔼 _M : MultiplexerTree n r ℓ, 𝔼 _c : LeafBits (2 ^ r) ℓ, (1 : ℝ) :=
          Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => by
            split_ifs <;> norm_num
      _ = 1 := by simp
  have hsum_no_le : ∑ O ∈ GoodAcc, pNo O ≤
      𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if T'.eval (noInstance M s b) = true then (1 : ℝ) else 0 := by
    dsimp only [pNo, GoodAcc]
    simp_rw [← Finset.expect_sum_comm, sum_outcomeConsistent_goodAcc_eq]
    refine Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun s _ =>
      Finset.expect_le_expect fun b _ => ?_
    change (if outcomeOf hℓ M (noLeafFn s b) (T'.queries (noInstance M s b)) ∈ GoodAcc
      then (1 : ℝ) else 0) ≤ _
    by_cases hm : outcomeOf hℓ M (noLeafFn s b) (T'.queries (noInstance M s b)) ∈ GoodAcc
    · obtain ⟨⟨M₀, c₀⟩, hmem, heq⟩ := mem_image.1 hm
      have hcon :=
        (finalOutcome_eq_iff_consistent hℓ T' M M₀ (noLeafFn s b) (yesLeafFn c₀)).1 heq.symm
      have heval : T'.eval (noInstance M s b) = true :=
        (T'.eval_eq_of_forall_mem_queries fun y hy =>
          multilevelTalagrand_eq_of_outcomeConsistent hℓ hcon hy).trans (mem_filter.1 hmem).2.1
      rw [ite_eq_left hm, ite_eq_left heval]
    · rw [ite_eq_right hm]
      split_ifs <;> norm_num
  have hperO : ∀ O ∈ GoodAcc, pYes O - pNo O ≤ δ * pYes O := fun O hO => by
    obtain ⟨⟨M₀, c₀⟩, hmem, rfl⟩ := mem_image.1 hO
    have hD := card_totalDangerousSet_le_of_good hℓ M₀ (yesLeafFn c₀)
      (fun x hx => hT'mid x (T'.queries_subset_allQueries _ hx))
      (by dsimp only [K']; nlinarith) (mem_filter.1 hmem).2.2
    rw [show 4 * K' = 64 * r * t by dsimp only [K']; ring] at hD
    refine (yes_sub_no_consistent_le (by omega : 0 < n) hℓ _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hD.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
          (Nat.cast_le.2 ((T'.card_queries_le_depth _).trans hT'd)) (by norm_num)) (by positivity))
        (by positivity))) (by positivity))
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num))
  have hsum_diff : (∑ O ∈ GoodAcc, pYes O) - (∑ O ∈ GoodAcc, pNo O) ≤ δ := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum hperO).trans <| (Finset.mul_sum ..).symm.trans_le <|
      (mul_le_mul_of_nonneg_left hsum_yes_le (by positivity)).trans_eq (mul_one δ)
  have hbad := prob_not_good_finalOutcome_le hℓ hr1 hrn (by omega) ht1 hq T' hT'd hT'mid
  dsimp only [δ, K'] at hsum_diff hbad ⊢
  linarith

end Cslib.BitString.NearSqrtMono
