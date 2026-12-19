/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distribution
import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distance
import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Indistinguishability
import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.LowerBound

/-!
# Collected results: near-`√n` adaptive two-sided monotonicity testing lower bound
-/

register_result "chen-chen-cui-pires-stockwell-monotonicity-near-sqrt-lower-bound" where
  title := "Two-sided adaptive monotonicity testing requires Ω(n^(1/2 - c)) queries"
  topic := "property testing"
  sources := [
    { paper := ChenChenCuiPiresStockwell2025,
      theorem := "Theorem 1 and Theorem 17",
      locator := "arXiv:2511.04558v2, §1.1 (thm:2l-layer-2s-adaptive-lb) and \
        §4 (theo:main100)" }
  ]
  theorems := [
    Cslib.BitString.NearSqrtMono.adaptive_monotonicity_nearSqrt_lower,
    Cslib.BitString.NearSqrtMono.adaptive_monotonicity_lower_fixedLevel
  ]
  corollaries := [
    Cslib.BitString.NearSqrtMono.nonadaptive_localTest_monotonicity_nearSqrt_lower,
    Cslib.BitString.NearSqrtMono.adaptive_tree_advantage_le,
    Cslib.BitString.NearSqrtMono.prob_far_noInstance_ge,
    Cslib.BitString.NearSqrtMono.monotone_yesInstance
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source comparison at 1ceda34f58c6 confirmed Theorems 1 \
    and 17, the two-sided membership-query model, and depth/distance conventions against pinned \
    arXiv:2511.04558v2 (§1.1, §2, §4, Appendix B.3); \
    https://github.com/cslib-community/cslib-frontier/pull/18471#issuecomment-7867419484 \
    (not human review)."
  scope := "Two-sided adaptive monotonicity testing on Boolean functions BitString n → Bool \
    in the RandomizedDecisionTree model (worst-case depth RandomizedDecisionTree.depth over \
    finitely supported trees, two-sided error at most 1/3 on monotone functions and on functions \
    with relDistMonotone f ≥ ε). adaptive_monotonicity_lower_fixedLevel (Theorem 17) proves \
    that for every integer ℓ ≥ 1 there exist ε, C > 0 and N₀ such that for all n ≥ N₀ every \
    tester satisfies C * n ^ (1/2 - 1 / (4 * ℓ + 2)) / (Nat.log 2 n + 1) ≤ μ.depth, with \
    explicit ε = noDistConst ℓ = 1 / (24 * 2 ^ (144 * ℓ)). adaptive_monotonicity_nearSqrt_lower \
    (Theorem 1) deduces that for every c > 0 there exist ε > 0 (depending on c via \
    ℓ = ⌈1 / (2 * c)⌉₊ + 1, matching the paper's ε_c quantifier order) and N₀ such that every \
    tester satisfies n ^ (1/2 - c) ≤ μ.depth for all n ≥ N₀. The corollary \
    nonadaptive_localTest_monotonicity_nearSqrt_lower transfers the bound to non-adaptive \
    PCP.LocalTest testers. The paper's limited-round adaptivity lower bound (Theorem 2), \
    relative-error monotonicity and unateness lower bounds (Theorem 3), and Fact 4 are not \
    formalized here."
