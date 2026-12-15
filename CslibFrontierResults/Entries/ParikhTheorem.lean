/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Parikh

/-!
# Collected results: Parikh's theorem
-/

register_result "parikh-theorem-context-free-semilinear" where
  title := "Parikh's theorem: context-free languages have semilinear Parikh images"
  topic := "formal languages"
  sources := [
    { paper := Parikh1966, theorem := unverified, locator := unverified },
    { paper := AutebertBerstelBoasson1997,
      theorem := "Theorem 2.6 (context-free sets in the free commutative monoid are rational)",
      locator := "Section 2.4, pp. 123–124" }
  ]
  theorems := [
    Cslib.Language.IsContextFree.isSemilinearSet_parikh,
    Cslib.Language.IsContextFree.exists_isRegular_parikh_eq
  ]
  corollaries := [
    Cslib.Language.isSemilinearSet_parikh_matches,
    Cslib.Language.IsRegular.isSemilinearSet_parikh,
    Cslib.Language.exists_regular_parikh_eq
  ]
  review := .recorded
  scope := "The Parikh map sends a word to its letter-count vector in `α → ℕ`, and \
    semilinearity is Mathlib's `IsSemilinearSet`. Proves that the Parikh image of every \
    context-free language (Mathlib `ContextFreeGrammar`, any alphabet with decidable equality) \
    is semilinear, and hence equals the Parikh image of some regular language. Over a finite \
    alphabet, also proves that regular languages have semilinear Parikh images and that every \
    semilinear set of count vectors is the Parikh image of a regular language. The Handbook \
    states the theorem as rationality of context-free sets in the free commutative monoid, \
    whose equivalent form is the one stated here. It proves the theorem by Pilling's \
    commutative equations; the formal proof instead pumps derivation trees stratified by \
    their sets of nonterminals."
