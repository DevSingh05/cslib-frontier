/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SyntacticMonoid

/-!
# Collected results: syntactic monoids of codes
-/

register_result "syntactic-monoids-of-infix-code-classes" where
  title := "Syntactic monoids of codes in invariant classes of infix codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Proposition 8.1(1), Proposition 8.2 (for I_i), and Theorem 8.1, (1) ⇔ (2)",
      locator := "Section 8, pp. 568–572" }
  ]
  theorems := [
    Cslib.Language.exists_mulEquiv_syntacticMonoid_iff,
    Cslib.Language.PointedPredicate.IsInvariant.iff_syntacticMonoid
  ]
  corollaries := [
    Cslib.Language.exists_mulEquiv_syntacticMonoid_isInfixFree_iff,
    Cslib.Language.isInvariant_infixCondition,
    Cslib.Language.infixCondition_iff
  ]
  review := .recorded
  scope := "Defines predicates on pointed monoids (`PointedPredicate`, quantifying over monoids \
    in `Type`) and their invariance, and proves Theorem 8.1, (1) ⇔ (2): for an invariant `P` \
    whose languages are infix codes, a monoid is isomorphic to the syntactic monoid of a \
    nonempty code `L ⊆ X⁺` over a finite alphabet with `P` true on `(X*, L)` iff it is \
    finitely generated, `M \\ {1}` is a subsemigroup, it has a zero, and it has a disjunctive \
    element `c ≠ 1, 0` with `c = x c y → x = y = 1` and `P` true on `(M, {c})`. Proves \
    Proposition 8.1(1) and the invariance of the condition `I_i` of infix codes, giving the \
    characterization for infix codes. Conditions (3) and (4) of Theorem 8.1 (core and \
    annihilators), Proposition 8.1(2) (decidability), Proposition 8.2 for the other \
    predicates of Table 8.1, and Theorem 8.2 are not formalized."
