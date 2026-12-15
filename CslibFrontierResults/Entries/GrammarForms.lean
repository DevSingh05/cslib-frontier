/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.GrammarForm

/-!
# Collected results: context-free grammar forms
-/

register_result "grammar-forms-regular-and-context-free-families" where
  title := "REG and CF are grammatical families; FIN is g-grammatical"
  topic := "formal languages"
  sources := [
    { paper := PaunSalomaa1997,
      theorem := "Definition 1.1, the grammatical families of G_REG and G_CF, and the \
        discussion of g-interpretations around Theorem 1.6",
      locator := "Section 1.2, pp. 814–818" }
  ]
  theorems := [
    Cslib.GrammarForm.strictLanguageFamily_rightLinearForm,
    Cslib.GrammarForm.strictLanguageFamily_cnfForm,
    Cslib.GrammarForm.generalLanguageFamily_eq_finite_iff
  ]
  corollaries := [
    Cslib.GrammarForm.strictLanguageFamily_cnfFormPos,
    Cslib.GrammarForm.generalLanguageFamily_rightLinearForm,
    Cslib.GrammarForm.generalLanguageFamily_cnfForm,
    Cslib.GrammarForm.strictLanguageFamily_subset_generalLanguageFamily,
    Cslib.GrammarForm.generalLanguageFamily_subset_isContextFree,
    Cslib.GrammarForm.strictLanguageFamily_singleLetterForm_ssubset_generalLanguageFamily
  ]
  review := .recorded
  scope := "Defines interpretations of a context-free grammar form via a disjoint finite \
    letter substitution (Definition 1.1) and g-interpretations (terminals interpreted as \
    finite sets of words), with their language families. Proves that the form `S → aS | ε` \
    yields the regular languages over a finite alphabet and the form `S → SS | a | ε` the \
    context-free languages, under both mechanisms and exactly rather than up to the \
    λ-convention, and `S → SS | a` the λ-free context-free languages. Proves that a form \
    yields `FIN` under g-interpretation iff its language is finite and has a nonempty word \
    (after Cremers and Ginsburg), and that for `S → a` the grammatical family is strictly \
    smaller than the g-grammatical family `FIN`. The general relation \
    `L_g(G) = H(L(G))` of Theorem 1.6 and the completeness results are not formalized."
