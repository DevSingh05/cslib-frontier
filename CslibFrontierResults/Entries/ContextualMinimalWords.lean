/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Minimal

/-!
# Collected results: factor-minimal words of external contextual languages
-/

register_result "external-contextual-languages-finitely-many-factor-minimal-words" where
  title := "An external contextual language has only finitely many words without a proper \
    factor in the language; a*ba*ba* is not external contextual"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.6 and Corollary 2.5",
      locator := "Section 2.4, p. 245" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.finite_minZero,
    Cslib.IsContextualLanguage.finite_minLevel,
    Cslib.Language.not_isContextualLanguage_external_twoB_of_minZero
  ]
  corollaries := [
    Cslib.ContextualGrammar.mem_axioms_or_exists_properFactor,
    Cslib.ContextualGrammar.mem_axioms_or_exists_step,
    Cslib.ContextualGrammar.finite_boundedSteps,
    Cslib.Language.infinite_minZero_twoB
  ]
  review := .recorded
  scope := "For any selector family. Min₀(L) is contained in the axiom set, because every \
    non-axiom word arises from a shorter generated word by adjoining a nonempty context (steps \
    with the empty context do not change the word). As in the Handbook, a*ba*ba* ∉ ECC \
    follows for a ≠ b, since every word baⁿb lies in Min₀. For the higher levels \
    Minᵢ₊₁(L) = Minᵢ(L) ∪ Min₀(L − Minᵢ(L)), Minᵢ(L) is contained, as in the printed proof, in \
    the finite set of words obtained from the axioms by at most i context adjunctions \
    (selectors ignored)."

register_result "two-b-language-internal-not-external-contextual" where
  title := "a*ba*ba* is an internal but not an external contextual language"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.1 (IC ⊄ ECC, proof) with Corollary 2.5",
      locator := "Section 2.5, p. 248" }
  ]
  theorems := [
    Cslib.Language.twoB_mem_ic_not_mem_ecc
  ]
  corollaries := [
    Cslib.Language.isContextualLanguage_internal_withoutChoice_twoB
  ]
  review := .recorded
  scope := "For distinct letters a, b, the grammar with axiom bb and the single context $a \
    generates a*ba*ba* in internal mode, while no external grammar with any selectors does \
    (Corollary 2.5). This witnesses IC ⊄ ECC in Figure 1."
