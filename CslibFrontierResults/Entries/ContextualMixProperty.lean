/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Mix

/-!
# Collected results: the mix property of contextual languages without choice
-/

register_result "contextual-languages-without-choice-mix-property" where
  title := "Contextual languages without choice have the mix property"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.3 and Corollary 2.3",
      locator := "Section 2.4, p. 244" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.hasMixProperty,
    Cslib.Language.not_isContextualLanguage_withoutChoice_plusUnion_of_mix
  ]
  corollaries := [
    Cslib.ContextualGrammar.count_le_or_exists_context,
    Cslib.Language.not_hasMixProperty_plusUnion
  ]
  review := .recorded
  scope := "For both derivation modes with all selectors ⊤ (EC ∪ IC). The constant is the \
    total axiom length: a word with more occurrences of a letter than that was derived with a \
    context containing the letter, and without choice the contexts for a and for b can be \
    adjoined alternately n times. Corollary 2.3 (a⁺ ∪ b⁺ ∉ EC ∪ IC, for a ≠ b) is derived \
    from the lemma, as in the Handbook."
