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
    factor in the language"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.6 (case i = 0)",
      locator := "Section 2.4, p. 245" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.finite_minZero
  ]
  corollaries := [
    Cslib.ContextualGrammar.mem_axioms_or_exists_properFactor
  ]
  review := .recorded
  scope := "For any selector family. Min₀(L) is contained in the axiom set, because every \
    non-axiom word arises from a shorter generated word by adjoining a nonempty context (steps \
    with the empty context do not change the word). The higher levels Minᵢ(L), i ≥ 1, are not \
    formalized."
