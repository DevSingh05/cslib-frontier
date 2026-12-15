/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.OneSided

/-!
# Collected results: contextual grammars with one-sided contexts
-/

register_result "right-sided-external-regular-choice-languages-are-regular" where
  title := "External contextual languages with right contexts and regular choice are regular"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.3, item 4 (rECC(REG) ⊂ REG)",
      locator := "Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.ContextualGrammar.isRegular_language_external_of_isRightSided
  ]
  corollaries := [
    Cslib.Language.abPlusA_isRegular_not_mem_rightSided
  ]
  review := .recorded
  scope := "The Handbook states the theorem without proof. Over any alphabet: a finite automaton \
    reads the axiom and then the adjoined right contexts, its states pairing the left quotients \
    of all selectors by the prefix read so far (finitely many, by Myhill–Nerode) with the \
    pending part of the current axiom or context. Strictness uses ab⁺a, which is regular but \
    in no external contextual class (Corollary 2.2). The item's other half, \
    rlECC(REG) ⊂ LIN, is not covered."
