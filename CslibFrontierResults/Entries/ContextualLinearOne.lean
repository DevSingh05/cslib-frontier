/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.LinearOne

/-!
# Collected results: simple linear grammars and external contextual languages
-/

register_result "simple-linear-languages-are-external-contextual" where
  title := "Simple linear languages are external contextual languages without choice"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.9, LIN₁ ⊆ EC (converse inclusion)",
      locator := "Section 2.5, p. 247" }
  ]
  theorems := [
    Cslib.IsLinOneGrammar.isContextualLanguage
  ]
  review := .recorded
  scope := "A simple linear grammar is a context-free grammar (Mathlib's `ContextFreeGrammar`) \
    with at most one nonterminal whose rules all produce a terminal word `x` or a word `uSv` \
    with terminal `u, v`. Its language is generated externally by the grammar without choice \
    whose axioms are the terminal right-hand sides and whose contexts are the pairs `(u, v)`. \
    Together with the inclusion `EC ⊆ LIN₁` (a separate group) this gives `EC = LIN₁`."
