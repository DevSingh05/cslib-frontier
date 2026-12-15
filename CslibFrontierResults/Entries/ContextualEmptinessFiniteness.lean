/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Decidability

/-!
# Collected results: emptiness and finiteness of contextual languages
-/

register_result "contextual-grammar-emptiness-and-finiteness-criteria" where
  title := "A contextual language is nonempty iff there is an axiom; without choice it is \
    infinite iff there is also a nonempty context"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemmas 2.14 and 2.15",
      locator := "Section 2.7, p. 253" }
  ]
  theorems := [
    Cslib.ContextualGrammar.language_nonempty_iff,
    Cslib.ContextualGrammar.language_withoutChoice_infinite_iff
  ]
  review := .recorded
  scope := "Emptiness holds for every grammar, mode and selector family. Finiteness is the \
    without-choice case (IC, EC) of Lemma 2.15, in both modes; empty contexts are allowed and \
    simply do not count. The case of ICC grammars with computable selectors is not \
    formalized, and the criteria are stated as characterizations rather than as decision \
    procedures."
