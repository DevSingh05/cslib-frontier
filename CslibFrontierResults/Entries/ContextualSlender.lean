/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Slender

/-!
# Collected results: internal contextual languages without choice are not slender
-/

register_result "internal-contextual-languages-without-choice-not-slender" where
  title := "Infinite internal contextual languages without choice over two letters are not \
    slender"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.7",
      locator := "Section 2.4, pp. 245–246" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.not_isSlender_internal_withoutChoice
  ]
  review := .recorded
  scope := "A language is slender if, for some k, it has at most k words of each length. For \
    an infinite IC language in which two distinct letters occur, and over an arbitrary \
    alphabet, the proof differs from the printed four-case analysis: one nonempty context, \
    inserted as uv around the empty factor, is placed either right after the leading block of \
    its own first letter c (which lengthens the block) or at the end of the word (which does \
    not), starting from a word with a letter other than c. This gives n + 1 words of equal \
    length with leading blocks of distinct lengths, for every n."
