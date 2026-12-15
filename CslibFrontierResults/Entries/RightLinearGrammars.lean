/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.RightLinearGrammar

/-!
# Collected results: right-linear grammars generate exactly the regular languages
-/

register_result "right-linear-grammars-generate-regular-languages" where
  title := "Right-linear grammars generate exactly the regular languages, and REG ⊊ CF"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Facts 2 and 3 (Chomsky hierarchy) of the telegraphic survey",
      locator := "Section 3.1, p. 30" }
  ]
  theorems := [
    ContextFreeGrammar.IsRightLinear.isRegular,
    Language.isRegular_iff_exists_rightLinear,
    Language.exists_isContextFree_not_isRegular
  ]
  corollaries := [
    Language.IsRegular.exists_rightLinear,
    ContextFreeGrammar.isRightLinear_ofDFA,
    ContextFreeGrammar.ofDFA_language,
    Language.not_isContextFree_top
  ]
  review := .recorded
  scope := "Right-linear grammars are Mathlib context-free grammars whose rules have \
    right-hand sides `w` or `wB` with `w` a terminal word. Proves that every right-linear \
    grammar generates a regular language over any alphabet, that over a finite alphabet a \
    language is regular iff some right-linear grammar generates it (via an explicit \
    DFA-to-grammar construction), and that `{aⁿbⁿ}` is context-free but not regular. Over \
    an infinite alphabet the full language is regular but not context-free, so the \
    finiteness hypothesis cannot be dropped. Left-linear grammars and the other inclusions \
    of the Chomsky hierarchy are not covered by this entry."
