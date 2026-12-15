/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ControlledGrammar.KGrammar

/-!
# Collected results: `k`-grammars
-/

register_result "k-grammars-three-grammar-generates-anbncn" where
  title := "k-grammars: a 1-grammar is context-free, and G₁₂ as a 3-grammar generates \
    {aⁿbⁿcⁿ | n ≥ 1}"
  topic := "formal languages"
  sources := [
    { paper := DassowPaunSalomaa1997,
      theorem := "Definition 2.10 and Example 2.12",
      locator := "Section 2.3, pp. 126–127" }
  ]
  theorems := [
    ContextFreeGrammar.kLanguage_g12_three,
    ContextFreeGrammar.kLanguage_one
  ]
  corollaries := [
    ContextFreeGrammar.kRewrites_one_iff,
    ContextFreeGrammar.kProduces_one_iff,
    ContextFreeGrammar.KRewrites.le_ntCount
  ]
  review := .recorded
  scope := "A k-grammar is a Mathlib ContextFreeGrammar whose derivation steps rewrite the \
    axiom by one production, or rewrite exactly k nonterminal occurrences in parallel, each by \
    some production (KRewrites). Proves that 1-grammars generate their context-free languages \
    and the 3-grammar case of Example 2.12: S → ABC, A → aA | a, B → bB | b, C → cC | c \
    generates {aⁿbⁿcⁿ | n ≥ 1}; the mixed steps (some of A, B, C continue, others stop) lead to \
    blocked forms. The 2-grammar and k ≥ 4 cases of the Example, non-context-freeness of \
    {aⁿbⁿcⁿ}, and Theorems 2.10–2.11 are not formalized."
