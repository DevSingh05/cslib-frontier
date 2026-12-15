/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Total

/-!
# Collected results: total contextual grammars
-/

register_result "total-contextual-languages-internal-bounded-step" where
  title := "Total contextual languages are exactly the languages with the IBS property"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Definitions 2.1–2.2 and Lemma 2.2",
      locator := "Section 2.2, pp. 238–239, and Section 2.4, p. 244" }
  ]
  theorems := [
    Cslib.isTotalContextualLanguage_iff_hasInternalBoundedStep
  ]
  corollaries := [
    Cslib.IsTotalContextualLanguage.hasInternalBoundedStep,
    Cslib.Language.not_isTotalContextualLanguage_powTwoPower
  ]
  review := .recorded
  scope := "Defines total contextual grammars (finite axioms and contexts, an arbitrary choice \
    mapping on factorizations x₁x₂x₃) and the IBS property. The forward direction holds over any \
    alphabet; the converse needs a finite alphabet and uses the Handbook's grammar: the words of \
    length at most p as axioms, all u$v with 0 < |uv| ≤ p as contexts, and u$v ∈ φ(x₁, x₂, x₃) \
    iff x₁ux₂vx₃ ∈ L. Also proves {a^(2ⁿ)} ∉ TC (Corollary 2.2, L₁) from the IBS property; \
    L₃ = {aⁿbaⁿbaⁿ} is not covered."

register_result "context-free-languages-are-total-contextual" where
  title := "Context-free and internal contextual languages are total contextual languages"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.11 (CF ⊆ TC) and Definition 2.3 (ICC ⊆ TC)",
      locator := "Section 2.2, p. 239, and Section 2.5, p. 248" }
  ]
  theorems := [
    Cslib.isTotalContextualLanguage_of_isContextFree,
    Cslib.IsContextualLanguage.isTotalContextualLanguage_internal
  ]
  review := .recorded
  scope := "Over a finite alphabet, every context-free language (Mathlib's `IsContextFree`) is \
    in TC, by the Bar-Hillel pumping lemma with no pumping and Lemma 2.2. The Handbook's \
    stronger claim CF ⊆ TCc, with a computable choice mapping, is not formalized. Every \
    internal contextual language, with any selectors, is in TC over any alphabet."
