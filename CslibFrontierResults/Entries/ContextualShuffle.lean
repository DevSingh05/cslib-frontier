/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Shuffle

/-!
# Collected results: external contextual languages under shuffle and concatenation
-/

register_result "external-contextual-languages-not-closed-under-shuffle" where
  title := "External contextual languages are not closed under shuffle"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, shuffle, columns EC and ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_shuffle
  ]
  review := .recorded
  scope := "For letters a ≠ b: {aa} and b⁺ are in EC, but their shuffle is in no external \
    contextual class. Every word of the shuffle has exactly two a's, and the words abᴺa begin \
    and end with a, so the EBS property fails (Lemma 2.1). The Handbook gives no explicit \
    witness; the IC, ICC and TC columns are not covered."

register_result "external-contextual-languages-without-choice-not-closed-under-concatenation" where
  title := "External contextual languages without choice are not closed under concatenation"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, concatenation, column EC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_balancedPower_mul
  ]
  review := .recorded
  scope := "For distinct letters a, b, c: {aⁿbⁿ | n ≥ 1} and {c} are in EC, but their \
    concatenation is in no external contextual class. In aᵖ⁺¹bᵖ⁺¹c a reduction step cannot \
    remove a suffix (it would remove the only c) and can only remove a's from the front, which \
    unbalances the word, so the EBS property fails (Lemma 2.1). The Handbook gives no explicit \
    witness."
