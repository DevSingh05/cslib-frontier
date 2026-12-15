/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.TotalClosure
import CslibFrontier.Computability.Languages.ContextualGrammar.TotalSubstitution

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
    Cslib.Language.not_isTotalContextualLanguage_powTwoPower,
    Cslib.Language.not_isTotalContextualLanguage_threeBlocks
  ]
  review := .recorded
  scope := "Defines total contextual grammars (finite axioms and contexts, an arbitrary choice \
    mapping on factorizations x₁x₂x₃) and the IBS property. The forward direction holds over any \
    alphabet; the converse needs a finite alphabet and uses the Handbook's grammar: the words of \
    length at most p as axioms, all u$v with 0 < |uv| ≤ p as contexts, and u$v ∈ φ(x₁, x₂, x₃) \
    iff x₁ux₂vx₃ ∈ L. Also proves {a^(2ⁿ)} ∉ TC and {aⁿbaⁿbaⁿ} ∉ TC for distinct a, b \
    (Corollary 2.2, L₁ and L₃) from the IBS property."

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

register_result "total-contextual-languages-closed-under-substitution" where
  title := "Total contextual languages are closed under substitution"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.12",
      locator := "Section 2.6, p. 251" }
  ]
  theorems := [
    Cslib.IsTotalContextualLanguage.substImage
  ]
  corollaries := [
    Cslib.HasInternalBoundedStep.substImage
  ]
  review := .recorded
  scope := "Over a finite alphabet, substituting total contextual languages over the same \
    alphabet for the letters of a total contextual language. As in the Handbook, the proof \
    goes through the IBS property (Lemma 2.2), with constant p₀·q + q, where p₀ is the constant \
    of L and q bounds those of the substituted languages. The printed proof does not treat a \
    reduction step of the preimage whose removed letters are all substituted by the empty \
    word; the formal proof then repeats the argument on the shorter preimage."

register_result "total-contextual-languages-closed-under-regular-operations-and-mirror" where
  title := "Total contextual languages are closed under union, concatenation, Kleene closure, \
    and mirror image"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, union, concatenation, Kleene closure, mirror image, \
        column TC)",
      locator := "Section 2.6, pp. 249–250" }
  ]
  theorems := [
    Cslib.IsTotalContextualLanguage.add,
    Cslib.IsTotalContextualLanguage.mul,
    Cslib.IsTotalContextualLanguage.kstar,
    Cslib.IsTotalContextualLanguage.reverse
  ]
  corollaries := [
    Cslib.HasInternalBoundedStep.add,
    Cslib.HasInternalBoundedStep.mul,
    Cslib.HasInternalBoundedStep.kstar,
    Cslib.HasInternalBoundedStep.reverse
  ]
  review := .recorded
  scope := "Over a finite alphabet, through the IBS property (Lemma 2.2); the Handbook leaves \
    these positive cases without proof. Union and concatenation take the sum of the constants; \
    for the Kleene closure, a long word either has a factor longer than the constant, which is \
    shortened, or a short nonempty factor, which is deleted. The morphism and finite \
    substitution cells of the column follow from the substitution group; the negative cells of \
    the column are not covered."
