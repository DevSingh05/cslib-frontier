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
# Collected results: right prolongation of contextual languages
-/

register_result "contextual-languages-right-prolongation-closure" where
  title := "External contextual languages with choice are closed under right prolongation; \
    contextual languages without choice are not"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.4",
      locator := "Section 2.6, p. 252" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.external_rightProlongation,
    Cslib.Language.not_isContextualLanguage_withoutChoice_rightProlongation
  ]
  corollaries := [
    Cslib.HasExternalBoundedStep.rightProlongation,
    Cslib.Language.rightProlongation_pair
  ]
  review := .recorded
  scope := "The ECC part is over a finite alphabet and holds for every second argument, via \
    the EBS characterization (Lemma 2.1). For a ≠ b, shows rp({a, b}, {aa, bb}) = a⁺ ∪ b⁺, \
    which is neither in IC nor in EC (Corollary 2.3). The non-closure of ICC and the closure \
    of TC are not formalized."

register_result "total-contextual-languages-closed-under-right-prolongation" where
  title := "Total contextual languages are closed under right prolongation"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.4 (TC part)",
      locator := "Section 2.6, p. 252" }
  ]
  theorems := [
    Cslib.IsTotalContextualLanguage.rightProlongation
  ]
  corollaries := [
    Cslib.HasInternalBoundedStep.rightProlongation
  ]
  review := .recorded
  scope := "Over a finite alphabet and with respect to an arbitrary language L₂, via the IBS \
    characterization (Lemma 2.2), as in the Handbook: a prolonged word loses its last letter. \
    The ICC part of the theorem (not closed) is not covered."
