/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep

/-!
# Collected results: the external bounded step property of contextual languages
-/

register_result "external-contextual-languages-bounded-step-characterization" where
  title := "A language is an external contextual language with choice iff it has the external \
    bounded step property; ab⁺a and a*ba*ba* are not"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.1, Corollary 2.2 (L₂ = ab⁺a) and Corollary 2.5",
      locator := "Section 2.4, pp. 243–245" }
  ]
  theorems := [
    Cslib.isContextualLanguage_external_iff_hasExternalBoundedStep,
    Cslib.Language.not_isContextualLanguage_external_abPlusA,
    Cslib.Language.not_isContextualLanguage_external_twoB
  ]
  corollaries := [
    Cslib.IsContextualLanguage.hasExternalBoundedStep,
    Cslib.Language.not_hasExternalBoundedStep_of_count
  ]
  review := .recorded
  scope := "EBS: some p such that every x ∈ L with |x| > p is uyv with y ∈ L and 0 < |uv| ≤ p. \
    Over a finite alphabet, ECC (external mode, arbitrary selectors) is exactly the class of \
    languages with EBS; the only-if half holds over any alphabet and allows empty contexts \
    (Convention 2.1 is not needed). For a ≠ b, ab⁺a and a*ba*ba* violate EBS, so neither is \
    in ECC. The Handbook proves the a*ba*ba* case from Lemma 2.6 (finiteness of the Min sets), \
    which is not formalized; we use EBS instead."
