/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ScatteredSubword

/-!
# Collected results: scattered subwords, Higman–Haines star-freeness, and scattered residuals
-/

register_result "scattered-subword-closures-are-star-free" where
  title := "Upward and downward scattered-subword closures of every language are star-free"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Theorem 2.6 and Corollaries 2.2–2.3",
      locator := "Section 2.4, pp. 20–23" },
    { paper := Haines1969, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.finite_sublist_minimal,
    Cslib.Language.isStarFree_subwordUp,
    Cslib.Language.isStarFree_subwordDown
  ]
  corollaries := [
    Cslib.Language.exists_minimal_sublist_of_mem,
    Cslib.Language.isStarFree_setOf_sublist,
    Cslib.Language.not_isRegular_subwordUp_dup
  ]
  review := .recorded
  scope := "Over a finite alphabet, proves that the scattered-subword-minimal words of any \
    language form a finite set (Higman's theorem in the finite-basis form of Corollary 2.2) \
    and that, for every language `L`, both the set of words containing a word of `L` as a \
    scattered subword and the set of scattered subwords of words in `L` are star-free \
    (Corollary 2.3, which states the latter via its complement). For any single word `u`, \
    `{w | u <+ w}` is star-free over any alphabet. Also shows that the finiteness assumption \
    is needed: over an infinite alphabet the words with a repeated letter are not regular."

register_result "commutative-regular-iff-finitely-many-scattered-residuals" where
  title := "A commutative language is regular iff it has finitely many scattered residuals"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Lemma 2.3 and Theorems 2.8–2.9",
      locator := "Section 2.5, pp. 24–27" },
    { paper := Mateescu1994, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.IsCommutative.isRegular_iff_finite_range_scatteredResidual
  ]
  corollaries := [
    Cslib.Language.IsCommutative.scatteredResidual_eq_leftQuotient,
    Cslib.Language.exists_isRegular_infinite_range_scatteredResidual,
    Cslib.Language.exists_not_isRegular_finite_range_scatteredResidual,
    Cslib.Language.IsRegular.shuffle,
    Cslib.Language.IsRegular.scatteredQuotient,
    Cslib.Language.IsRegular.scatteredResidual
  ]
  review := .recorded
  scope := "The scattered residual of `L` by `v` is the set of words `w` such that some \
    shuffle of `w` and `v` lies in `L`, which is the characterization of Lemma 2.3. Proves \
    that a permutation-closed language is regular iff it has finitely many scattered \
    residuals, and that both directions fail without commutativity. Also proves that \
    regular languages are closed under shuffle, under scattered quotient by regular \
    languages, and under scattered residuals by words, over any alphabet."
