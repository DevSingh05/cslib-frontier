/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StarHeight

/-!
# Collected results: star height of regular languages
-/

register_result "regular-language-star-height-zero-iff-finite" where
  title := "Star height of regular languages: height zero exactly for finite languages"
  topic := "formal languages"
  sources := [
    { paper := Yu1997,
      theorem := "Star height H(e) and H(R) definitions; star-free expressions denote only \
        finite languages; Example 3.5",
      locator := "Section 3.4, p. 77" }
  ]
  theorems := [
    Cslib.Language.IsRegular.starHeight_eq_zero_iff,
    Cslib.Language.IsRegular.starHeight_le_iff
  ]
  corollaries := [
    RegularExpression.finite_matches'_of_starHeight_eq_zero,
    Cslib.Language.exists_starHeight_zero_of_finite
  ]
  review := .recorded
  scope := "Defines the star height of Mathlib regular expressions by Yu's recursion and the \
    star height of a regular language over a finite alphabet as the least height of an \
    expression denoting it. Proves that this least height is at most k iff some expression of \
    height at most k exists, and that height zero characterizes the finite languages (Yu's \
    remark that star-free expressions denote only finite languages, plus the converse). \
    Example 3.5's computations are checked as private examples. Eggan's theorem \
    (Theorem 3.2, languages of every star height) is not formalized."
