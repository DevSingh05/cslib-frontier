/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Picture.Separation

/-!
# Collected results: separations for recognizable picture languages
-/

register_result "recognizable-picture-languages-not-closed-under-complement" where
  title := "Recognizable picture languages are not closed under complement"
  topic := "formal languages"
  sources := [
    { paper := GiammarresiRestivo1997,
      theorem := "Theorem 7.5, Example 7.2, and LOC ⊊ REC",
      locator := "Sections 7.2–7.3, pp. 236 and 241; Section 9, p. 258" }
  ]
  theorems := [
    Cslib.Picture.not_isRecognizable_doubleSquare,
    Cslib.Picture.isRecognizable_compl_doubleSquare,
    Cslib.Picture.exists_isRecognizable_not_isRecognizable_compl
  ]
  corollaries := [
    Cslib.Picture.isRecognizable_complInNonempty_doubleSquare,
    Cslib.Picture.exists_isRecognizable_not_isRecognizable_complInNonempty,
    Cslib.Picture.isRecognizable_squares,
    Cslib.Picture.isRecognizable_evenCols,
    Cslib.Picture.not_isLocalLanguage_evenCols,
    Cslib.Picture.exists_isRecognizable_not_isLocalLanguage,
    Cslib.Picture.exists_isLocalLanguage_not_isLocalLanguage_union
  ]
  review := .recorded
  scope := "Over any alphabet with two distinct letters, proves that the language of pictures \
    made of two identical squares side by side is not tiling-recognizable, by the counting \
    argument of Theorem 7.5, and over a finite alphabet that its complement is \
    recognizable; the source places the squares one above the other, which is the same up \
    to rotation (Theorem 7.6). Also proves that square pictures are recognizable \
    (Example 7.2), that pictures with an even number of columns are recognizable but not \
    local (so `LOC ⊊ REC`), and that local picture languages are not closed under union."
