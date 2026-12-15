/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Picture.Basic
import CslibFrontier.Computability.Languages.Picture.Closure

/-!
# Collected results: local and tiling-recognizable picture languages and their closure properties
-/

register_result "local-picture-languages-are-tiling-recognizable" where
  title := "Local picture languages are tiling-recognizable and REC is closed under projection"
  topic := "formal languages"
  sources := [
    { paper := GiammarresiRestivo1997,
      theorem := "Definitions 7.1–7.2 (LOC and tiling systems) and Theorem 7.1",
      locator := "Sections 7.1–7.3, pp. 234–238" }
  ]
  theorems := [
    Cslib.Picture.IsRecognizable.of_local,
    Cslib.Picture.IsRecognizable.map
  ]
  corollaries := [
    Cslib.Picture.TilingSystem.isRecognizable,
    Cslib.Picture.localLanguage_singleton_allBorder,
    Cslib.Picture.IsRecognizable.of_eq_on_isNonempty
  ]
  review := .recorded
  scope := "Pictures range over `Σ^{**} = Σ^{++} ∪ {Λ}` with `#`-bordered `2 × 2` windows. Proves \
    that every local language over a finite alphabet is the language of a tiling system \
    (`LOC ⊆ REC`) and that tiling-recognizable languages are closed under letter-to-letter \
    projections (Theorem 7.1), with a tiling system's local alphabet reindexable into `Type`. \
    Also records that membership of the empty picture can be toggled independently of the \
    nonempty pictures, matching the chapter's convention for the all-`#` tile."

register_result "tiling-recognizable-picture-languages-closure-properties" where
  title := "Closure of tiling-recognizable picture languages under Boolean union and \
    intersection, concatenations, positive closures, and rotation"
  topic := "formal languages"
  sources := [
    { paper := GiammarresiRestivo1997,
      theorem := "Theorems 7.2, 7.3, 7.4, and 7.6",
      locator := "Section 7.3, pp. 238–242" }
  ]
  theorems := [
    Cslib.Picture.IsRecognizable.union,
    Cslib.Picture.IsRecognizable.inter,
    Cslib.Picture.IsRecognizable.colConcat,
    Cslib.Picture.IsRecognizable.rowConcat,
    Cslib.Picture.IsRecognizable.colPlus,
    Cslib.Picture.IsRecognizable.rowPlus,
    Cslib.Picture.IsRecognizable.rotate90
  ]
  corollaries := [
    Cslib.Picture.IsRecognizable.iUnion,
    Cslib.Picture.IsRecognizable.singleton,
    Cslib.Picture.IsRecognizable.of_finite,
    Cslib.Picture.IsRecognizable.transpose,
    Cslib.Picture.IsRecognizable.reverseRows,
    Cslib.Picture.IsRecognizable.reverseCols,
    Cslib.Picture.isRecognizable_univ_iff,
    Cslib.Picture.isRecognizable_nonemptyUniv_iff,
    Cslib.Picture.IsLocalLanguage.inter,
    Cslib.Picture.IsLocalLanguage.transpose,
    Cslib.Picture.IsLocalLanguage.rotate90
  ]
  review := .recorded
  scope := "Proves that `REC` is closed under union and intersection (Theorem 7.4), column and \
    row concatenation (Theorem 7.2), positive column and row closure (Theorem 7.3), and \
    rotation by 90 degrees (Theorem 7.6). Also proves closure under all dihedral symmetries, \
    finite unions, and finite languages; that `Σ^{**}` and `Σ^{++}` are recognizable iff `Σ` \
    is finite; and closure of `LOC` under intersection and the dihedral symmetries. The Handbook's \
    closures (Definition 2.7, p. 221) include `L⁰ = {Λ}`; the formalization proves the positive \
    closures `colPlus` and `rowPlus`, which differ from them only in the empty picture."
