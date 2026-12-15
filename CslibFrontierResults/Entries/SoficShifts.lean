/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.SymbolicDynamics.Basic
import CslibFrontier.Computability.SymbolicDynamics.BlockLanguage
import CslibFrontier.Computability.SymbolicDynamics.SoficShift
import CslibFrontier.Computability.SymbolicDynamics.SoficFactors

/-!
# Subshifts, sliding block codes, and sofic systems (Béal–Perrin)
-/

register_result "curtis-hedlund-lyndon-sliding-block-codes" where
  title := "Curtis–Hedlund–Lyndon theorem: morphisms of subshifts are sliding block codes"
  topic := "automata theory"
  sources := [
    { paper := BealPerrin1997, theorem := "Theorem 2.1",
      locator := "Volume II, Chapter 10, Section 2, p. 469" }
  ]
  theorems := [
    Cslib.SymbolicDynamics.isSlidingBlockCode_iff_continuous_shiftComm
  ]
  corollaries := [
    Cslib.SymbolicDynamics.ShiftHom.exists_equiv_image_of_injective
  ]
  review := .recorded
  scope := "For subshifts over finite alphabets with the discrete product topology, a map \
    between subshifts is a sliding block code iff it is continuous and commutes with the shift. \
    Also proves that an injective sliding block code is a conjugacy onto its image, matching \
    the book's remark that inverses of conjugacies are conjugacies."

register_result "subshifts-and-factorial-extendable-languages" where
  title := "Subshifts correspond to factorial extendable languages"
  topic := "automata theory"
  sources := [
    { paper := BealPerrin1997, theorem := "Proposition 2.1",
      locator := "Volume II, Chapter 10, Section 2, p. 467" }
  ]
  theorems := [
    Cslib.SymbolicDynamics.Subshift.ofLanguage_language,
    Cslib.SymbolicDynamics.Subshift.language_ofLanguage
  ]
  corollaries := [
    Cslib.SymbolicDynamics.Subshift.isFactorial_language,
    Cslib.SymbolicDynamics.Subshift.isExtendable_language,
    Cslib.SymbolicDynamics.Subshift.eq_ofForbidden_compl_language
  ]
  review := .recorded
  scope := "Two-sided subshifts and factorial extendable languages are in bijection: the block \
    language of a subshift is factorial and extendable, the subshift defined by such a language \
    has exactly that block language, and every subshift is defined by forbidding the complement \
    of its block language."

register_result "sofic-shifts-have-regular-block-languages" where
  title := "A subshift is sofic iff its block language is regular"
  topic := "automata theory"
  sources := [
    { paper := BealPerrin1997, theorem := "Proposition 2.2",
      locator := "Volume II, Chapter 10, Section 2, p. 467" }
  ]
  theorems := [
    Cslib.SymbolicDynamics.Subshift.isSofic_iff_isRegular
  ]
  corollaries := [
    Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_isEssential,
    Cslib.SymbolicDynamics.isEssential_essentialCore,
    Cslib.SymbolicDynamics.biInfLabels_essentialCore
  ]
  review := .recorded
  scope := "Sofic shifts are subshifts presented as bi-infinite label sets of finite-state \
    labeled transition systems; the book's trim automata correspond to the essential core. \
    Proves the final claim of Proposition 2.2 (sofic iff the block language is regular) and \
    that every sofic shift has an essential finite presentation."

register_result "sofic-shifts-factors-of-finite-type" where
  title := "Sofic systems are the factors of shifts of finite type"
  topic := "automata theory"
  sources := [
    { paper := BealPerrin1997,
      theorem := "Propositions 4.3, 4.6, 4.7 and 5.1 (first part)",
      locator := "Volume II, Chapter 10, Sections 4–5, pp. 474–477" }
  ]
  theorems := [
    Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_sft_shiftHom_image,
    Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_sft_oneBlock_image,
    Cslib.SymbolicDynamics.Subshift.IsSFT.isSofic,
    Cslib.SymbolicDynamics.Subshift.IsSofic.image,
    Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_deterministic_essential_lts
  ]
  corollaries := [
    Cslib.SymbolicDynamics.Subshift.isSofic_iff_finite_range_leftQuotient,
    Cslib.SymbolicDynamics.Subshift.IsSofic.union,
    Cslib.SymbolicDynamics.Subshift.IsSofic.inter,
    Cslib.SymbolicDynamics.evenShift_isSofic,
    Cslib.SymbolicDynamics.evenShift_not_isSFT,
    Cslib.SymbolicDynamics.squareShift_not_isSofic
  ]
  review := .recorded
  scope := "Over finite alphabets: a subshift is sofic iff it is the image of a shift of finite \
    type under a sliding block code (equivalently a 1-block map), every shift of finite type is \
    sofic (the inclusion half of Proposition 4.3; the local-automaton characterization is not \
    formalized), sofic shifts are closed under sliding block codes and hence conjugacy, and \
    every sofic shift has a deterministic essential presentation (the irreducible/transitive \
    half of Proposition 5.1 is not formalized). Also proves the follower-set characterization, \
    closure under union and intersection, and the strict hierarchy SFT ⊊ sofic ⊊ subshift via \
    the even shift and the square shift."
