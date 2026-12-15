/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.BracketedLSystem

/-!
# Collected results: bracketed strings, axial trees, and stack-based turtle interpretation
-/

register_result "bracketed-strings-represent-axial-trees" where
  title := "Well-nested bracketed strings uniquely represent axial trees, and bracketed \
    rewriting and turtle interpretation respect this representation"
  topic := "formal languages"
  sources := [
    { paper := PrusinkiewiczHammelHananMech1997,
      theorem := "Bracketed string notation (3.1) for axial trees, uniqueness of the \
        decomposition of well-nested words, and the turtle's push/pop symbols `[` and `]`",
      locator := "Sections 3.1–3.3, pp. 540–545" }
  ]
  theorems := [
    Cslib.Language.parseAxial_isSome_iff,
    Cslib.Language.toBracketWord_of_parseAxial,
    Cslib.Language.wellBracketed_toBracketWord,
    Cslib.Language.toBracketWord_iterate_rewriteTree,
    Cslib.Language.turtleTrace_toBracketWord
  ]
  corollaries := [
    Cslib.Language.wellBracketed_iff_bracketDepth,
    Cslib.Language.WellBracketed.count_openBranch_eq_count_closeBranch,
    Cslib.Language.WellBracketed.iterate_bracketHom,
    Cslib.Language.parseAxial_iterate_bracketHom,
    Cslib.Language.size_toBracketWord,
    Cslib.Language.countSym_branch_eq_count_open
  ]
  review := .recorded
  scope := "Axial trees over a finite module alphabet are ranked trees with a leaf, unary \
    straight segments, and binary lateral branching. Proves that parsing succeeds exactly on \
    well-bracketed strings and inverts serialization, so axial trees and well-bracketed \
    strings are in bijection (the source cites uniqueness of the decomposition to [57]). \
    Parallel rewriting of axial trees commutes with iterated bracket-preserving \
    homomorphisms. For an arbitrary turtle step function, stack-based push/pop execution of a \
    serialized tree never underflows and agrees with recursive traversal. Geometric 3D turtle \
    semantics, parametric, stochastic, and context-sensitive L-systems are not formalized, nor \
    is the module's dichotomous-branching plant example, which is not taken from the chapter."
