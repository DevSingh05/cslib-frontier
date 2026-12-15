/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.LSystem.Families
import CslibFrontier.Computability.Languages.LSystem.Growth

/-!
# Collected results: L systems
-/

register_result "0l-and-d0l-languages-non-closure" where
  title := "Non-closure of the 0L and D0L language families"
  topic := "formal languages"
  sources := [
    { paper := KariRozenbergSalomaa1997,
      theorem := "Theorem 2.2 (0L and D0L are anti-AFLs), for union, catenation, morphism, \
        and intersection with regular languages",
      locator := "Section 2.2, pp. 265–266" }
  ]
  theorems := [
    Cslib.Language.not_is0L_closed_add,
    Cslib.Language.not_is0L_closed_mul,
    Cslib.Language.not_is0L_closed_inter_regular,
    Cslib.Language.not_is0L_closed_image
  ]
  corollaries := [
    Cslib.Language.not_is0L_one_two,
    Cslib.Language.exists_isRegular_not_is0L,
    Cslib.Language.exists_isPD0L_not_isRegular,
    Cslib.Language.not_isRegular_pow2Length
  ]
  review := .recorded
  scope := "Defines 0L, D0L, P0L, PD0L, E0L, and ED0L languages, and proves that the family \
    of 0L languages, and hence each of D0L, P0L, PD0L, is not closed under union, catenation, \
    intersection with regular languages, or propagating morphisms: in each case PD0L \
    languages are combined into a language that is not 0L (`{a, aa}` is not 0L; the source \
    mentions `{a, a³}`). Non-closure under Kleene star and inverse morphism, and the closure \
    properties of E0L in Theorem 2.2, are not formalized."

register_result "context-free-languages-are-e0l" where
  title := "Every context-free language is an E0L language"
  topic := "formal languages"
  sources := [
    { paper := KariRozenbergSalomaa1997,
      theorem := "Theorem 2.4 (CF ⊆ E0L) and the remark following it",
      locator := "Section 2.2, p. 267" }
  ]
  theorems := [
    Cslib.Language.isE0L_of_isContextFree
  ]
  corollaries := [
    Cslib.Language.E0LSystem.ofContextFree_language,
    Cslib.Language.exists_isE0L_not_is0L
  ]
  review := .recorded
  scope := "Proves that a context-free grammar becomes an E0L system with the same language \
    by adding the production `x → x` for every symbol, as described after Theorem 2.4, and \
    that `0L ⊊ E0L`. The strictness `CF ⊊ E0L`, the other equalities of Theorem 2.4, and \
    `E0L ⊊ CS` are not formalized."

register_result "d0l-growth-equivalence-decidable" where
  title := "Growth equivalence of D0L systems is decidable"
  topic := "formal languages"
  sources := [
    { paper := KariRozenbergSalomaa1997,
      theorem := "Decision method for D0L growth equivalence via the first n + n' terms",
      locator := "Section 5.1, p. 292" }
  ]
  theorems := [
    Cslib.Language.D0LSystem.growth_eq_iff_forall_lt
  ]
  corollaries := [
    Cslib.Language.D0LSystem.growth_eq_dotProduct,
    Cslib.Language.D0LSystem.growth_charpoly_recurrence,
    Cslib.Language.D0LSystem.growth_add_card,
    Cslib.Language.D0LSystem.parikh_word_eq_vecMul_pow
  ]
  review := .recorded
  scope := "Proves the matrix representation `f(n) = π(ω) Mⁿ η` of D0L growth functions, \
    that each growth function satisfies the linear recurrence given by the characteristic \
    polynomial of its growth matrix, and that two D0L systems over alphabets of sizes `n` \
    and `n'` have the same growth function iff their first `n + n'` word lengths agree, which \
    gives a computable decision instance. The optimality of the bound `n + n'` is not \
    formalized."
