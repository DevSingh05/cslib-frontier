/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.OmegaContinuous
import CslibFrontier.Computability.Automata.Weighted.KleeneSchutzenberger

/-!
# Collected results: semirings and formal power series (Kuich)
-/

register_result "kleene-schutzenberger-omega-continuous-semirings" where
  title := "Kleene's theorem for power series over ω-continuous semirings"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997,
      theorem := "Corollary 4.14, with Theorems 4.5, 4.10, and 4.13 for power series",
      locator := "Section 4, pp. 626–631" }
  ]
  theorems := [
    Cslib.Automata.Weighted.Series.isFullRational_iff_isRecognizable,
    Cslib.Automata.Weighted.Series.isFullRational_iff_exists_normalized_epsRep
  ]
  corollaries := [
    Cslib.Automata.Weighted.Series.isFullRational_iff_isRational,
    Cslib.Automata.Weighted.Series.isRecognizable_iff_exists_normalized_epsRep,
    Cslib.Automata.Weighted.EpsRep.series_eq_elimEps,
    Cslib.Automata.Weighted.Series.fullStar_eq_kstar
  ]
  review := .recorded
  scope := "Defines ω-continuous semirings as ordered semirings with least element 0 whose \
    ω-chains have suprema preserved by addition and multiplication; every ω-continuous \
    semiring of the source (complete, naturally ordered, Section 2) is one, with the same \
    star. For a finite alphabet, proves that a power series lies in the closure of \
    `{a·x | a ∈ A, x ∈ Σ ∪ {ε}}` under sum, product, and (full) star iff it is the behavior \
    of a finite automaton with letter transitions (Corollary 4.14; the automaton has an \
    arbitrary initial vector rather than a single initial state), iff it is the behavior of a \
    normalized automaton with ε-transitions (Theorems 4.5, 4.10). Also proves ε-elimination \
    (Theorem 4.13, with the ε-closure applied on the left), and that the full-star closure \
    equals the proper-star closure. Infinite automata, algebraic systems, and the general \
    `Rat(A')` of Theorem 4.10 for subsemirings other than power series are not formalized."

register_result "regular-languages-as-boolean-recognizable-series" where
  title := "Regular languages are the Boolean recognizable series"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997,
      theorem := "Theorem 4.15",
      locator := "Section 4, p. 631" }
  ]
  theorems := [
    Cslib.Automata.Weighted.Series.isRegular_iff_isRecognizable_ofLanguage
  ]
  corollaries := [
    Cslib.Automata.Weighted.RatExpr.supportLang_ofRegularExpression,
    Cslib.Automata.Weighted.RatExpr.matches'_toRegularExpression
  ]
  review := .recorded
  scope := "Proves that a language is regular iff its characteristic series over the Boolean \
    semiring is the behavior of a finite automaton with letter transitions ((i) ⇔ (ii), with \
    an arbitrary initial vector), over any alphabet, and translates between Mathlib regular \
    expressions and Boolean weighted rational expressions ((ii) ⇔ (iii))."
