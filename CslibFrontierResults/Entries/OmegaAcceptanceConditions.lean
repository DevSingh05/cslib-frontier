/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.NA.OmegaHierarchy

/-!
# Collected results: equivalence of nondeterministic ω-automaton acceptance conditions
-/

register_result "nondeterministic-omega-acceptance-conditions-equivalent" where
  title := "Nondeterministic Büchi, Muller, Rabin, Streett, parity, and generalized Büchi \
    automata recognize the same ω-languages"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997,
      theorem := "Proposition 5.1",
      locator := "Section 5.1, pp. 416–417" }
  ]
  theorems := [
    Cslib.ωLanguage.IsRegular.iff_na_muller,
    Cslib.ωLanguage.IsRegular.iff_na_rabin,
    Cslib.ωLanguage.IsRegular.iff_na_streett,
    Cslib.ωLanguage.IsRegular.iff_na_parity,
    Cslib.ωLanguage.IsRegular.iff_na_genBuchi
  ]
  corollaries := [
    Cslib.ωLanguage.IsRegular.map,
    Cslib.ωLanguage.coBuchi_strict_separation,
    Cslib.Automata.NA.Buchi.nonempty_iff_bounded_lasso,
    Cslib.Automata.NA.Buchi.decideNonempty_eq_true_iff
  ]
  review := .recorded
  scope := "ω-regularity is CSLib's `ωLanguage.IsRegular` (finite-state nondeterministic \
    Büchi recognizability). Proves that it coincides with recognizability by finite-state \
    nondeterministic Muller, Rabin, and Streett automata (Proposition 5.1) and also by parity \
    and generalized Büchi automata. Further results not stated in the chapter are proved \
    alongside: closure under letter-to-letter images, the separation of nondeterministic \
    co-Büchi from deterministic Büchi automata by `∃^∞ k, x k = true`, and the bounded \
    `uvʷ` characterization and decision procedure for Büchi nonemptiness."
