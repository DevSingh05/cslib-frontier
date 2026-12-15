/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.Rat

/-!
# Collected results: closure of recognizable series and normalized automata
-/

register_result "recognizable-series-rational-closure-normalized-automata" where
  title := "Series realized by finite weighted automata are closed under the rational \
    operations, and automata can be normalized"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997,
      theorem := "Theorem 4.5 (normalized automata) and Theorem 4.6 (behaviors of finite \
        automata form a fully rationally closed semiring)",
      locator := "Section 4, pp. 628–630" },
    { paper := Schutzenberger1961, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Weighted.RatLe.add,
    Cslib.Automata.Weighted.RatLe.mul,
    Cslib.Automata.Weighted.RatLe.kstar,
    Cslib.Automata.Weighted.Rep.normalize_series,
    Cslib.Automata.Weighted.RatLe.normal
  ]
  corollaries := [
    Cslib.Automata.Weighted.RatLe.zero,
    Cslib.Automata.Weighted.RatLe.one,
    Cslib.Automata.Weighted.RatLe.smul,
    Cslib.Automata.Weighted.RatLe.letter,
    Cslib.Automata.Weighted.RatLe.sum,
    Cslib.Automata.Weighted.RatLe.ne
  ]
  review := .recorded
  scope := "Series are functions List Ω → F over an arbitrary semiring, realized by linear \
    representations (row vector, one matrix per letter, column vector), i.e. finite \
    A⟨Σ⟩-automata without ε-moves. Proves that realizable series contain 0, 1, the letters \
    and scalar multiples, and are closed under sum, Cauchy product and star with additive \
    dimension bounds (the constructions of Theorem 4.6). The star is the star of the proper \
    part, f* = 1 + (f − f(ε)) f*, so no star of the constant term is needed. Normalization \
    (Theorem 4.5) is proved for the proper part: a representation with one initial and one \
    distinct final state, no transitions into the initial or out of the final state, \
    realizes f on nonempty words. The converse direction of Kleene–Schützenberger \
    (Theorem 4.7) is not formalized here."
