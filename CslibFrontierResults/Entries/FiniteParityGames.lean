/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy

/-!
# Collected results: finite parity games (positional determinacy, Zielonka, progress measures)
-/

register_result "finite-parity-games-positional-determinacy-zielonka" where
  title := "Finite parity games are positionally determined, and Zielonka's algorithm computes \
    the winning regions"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997,
      theorem := "Theorem 6.4 with the Attractor Lemma 6.1 and its proof by attractors and traps",
      locator := "Section 6.2, pp. 439–442" },
    { paper := Zielonka1998, theorem := unverified, locator := unverified },
    { paper := EmersonJutla1991, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Omega.ParityGame.positional_determinacy,
    Cslib.Automata.Omega.ParityGame.mem_zielonkaEven_iff
  ]
  corollaries := [
    Cslib.Automata.Omega.ParityGame.evenWinsPlay_iff_limSup_and_not_odd
  ]
  review := .recorded
  scope := "On a finite game graph with natural-number priorities, proves that the winning \
    regions of the two players are disjoint and cover all vertices, and that each player has \
    one positional strategy winning from every vertex of its region against arbitrary \
    history-dependent opponents (Theorem 6.4 for Rabin chain conditions, restricted to \
    finite arenas). Proves that the executable recursive attractor algorithm returns exactly \
    these regions, following the attractor and trap construction used in the Handbook's \
    proof."

register_result "parity-games-small-progress-measures-certificates" where
  title := "Small progress measures characterize parity-game winning regions and give \
    polynomial certificates for both players"
  topic := "automata theory"
  sources := [
    { paper := Jurdzinski1998, theorem := unverified, locator := unverified },
    { paper := Jurdzinski2000, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Omega.ParityGame.mem_winEven_iff_smallProgressMeasure,
    Cslib.Automata.Omega.ParityGame.witness_certificate_dichotomy
  ]
  corollaries := [
    Cslib.Automata.Omega.ParityGame.posWinsEvenFrom_iff_strategyMeasure
  ]
  review := .recorded
  scope := "On a finite game graph with priorities below `2h`, proves that a vertex is won by \
    the even player iff some small progress measure is defined there, that a positional \
    strategy wins iff it admits a local strategy measure, and that both players' winning \
    regions have certificates checked by computable verifiers whose bit length is \
    polynomial in the graph size, so exactly one player has a certificate (the `NP ∩ coNP` \
    membership argument)."
