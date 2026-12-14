/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Density

/-! # Collected results: densities of regular languages -/

register_result "regular-density-polynomial-or-exponential" where
  title := "The density of a regular language is polynomial or exponential"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.11",
      locator := "Vol. 1, Ch. 2, §3.5, p. 82" }
  ]
  theorems := [
    Language.IsRegular.density_polynomial_or_exponential
  ]
  scope := "Language.density L n is the number of words of length n in L (Yu's p_L(n), §3.5, \
    p. 80). For a regular language L over a finite alphabet, either L.density n ≤ c (n + 1)^k \
    for all n, for some c and k (Yu's O(n^k)), or there are c and m > 0 with \
    2^j ≤ L.density (c + j m) for all j. Yu's theorem says no regular density is neither O(n^k) \
    for any k nor of the order 2^Ω(n); the second alternative is stated on the lengths c + j m, \
    since it can hold only infinitely often (((a + b)(a + b))* has density 0 at odd lengths). \
    Yu states the theorem without proof and cites [120]; the proof here uses a DFA for L. If \
    some reachable and co-reachable state q has loops u, v with uv ≠ vu, reading j blocks, each \
    uv or vu, gives 2^j distinct accepted words; otherwise each such state has at most one letter \
    leading back into its strongly connected component, and the number of accepted words of \
    length n from q is at most ((|Σ| + 1)(n + 1))^m with m the number of states reachable from q, \
    by induction on m."
