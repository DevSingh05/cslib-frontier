/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem
import CslibFrontier.Foundations.Combinatorics.Words.CriticalFactorization

/-!
# Collected results: combinatorics of words (Choffrut–Karhumäki)
-/

register_result "defect-theorem-word-ranks" where
  title := "The defect theorem and the hierarchy of word ranks"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Lemma 4.1, Theorems 4.1 and 4.2, and Corollary 4.1",
      locator := "Section 4.1–4.2, pp. 354–359" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.freeRank_lt_card_iff_not_isUniquelyDecodable,
    Cslib.Combinatorics.Words.combinatorialRank_le_prefixRank,
    Cslib.Combinatorics.Words.prefixRank_le_freeRank,
    Cslib.Combinatorics.Words.freeRank_le_card,
    Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root
  ]
  corollaries := [
    Cslib.Combinatorics.Words.isFreeSubmonoid_iff_isStable,
    Cslib.Combinatorics.Words.isRightUnitary_iff_isPrefixFree_submonoidBase,
    Cslib.Combinatorics.Words.freeRank_eq_card_of_isUniquelyDecodable,
    Cslib.Combinatorics.Words.prefixRank_eq_card_of_isPrefixFree
  ]
  review := .recorded
  scope := "Defines the free hull and prefix hull of a set of words (least stable, resp. right \
    unitary, submonoid containing it) and, for a finite set `X`, the degree `d(X)` (least `|F|` \
    with `X ⊆ F*`), the prefix rank `p(X)`, and the rank `r(X)` (numbers of minimal generators \
    of the two hulls). Proves `d(X) ≤ p(X) ≤ r(X) ≤ |X|` and the defect theorem in the form \
    `r(X) < |X|` iff `X` satisfies a nontrivial relation (is not a code); with `p(X) ≤ r(X)` \
    this gives Theorem 4.1's `p(X) < |X|` for non-codes. Proves Corollary 4.1 for commuting \
    words, and that a word submonoid is free iff it is stable, and is right unitary iff its \
    minimal generating set is a prefix code (Lemma 4.1). Works with submonoids of `A*` rather than \
    subsemigroups of `A⁺`, and allows the empty word in `X`. The unique factorization rank \
    `u(X)`, Procedure P, and Corollaries 4.2–4.4 are not formalized."

register_result "critical-factorization-theorem" where
  title := "The critical factorization theorem"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 6.2 (Critical Factorization Theorem)",
      locator := "Section 6.3, pp. 380–383" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.exists_criticalFactorization
  ]
  corollaries := [
    Cslib.Combinatorics.Words.localPeriod_le_minPeriod,
    Cslib.Combinatorics.Words.localPeriod_criticalSplitPos,
    Cslib.Combinatorics.Words.criticalSplitPos_lt_minPeriod
  ]
  review := .recorded
  scope := "Defines local periods by the four overlap cases of (1) on p. 381 (a nonempty word \
    suffix-comparable with `u` and prefix-comparable with `v`) and proves that every word of \
    length at least 2 has a factorization `w = uv` with `u, v` nonempty whose local period \
    equals the period of `w`, with `|u| < p(w)` when `p(w) > 1`. As printed, the theorem asks \
    for `|u| < p(w)` also for unary words, where `p(w) = 1` and no nonempty `u` qualifies; the \
    proof treats only `p(w) > 1`, and the formal statement adds that hypothesis. Over a \
    linearly ordered alphabet the factorization is the maximal-suffix construction of the \
    proof. Proposition 6.1 is not formalized."
