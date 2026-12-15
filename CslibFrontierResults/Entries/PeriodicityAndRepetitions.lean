/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.FineWilf
import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.Shirshov

/-!
# Collected results: Fine–Wilf extremal words, Thue–Morse repetitions, and Shirshov's theorem
-/

register_result "fine-wilf-bound-is-optimal" where
  title := "The Fine–Wilf bound p + q − gcd(p, q) is optimal, with binary extremal words"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 6.1, Corollary 6.1, and Example 6.1",
      locator := "Section 6.2, pp. 378–379" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.fineWilfExtremalWord_spec_and_iff
  ]
  corollaries := []
  review := .recorded
  scope := "For `p, q ≥ 1` with neither dividing the other, constructs an explicit binary word \
    of length `p + q − gcd(p, q) − 1` with periods `p` and `q` but not `gcd(p, q)`, and shows \
    that a binary counterexample of that length exists iff neither divides the other. This \
    is the optimality of Corollary 6.1 discussed after Theorem 6.1 and in Example 6.1; the \
    periodicity theorem itself is used from the shared `List.HasPeriod` API rather than \
    registered here, and uniqueness of the extremal word up to renaming is not formalized."

register_result "thue-morse-overlap-free-and-ternary-square-free" where
  title := "The Thue–Morse word is overlap-free, and there is an infinite square-free ternary \
    word"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorems 8.1 and 8.2",
      locator := "Section 8.2, p. 413" },
    { paper := DeLucaVarricchio1997,
      theorem := "Example 1.3 (Thue–Morse words t and m)",
      locator := "Section 1.6, pp. 760–761" },
    { paper := Thue1906, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Words.thueMorse_overlapFree_and_cubeFree,
    Cslib.Combinatorics.Words.thueTernary_surjective_and_squareFree
  ]
  corollaries := [
    Cslib.Combinatorics.Words.thueMorse_recurrence,
    Cslib.Combinatorics.Words.binary_square_threshold_four,
    Cslib.Combinatorics.Words.prouhet_thueMorse_power_sums
  ]
  review := .recorded
  scope := "The Thue–Morse word is the parity of the binary digit sum, and the ternary word \
    encodes consecutive Thue–Morse letter pairs. Proves that the Thue–Morse word contains no \
    overlap `cucuc` and no cube (Theorem 8.1), and that the ternary word uses all three \
    letters and contains no square (Theorem 8.2). Also proves the Thue–Morse recurrences, \
    that every binary word of length at least 4 contains a square while `aba` does not, and \
    the Prouhet–Tarry–Escott power-sum identities, which the chapters do not state."

register_result "shirshov-unavoidability-theorem" where
  title := "Shirshov's theorem: long words contain a p-th power or an n-divided factor"
  topic := "combinatorics on words"
  sources := [
    { paper := DeLucaVarricchio1997,
      theorem := "Definition 1.4 and Theorem 1.6 (Shirshov)",
      locator := "Section 1.4, pp. 754–755" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.shirshov_unavoidability
  ]
  corollaries := [
    Cslib.Combinatorics.Words.shirshov_sharpness_and_thue_corollaries
  ]
  review := .recorded
  scope := "Over the ordered alphabet `Fin k`, a word is `n`-divided if it splits into `n` \
    nonempty blocks and is strictly lexicographically greater than every nontrivial \
    rearrangement of the blocks (Definition 1.4). For `k, p, n ≥ 1` proves that every word \
    of length at least an explicit computable threshold `N(k, p, n)` contains a nonempty \
    `p`-th power or an `n`-divided factor (Theorem 1.6). Also proves sharpness in degenerate \
    cases and that the Thue–Morse and ternary Thue words contain `n`-divided factors of \
    every order."
