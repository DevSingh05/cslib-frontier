/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.KMP.Search
import CslibFrontier.Algorithms.WordRAM.KMP

/-!
# Collected results: Knuth–Morris–Pratt string matching
-/

register_result "kmp-string-matching-correctness" where
  title := "Knuth–Morris–Pratt search reports exactly the occurrences of the pattern"
  topic := "algorithms"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Theorem 6.1 (Knuth, Morris, and Pratt), correctness part",
      locator := "Section 6.1, p. 422" },
    { paper := KnuthMorrisPratt1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.KMP.mem_kmpMatches_iff,
    Cslib.Algorithms.Lean.KMP.getElem_computePrefix,
    Cslib.Algorithms.Lean.KMP.advance_eq_maxPrefixSuffixUpTo_take_succ
  ]
  corollaries := [
    Cslib.Algorithms.Lean.KMP.isPrefixTableFor_computePrefix,
    Cslib.Algorithms.Lean.KMP.computePrefix_size,
    Cslib.Algorithms.Lean.KMP.pairwise_lt_kmpMatches,
    Cslib.Algorithms.Lean.KMP.nodup_kmpMatches,
    Cslib.Algorithms.Lean.KMP.mem_kmpMatchesList_iff,
    Cslib.Algorithms.Lean.KMP.kmpMatchesList_eq_filter_range
  ]
  review := .recorded
  scope := "Proves that the failure-table construction stores, at each position, the length \\
    of the longest proper border of the corresponding pattern prefix, that each search step \\
    maintains the longest pattern prefix that is a suffix of the text read so far, and that \\
    the reported shifts are exactly the occurrences of the pattern, strictly increasing and \\
    without duplicates, for all patterns (including the empty one) and texts."

register_result "kmp-string-matching-word-ram-linear-time" where
  title := "Knuth–Morris–Pratt string matching runs in O(|x| + |y|) Word-RAM time"
  topic := "algorithms"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Theorem 6.1 (Knuth, Morris, and Pratt), time bound",
      locator := "Section 6.1, p. 422" },
    { paper := KnuthMorrisPratt1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.KMP.searchProgram_computesListInTime,
    Cslib.Algorithms.WordRAM.KMP.prefixProgram_computesListInTime
  ]
  corollaries := []
  review := .recorded
  scope := "Gives Word-RAM programs that compute the failure table of a pattern `x` in \\
    `31·|x| + 10` instructions and output the list of all occurrences of `x` in `y` in \\
    `31·|x| + 37·|y| + 23` instructions, at word widths fitting `2·|x| + 2·|y| + 4`. This is \\
    the `O(|x| + |y|)` time bound of Theorem 6.1; the `O(|x|)` space and the delay bound are \\
    not stated as separate theorems."
