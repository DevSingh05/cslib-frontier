/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.EditDistance.HuntSzymanski
import CslibFrontier.Algorithms.WordRAM.EditDistance.HuntSzymanski

/-!
# The Hunt–Szymanski longest-common-subsequence algorithm (Apostolico)
-/

register_result "hunt-szymanski-lcs-correctness" where
  title := "Correctness of the Hunt–Szymanski threshold algorithm for longest common subsequences"
  topic := "algorithms"
  sources := [
    { paper := Apostolico1997, theorem := "Algorithm LCS2 (HS) and its threshold invariant",
      locator := "Volume II, Chapter 8, Section 2.2, pp. 371–372" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.EditDistance.huntSzymanskiThresh_spec,
    Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLength_eq_lcsLength,
    Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLCS_spec
  ]
  corollaries := [
    Cslib.Algorithms.Lean.EditDistance.matchPairs_eq_card,
    Cslib.Algorithms.Lean.EditDistance.matchPairs_le_mul,
    Cslib.Algorithms.Lean.EditDistance.matchPairs_comm,
    Cslib.Algorithms.Lean.EditDistance.lcsLength_le_matchPairs
  ]
  review := .recorded
  scope := "The final threshold array of Hunt and Szymanski is characterized exactly: it is \
    strictly increasing, has length equal to the LCS length, and its `k`-th entry is the least \
    index `j` such that `x` and `y.take (j + 1)` have a common subsequence of length `k + 1`; \
    the computed length equals the LCS length, and the reconstructed \
    list is a common subsequence of maximum length. Also relates the number `r` of matching \
    pairs to the input lengths and the LCS length."

register_result "hunt-szymanski-lcs-word-ram-time" where
  title := "Hunt–Szymanski computes an LCS in O((r + m + n) log n) Word-RAM time"
  topic := "algorithms"
  sources := [
    { paper := Apostolico1997, theorem := "Time bound O((r + m) log n + n log s) of Algorithm HS",
      locator := "Volume II, Chapter 8, Section 2.2, p. 372" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.EditDistance.computesListInTime_huntSzymanskiLCS,
    Cslib.Algorithms.WordRAM.EditDistance.computesInTime_huntSzymanskiLength,
    Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_huntSzymanskiLength
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiCode_exec
  ]
  review := .recorded
  scope := "A concrete Word-RAM program outputs a longest common subsequence (and another its \
    length) of two word sequences of lengths `m` and `n` within the explicit instruction bound \
    `66 · (r + m + n + 1) · (⌊log₂ n⌋ + 1)`, where `r` is the number of matching pairs, for \
    any word width admitting the input (logarithmic width in `m + n` suffices). The bound \
    absorbs the book's `n log s` preprocessing term into `n log n`; the space bound is not \
    formalized."
