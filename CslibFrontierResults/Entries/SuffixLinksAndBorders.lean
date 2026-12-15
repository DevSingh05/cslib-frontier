/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SuffixAutomaton.SuffixLink
import CslibFrontier.Algorithms.Lean.KMP.Basic

/-!
# Suffix links of suffix automata and borders of words (Crochemore–Hancart)
-/

register_result "suffix-automaton-suffix-links-and-online-growth" where
  title := "Suffix links of the suffix automaton and its on-line growth by at most two states"
  topic := "algorithms"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Lemmas 7.4–7.6, Theorem 7.2 and Corollary 7.6",
      locator := "Volume 2, Chapter 9, §§7.2–7.3, pp. 436–439 and 442" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.SuffixAutomaton.eq_suffixLink_iff,
    Cslib.Algorithms.Lean.SuffixAutomaton.maxLen_suffixLink_add_one,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_splitStates_le_one,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposClasses_append_singleton,
    Cslib.Algorithms.Lean.SuffixAutomaton.mem_suffixLinkChain_fullState_iff
  ]
  corollaries := [
    Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_iff_leftQuotient_eq,
    Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_state_iff,
    Cslib.Algorithms.Lean.SuffixAutomaton.maxLen_suffixLink_lt,
    Cslib.Algorithms.Lean.SuffixAutomaton.rootState_mem_suffixLinkChain,
    Cslib.Algorithms.Lean.SuffixAutomaton.coaccessible_suffixDFA_iff,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_le_coaccessible
  ]
  review := .recorded
  scope := "States of the suffix automaton of `w` are the classes of the right congruence \
    `u⁻¹Suff(w) = v⁻¹Suff(w)` (equivalently equal end-position sets); each class is a contiguous \
    interval of suffixes of its longest member, the suffix link of a state is the unique class \
    strictly covering it and its longest length is one less than the shortest length of the \
    state, and the terminal states are exactly those on the suffix-link chain of the full \
    word. Appending a letter creates the new full state and splits at most one existing class, \
    giving the exact state-count recurrence behind Theorem 7.2 and Corollary 7.4."

register_result "borders-periods-and-string-matching-transitions" where
  title := "Borders, periods, and the border recurrence of string-matching automata"
  topic := "combinatorics on words"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Border identity for h_x(pa) and Lemma 6.1 (Section 6.2)",
      locator := "Volume 2, Chapter 9, §6.2, p. 424" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.KMP.dfaStep_eq_borderLen,
    Cslib.Algorithms.Lean.KMP.isProperBorderLen_iff_hasPeriod,
    Cslib.Algorithms.Lean.KMP.minPeriod_add_maxBorderLen
  ]
  corollaries := [
    Cslib.Algorithms.Lean.KMP.IsProperBorderLen.trans,
    Cslib.Algorithms.Lean.KMP.IsProperBorderLen.to_take,
    Cslib.Algorithms.Lean.KMP.mem_borderChain_iff,
    Cslib.Algorithms.Lean.KMP.pairwise_gt_borderChain,
    Cslib.Algorithms.Lean.KMP.maxPrefixSuffixUpTo_append_singleton,
    Cslib.Algorithms.Lean.KMP.borderLen_succ,
    Cslib.Algorithms.Lean.KMP.dfaStep_eq_maxPrefixSuffixUpTo,
    Cslib.Algorithms.Lean.KMP.dfaStep_maxPrefixSuffixUpTo
  ]
  review := .recorded
  scope := "A proper border of length `k` of `w` corresponds to the period `|w| − k`, so the \
    least period and the longest proper border sum to `|w|`; iterating the border function \
    enumerates all proper borders in decreasing order. The transition of the string-matching \
    automaton from prefix `p` on letter `a` is `pa` if `pa` is a prefix of the pattern and \
    otherwise the transition from the border of `p` (the book's identity \
    `h_x(pa) = Bord(pa)`), which is the recurrence underlying the on-line construction of \
    Lemma 6.1."
