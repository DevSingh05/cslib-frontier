/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
import CslibFrontier.Algorithms.Lean.AhoCorasick.Search
import CslibFrontier.Algorithms.WordRAM.AhoCorasick

/-!
# Collected results: dictionary matching (Aho–Corasick)
-/

register_result "dictionary-matching-automaton-longest-suffix" where
  title := "The dictionary-matching automaton moves to the longest suffix in Pref(X), and \
    failure links compute its transitions"
  topic := "algorithms"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Proposition 5.1 and Lemmas 5.1–5.2",
      locator := "Sections 5.2–5.3, pp. 415–416" },
    { paper := AhoCorasick1975, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.AhoCorasick.longestNodeSuffix_append_singleton_eq_nextMove,
    Cslib.Algorithms.Lean.AhoCorasick.nextMove_eq_longestNodeSuffix
  ]
  corollaries := [
    Cslib.Algorithms.Lean.AhoCorasick.longestNodeSuffix_append_singleton,
    Cslib.Algorithms.Lean.AhoCorasick.failure_append_singleton,
    Cslib.Algorithms.Lean.AhoCorasick.length_failure_lt,
    Cslib.Algorithms.Lean.AhoCorasick.eq_failure_iff
  ]
  review := .recorded
  scope := "States are prefixes of the keywords, and `longestNodeSuffix P w` is the source's \
    `h_X(w)`, the longest suffix of `w` that is a prefix of a keyword. Proves that \
    `h_X(wa)` is obtained from `h_X(w)` by one transition (Lemma 5.1 (iii), which underlies \
    Proposition 5.1), and that this transition follows the goto edge or the failure link \
    `f_X(u)`, the longest proper suffix in `Pref(X)` (Lemma 5.2)."

register_result "aho-corasick-dictionary-matching-correctness" where
  title := "Aho–Corasick dictionary matching reports exactly the keyword occurrences"
  topic := "algorithms"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Main Theorem 5.1 (correctness part) and the search phase of Section 5.4",
      locator := "Sections 5.1–5.4, pp. 414–421" },
    { paper := AhoCorasick1975, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.AhoCorasick.scan_eq_occurrences,
    Cslib.Algorithms.Lean.AhoCorasick.isValid_build,
    Cslib.Algorithms.Lean.AhoCorasick.mem_search_iff
  ]
  corollaries := [
    Cslib.Algorithms.Lean.AhoCorasick.search_eq,
    Cslib.Algorithms.Lean.AhoCorasick.step_eq_nextMove
  ]
  review := .recorded
  scope := "Over any alphabet with decidable equality, proves that scanning a text with valid \
    failure and output tables reports exactly the pairs (end position, keyword) of keyword \
    occurrences, and that the level-by-level construction produces valid tables, so the \
    combined search is exact. This is the pure functional reference; complexity is the \
    subject of the Word-RAM entry `aho-corasick-word-ram-linear-time`."

register_result "aho-corasick-word-ram-linear-time" where
  title := "Aho–Corasick dictionary matching runs in O((‖P‖ + 1)·σ + |P| + |t| + occ) \
    Word-RAM time"
  topic := "algorithms"
  sources := [
    { paper := CrochemoreHancart1997,
      theorem := "Main Theorem 5.1 (matrix-representation variant)",
      locator := "Section 5.1, pp. 414–415" },
    { paper := AhoCorasick1975, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.AhoCorasick.searchProgram_computesListInTime
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.AhoCorasick.searchProgram_executesList,
    Cslib.Algorithms.WordRAM.AhoCorasick.decodeOccurrences_encodeOccurrences,
    Cslib.Algorithms.WordRAM.AhoCorasick.wordBound_le
  ]
  review := .recorded
  scope := "For keyword sets and texts over an integer alphabet `[0, σ)`, gives a Word-RAM \
    program that builds the trie, failure links, a full next-move table, and output links, \
    scans the text, and outputs exactly the encoded occurrence list in \
    `O((‖P‖ + 1)·σ + |P| + |t| + occ)` instructions. This corresponds to the variant after \
    Main Theorem 5.1 that uses `O(|X|·card(A))` space to obtain preprocessing time \
    `O(|X|)` and search time `O(|y|)` for a fixed alphabet; the `log card(A)` adjacency-list \
    bounds of the theorem itself are not formalized."
