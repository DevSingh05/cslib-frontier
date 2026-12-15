/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Parsing.Schema
import CslibFrontier.Algorithms.Lean.Parsing.CYK

/-!
# Parsing schemata: filtering and simulation, and correctness of the CYK schema (Sikkel–Nijholt)
-/

register_result "parsing-schemata-filtering-preserves-soundness" where
  title := "Filtering and simulation of parsing schemata preserve soundness"
  topic := "algorithms"
  sources := [
    { paper := SikkelNijholt1997,
      theorem := "Definitions 5.2–5.3 and Proposition 5.11 (filtering preserves soundness)",
      locator := "Volume II, Chapter 2, Section 5, pp. 80 and 83" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Parsing.ParsingSchema.language_le_of_filtering,
    Cslib.Algorithms.Lean.Parsing.ParsingSchema.language_le_of_simulates
  ]
  corollaries := [
    Cslib.Algorithms.Lean.Parsing.ParsingSystem.IsFiltering.derivable,
    Cslib.Algorithms.Lean.Parsing.ParsingSystem.Simulates.derivable
  ]
  review := .recorded
  scope := "Parsing systems are hypothesis/deduction-step systems over an item type. A filtering \
    (whose hypotheses are hypotheses of the original and whose deduction steps are admissible \
    inferences there) derives only items the original derives, and a relational simulation \
    transports derivability between item domains; consequently the recognized languages are \
    included. Static and dynamic filtering are covered by one notion; step contraction and the \
    refinement/generalization relations of Section 4 are not formalized in this module."

register_result "cyk-parsing-schema-correctness" where
  title := "Correctness of the CYK parsing schema for grammars in Chomsky normal form"
  topic := "algorithms"
  sources := [
    { paper := SikkelNijholt1997, theorem := "Schema 3.9 (CYK) and Definition 3.15",
      locator := "Volume II, Chapter 2, Section 3, pp. 71 and 73" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Parsing.derivable_cyk_nonterminal_iff,
    Cslib.Algorithms.Lean.Parsing.language_cykSchema
  ]
  corollaries := [
    Cslib.Algorithms.Lean.Parsing.derivable_cyk_nonterminal_iff_mem_table,
    Cslib.Algorithms.Lean.Parsing.derivable_cyk_nonterminal_iff_nonempty_parseTree,
    Cslib.Algorithms.Lean.Parsing.recognizes_cykSchema_iff_cyk
  ]
  review := .recorded
  scope := "For a grammar in Chomsky normal form and an input word, an item `[A, i, j]` is \
    derivable in the CYK parsing system iff `A` derives the factor from position `i` to `j` \
    (soundness and completeness in the sense of Definition 3.15), so the schema recognizes \
    exactly the grammar's language. The derivable items coincide with the entries of the \
    executable CYK table and with the existence of parse trees."
