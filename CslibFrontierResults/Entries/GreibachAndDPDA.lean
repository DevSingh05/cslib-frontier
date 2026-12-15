/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.GreibachNormalForm
import CslibFrontier.Computability.Automata.DPDA.Compl

/-!
# Collected results: Greibach normal form and complementation of deterministic pushdown automata
-/

register_result "quadratic-greibach-normal-form" where
  title := "Quadratic Greibach normal form for proper context-free grammars"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := "Theorem 3.2",
      locator := "Section 3.2, p. 126" }
  ]
  theorems := [
    ContextFreeGrammar.exists_quadraticGreibach_of_isProper
  ]
  corollaries := [
    ContextFreeGrammar.exists_quadraticGreibach_of_nil_notMem,
    ContextFreeGrammar.exists_quadraticGreibach_sdiff_nil,
    ContextFreeGrammar.exists_quadraticGreibach_withNil
  ]
  review := .recorded
  scope := "Proves that every proper context-free grammar (no ε-rules and no unit rules) has \
    an equivalent grammar whose rules have the forms `A → a`, `A → aB`, `A → aBC`, via \
    Rosenkrantz's construction from Chomsky normal form, and derives the versions for \
    languages without, and with, the empty word. The double Greibach normal forms of \
    Theorems 3.3–3.4 are not formalized."

register_result "deterministic-context-free-languages-closed-under-complement" where
  title := "Deterministic context-free languages are closed under complementation"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := "Theorem 5.2",
      locator := "Section 5.2, p. 145" }
  ]
  theorems := [
    Cslib.Automata.DPDA.language_compl
  ]
  corollaries := [
    Cslib.Automata.DPDA.accepts_compl_iff
  ]
  review := .recorded
  scope := "For deterministic pushdown automata accepting by final state, constructs a \
    deterministic pushdown automaton for the complement language: it keeps a bottom \
    sentinel, tracks whether an accepting state occurs during each burst of ε-moves, and \
    detects infinite ε-computations, so that it reads every input completely. The \
    construction is classical (noncomputable); no decision procedure is claimed."
