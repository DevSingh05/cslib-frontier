/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.PhraseStructure.NormalForm
import CslibFrontier.Computability.Languages.PhraseStructure.Type0NormalForm
import CslibFrontier.Computability.Languages.ContextSensitive.TapeCompression

/-!
# Collected results: aspects of classical language theory (Mateescu–Salomaa)
-/

register_result "kuroda-normal-form" where
  title := "Kuroda normal form for context-sensitive grammars"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorem 2.2 (Kuroda normal form)",
      locator := "Section 2.2, p. 190" }
  ]
  theorems := [
    Cslib.Language.PhraseStructureGrammar.exists_kurodaNormalForm
  ]
  corollaries := [
    Cslib.Language.PhraseStructureGrammar.exists_pureContextSensitive_of_kuroda,
    Cslib.Language.anbncn_isContextSensitive
  ]
  review := .recorded
  scope := "Proves that every grammar whose rules do not decrease length (in particular every \
    context-sensitive grammar for a language without the empty word, as assumed in the \
    source) has an equivalent grammar with rules `A → a`, `A → BC`, `AB → CD` only. Also \
    proves that `{aⁿbⁿcⁿ | n ≥ 1}` is context-sensitive."

register_result "type-0-languages-from-context-sensitive" where
  title := "Recursively enumerable languages from context-sensitive grammars"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorems 1.4 and 1.10",
      locator := "Sections 1.2–1.3, pp. 180–181" }
  ]
  theorems := [
    Cslib.Language.PhraseStructureGrammar.exists_contextSensitive_plus_single_erase,
    Language.IsType0.exists_contextSensitive_image_reduceOption
  ]
  corollaries := []
  review := .recorded
  scope := "Proves that every phrase-structure grammar is equivalent to one whose rules are \
    context-sensitive except for a single erasing rule `E → λ` (Theorem 1.4), and that every \
    type-0 language is the image of a context-sensitive language under a morphism, in fact \
    under the weak identity erasing one padding symbol (Theorem 1.10)."

register_result "lba-tape-compression" where
  title := "Constant-factor tape compression for linear-bounded automata"
  topic := "computability"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorem 2.7 (for linear space) and Definition 2.6",
      locator := "Section 2.4, p. 193" }
  ]
  theorems := [
    Cslib.LinearBoundedAutomaton.compress_runsInSpace,
    Cslib.Language.isLinearBounded_iff_isExactLinearBounded
  ]
  corollaries := [
    Cslib.LinearBoundedAutomaton.compress_language,
    Cslib.LinearBoundedAutomaton.compress_isExactSpace,
    Cslib.LinearBoundedAutomaton.exists_exactSpace
  ]
  review := .recorded
  scope := "For linear-bounded automata (one-work-tape nondeterministic machines with a \
    read-only framed input), proves that packing `K` work-tape cells into one reduces a \
    space bound `s` to `(s - 1) / K + 1` without changing the language, and hence that \
    affine space bounds and the exact `n`-cell bound of Definition 2.6 (one cell for the \
    empty input) give the same class of languages. This is Theorem 2.7 for linear `S(n)`; \
    the general `NSPACE(S(n)) = NSPACE(cS(n))` and its deterministic version are not \
    formalized."
