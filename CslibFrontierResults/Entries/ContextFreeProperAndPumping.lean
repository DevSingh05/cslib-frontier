/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ProperGrammar
import CslibFrontier.Computability.Languages.ContextFreePumping

/-!
# Collected results: proper context-free grammars and the Bar-Hillel pumping lemma
-/

register_result "context-free-grammars-have-equivalent-proper-grammars" where
  title := "Every context-free grammar has an effectively constructed equivalent proper \
    grammar (up to the empty word)"
  topic := "formal languages"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := "Proper grammars: equivalent proper grammar for any G (stated in the text)",
      locator := "Section 1.1, p. 113" }
  ]
  theorems := [
    ContextFreeGrammar.isProper_toProper,
    ContextFreeGrammar.language_toProper
  ]
  corollaries := [
    ContextFreeGrammar.language_elimNil,
    ContextFreeGrammar.language_elimUnit,
    ContextFreeGrammar.nil_mem_language_iff,
    ContextFreeGrammar.exists_cnf_of_isProper
  ]
  review := .recorded
  scope := "Defines proper grammars (no ε-rules and no unit rules X → Y), and gives a \
    computable conversion `toProper` that first eliminates ε-rules via the nullable \
    nonterminals and then eliminates unit rules. Proves the result is proper and generates \
    L(G) \\ {ε}; the Handbook states the variant for L(G) ≠ {ε} up to ε. Also proves \
    decidability of ε ∈ L(G) via the nullable set, and that every proper grammar has an \
    equivalent Chomsky normal form grammar."

register_result "bar-hillel-perles-shamir-pumping-lemma" where
  title := "Bar-Hillel–Perles–Shamir pumping lemma for context-free languages"
  topic := "formal languages"
  sources := [
    { paper := BarHillelPerlesShamir1961, theorem := unverified, locator := unverified },
    { paper := AutebertBerstelBoasson1997,
      theorem := "Classical iteration theorem of Bar-Hillel, Perles and Shamir (cited after \
        Theorem 6.1)",
      locator := "Section 6.1, p. 157" }
  ]
  theorems := [
    Language.IsContextFree.pumping_lemma
  ]
  corollaries := [
    ContextFreeGrammar.pumping_lemma,
    Cslib.Language.not_isContextFree_pow2,
    Cslib.Language.not_isContextFree_aba
  ]
  review := .recorded
  scope := "Proves the usual version referred to in the Handbook: every context-free \
    language has a constant p ≥ 1 such that each word w of length at least p factors as \
    uvxyz with |vxy| ≤ p, vy ≠ ε, and u vᵏ x yᵏ z in the language for all k ≥ 0. The proof \
    uses derivation trees. As applications, {a^(2^n)} and {aⁿbⁿaⁿ | n ≥ 1} are shown not \
    context-free. The Handbook only cites the theorem; the linear-language variant \
    (Theorem 6.1) is not formalized here."
