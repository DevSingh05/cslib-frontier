/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PostCorrespondence.Variants
import CslibFrontier.Computability.Languages.EqualitySet

/-!
# PCP variants and regular equality sets (Harju–Karhumäki)
-/

register_result "pcp-decidable-for-periodic-morphisms" where
  title := "PCP is decidable for periodic instances; GPCP(n) reduces to PCP(n + 2)"
  topic := "computability"
  sources := [
    { paper := HarjuKarhumaki1997, theorem := "Theorems 3.1 and 3.2",
      locator := "Chapter 7, Sections 3.1–3.2, pp. 448–450" }
  ]
  theorems := [
    Cslib.PostCorrespondence.computablePred_periodic_solvable,
    Cslib.PostCorrespondence.gpcpSolvableOfSize_manyOneReducible,
    Cslib.PostCorrespondence.not_computablePred_pcpSolvableOfSize_of_gpcp
  ]
  corollaries := [
    Cslib.PostCorrespondence.exists_computable_decider_periodic_solvable,
    Cslib.PostCorrespondence.computablePred_solvable_unit,
    Cslib.PostCorrespondence.computablePred_boundedSolvable,
    Cslib.PostCorrespondence.solvable_iff_equalitySet_nonempty,
    Cslib.PostCorrespondence.gpcpSolvable_iff_genEqualitySet_nonempty,
    Cslib.PostCorrespondence.not_computablePred_gpcpSolvable_bool
  ]
  review := .recorded
  scope := "Theorem 3.1 is stated as computability (Mathlib `ComputablePred`) of the predicate \
    \"the top morphism of the domino list is periodic and the instance is solvable\", over any \
    `Primcodable` alphabet, together with a promise-problem Boolean decider. Theorem 3.2 is a \
    size-respecting many-one reduction from `GPCP(n)` over an arbitrary encodable alphabet to \
    `PCP(n + 2)` over `Bool`, via shift morphisms and a binary recoding. Also proves that \
    unary-target and length-bounded PCP are decidable, that (G)PCP solvability is (generalized) \
    equality-set nonemptiness, and that binary GPCP is undecidable."

register_result "regular-equality-sets-overflow-automata" where
  title := "Regular equality sets: overflow automata, bounded delay, effective construction"
  topic := "combinatorics on words"
  sources := [
    { paper := HarjuKarhumaki1997,
      theorem := "Theorems 5.4–5.9, Lemmas 5.3–5.4 and Corollary 5.2",
      locator := "Chapter 7, Sections 5.3–5.4, pp. 472–477" }
  ]
  theorems := [
    Cslib.Language.isRegular_genEqualitySet_iff_finite_activeOverflow,
    Cslib.Language.isRegular_equalitySet_iff_exists_boundedEqualitySet,
    Cslib.Language.isRegular_equalitySet_of_hasBoundedDelay,
    Cslib.Language.effectiveEqualityDA_language,
    Cslib.Language.effectiveGenEqualityDA_language
  ]
  corollaries := [
    Cslib.Language.language_overflowDA,
    Cslib.Language.isRegular_equalitySet_iff_finite_activeOverflow,
    Cslib.Language.leftQuotient_genEqualitySet,
    Cslib.Language.leftQuotient_genEqualitySet_disjoint_or_eq,
    Cslib.Language.effectiveEqualityZeroDA_language,
    Cslib.Language.effectiveEqualityDAOfStrong_language
  ]
  review := .recorded
  scope := "Regularity of a (generalized) equality set is characterized by finiteness of the \
    reachable, co-accessible overflow states `g(w)⁻¹h(w)` (the book's minimal automata \
    `A(h, g)` / `B(h, g)`), and equivalently by `E(h, g) = E_k(h, g)` for some `k`; equality \
    sets of bounded-delay morphisms over a finite alphabet are regular. The effectiveness \
    results (Theorems 5.8, 5.9, Corollary 5.2) are formalized relative to Boolean oracle \
    structures for the (strong) solvability condition: given the oracle and a regularity proof, \
    an executable finite automaton is built by breadth-first state discovery and proved to accept \
    exactly the equality set. No Mathlib `Computable` statement is claimed for these \
    constructions."
