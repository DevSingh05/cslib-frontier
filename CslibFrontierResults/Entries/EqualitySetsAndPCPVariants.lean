/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Morphism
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

register_result "bounded-delay-morphisms-are-injective" where
  title := "Morphisms of bounded delay are injective, and bounded delay 0 means prefix"
  topic := "combinatorics on words"
  sources := [
    { paper := HarjuKarhumaki1997,
      theorem := "Bounded delay and its basic properties",
      locator := "Section 2.1, p. 442" }
  ]
  theorems := [
    Language.Hom.HasBoundedDelay.injective,
    Language.Hom.hasBoundedDelay_zero_iff
  ]
  corollaries := [
    Language.Hom.HasBoundedDelay.injective_of_isPropagating,
    Language.Hom.HasBoundedDelay.isPropagating,
    Language.Hom.HasBoundedDelay.mono
  ]
  review := .recorded
  scope := "A morphism `h` has bounded delay `p` if `h(au)` being a prefix of `h(bv)` with \
    `|u| ≥ p` forces `a = b`. Proves that a bounded-delay morphism is injective (over an \
    alphabet with at least two letters, or whenever it is nonerasing), and that bounded \
    delay `0` characterizes prefix morphisms, the facts stated without proof in Section 2.1."

register_result "equality-sets-basic-properties" where
  title := "Basic properties of equality sets: binary realization, cancellation laws, biprefix \
    bases, and closure properties"
  topic := "combinatorics on words"
  sources := [
    { paper := HarjuKarhumaki1997,
      theorem := "Lemmas 3.1, 5.1, and 5.2, Corollary 5.1, and Theorem 5.3",
      locator := "Sections 3.1 and 5.1, pp. 448, 468–470" }
  ]
  theorems := [
    Cslib.Language.exists_binary_equalitySet,
    Cslib.Language.equalitySet_right_cancel,
    Cslib.Language.equalitySet_append_replicate,
    Cslib.Language.equalitySet_append_mul,
    Cslib.Language.isBiprefix_equalityBase,
    Cslib.Language.equalitySetZero_eq_kstar_base,
    Cslib.Language.preimage_equalitySet_of_isPropagating,
    Cslib.Language.reverse_equalitySet
  ]
  corollaries := [
    Cslib.Language.exists_binary_equalitySet_of_encodable,
    Cslib.Language.equalitySet_left_cancel,
    Cslib.Language.equalityBase_unique_factorization,
    Cslib.Language.preimage_equalitySetZero,
    Cslib.Language.not_equalitySet_union_bool,
    Cslib.Language.not_equalitySet_mul_bool,
    Cslib.Language.not_equalitySet_compl_nonempty_bool,
    Cslib.Language.not_equalitySet_image_isPropagating,
    Cslib.Language.not_equalitySet_inter_equalCounts
  ]
  review := .recorded
  scope := "Equality sets are `E(h, g) = {w ≠ ε | h(w) = g(w)}`. Proves that every equality \
    set is realized by morphisms into a binary alphabet when the domain alphabet is finite \
    or the target alphabet is encodable (Lemmas 3.1 and 5.1), the three cancellation and \
    insertion laws of Lemma 5.2, and that `E(h, g) ∪ {ε}` is freely generated by a biprefix \
    base (Corollary 5.1). For Theorem 5.3 proves closure under mirror image and under \
    inverse images of nonerasing morphisms (of arbitrary morphisms once `ε` is included), \
    and gives explicit witnesses for non-closure under union, catenation, complement, \
    nonerasing morphic images, and intersection."
