/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.PhraseStructure.RecursivelyEnumerable
import CslibFrontier.Computability.Languages.PhraseStructure.Decidability

/-!
# Collected results: type-0 and context-sensitive languages and computability
-/

register_result "type-0-languages-are-recursively-enumerable" where
  title := "Phrase-structure (type-0) languages are exactly the recursively enumerable \
    languages, with their closure properties"
  topic := "computability"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorem 1.1 (L₀ = RE), Theorems 1.2–1.3, and Corollary 1.1",
      locator := "Section 1.1, pp. 178–180" }
  ]
  theorems := [
    Language.isType0_iff_rePred,
    Language.IsType0.rePred,
    Language.exists_isType0_not_compl
  ]
  corollaries := [
    Language.IsType0.inter,
    Language.IsType0.mul,
    Language.IsType0.kstar,
    Language.IsType0.kplus,
    Language.IsType0.inter_regular,
    Language.IsType0.image,
    Language.IsType0.preimage,
    Language.IsType0.subst,
    Language.IsRegular.computablePred
  ]
  review := .recorded
  scope := "Recursive enumerability is Mathlib's `REPred` (partial recursive semi-decidability) \
    over a `Primcodable` alphabet, standing in for Turing-machine acceptance. Proves that every \
    type-0 language is recursively enumerable and, over a finite alphabet, the converse \
    (Theorem 1.1). Proves closure of type-0 languages under intersection, catenation, Kleene \
    `*` and `+`, intersection with regular languages, morphism, inverse morphism, and \
    substitution (Theorem 1.2), and gives a type-0 language over `Bool` whose complement is \
    not type 0 (Theorem 1.3). Union and mirror closure come from the companion \
    `PhraseStructure.Basic` module and are not listed here."

register_result "context-sensitive-languages-are-recursive" where
  title := "Membership in context-sensitive languages is decidable, so CS languages are \
    recursive"
  topic := "computability"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorem 2.13 and Corollary 2.3",
      locator := "Section 2.6, pp. 196–197" }
  ]
  theorems := [
    Cslib.Language.IsContextSensitive.computablePred,
    Cslib.Language.IsNoncontracting.primrecPred
  ]
  corollaries := [
    Cslib.Language.PhraseStructureGrammar.derives_iff_derivesWithinWorkspace_of_length_le
  ]
  review := .recorded
  scope := "Proves that every noncontracting language over a `Primcodable` alphabet has a \
    primitive recursive membership predicate, so every context-sensitive language is \
    recursive (`ComputablePred`), in the sense of Mathlib's computability theory. The key \
    lemma is the source's argument: in a length-nondecreasing grammar a derivation of `w` \
    never uses sentential forms longer than `w`, so the reachable forms can be enumerated \
    exhaustively. Strictness of CS ⊊ REC and PSPACE-completeness are not formalized."
