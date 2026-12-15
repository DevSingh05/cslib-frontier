/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.TermRewriting.Termination
import CslibFrontier.Foundations.TermRewriting.Unification
import CslibFrontier.Foundations.TermRewriting.WordRewrite

/-!
# Term rewriting: termination by monotone algebras, unification, string rewriting (Jantzen)
-/

register_result "term-rewriting-termination-monotone-algebras" where
  title := "A term rewriting system terminates iff it is compatible with a monotone algebra"
  topic := "term rewriting"
  sources := [
    { paper := Jantzen1997, theorem := "Theorem 4.4 (Manna and Ness 1969)",
      locator := "Volume III, Chapter 5, Section 4, p. 287" }
  ]
  theorems := [
    Cslib.TermRewriting.terminating_iff_exists_monotone_algebra,
    Cslib.TermRewriting.terminating_of_strictlyMonotone
  ]
  corollaries := [
    Cslib.TermRewriting.realize_lt_of_step,
    Cslib.TermRewriting.realize_fill_lt
  ]
  review := .recorded
  scope := "Stated for first-order terms over an arbitrary signature (Mathlib's \
    `FirstOrder.Language.Term`) in the algebraic form: the rewrite relation on terms over the \
    rule variables terminates iff some nonempty structure with a well-founded strict order, in \
    which every operation is strictly monotone in each argument, interprets every right-hand \
    side strictly below its left-hand side under all assignments. This is the semantic \
    counterpart of the book's reduction-ordering characterization; the sufficient direction is \
    proved for terms over every variable type."

register_result "syntactic-unification-most-general-unifiers" where
  title := "Syntactic unification: unifiable terms have a computable most general unifier"
  topic := "term rewriting"
  sources := [
    { paper := Jantzen1997, theorem := "Definition 2.6 and the following remark (Robinson)",
      locator := "Volume III, Chapter 5, Section 2, pp. 273–274" }
  ]
  theorems := [
    Cslib.TermRewriting.unify_isMGU,
    Cslib.TermRewriting.unify_complete,
    Cslib.TermRewriting.exists_isMGU_of_isUnifier
  ]
  corollaries := [
    Cslib.TermRewriting.unify_sound,
    Cslib.TermRewriting.unify_mgu_general,
    Cslib.TermRewriting.unify_idempotent,
    Cslib.TermRewriting.unify_eq_none_iff,
    Cslib.TermRewriting.IsMGU.exists_factor
  ]
  review := .recorded
  scope := "A computable Martelli–Montanari unification algorithm on first-order terms is sound, \
    complete (it succeeds whenever a unifier into any variable type exists) and returns an \
    idempotent most general unifier through which every unifier factors. Uniqueness of most \
    general unifiers up to renaming is not stated."

register_result "string-rewriting-as-term-rewriting" where
  title := "Semi-Thue systems embed into term rewriting; critical-pair confluence criteria"
  topic := "term rewriting"
  sources := [
    { paper := Jantzen1997,
      theorem := "String rewriting as a special case; Theorems 3.1 and 3.5 for semi-Thue systems",
      locator := "Volume III, Chapter 5, Sections 1 and 3, pp. 269 and 280–282" }
  ]
  theorems := [
    Cslib.TermRewriting.step_wordRules_iff,
    Cslib.TermRewriting.confluent_step_wordRules_iff,
    Cslib.TermRewriting.terminating_step_wordRules_iff,
    Cslib.TermRewriting.confluent_rewrites_iff_criticalPairs_joinable
  ]
  corollaries := [
    Cslib.TermRewriting.wordToTerm_injective,
    Cslib.TermRewriting.reflTransGen_step_wordRules_iff,
    Cslib.TermRewriting.eqvGen_step_wordRules_iff,
    Cslib.TermRewriting.normal_step_wordRules_iff,
    Cslib.TermRewriting.locallyConfluent_step_wordRules_iff,
    Cslib.TermRewriting.convergent_step_wordRules_iff,
    Cslib.TermRewriting.locallyConfluent_rewrites_iff_criticalPairs_joinable,
    Cslib.TermRewriting.confluent_rewrites_of_terminating_of_criticalPairsOfList
  ]
  review := .recorded
  scope := "Words are encoded as terms over unary function symbols, and a semi-Thue system \
    becomes a term rewriting system whose one-step relation, reflexive-transitive and \
    equivalence closures, normal forms, local confluence, confluence and termination agree \
    exactly with those of the string rewriting system. Via the term-level critical-pair theorem \
    and Newman's lemma this yields critical-pair criteria for (local) confluence of semi-Thue \
    systems, including a criterion over the explicitly computed list of critical pairs of a \
    finite terminating system."
