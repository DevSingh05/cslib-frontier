/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.OmegaLanguage
import CslibFrontier.Computability.Languages.OmegaRegularLanguage
import CslibFrontier.Computability.Automata.DA.CoBuchi

/-!
# ω-languages: Cantor topology, regular ω-languages, co-Büchi determinization (Staiger)
-/

register_result "omega-languages-delta-limits-and-cantor-topology" where
  title := "G_δ ω-languages are δ-limits; closures are adherences of prefix languages"
  topic := "automata theory"
  sources := [
    { paper := Staiger1997, theorem := "Proposition 2.1, Corollary 2.1 and identity (2.3)",
      locator := "Volume III, Chapter 6, Section 2.1, p. 342" }
  ]
  theorems := [
    Cslib.ωLanguage.isGδ_iff_exists_omegaLim,
    Cslib.ωLanguage.closure_eq_prefixes_omegaLim,
    Cslib.ωLanguage.isClosed_iff_eq_prefixes_omegaLim
  ]
  corollaries := [
    Cslib.ωLanguage.isOpen_iff_exists_hmul_top,
    Cslib.ωLanguage.isGδ_omegaLim,
    Cslib.ωLanguage.hmul_mul_omegaPow,
    Cslib.ωLanguage.add_omegaPow,
    Cslib.ωLanguage.pow_omegaPow,
    Cslib.ωLanguage.map_omegaPow
  ]
  review := .recorded
  scope := "In the Cantor (product of discrete) topology on infinite words over an arbitrary \
    alphabet: an ω-language is `G_δ` iff it is the δ-limit `W↗ω` of a language of finite words, \
    its closure is the δ-limit of its prefix language, and open sets are exactly `W · X^ω`. Also \
    proves standard ω-power identities. Closedness is stated via `prefixes↗ω` rather than the \
    book's adherence operator `ls`."

register_result "regular-omega-languages-staiger" where
  title := "Regular ω-languages: Büchi's normal form, closure properties, and Borel classes"
  topic := "automata theory"
  sources := [
    { paper := Staiger1997,
      theorem := "Theorems 3.1–3.2, Proposition 3.3, Lemma 3.5 and Proposition 3.4",
      locator := "Volume III, Chapter 6, Section 3.2, pp. 353–355" }
  ]
  theorems := [
    Cslib.ωLanguage.IsRegular.iff_fin_iSup_factorization,
    Cslib.ωLanguage.isGδ_iff_exists_da_buchi,
    Cslib.ωLanguage.exists_da_buchi_iff_exists_regular_omegaLim,
    Cslib.ωLanguage.exists_na_coBuchi_iff_exists_da_coBuchi,
    Cslib.ωLanguage.IsRegular.prefixes,
    Cslib.ωLanguage.IsRegular.isOpen_iff_exists_regular_hmul_top
  ]
  corollaries := [
    Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow_idem,
    Cslib.ωLanguage.IsRegular.preimage,
    Cslib.ωLanguage.IsRegular.leftQuot,
    Cslib.ωLanguage.IsRegular.closure,
    Cslib.ωLanguage.IsRegular.interior,
    Cslib.ωLanguage.exists_na_coBuchi_iff_compl_da_buchi,
    Cslib.ωLanguage.IsRegular.isClosed_exists_da_buchi_and_da_coBuchi,
    Cslib.ωLanguage.exists_isRegular_not_da_buchi_not_na_coBuchi,
    Cslib.ωLanguage.IsRegular.finite_range_leftQuot,
    Cslib.ωLanguage.exists_finite_range_leftQuot_not_isRegular,
    Cslib.ωLanguage.IsRegular.eq_iff_lasso,
    Cslib.Automata.NA.Buchi.decideUniv_eq_true_iff,
    Cslib.Automata.NA.Buchi.decideSubset_eq_true_iff,
    Cslib.Automata.NA.Buchi.decideEq_eq_true_iff
  ]
  review := .recorded
  scope := "Regular ω-languages are those accepted by finite nondeterministic Büchi automata. \
    Proves Büchi's normal form `F = ⋃ Wᵢ · Vᵢ^ω` with regular `Wᵢ, Vᵢ` (Theorem 3.2), that the \
    prefix language is regular (Lemma 3.5), that regular open sets are `W · X^ω` with `W` \
    regular (Proposition 3.4, row 1), and the deterministic Büchi and co-Büchi rows of Theorem \
    3.1: deterministic Büchi automata accept exactly the `G_δ` sets (with arbitrary state \
    spaces) and, with finitely many states, exactly the δ-limits of regular languages; finite \
    nondeterministic and deterministic co-Büchi automata accept the same ω-languages, the \
    complements of the deterministic Büchi ones. Closure under the Boolean operations of \
    Proposition 3.3 is given by executable Büchi constructions with verified universality, \
    inclusion and equality tests; closure under projection is not part of this entry. Also \
    gives a regular ω-language that is neither deterministic Büchi nor co-Büchi, and shows that \
    finitely many left quotients is necessary but not sufficient for regularity."

register_result "miyano-hayashi-co-buchi-determinization" where
  title := "Determinization of co-Büchi automata (Miyano–Hayashi breakpoint construction)"
  topic := "automata theory"
  sources := [
    { paper := Staiger1997, theorem := "Theorem 3.1 (NFA(inf, ⊆) = DFA(inf, ⊆))",
      locator := "Volume III, Chapter 6, Section 3.2, pp. 353–354" },
    { paper := MiyanoHayashi1984, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.NA.CoBuchi.toDACoBuchi_language_eq
  ]
  corollaries := [
    Cslib.Automata.DA.CoBuchi.compl_language_eq,
    Cslib.Automata.DA.Buchi.compl_language_eq,
    Cslib.Automata.DA.CoBuchi.toNACoBuchi_language_eq
  ]
  review := .recorded
  scope := "Every finite nondeterministic co-Büchi automaton over an arbitrary alphabet is \
    converted by the computable breakpoint (subset plus safe-run) construction into a \
    language-equivalent deterministic co-Büchi automaton; deterministic Büchi and co-Büchi \
    automata complement each other on the same transition structure. The Miyano–Hayashi paper \
    was not inspected locally, so its internal locator remains unverified."
