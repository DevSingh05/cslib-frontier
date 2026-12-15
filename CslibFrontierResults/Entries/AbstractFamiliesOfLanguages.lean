/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.AFL
import CslibFrontier.Computability.Automata.Transducers.Rational

/-!
# Collected results: abstract families of languages (cones, AFLs, and full AFLs)
-/

register_result "afl-catenation-closure-and-regular-languages-in-cones" where
  title := "AFLs and full AFLs are closed under catenation, and every cone contains the \
    regular languages"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorem 3.1, Definition 3.1, and Theorem 3.5",
      locator := "Section 3.1, pp. 200–203" }
  ]
  theorems := [
    Cslib.LanguageFamily.closedUnderMul_of_closures,
    Cslib.LanguageFamily.IsCone.mem_of_isRegular
  ]
  corollaries := [
    Cslib.LanguageFamily.IsAFL.mul,
    Cslib.LanguageFamily.IsFullAFL.mul,
    Cslib.LanguageFamily.IsFullAFL.isAFL,
    Cslib.LanguageFamily.regular_isFullAFL,
    Cslib.LanguageFamily.type0_isFullAFL
  ]
  review := .recorded
  scope := "Language families are predicates on languages over finite alphabets, and cones, \
    AFLs, and full AFLs follow Definition 3.1, together with the requirement that the family \
    contains a nonempty language. Proves Theorem 3.1 (closure under union, Kleene `*` or `+`, \
    letter-to-letter morphism, inverse morphism, and intersection with regular languages \
    implies closure under catenation) and Theorem 3.5. Also proves that full AFLs are AFLs \
    and that the regular and the type-0 languages are full AFLs, which the chapter only \
    remarks on in passing."

register_result "cones-rational-transductions-and-full-afl-closure" where
  title := "Cones are the families closed under rational transductions, Nivat's normal form \
    for cone closures, and the full AFL closure order"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorems 3.7–3.10 (Theorem 3.8 is Nivat's theorem)",
      locator := "Section 3.2, pp. 207–210" },
    { paper := Nivat1968, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.LanguageFamily.IsCone.closedUnderTransduction,
    Cslib.LanguageFamily.coneClosure_iff_transduction,
    Cslib.LanguageFamily.coneClosure_iff_nivat,
    Cslib.LanguageFamily.fullAFLClosure_iff_regClosure_coneClosure
  ]
  corollaries := [
    Cslib.LanguageFamily.isCone_coneClosure
  ]
  review := .recorded
  scope := "Over finite alphabets, proves that every cone is closed under rational \
    transductions, and that the cone closure of any family consists exactly of its images \
    under rational transducers and exactly of the languages `g(h⁻¹(L) ∩ R)` with morphisms \
    `g`, `h` and regular `R` (Theorem 3.9). For any family containing a nonempty language, \
    the full AFL closure equals the closure under regular operations of the cone closure \
    (Theorem 3.10). Theorems 3.7–3.8 enter through these statements rather than as separate \
    declarations."

register_result "nivat-theorem-rational-transductions" where
  title := "Nivat's theorem: every rational transduction is g(h⁻¹(L) ∩ R), and rational \
    transductions compose"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997,
      theorem := "Theorems 3.7 and 3.8 (Nivat's theorem)",
      locator := "Section 3.2, p. 207" },
    { paper := Nivat1968, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.RationalTransducer.exists_nivat_representation,
    Cslib.Automata.RationalTransducer.apply_comp
  ]
  corollaries := [
    Cslib.Automata.RationalTransducer.apply_ofHom,
    Cslib.Automata.RationalTransducer.apply_ofPreimage,
    Cslib.Automata.RationalTransducer.exists_ofInterRegular,
    Cslib.Automata.RationalTransducer.run_iff_idSteps
  ]
  review := .recorded
  scope := "Rational transducers have finitely many moves `(a, s, s', b)` reading and \
    writing words. Over finite alphabets, proves Nivat's theorem in the source's form: there \
    are morphisms `g`, `h` and a regular `R` over the alphabet of moves with \
    `T(L) = g(h⁻¹(L) ∩ R)` for every language `L`, and `g` is nonerasing when `T` is \
    ε-free (Theorem 3.8). Proves that morphisms, inverse morphisms, and intersection with a \
    regular language are rational transductions, and that rational transductions are closed \
    under composition (Theorem 3.7)."
