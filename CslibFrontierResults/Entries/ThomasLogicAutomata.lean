/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.SecondOrder.WordMSO.OfRegular
import CslibFrontier.Logics.SecondOrder.TreeMSO.OfRegular
import CslibFrontier.Logics.SecondOrder.WordMSO.BuchiOmega
import CslibFrontier.Logics.SecondOrder.S2S
import CslibFrontier.Computability.Automata.Tree.InfiniteComplementation
import CslibFrontier.Computability.Automata.Omega.InfiniteParityGameDeterminacy
import CslibFrontier.Computability.Automata.Omega.PitermanDeterminization

/-!
# Logical definability and automata (Thomas, Handbook Vol. III, Chapter 7)
-/

register_result "buchi-elgot-trakhtenbrot-theorem" where
  title := "Büchi–Elgot–Trakhtenbrot: MSO-definable languages of finite words are the regular ones"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorem 3.1",
      locator := "Volume III, Chapter 7, Section 3.1, p. 396" }
  ]
  theorems := [
    Cslib.Logic.WordMSO.definable_iff_isRegular
  ]
  corollaries := [
    Cslib.Logic.WordMSO.definable_of_isRegular,
    Cslib.Logic.WordMSO.dfaSentence_language
  ]
  review := .recorded
  scope := "Over a finite alphabet, a language of finite words is definable by a monadic \
    second-order sentence over the successor/order signature with letter predicates iff it is \
    regular. The automaton-to-formula direction is the explicit sentence `dfaSentence` describing \
    accepting runs of a DFA. Effectiveness of the conversions is not stated as a Mathlib \
    `Computable` result."

register_result "thatcher-wright-doner-tree-mso" where
  title := "Thatcher–Wright/Doner: MSO-definable finite ranked-tree languages are the regular ones"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorem 3.6",
      locator := "Volume III, Chapter 7, Section 3.2, p. 402" }
  ]
  theorems := [
    Cslib.Logic.TreeMSO.definable_iff_isRegular
  ]
  corollaries := [
    Cslib.Logic.TreeMSO.definable_of_isRegular,
    Cslib.Logic.TreeMSO.dftaSentence_language
  ]
  review := .recorded
  scope := "A set of finite trees over a ranked alphabet is MSO-definable iff it is recognized by \
    a finite bottom-up tree automaton; the automaton-to-formula direction uses complete \
    deterministic bottom-up tree automata. Effectiveness is not stated separately."

register_result "buchi-theorem-s1s" where
  title := "Büchi's theorem: MSO-definable ω-languages are the ω-regular ones; S1S is decidable"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorem 5.4 and Corollary 5.1",
      locator := "Volume III, Chapter 7, Section 5.2, p. 425" }
  ]
  theorems := [
    Cslib.Logic.WordMSO.omegaDefinable_iff_isRegular,
    Cslib.Logic.WordMSO.sentenceToFinBuchi_language_eq,
    Cslib.Logic.WordMSO.s1sValidTest_eq_true_iff
  ]
  corollaries := [
    Cslib.Logic.WordMSO.omegaDefinable_of_isRegular,
    Cslib.Logic.WordMSO.formulaToFinBuchi_language_eq,
    Cslib.Logic.WordMSO.s1sSatTest_eq_true_iff,
    Cslib.Logic.WordMSO.FinBuchi.isNonempty_eq_true_iff,
    Cslib.Logic.WordMSO.FinBuchi.union_language_eq,
    Cslib.Logic.WordMSO.FinBuchi.inter_language_eq,
    Cslib.Logic.WordMSO.FinBuchi.compl_language_eq
  ]
  review := .recorded
  scope := "Over a finite alphabet, an ω-language is MSO-definable over `(ℕ, succ, <)` with \
    letter predicates iff it is ω-regular (Büchi-recognizable). The formula-to-automaton \
    direction is an executable compiler into finite Büchi automata with executable union, \
    intersection, complementation and emptiness test; the resulting Boolean satisfiability and \
    validity tests for MSO sentences over ω-words are proved correct, which gives the \
    decidability of S1S in the sense of a verified decision procedure (not a Mathlib \
    `ComputablePred` statement)."

register_result "rabin-tree-theorem-s2s" where
  title := "Rabin's tree theorem: S2S-definable tree languages are tree-regular; S2S is decidable"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorems 6.7 and 6.8",
      locator := "Volume III, Chapter 7, Section 6.3, pp. 445–446" }
  ]
  theorems := [
    Cslib.Logic.S2S.definable_iff_isParityTreeRegular,
    Cslib.Logic.S2S.sentenceToParityTree_language_eq,
    Cslib.Logic.S2S.s2sValidTest_eq_true_iff
  ]
  corollaries := [
    Cslib.Logic.S2S.definable_iff_isRabinTreeRegular,
    Cslib.Logic.S2S.formulaToParityTree_language_eq,
    Cslib.Logic.S2S.parityTreeSentence_language,
    Cslib.Logic.S2S.s2sSatTest_eq_true_iff
  ]
  review := .recorded
  scope := "Over a finite alphabet, a set of labelled infinite binary trees is definable in \
    monadic second-order logic with two successors iff it is accepted by a finite parity \
    (equivalently Rabin) tree automaton. The formula-to-automaton direction is an executable \
    compiler; combined with the executable parity-tree emptiness test, the resulting Boolean \
    satisfiability and validity tests for S2S sentences are proved correct (decidability as a \
    verified decision procedure, not a Mathlib `ComputablePred` statement)."

register_result "rabin-tree-automata-complementation" where
  title := "Complementation of parity tree automata; Muller, Rabin and parity tree automata agree"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorems 6.1 and 6.3",
      locator := "Volume III, Chapter 7, Sections 6.1–6.2, pp. 433 and 436" }
  ]
  theorems := [
    Cslib.Automata.Tree.IsParityTreeRegular.compl,
    Cslib.Automata.Tree.isParityTreeRegular_iff_isMullerTreeRegular,
    Cslib.Automata.Tree.isParityTreeRegular_iff_isRabinTreeRegular
  ]
  corollaries := [
    Cslib.Automata.Tree.IsRabinTreeRegular.compl,
    Cslib.Automata.Tree.IsParityTreeRegular.union,
    Cslib.Automata.Tree.IsParityTreeRegular.inter,
    Cslib.Automata.Tree.IsParityTreeRegular.map,
    Cslib.Automata.Tree.IsParityTreeRegular.nonempty_iff_exists_regularTree
  ]
  review := .recorded
  scope := "Tree languages of infinite binary trees accepted by finite parity (Rabin chain) tree \
    automata are closed under complement, union, intersection and alphabetic projection, and \
    coincide with those accepted by finite Muller and Rabin tree automata. Complementation goes \
    through positional determinacy of the acceptance game, as in the book."

register_result "positional-determinacy-parity-games" where
  title := "Positional determinacy of parity games with finitely many priorities"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorems 6.2 and 6.4",
      locator := "Volume III, Chapter 7, Section 6.2, pp. 436 and 439" }
  ]
  theorems := [
    Cslib.Automata.Omega.ParityGame.positional_determinacy_of_prio_le
  ]
  corollaries := [
    Cslib.Automata.Omega.ParityGame.not_evenWinsPlay_and_oddWinsPlay,
    Cslib.Automata.Omega.ParityGame.evenWinsPlay_iff_not_odd_of_prio_le
  ]
  review := .recorded
  scope := "On an arbitrary (possibly infinite) game graph whose priorities are bounded, the \
    winning regions of the two players partition the vertex set and each player has a single \
    memoryless (positional) strategy winning from every vertex of its region. Parity \
    conditions are the book's Rabin chain conditions."

register_result "piterman-buchi-to-deterministic-parity" where
  title := "Determinization of Büchi automata into deterministic parity automata (Piterman)"
  topic := "automata theory"
  sources := [
    { paper := Thomas1997, theorem := "Theorem 5.1 (McNaughton's theorem)",
      locator := "Volume III, Chapter 7, Section 5.1, p. 419" },
    { paper := Piterman2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Omega.pitermanDetParity_language_eq
  ]
  corollaries := [
    Cslib.Automata.Omega.pitermanDetParity_prio_le
  ]
  review := .recorded
  scope := "Every nondeterministic Büchi automaton with `n` states is converted to a language- \
    equivalent deterministic parity automaton via Piterman's Safra-tree construction with \
    bounded priorities; this is a strengthening of the book's Theorem 5.1 (deterministic Muller \
    via Safra's construction). Piterman's paper was not inspected locally, so its internal \
    locator remains unverified."
