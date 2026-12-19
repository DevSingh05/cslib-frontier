/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.DiffieHellman.OneMoreGapDH
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security

/-!
# Collected results: One-More Gap-DH and UC `2HashDH` OPRF / VOPRF security
-/

register_result "one-more-gap-dh-implies-gap-cdh-and-dlog" where
  title := "Word-level One-More Gap Diffie–Hellman implies Gap-CDH, CDH, discrete log, and \
    negligible inverse group order"
  topic := "cryptography"
  original := true
  sources := [
    { paper := KatzLindell2020,
      theorem := "Section 12.4.4 (Gap-CDH and fixed-base DDH oracle O_y; background)",
      locator := "3rd edition, §12.4.4, p. 434" }
  ]
  theorems := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_gapCDHWordGame_le_oneMoreGapDH,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.gapCDH,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.negligible_expected_inv_order
  ]
  corollaries := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.wordCDH,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.cdh,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.OneMoreGapDH.discreteLog,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_gapCDHToOneMoreGapDH,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero_const
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Crypto/Computational/DiffieHellman/OneMoreGapDH.lean \
    (#18016). OneMoreGapDH is a library-novel uniform strict oracle-PPT assumption listed in \
    manual/programs-crypto-and-probability/assumptions.md (background: JareckiKiayiasKrawczyk2014 \
    uninspected locally; KatzLindell2020 §12.4.4 p. 434 for Gap-CDH); kept at .recorded pending \
    independent review."
  scope := "Over any DecodablePrimeOrderGroupFamily F and arbitrary setup law \
    setup : ℕ → PMF F.Desc, certifies the interactive word-level One-More Gap Diffie–Hellman \
    assumption F.OneMoreGapDH setup (three oracle channels .challenge, .dhEval, .ddh; uniform \
    strict oracle-PPT adversaries IsOraclePPTOn) relative to standard Diffie–Hellman assumptions. \
    succProbability_gapCDHWordGame_le_oneMoreGapDH bounds Gap-CDH success by the One-More Gap-DH \
    advantage of the certified uniform strict oracle-PPT reduction gapCDHToOneMoreGapDH \
    (isOraclePPTOn_gapCDHToOneMoreGapDH) plus the exact expected inverse group order from the \
    zero-key guesser oneMoreGapDHGuessZero (oneMoreGapDHAdvantage_guessZero). Derives asymptotic \
    F.GapCDH setup, WordCDH, CDH, DiscreteLog, and negligible expected 1 / F.order d."

register_result "uc-2hashdh-oprf-all-corruptions" where
  title := "All-corruption concrete and uniform strict-PPT UC security of 2HashDH OPRF from \
    One-More Gap-DH in the pull-based programmable-RO UC model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_all_corruptions,
    Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_dummy_all_corruptions,
    Cslib.Crypto.Protocols.UC.OPRF.negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH
  ]
  review := .recorded
  reviewNote := "Recorded from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/HonestServerReduction.lean (#18016). \
    Original formalization in this library's local pull-based programmable-RO UC model \
    (background: JareckiKiayiasKrawczyk2014, uninspected locally, and Canetti2020); kept at \
    .recorded pending independent review."
  scope := "Original local-model UC security theorems for 2HashDH OPRF (oprfReal vs ideal foprf \
    with black-box simulator compSim (oprfSim F outBits) A, or oprfSim F outBits against the dummy \
    adversary) across all four static corruption sets C ∈ {∅, {0}, {1}, {0, 1}} over any \
    DecodablePrimeOrderGroupFamily F. Concrete layer (advantage_oprf_all_corruptions, \
    advantage_oprf_dummy_all_corruptions): for any q-query-bounded absorbed execution, bounds \
    real-vs-ideal UC advantage by 0 for corrupted server (0 ∈ C), Gap-CDH success of oprfGapCDHRed \
    + 2 * q / 2 ^ κ for C = ∅, and One-More Gap-DH advantage of oprfOMGapDHRed + q / 2 ^ κ for \
    C = {1}. Asymptotic word layer \
    (negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH): under the single uniform \
    strict oracle-PPT assumption F.OneMoreGapDH (fun n => (gen n).eval), with strict-PPT group \
    sampler gen, strict-PPT auxiliary-input sampler draw, polytime outBits and off-group length \
    cap elemCap (F.elemLenBound d ≤ elemCap κ d), strict-PPT absorbed environment \
    (absorbAdversary C A Z).IsPPT, and OPRFElemBoundedAt on draw's support, proves negligible \
    sampled UC distinguishing advantage for every static corruption set C. Stated in this \
    library's pull-based programmable-RO UC word model (no equivalence to ITM UC Canetti2020 or \
    JareckiKiayiasKrawczyk2014 is claimed)."

register_result "uc-2hashdh-voprf-corrupt-server-soundness" where
  title := "Information-theoretic corrupted-server UC security (verifiability and obliviousness) \
    of 2HashDH VOPRF in the programmable ROM"
  topic := "cryptography"
  original := true
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 4.7 (Difference Lemma / Identical-Until-Bad; background)",
      locator := "Version 0.6, printed p. 136 / PDF p. 152" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_corruptServer_le,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_ucWithinCalls_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_bothCorrupt_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_bothCorrupt_dummy_indistinguishableWithin
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.VOPRF.prob_isForgingChal_le,
    Cslib.Crypto.Protocols.UC.VOPRF.prob_zkCollision_le,
    Cslib.Crypto.Protocols.UC.VOPRF.voprfBadGame_corruptServer_succWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_indistinguishableWithin_of_bad_succWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_dummy_indistinguishableWithin_of_badDummy
  ]
  review := .recorded
  reviewNote := "Recorded from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/Security.lean (#18005, #18111). \
    Original local-model concrete security bounds using Identical-Until-Bad (BonehShoup2023 \
    Theorem 4.7, printed p. 136 / PDF p. 152); background references JareckiKiayiasKrawczyk2014, \
    ChaumPedersen1992, FiatShamir1986, and IETF RFC 9497 mode 0x01 are not inspected locally here; \
    kept at .recorded pending independent review."
  scope := "Original concrete call-bounded, pull-based, static-corruption, programmable-RO UC \
    security bounds for verifiable 2HashDH + Fiat–Shamir Chaum–Pedersen DLEQ VOPRF (voprfReal) \
    against key-committed ideal fvoprf (with write-once registerKey) and unified simulator \
    voprfSim, with computationally unbounded local participants. When the server is corrupted \
    ((0 : Fin 2) ∈ C, covering both malicious-server verifiability + obliviousness C = {0} and \
    both-corrupt C = {0, 1}), proves adaptive UC distinguishing advantage at most qChal / M κ \
    (and exact 0 when C = {0, 1}) for any adversary/environment making at most qChal \
    challenge-bearing queries (deliverToClient or hashChal) whenever every group in \
    (gen κ).eval.support has order at least M κ > 0, with zero computational hardness assumptions \
    (backed by exact 1 / q single-query Fiat–Shamir DLEQ soundness prob_isForgingChal_le). Also \
    includes the standalone ≤ |S| / q DLEQ commitment-collision bound prob_zkCollision_le and \
    until-bad Game.IndistinguishableWithin reductions. Computational honest-server DH reductions \
    for VOPRF (C ∈ {∅, {1}}) are out of scope here."
