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
# Collected results: Concrete Gap-CDH / One-More Gap-DH bounds and UC `2HashDH` OPRF / VOPRF security
-/

register_result "one-more-gap-dh-concrete-reduction" where
  title := "Concrete strict oracle-PPT reduction from word-level Gap-CDH to One-More Gap Diffie–Hellman"
  topic := "cryptography"
  original := true
  sources := [
    { paper := KatzLindell2020,
      theorem := "Section 12.4.4 (Gap-CDH and fixed-base DDH oracle O_y; background)",
      locator := "3rd edition, §12.4.4, p. 434" }
  ]
  theorems := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_gapCDHWordGame_le_oneMoreGapDH,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_gapCDHToOneMoreGapDH
  ]
  corollaries := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero_const
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Crypto/Computational/DiffieHellman/OneMoreGapDH.lean \
    (#18016). Registers only the unconditional concrete reduction and strict oracle-PPT witness \
    (asymptotic corollaries resting on the library-novel assumption OneMoreGapDH are omitted from \
    the results inventory per assumptions policy); kept at .recorded pending independent review."
  scope := "Over any DecodablePrimeOrderGroupFamily F and arbitrary setup law \
    setup : ℕ → PMF F.Desc, succProbability_gapCDHWordGame_le_oneMoreGapDH bounds Gap-CDH success \
    by the One-More Gap-DH advantage of the certified uniform strict oracle-PPT reduction \
    gapCDHToOneMoreGapDH (isOraclePPTOn_gapCDHToOneMoreGapDH) plus the exact expected inverse \
    group order from the zero-key guesser oneMoreGapDHGuessZero (oneMoreGapDHAdvantage_guessZero). \
    Asymptotic implications assuming the library-novel assumption F.OneMoreGapDH are omitted."

register_result "uc-2hashdh-oprf-all-corruptions" where
  title := "All-corruption concrete UC security bounds for 2HashDH OPRF in the pull-based \
    programmable-RO UC model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_all_corruptions,
    Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_dummy_all_corruptions
  ]
  review := .recorded
  reviewNote := "Recorded from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/HonestServerReduction.lean (#18016). \
    Original formalization in this library's local pull-based programmable-RO UC model \
    (background: JareckiKiayiasKrawczyk2014, uninspected locally, and Canetti2020); registers the \
    concrete bounds only (omitting the asymptotic corollary over the library-novel assumption \
    OneMoreGapDH); kept at .recorded pending independent review."
  scope := "Original local-model concrete UC security bounds for 2HashDH OPRF (oprfReal vs ideal \
    foprf with black-box simulator compSim (oprfSim F outBits) A, or oprfSim F outBits against the \
    dummy adversary) across all four static corruption sets C ∈ {∅, {0}, {1}, {0, 1}} over any \
    DecodablePrimeOrderGroupFamily F. For any q-query-bounded absorbed execution, bounds \
    real-vs-ideal UC advantage by 0 for corrupted server (0 ∈ C), Gap-CDH success of oprfGapCDHRed \
    + 2 * q / 2 ^ κ for C = ∅, and One-More Gap-DH advantage of oprfOMGapDHRed + q / 2 ^ κ for \
    C = {1}. Stated in this library's pull-based programmable-RO UC word model (no equivalence to \
    ITM UC Canetti2020 or JareckiKiayiasKrawczyk2014 is claimed)."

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
