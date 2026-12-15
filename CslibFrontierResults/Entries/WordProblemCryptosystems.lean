/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.LanguageTheoretic

/-!
# Word-problem public-key encryption (Wagner–Magyarik, Oleshchuk; surveyed by Niemi)
-/

register_result "word-problem-public-key-encryption" where
  title := "Word-problem public-key encryption: correctness and CPA attacks from decidable \
    word problems"
  topic := "cryptography"
  sources := [
    { paper := Niemi1997, theorem := "Wagner–Magyarik system and Oleshchuk system",
      locator := "Volume II, Chapter 11, Sections 4.1 and 4.6, pp. 511–512 and 515" }
  ]
  theorems := [
    Cslib.Crypto.LanguageTheoretic.thuePKE_correct,
    Cslib.Crypto.LanguageTheoretic.cpaAdvantage_thuePKE_eq_one_of_wordChoiceDecider,
    Cslib.Crypto.LanguageTheoretic.cpaAdvantage_thuePKE_eq_one_of_public_churchRosser
  ]
  corollaries := [
    Cslib.Crypto.LanguageTheoretic.ThueSecretKey.decrypt_of_thueCong,
    Cslib.Crypto.LanguageTheoretic.ThueSecretKey.not_thueCong_public,
    Cslib.Crypto.LanguageTheoretic.thuePKE_randomRewriteWalk_correct,
    Cslib.Crypto.LanguageTheoretic.thueCong_of_mem_support_randomRewriteWalk
  ]
  review := .recorded
  scope := "Bit-by-bit public-key encryption as in the Wagner–Magyarik and Oleshchuk systems: \
    the public key is a Thue system with two inequivalent words, encryption samples a word in \
    the congruence class of the chosen word by random bidirectional rewriting, and the secret \
    key adds rules under which equivalence is decidable while keeping the two words \
    inequivalent. Proves decryption correctness for any sampler that stays in the public class, \
    and that any decider for the public word-choice problem (in particular a length-reducing \
    Church–Rosser public rule set) gives CPA advantage 1. No hardness or security claim is made."
