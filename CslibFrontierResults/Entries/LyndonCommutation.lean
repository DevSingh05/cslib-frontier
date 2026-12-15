/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Lyndon

/-!
# Collected results: Lyndon's theorems, conjugates, and stars of imprimitive words
-/

register_result "lyndon-commutation-and-conjugates-of-primitive-words" where
  title := "Lyndon's theorems: xy = yz and xy = yx, and primitive words have |w| distinct \
    conjugates"
  topic := "combinatorics on words"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Theorems 2.1, 2.2 and 2.3",
      locator := "Section 2.2, pp. 13–14" }
  ]
  theorems := [
    Cslib.Language.exists_of_append_eq_append,
    Cslib.Language.exists_pow_of_append_comm,
    Cslib.Language.isPrimitive_iff_card_conjugates
  ]
  corollaries := [
    Cslib.Language.card_conjugates_le
  ]
  review := .recorded
  scope := "Theorem 2.1: xy = yz with x ≠ ε gives x = uv, y = (uv)ᵏu, z = vu. Theorem 2.2: \
    xy = yx gives x = wⁱ, y = wʲ; the proof uses strong induction directly on the \
    commutation equation, not Theorem 2.1, and also covers empty words. Theorem 2.3: \
    conjugates are the rotations w.rotate k (k < |w|), and a nonempty w is primitive (not uᵏ \
    with k ≥ 2) iff it has exactly |w| distinct conjugates."

register_result "kleene-star-of-imprimitive-word-not-star-free" where
  title := "If w is not primitive, w* is not star-free"
  topic := "formal languages"
  sources := [
    { paper := MateescuSalomaa1997Intro,
      theorem := "Theorem 2.5 (only if part), via Lemma 2.2 (star-free implies noncounting)",
      locator := "Section 2.3, pp. 16–17" }
  ]
  theorems := [
    Cslib.Language.not_isStarFree_kstar_of_pow,
    Cslib.Language.isPrimitive_of_isStarFree_kstar
  ]
  corollaries := [
    Cslib.Language.mem_kstar_singleton_iff
  ]
  review := .recorded
  scope := "For u ≠ ε and i ≥ 2, the Mathlib Kleene star {uⁱ}∗ is not star-free. As in the \
    Handbook's proof, it violates the noncounting property, using the repository's \
    star-free ⇒ aperiodic theorem (Lemma 2.2). Equivalently, a nonempty w with w* star-free \
    is primitive. The converse (w primitive ⇒ w* star-free, the window argument) is not \
    formalized."
