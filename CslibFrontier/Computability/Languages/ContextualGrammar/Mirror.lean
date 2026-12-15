/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
public import Mathlib.Computability.NFA

/-!
# Contextual language families are closed under mirror image

Figure 2 of [Ehrenfeucht, Păun, and Rozenberg][EhrenfeuchtPaunRozenberg1997] (Theorem 2.3) lists
closure under mirror image for all of `IC`, `EC`, `ICC`, `ECC` and `TC`, calling the first four
"obvious". Reversing the axioms, the selectors and the contexts of a grammar (a context `(u, v)`
becomes `(vᴿ, uᴿ)`) reverses the generated language in either mode
(`Cslib.ContextualGrammar.language_reverse`). This file specializes that construction to the
selector families of the table.

## Main results

* `Cslib.IsContextualLanguage.reverse_withoutChoice`: `IC` and `EC` are closed under mirror image.
* `Cslib.IsContextualLanguage.reverse_arbitraryChoice`: `ICC` and `ECC` are closed under mirror
  image.
* `Cslib.IsContextualLanguage.reverse_regularChoice`: so are `ICC(REG)` and `ECC(REG)`.
-/

public section

namespace Cslib.IsContextualLanguage

variable {T : Type*} {L : _root_.Language T}

/-- **Theorem 2.3, Figure 2, mirror image, columns `IC` and `EC`**
[EhrenfeuchtPaunRozenberg1997]: the mirror image of a contextual language without choice is a
contextual language without choice, in either mode. -/
theorem reverse_withoutChoice {m : ContextualMode} (hL : IsContextualLanguage m (· = ⊤) L) :
    IsContextualLanguage m (· = ⊤) L.reverse :=
  hL.reverse fun S hS => by
    subst hS
    ext w
    exact Iff.rfl

/-- **Theorem 2.3, Figure 2, mirror image, columns `ICC` and `ECC`**
[EhrenfeuchtPaunRozenberg1997]: the mirror image of a contextual language with arbitrary choice
is a contextual language with arbitrary choice, in either mode. -/
theorem reverse_arbitraryChoice {m : ContextualMode}
    (hL : IsContextualLanguage m (fun _ => True) L) :
    IsContextualLanguage m (fun _ => True) L.reverse :=
  hL.reverse fun _ _ => trivial

/-- The mirror image of a contextual language with regular choice (`ICC(REG)`, `ECC(REG)`) is a
contextual language with regular choice, in either mode. -/
theorem reverse_regularChoice {m : ContextualMode}
    (hL : IsContextualLanguage m _root_.Language.IsRegular L) :
    IsContextualLanguage m _root_.Language.IsRegular L.reverse :=
  hL.reverse fun _ hS => hS.reverse

end Cslib.IsContextualLanguage
