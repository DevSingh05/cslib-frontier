/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.SubLogLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.ConstantSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SubLogLogSpace
import CslibFrontier.Computability.Kolmogorov.RegularLanguage

/-!
# Regular languages via small space and via Kolmogorov complexity (Calude–Hromkovič)
-/

register_result "sub-log-log-space-is-regular" where
  title := "Space o(log log n) recognizes exactly the regular languages"
  topic := "space complexity"
  sources := [
    { paper := CaludeHromkovic1997,
      theorem := "SPACE(O(1)) = REG and SPACE(o(log log n)) ⊆ REG (remark after Theorem 3.3)",
      locator := "Volume II, Chapter 1, Section 3.1, p. 23" }
  ]
  theorems := [
    Cslib.Complexity.NSPACE_eq_isRegular_of_isLittleO_log_log,
    Cslib.Complexity.DSPACE_eq_isRegular_of_isLittleO_log_log
  ]
  corollaries := []
  review := .recorded
  scope := "For binary languages and the multitape Turing machine model with a read-only input \
    tape, both nondeterministic and deterministic space `s(n) = o(log log n)` (as a real \
    little-o condition) recognize exactly the regular languages. The book states this \
    without proof as a summary of the small-space literature."

register_result "constant-space-turing-machines-are-regular" where
  title := "Constant-space Turing machines recognize exactly the regular languages"
  topic := "space complexity"
  sources := [
    { paper := CaludeHromkovic1997, theorem := "SPACE(O(1)) is the class of regular languages",
      locator := "Volume II, Chapter 1, Section 3.1, p. 23" }
  ]
  theorems := [
    Turing.MultiTapeNTM.isRegular_of_constSpace,
    Turing.MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular
  ]
  corollaries := []
  review := .recorded
  scope := "Every language recognized by a finite-state nondeterministic multitape Turing \
    machine within a constant work-tape bound is regular, and every regular binary language is \
    decided by a deterministic multitape machine in time `n + 1` with zero work-tape space."

register_result "sub-log-log-space-collapses-to-constant" where
  title := "Space bounds o(log log n) collapse to constant space"
  topic := "space complexity"
  sources := [
    { paper := CaludeHromkovic1997,
      theorem := "SPACE(o(log log n)) contains only regular languages",
      locator := "Volume II, Chapter 1, Section 3.1, p. 23" }
  ]
  theorems := [
    Turing.MultiTapeNTM.exists_const_runsInSpace_of_isLittleO_log_log,
    Turing.MultiTapeNTM.isRegular_of_isLittleO_log_log
  ]
  corollaries := []
  review := .recorded
  scope := "A finite-state nondeterministic multitape Turing machine running within \
    work space `o(log log n)` in fact runs within a global constant space bound, hence \
    recognizes a regular language (crossing-sequence argument)."

register_result "kolmogorov-characterization-of-regular-languages" where
  title := "Kolmogorov-complexity characterization of regular languages (Li–Vitányi)"
  topic := "Kolmogorov complexity"
  sources := [
    { paper := CaludeHromkovic1997, theorem := "Theorem 4.6",
      locator := "Volume II, Chapter 1, Section 4.4, p. 45" }
  ]
  theorems := [
    Cslib.Kolmogorov.isRegular_iff_exists_condComplexity_leftQuotientPrefix_le
  ]
  corollaries := [
    Cslib.Kolmogorov.IsRegular.exists_condComplexity_nth_leftQuotient_le
  ]
  review := .recorded
  scope := "A binary language `L` is regular iff the conditional (plain) Kolmogorov complexity \
    of the length-`m` characteristic prefix of each left quotient `x⁻¹L`, given `m`, is bounded \
    by a constant. This is a conditional-complexity form of the book's first criterion \
    `K(χ(n)) ≤ K(string(n)) + c`; the second criterion is not formalized. Also proves the \
    Li–Vitányi incompressibility bound for the `n`-th word of a left quotient of a regular \
    language."
