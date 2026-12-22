/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.ConversionRate
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserChecks
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserChecks16
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The laser-method bound on the rate of `W`, from `W^{⊗ 16}`

This file proves the bound `r(W) ≥ 0.427104` of [Singh][Singh2026WRate], Theorem 5.4,
conditionally on the zero-penalty laser method `LaserMethodZeroPenalty` ([Le Gall][LeGall2014],
Theorem 4.1 with `Γ = 0`), which is **not proved** in the library: for every field `K`,
`0.427104 ≤ r(W)`, where `r` is `mmRate`.

The proof runs Le Gall's recursion ([Le Gall][LeGall2014], §5) on `W^{⊗ 2}, W^{⊗ 4}, W^{⊗ 8}` and
`W^{⊗ 16}` with Hamming-weight levels, with checked rational tables
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.WStateLaserChecks`,
`Cslib.Circuits.Arithmetic.MatrixMultiplication.WStateLaserChecks16`), and applies the laser
method once more to all blocks of `W^{⊗ 16}`. This gives `λ ≤ log₂ V_{9/4}(W^{⊗ 16})` for
`λ = coeffValue wCertTop.val ≥ 15.375744`, hence `3 λ / (9/4) ≤ r(W^{⊗ 48})` and
`r(W) ≥ λ / 36 ≥ 0.427104`, using `ω ≤ 9 / 4` (`omega_le_nine_quarters`).

Unlike the paper, every distribution used is the product-form one (`P = Q` in the notation of
[Le Gall][LeGall2014], §5, Algorithm B), so each application of the laser method has penalty
`Γ = 0`; the paper's general witnesses give `log₂ V ≥ 15.375773`, these give `15.375770`, and
both give `0.427104`.

## Main results

* `levelBound_wLevelData16_of_laserMethodZeroPenalty`: the value bounds on all blocks of
  `W^{⊗ 16}`.
* `leLogValue_tpow_sixteen_wState_of_laserMethodZeroPenalty`:
  `15.375744 ≤ log₂ V_{9/4}(W^{⊗ 16})`.
* `mmRate_wState_ge_of_laserMethodZeroPenalty_sixteen`: `0.427104 ≤ r(W)`.

## References

* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Theorem 5.4
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], Theorem 4.1
  and §5
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

variable {K : Type*} [Field K]

/-- The value bounds on the blocks of `W^{⊗ 2}`, all of which are edges. -/
theorem levelBound_wLevelData2 : LevelBound K 2 wLevelData2 :=
  leLogValue_level_of_edges wLevelData2_edgeOK fun _ _ _ hab hbc h => by omega

/-- **The value bounds on the blocks of `W^{⊗ 16}`**, conditional on the zero-penalty laser
method `LaserMethodZeroPenalty K`, which the library does not prove: three steps of Le Gall's
recursion from `W^{⊗ 2}`. -/
theorem levelBound_wLevelData16_of_laserMethodZeroPenalty (hlaser : LaserMethodZeroPenalty K) :
    LevelBound K 16 wLevelData16 :=
  have h4 : LevelBound K 4 wLevelData4 := leLogValue_level_of_laserMethodZeroPenalty (m := 2)
    hlaser levelBound_wLevelData2 wLevelData4_edgeOK wLevelData4_nodeOK
  have h8 : LevelBound K 8 wLevelData8 := leLogValue_level_of_laserMethodZeroPenalty (m := 4)
    hlaser h4 wLevelData8_edgeOK wLevelData8_nodeOK
  leLogValue_level_of_laserMethodZeroPenalty (m := 8) hlaser h8 wLevelData16_edgeOK
    wLevelData16_nodeOK

/-- The certified value coefficients of `W^{⊗ 16}`. -/
theorem wCertTop_val : wCertTop.val =
    (332062043 / 1000000000000, 13907688158061 / 1000000000000,
      -1016756605038547 / 1000000000000) := by
  decide +kernel

/-- `15.375744 ≤ (a + b log 2 + c log (999/1000)) / log 2` for the certified coefficients of
`W^{⊗ 16}`, from `log 2 < 0.693147181` and `log (999/1000) ≤ -x - x²/2 + x³/(1 - x)` at
`x = 1/1000`. -/
theorem le_coeffValue_wCertTop_val : (15375744 / 1000000 : ℝ) ≤ coeffValue wCertTop.val := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL := Real.log_two_lt_d9
  have hx : |(1 / 1000 : ℝ)| < 1 := by norm_num [abs_of_pos]
  have hs := Real.abs_log_sub_add_sum_range_le hx 2
  norm_num [Finset.sum_range_succ, abs_of_pos] at hs
  have hc : logC ≤ -(1 / 1000 + 1 / 2000000) + 1 / 999000000 := by
    rw [logC_def]
    norm_num
    linarith [(abs_le.mp hs).2]
  rw [wCertTop_val, coeffValue, le_div_iff₀ hl2]
  push_cast
  nlinarith

/-- **The laser bound on the value of `W^{⊗ 16}`** ([Singh][Singh2026WRate], proof of Theorem
5.4), conditional on the zero-penalty laser method `LaserMethodZeroPenalty K`, which the library
does not prove: `15.375744 ≤ log₂ V_{9/4}(W^{⊗ 16})`. -/
theorem leLogValue_tpow_sixteen_wState_of_laserMethodZeroPenalty
    (hlaser : LaserMethodZeroPenalty K) :
    LeLogValue (9 / 4) (tpow 16 (wState K)) (15375744 / 1000000) := by
  have h16 := levelBound_wLevelData16_of_laserMethodZeroPenalty hlaser
  refine (leLogValue_of_nodeCert hlaser (by norm_num) (by norm_num) (tpow 16 (wState K))
    hammingLevel hammingLevel hammingLevel (isTight_tpow_wState K 16) (fun _ _ _ => true)
    wCertTop (fun i j k => wLevelData16.tbl (i, j, k)) (fun s => ?_) (fun s hs _ => h16 s hs)
    wCertTop_valid).mono le_coeffValue_wCertTop_val
  exact ⟨fun h => ⟨val_add_val_add_val_of_levelBlock_tpow_wState_ne_zero h, rfl⟩,
    fun h => levelBlock_tpow_wState_ne_zero K s h.1⟩

/-- `W^{⊗ 16} ⊗ (W^{⊗ 16})^C ⊗ (W^{⊗ 16})^{C²}` is a restriction of `W^{⊗ 48}`, since `W` is
invariant under rotation. -/
private theorem isRestriction_cycSym_tpow_sixteen_wState :
    IsRestriction (cycSym (tpow 16 (wState K))) (tpow 48 (wState K)) := by
  have h32 : IsRestriction (tprod (tpow 16 (wState K)) (tpow 16 (wState K)))
      (tpow 32 (wState K)) := by
    rw [show (32 : ℕ) = 16 + 16 from rfl, tpow_add]; exact isRestriction_of_reindex _ _ _ _
  have h48 : IsRestriction (tprod (tpow 16 (wState K)) (tpow 32 (wState K)))
      (tpow 48 (wState K)) := by
    rw [show (48 : ℕ) = 16 + 32 from rfl, tpow_add]; exact isRestriction_of_reindex _ _ _ _
  rw [cycSym, cycRot_tpow_wState, cycRot_tpow_wState]
  exact ((IsRestriction.refl _).tprod h32).trans h48

/-- **`r(W) ≥ 0.427104` over every field** ([Singh][Singh2026WRate], Theorem 5.4), conditional
on the zero-penalty laser method `LaserMethodZeroPenalty K` ([Le Gall][LeGall2014], Theorem 4.1
with `Γ = 0`), which the library does not prove. The exponent bound `ω ≤ 9 / 4` is the theorem
`omega_le_nine_quarters`; the value bound is
`leLogValue_tpow_sixteen_wState_of_laserMethodZeroPenalty`, and `0.427104 ≤ 15.375744 / 36`. -/
theorem mmRate_wState_ge_of_laserMethodZeroPenalty_sixteen (hlaser : LaserMethodZeroPenalty K) :
    (0.427104 : ℝ) ≤ mmRate (wState K) := by
  have h1 := three_mul_div_le_mmRate_cycSym_of_leLogValue
    (leLogValue_tpow_sixteen_wState_of_laserMethodZeroPenalty hlaser) (omega_le_nine_quarters K)
  have h2 := mmRate_le_mul_of_isRestriction_tpow (by norm_num)
    (isRestriction_cycSym_tpow_sixteen_wState (K := K))
  push_cast at h2
  norm_num at h1 ⊢
  linarith

end Cslib.Circuits.Arithmetic.MatrixMultiplication
