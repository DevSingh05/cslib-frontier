/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.Web.OVToEditDistance
import CslibFrontier.Computability.Complexity.FineGrained.Web.OVToFrechet

/-!
# Concrete Witnesses for `OV → Edit Distance` and `OV → Discrete Fréchet`

Strict-`module` tests (`0` exported declarations) exercising concrete positive (orthogonal),
negative (non-orthogonal), empty, `d = 0`, rectangular, and ragged instances for:

* `CslibFrontier.Computability.Complexity.FineGrained.Web.EditDistGadgets` and `OVToEditDistance`:
  direct `decide` / `decide +kernel` evaluation of `editDist Costs.unit` on coordinate gadgets,
  vector gadgets, normalized vector gadgets, empty outputs, and nonempty `ovToEditDist` YES/NO
  instances, plus encoding boundary checks.
* `CslibFrontier.Computability.Complexity.FineGrained.Web.FrechetGadgets` and `OVToFrechet`:
  direct `decide` / `decide +kernel` evaluation of the executable bottom-up DP specification
  `discreteFrechetDP pointDistSq` on empty, `d = 0`, `d = 1`, ragged, rectangular, and 2-vector
  orthogonal/non-orthogonal `ovToFrechet` curve pairs, plus encoding boundary checks.
-/

namespace CslibFrontierTests.FineGrained.Web

open Cslib.Complexity Cslib.Algorithms.Lean.EditDistance Turing.MultiTapeTM

/-! ### 1. Concrete `OV → Edit Distance` gadget and reduction witnesses -/

example :
    editDist Costs.unit (EditDistReduction.cgA false) (EditDistReduction.cgB false) = 1 ∧
      editDist Costs.unit (EditDistReduction.cgA false) (EditDistReduction.cgB true) = 1 ∧
      editDist Costs.unit (EditDistReduction.cgA true) (EditDistReduction.cgB false) = 1 ∧
      editDist Costs.unit (EditDistReduction.cgA true) (EditDistReduction.cgB true) = 2 := by
  decide

example :
    editDist Costs.unit (EditDistReduction.vgA [true, false])
        (EditDistReduction.vgB [false, true]) = 2 ∧
      editDist Costs.unit (EditDistReduction.vgA [true, true])
        (EditDistReduction.vgB [true, false]) = 3 := by
  decide

example :
    editDist Costs.unit (EditDistReduction.nvgA 1 [false]) (EditDistReduction.nvgB 1 [true]) = 17 ∧
      editDist Costs.unit (EditDistReduction.nvgA 1 [true]) (EditDistReduction.nvgB 1 [true]) = 18 ∧
      editDist Costs.unit (EditDistReduction.nvgA 1 [false]) (EditDistReduction.dummyB 1) = 18 := by
  decide

example :
    let pEmpty : OVInstance := ⟨[], [[false, false]]⟩
    editDist Costs.unit (EditDistReduction.ovToEditDist pEmpty).fst
        (EditDistReduction.ovToEditDist pEmpty).snd = 1 ∧
      (EditDistReduction.ovToEditDist pEmpty).target = 0 := by
  decide

example :
    let instZero : EditDistInstance (Fin 12) := ⟨[], [], 0⟩
    (encEditDistFin12 instZero).length = 2 ∧
      instZero ∈ EditDistFin12 := by
  intro instZero
  refine ⟨by rw [length_encEditDistFin12_eq]; decide,
    (mem_EditDistFin12_iff instZero).mpr (by decide)⟩

-- Direct kernel `decide +kernel` evaluation of `editDist Costs.unit` on nonempty `ovToEditDist`
-- YES/NO instances (`d = 0`, `d = 1` orthogonal, and `d = 1` non-orthogonal).
example :
    let pDimZero : OVInstance := ⟨[[]], [[]]⟩
    let pYes1 : OVInstance := ⟨[[false]], [[true]]⟩
    let pNo1 : OVInstance := ⟨[[true]], [[true]]⟩
    editDist Costs.unit (EditDistReduction.ovToEditDist pDimZero).fst
        (EditDistReduction.ovToEditDist pDimZero).snd = 6 ∧
      (EditDistReduction.ovToEditDist pDimZero).target = 6 ∧
      editDist Costs.unit (EditDistReduction.ovToEditDist pYes1).fst
        (EditDistReduction.ovToEditDist pYes1).snd = 17 ∧
      (EditDistReduction.ovToEditDist pYes1).target = 17 ∧
      editDist Costs.unit (EditDistReduction.ovToEditDist pNo1).fst
        (EditDistReduction.ovToEditDist pNo1).snd = 18 ∧
      (EditDistReduction.ovToEditDist pNo1).target = 17 := by
  decide +kernel

example :
    let pYes : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, false], [false, true]]⟩
    (EditDistReduction.ovToEditDist pYes).target = 463 := by
  decide

/-! ### 2. Concrete `OV → Discrete Fréchet Distance` DP and reduction witnesses -/

example :
    discreteFrechetDP pointDistSq [] [⟨0, 0⟩] = none ∧
      discreteFrechetDP pointDistSq [⟨0, 0⟩, ⟨3, 4⟩] [⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 4⟩] = some 0 ∧
      discreteFrechetDP pointDistSq [⟨0, 0⟩, ⟨3, 4⟩] [⟨0, 0⟩, ⟨6, 8⟩] = some 25 := by
  decide

example :
    let instZero : FrechetInstance := ⟨[], [], 0⟩
    (encFrechetInstance instZero).length = 2 ∧
      instZero ∉ DiscreteFrechet2D := by
  intro instZero
  refine ⟨by rw [length_encFrechetInstance_eq]; decide,
    fun h => not_walksUnder_nil_left _ _ _ ((mem_DiscreteFrechet2D_iff instZero).mp h)⟩

example :
    let pEmpty : OVInstance := ⟨[], [[false]]⟩
    discreteFrechetDP pointDistSq (FrechetReduction.ovToFrechet pEmpty).fst
      (FrechetReduction.ovToFrechet pEmpty).snd = some 40000 := by
  decide

example :
    (discreteFrechetDP pointDistSq
        (FrechetReduction.vgA [true, false])
        (FrechetReduction.vgBInner [false, true])).any (· ≤ FrechetReduction.thrSq) = true ∧
      (discreteFrechetDP pointDistSq
        (FrechetReduction.vgA [true, false])
        (FrechetReduction.vgBInner [true, true])).any (· ≤ FrechetReduction.thrSq) = false := by
  decide

-- Direct kernel `decide +kernel` evaluation of `discreteFrechetDP pointDistSq` on nonempty
-- `ovToFrechet` YES/NO instances (`d = 0`, `d = 1`, ragged, rectangular, and 2-vector YES/NO).
example :
    let check (p : OVInstance) : Bool :=
      let inst := FrechetReduction.ovToFrechet p
      (discreteFrechetDP pointDistSq inst.fst inst.snd).any (· ≤ inst.thresholdSq)
    let pYes : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, false], [false, true]]⟩
    let pNo : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, true], [true, false]]⟩
    let pEmpty : OVInstance := ⟨[], [[false]]⟩
    let pDimZero : OVInstance := ⟨[[]], [[]]⟩
    let pYes1 : OVInstance := ⟨[[false]], [[true]]⟩
    let pNo1 : OVInstance := ⟨[[true]], [[true]]⟩
    let pRaggedYes : OVInstance := ⟨[[true]], [[false, true]]⟩
    let pRaggedNo : OVInstance := ⟨[[true]], [[true, false]]⟩
    let pRectYes : OVInstance :=
      ⟨[[true, true], [false, true]], [[true, true], [true, true], [true, false]]⟩
    check pYes = true ∧
      check pNo = false ∧
      check pEmpty = false ∧
      check pDimZero = true ∧
      check pYes1 = true ∧
      check pNo1 = false ∧
      check pRaggedYes = true ∧
      check pRaggedNo = false ∧
      check pRectYes = true := by
  decide +kernel

example :
    let pYes : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, false], [false, true]]⟩
    (FrechetReduction.ovToFrechet pYes).fst.length = 29 ∧
      (FrechetReduction.ovToFrechet pYes).snd.length = 65 ∧
      (FrechetReduction.ovToFrechet pYes).thresholdSq = 10000 := by
  decide

end CslibFrontierTests.FineGrained.Web
