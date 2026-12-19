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
  direct `decide` evaluation of `editDist Costs.unit` on coordinate gadgets, vector gadgets, and
  empty outputs, plus concrete YES/NO membership and encoding boundary checks for `ovToEditDist`.
* `CslibFrontier.Computability.Complexity.FineGrained.Web.FrechetGadgets` and `OVToFrechet`:
  direct `decide` evaluation of the `O(|P| · |Q|)` bottom-up DP `discreteFrechetDP pointDistSq` on
  both orthogonal and non-orthogonal `ovToFrechet` curve pairs, plus encoding boundary checks.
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

example :
    let pYes : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, false], [false, true]]⟩
    let pNo : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, true], [true, false]]⟩
    let pEmpty : OVInstance := ⟨[], [[false]]⟩
    let pDimZero : OVInstance := ⟨[[]], [[]]⟩
    let pRaggedYes : OVInstance := ⟨[[true]], [[false, true]]⟩
    let pRaggedNo : OVInstance := ⟨[[true]], [[true, false]]⟩
    let pRectYes : OVInstance :=
      ⟨[[true, true], [false, true]], [[true, true], [true, true], [true, false]]⟩
    EditDistReduction.ovToEditDist pYes ∈ EditDistFin12 ∧
      EditDistReduction.ovToEditDist pNo ∉ EditDistFin12 ∧
      EditDistReduction.ovToEditDist pEmpty ∉ EditDistFin12 ∧
      EditDistReduction.ovToEditDist pDimZero ∈ EditDistFin12 ∧
      EditDistReduction.ovToEditDist pRaggedYes ∈ EditDistFin12 ∧
      EditDistReduction.ovToEditDist pRaggedNo ∉ EditDistFin12 ∧
      EditDistReduction.ovToEditDist pRectYes ∈ EditDistFin12 := by
  intro pYes pNo pEmpty pDimZero pRaggedYes pRaggedNo pRectYes
  refine ⟨(EditDistReduction.ovToEditDist_mem_EditDistFin12_iff pYes).mpr (by decide),
    fun h => absurd ((EditDistReduction.ovToEditDist_mem_EditDistFin12_iff pNo).mp h) (by decide),
    fun h => absurd ((EditDistReduction.ovToEditDist_mem_EditDistFin12_iff pEmpty).mp h)
      (by decide),
    (EditDistReduction.ovToEditDist_mem_EditDistFin12_iff pDimZero).mpr (by decide),
    (EditDistReduction.ovToEditDist_mem_EditDistFin12_iff pRaggedYes).mpr (by decide),
    fun h => absurd ((EditDistReduction.ovToEditDist_mem_EditDistFin12_iff pRaggedNo).mp h)
      (by decide),
    (EditDistReduction.ovToEditDist_mem_EditDistFin12_iff pRectYes).mpr (by decide)⟩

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
    (encFrechetInstance instZero).length = 3 ∧
      instZero ∉ DiscreteFrechet2D := by
  intro instZero
  refine ⟨by rw [length_encFrechetInstance_eq]; decide, fun h => by cases h⟩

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

example :
    let pYes : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, false], [false, true]]⟩
    let pNo : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, true], [true, false]]⟩
    let pEmpty : OVInstance := ⟨[], [[false]]⟩
    let pDimZero : OVInstance := ⟨[[]], [[]]⟩
    let pRaggedYes : OVInstance := ⟨[[true]], [[false, true]]⟩
    let pRaggedNo : OVInstance := ⟨[[true]], [[true, false]]⟩
    let pRectYes : OVInstance :=
      ⟨[[true, true], [false, true]], [[true, true], [true, true], [true, false]]⟩
    FrechetReduction.ovToFrechet pYes ∈ DiscreteFrechet2D ∧
      FrechetReduction.ovToFrechet pNo ∉ DiscreteFrechet2D ∧
      FrechetReduction.ovToFrechet pEmpty ∉ DiscreteFrechet2D ∧
      FrechetReduction.ovToFrechet pDimZero ∈ DiscreteFrechet2D ∧
      FrechetReduction.ovToFrechet pRaggedYes ∈ DiscreteFrechet2D ∧
      FrechetReduction.ovToFrechet pRaggedNo ∉ DiscreteFrechet2D ∧
      FrechetReduction.ovToFrechet pRectYes ∈ DiscreteFrechet2D := by
  intro pYes pNo pEmpty pDimZero pRaggedYes pRaggedNo pRectYes
  refine ⟨(FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff pYes).mpr (by decide),
    fun h => absurd ((FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff pNo).mp h) (by decide),
    fun h => absurd ((FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff pEmpty).mp h)
      (by decide),
    (FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff pDimZero).mpr (by decide),
    (FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff pRaggedYes).mpr (by decide),
    fun h => absurd ((FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff pRaggedNo).mp h)
      (by decide),
    (FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff pRectYes).mpr (by decide)⟩

example :
    let pYes : OVInstance :=
      ⟨[[true, true], [true, false]], [[true, false], [false, true]]⟩
    (FrechetReduction.ovToFrechet pYes).fst.length = 29 ∧
      (FrechetReduction.ovToFrechet pYes).snd.length = 65 ∧
      (FrechetReduction.ovToFrechet pYes).thresholdSq = 10000 := by
  decide

end CslibFrontierTests.FineGrained.Web
