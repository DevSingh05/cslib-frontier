/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.Web.EditDistGadgets
import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching
import CslibFrontier.Computability.Complexity.FineGrained.LCSHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal Vectors hardness of unit-cost Edit Distance (`OV → Edit Distance`)

This module is an original 12-symbol gadget formalization (inspired by
[Backurs and Indyk][BackursIndyk2015]) reducing Orthogonal Vectors (`Cslib.Complexity.OV`) to
unit-cost Levenshtein edit distance (`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`) over
`Fin 12`, together with a `MultiTapeTM` `ComputableInOWithOutput` time bound, unconditional
subquadratic algorithmic transfer, conditional moderate-dimension `OVH` lower bounds, and a
`Basis.additive` word-RAM transducer lift.

The coordinate, vector, and normalized gadgets (`cgA`, `cgB`, `vgA`, `vgB`, `nvgA`, `nvgB`,
`dummyB`, `padBlock`, `wrapBlock`) and the guard-filtering lemmas are defined in
`CslibFrontier.Computability.Complexity.FineGrained.Web.EditDistGadgets`.

## Main definitions

* `Cslib.Complexity.EditDistReduction.ovToEditDist`: linear-size combinatorial reduction from
  `OVInstance` to `EditDistInstance (Fin 12)`.

## Main results

* `Cslib.Complexity.EditDistReduction.ovToEditDist_iff`:
  `editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd ≤ (ovToEditDist p).target ↔ p ∈ OV`
  for every `p : OVInstance` (including empty, rectangular, ragged, and `d = 0` instances).
* `Cslib.Complexity.EditDistReduction.ovToEditDist_fst_length_le`,
  `ovToEditDist_snd_length_le`, `length_encEditDistFin12_ovToEditDist_le`: explicit linear output
  and encoded-length bounds in `(|p.left| + |p.right| + 1) * (OV.dim p + 1)`.
* `Cslib.Complexity.OV.exists_computableInO_ovToEditDist`: `MultiTapeTM` time and space
  `O((|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E)`.
* `Cslib.Complexity.DecidableInTimeO.decidableInTimeO_OV_of_editDistFin12`: unconditional
  subquadratic algorithmic transfer to `OV`.
* `Cslib.Complexity.not_decidableInTimeO_editDistFin12_of_OVH`,
  `Cslib.Complexity.not_decidableInTimeO_editDistFin12_size_of_OVH`: conditional `OVH` lower
  bounds in encoding-length and string-length parameterizations.
* `Cslib.Complexity.OV.exists_computesListInTime_ovToEditDist`: fixed `Basis.additive` word-RAM
  transducer at logarithmic word size.

## Scope and hypothesis status

This is an original formalization motivated by [BackursIndyk2015] rather than a line-by-line
reproduction of the paper's constant-size binary/7-symbol gadgetry. All hardness statements are
scoped to the fixed 12-symbol alphabet `Fin 12` (which lifts directly to any alphabet of size
`≥ 12`) and use moderate-dimension `OVH` (`Cslib.Complexity.OVH`, [Williams2005]) directly, because
fixed-width `SETH` is refuted on the repository's native machines
(`Cslib.Complexity.CountingNativeEndpoint.not_SETH`). `decidableInTimeO_OV_of_editDistFin12` is
unconditional.

## References

* [A. Backurs and P. Indyk, *Edit Distance Cannot Be Computed in Strongly Subquadratic Time
  (unless SETH is false)*][BackursIndyk2015]
* [R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its
  implications*][Williams2005]
-/

public section

namespace Cslib.Complexity

open Cslib.Algorithms.Lean.EditDistance Turing.MultiTapeTM
open scoped List

namespace EditDistReduction

/-! ### 1. Outer alignment `ovToEditDist` and completeness -/

private def rightBlocks (p : OVInstance) : List (List (Fin 12)) :=
  let d := OV.dim p
  List.replicate (p.left.length - 1) (dummyB d) ++
    p.right.map (nvgB d) ++
    List.replicate (p.left.length - 1) (dummyB d)

private def targetEditDist (nA nB d : ℕ) : ℕ :=
  (7 * (nA + nB - 2) + nA) * vecLen d - 1

/-- Linear-size combinatorial reduction from `OV` to unit-cost Levenshtein edit distance over
`Fin 12`. Empty instances map to `([0], [1], 0)` (edit distance `1 > 0`). -/
@[expose] def ovToEditDist (p : OVInstance) : EditDistInstance (Fin 12) :=
  if p.left.isEmpty || p.right.isEmpty then
    ⟨[0], [1], 0⟩
  else
    let d := OV.dim p
    let P := p.left.length + p.right.length - 2
    let pads := (List.replicate P (padBlock d)).flatten
    let rBlocks := List.replicate (p.left.length - 1) (dummyB d) ++
      p.right.map (nvgB d) ++ List.replicate (p.left.length - 1) (dummyB d)
    { fst := pads ++ p.left.flatMap (fun a => wrapBlock d (nvgA d a)) ++ pads ++
        List.replicate (vecLen d) 5
      snd := rBlocks.flatMap (wrapBlock d) ++ List.replicate (vecLen d) 5
      target := (7 * P + p.left.length) * vecLen d - 1 }

/-- Explicit unfolding of `ovToEditDist` on empty instances. -/
theorem ovToEditDist_of_empty {p : OVInstance} (h : p.left = [] ∨ p.right = []) :
    ovToEditDist p = ⟨[0], [1], 0⟩ := by
  have he : (p.left.isEmpty || p.right.isEmpty) = true := by
    rcases h with h | h <;> simp [h]
  simp [ovToEditDist, he]

private theorem rightBlocks_length {p : OVInstance} (hA : p.left ≠ []) (hB : p.right ≠ []) :
    (rightBlocks p).length = (p.left.length + p.right.length - 2) + p.left.length := by
  have hnA : 1 ≤ p.left.length := List.length_pos_of_ne_nil hA
  have hnB : 1 ≤ p.right.length := List.length_pos_of_ne_nil hB
  simp only [rightBlocks, List.length_append, List.length_replicate, List.length_map]
  omega

private theorem mem_rightBlocks_length {p : OVInstance} {B : List (Fin 12)}
    (hB : B ∈ rightBlocks p) : B.length = vecLen (OV.dim p) := by
  simp only [rightBlocks, List.mem_append, List.mem_replicate, List.mem_map] at hB
  rcases hB with (⟨_, rfl⟩ | ⟨v, _, rfl⟩) | ⟨_, rfl⟩
  · exact dummyB_length _
  · exact nvgB_length _ _
  · exact dummyB_length _

private theorem editDist_pad_wrap (d : ℕ) {B : List (Fin 12)} (hB : B.length = vecLen d) :
    editDist Costs.unit (padBlock d) (wrapBlock d B) ≤ 3 * vecLen d := by
  have h1 := editDist_append_le Costs.unit (List.replicate (vecLen d) (5 : Fin 12))
    (List.replicate (3 * vecLen d) 9) (List.replicate (vecLen d) 5)
    (List.replicate (vecLen d) 10 ++ B ++ List.replicate (vecLen d) 11)
  have h2 := editDist_unit_le_max_length (List.replicate (3 * vecLen d) (9 : Fin 12))
    (List.replicate (vecLen d) 10 ++ B ++ List.replicate (vecLen d) 11)
  rw [editDist_unit_self] at h1
  simp only [List.length_append, List.length_replicate, hB] at h2
  simpa only [padBlock, wrapBlock, List.append_assoc] using h1.trans (by omega)

private theorem editDist_wrap_wrap (d : ℕ) (A B : List (Fin 12)) :
    editDist Costs.unit (wrapBlock d A) (wrapBlock d B) ≤ editDist Costs.unit A B := by
  set pre := List.replicate (vecLen d) (5 : Fin 12) ++ List.replicate (vecLen d) 10
  set suf := List.replicate (vecLen d) (11 : Fin 12)
  have h1 := editDist_append_le Costs.unit (pre ++ A) suf (pre ++ B) suf
  have h2 := editDist_append_le Costs.unit pre A pre B
  rw [editDist_unit_self] at h1 h2
  change editDist Costs.unit (pre ++ A ++ suf) (pre ++ B ++ suf) ≤ editDist Costs.unit A B
  omega

private theorem editDist_flatMap_pad_le (d : ℕ) (Bs : List (List (Fin 12)))
    (hBs : ∀ B ∈ Bs, B.length = vecLen d) :
    editDist Costs.unit (List.replicate Bs.length (padBlock d)).flatten (Bs.flatMap (wrapBlock d)) ≤
      3 * Bs.length * vecLen d := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    have h1 := editDist_append_le Costs.unit (padBlock d)
      (List.replicate Bs.length (padBlock d)).flatten (wrapBlock d B) (Bs.flatMap (wrapBlock d))
    have hhead := editDist_pad_wrap d (hBs B List.mem_cons_self)
    have hih := ih fun B' hB' => hBs B' (List.mem_cons_of_mem B hB')
    simp only [List.length_cons, List.replicate_succ, List.flatten_cons, List.flatMap_cons] at h1 ⊢
    nlinarith

private theorem editDist_flatMap_wrap_le (d : ℕ) (As Bs : List (List (Fin 12)))
    (hlen : As.length = Bs.length)
    (hA : ∀ A ∈ As, A.length = vecLen d) (hB : ∀ B ∈ Bs, B.length = vecLen d) :
    editDist Costs.unit (As.flatMap (wrapBlock d)) (Bs.flatMap (wrapBlock d)) ≤
      As.length * vecLen d := by
  induction As generalizing Bs with
  | nil => cases Bs <;> simp_all
  | cons A As ih =>
    cases Bs with
    | nil => simp at hlen
    | cons B Bs =>
      have h1 := editDist_append_le Costs.unit (wrapBlock d A) (As.flatMap (wrapBlock d))
        (wrapBlock d B) (Bs.flatMap (wrapBlock d))
      have hhead := (editDist_wrap_wrap d A B).trans (editDist_unit_le_max_length A B)
      rw [hA A List.mem_cons_self, hB B List.mem_cons_self, max_self] at hhead
      have htail := ih Bs (by simpa using hlen) (fun x hx => hA x (List.mem_cons_of_mem A hx))
        (fun x hx => hB x (List.mem_cons_of_mem B hx))
      simp only [List.flatMap_cons, List.length_cons] at h1 ⊢
      nlinarith

private theorem editDist_flatMap_wrap_hit (d : ℕ) (As Bs : List (List (Fin 12)))
    (hlen : As.length = Bs.length)
    (hA : ∀ A ∈ As, A.length = vecLen d) (hB : ∀ B ∈ Bs, B.length = vecLen d)
    {i : ℕ} (hi : i < As.length)
    (hhit : editDist Costs.unit As[i] (Bs[i]'(hlen ▸ hi)) ≤ vecLen d - 1) :
    editDist Costs.unit (As.flatMap (wrapBlock d)) (Bs.flatMap (wrapBlock d)) ≤
      As.length * vecLen d - 1 := by
  induction As generalizing Bs i with
  | nil => simp at hi
  | cons A As ih =>
    cases Bs with
    | nil => simp at hlen
    | cons B Bs =>
      have h1 := editDist_append_le Costs.unit (wrapBlock d A) (As.flatMap (wrapBlock d))
        (wrapBlock d B) (Bs.flatMap (wrapBlock d))
      have hmul : (As.length + 1) * vecLen d = As.length * vecLen d + vecLen d := by ring
      have hA' : ∀ x ∈ As, x.length = vecLen d := fun x hx => hA x (List.mem_cons_of_mem A hx)
      have hB' : ∀ x ∈ Bs, x.length = vecLen d := fun x hx => hB x (List.mem_cons_of_mem B hx)
      cases i with
      | zero =>
        have hhead := (editDist_wrap_wrap d A B).trans hhit
        have htail := editDist_flatMap_wrap_le d As Bs (by simpa using hlen) hA' hB'
        have hvpos : 1 ≤ vecLen d := by simp only [vecLen]; omega
        simp only [List.flatMap_cons, List.length_cons] at h1 ⊢
        omega
      | succ i =>
        have hhead := (editDist_wrap_wrap d A B).trans (editDist_unit_le_max_length A B)
        rw [hA A List.mem_cons_self, hB B List.mem_cons_self, max_self] at hhead
        have htail := ih Bs (by simpa using hlen) hA' hB' (by simpa using hi) hhit
        have hvpos : 1 ≤ As.length * vecLen d :=
          Nat.mul_pos (by simp only [List.length_cons] at hi; omega) (by simp [vecLen])
        simp only [List.flatMap_cons, List.length_cons] at h1 ⊢
        omega

private theorem editDist_del_pads (d k : ℕ) :
    editDist Costs.unit (List.replicate k (padBlock d)).flatten [] = 4 * k * vecLen d := by
  rw [editDist_unit_nil_right, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, padBlock_length]
  ring

private theorem editDist_midX_le {p : OVInstance} {i j : ℕ} (hi : i < p.left.length)
    (hj : j < p.right.length) (horth : OV.Orthogonal p.left[i] p.right[j]) :
    let d := OV.dim p
    let P := p.left.length + p.right.length - 2
    let s := (p.right.length - 1 - j) + i
    editDist Costs.unit
      ((List.replicate (P - s) (padBlock d)).flatten ++
        p.left.flatMap (fun a => wrapBlock d (nvgA d a)) ++
        (List.replicate s (padBlock d)).flatten)
      ((rightBlocks p).flatMap (wrapBlock d)) ≤
      3 * P * vecLen d + p.left.length * vecLen d - 1 := by
  intro d P s
  set Bs := rightBlocks p
  have hBs_len : Bs.length = P + p.left.length :=
    rightBlocks_length (List.ne_nil_of_length_pos (by omega)) (List.ne_nil_of_length_pos (by omega))
  set B₁ := Bs.take (P - s)
  set B₂ := (Bs.drop (P - s)).take p.left.length
  set B₃ := Bs.drop (P - s + p.left.length)
  have hBs_eq : Bs = B₁ ++ B₂ ++ B₃ := by
    simp only [B₁, B₂, B₃, List.append_assoc, ← List.drop_drop, List.take_append_drop]
  have hB₂_hit : B₂[i]'(by simp [B₂]; omega) = nvgB d p.right[j] := by
    simp only [B₂, List.getElem_take, List.getElem_drop, Bs, rightBlocks,
      show P - s + i = (p.left.length - 1) + j by omega, List.append_assoc]
    rw [List.getElem_append_right (by rw [List.length_replicate]; omega),
      List.getElem_append_left (by simp only [List.length_replicate, List.length_map]; omega)]
    simp [d]
  have h1 := editDist_flatMap_pad_le d B₁ fun B h => mem_rightBlocks_length (List.mem_of_mem_take h)
  have h3 := editDist_flatMap_pad_le d B₃ fun B h => mem_rightBlocks_length (List.mem_of_mem_drop h)
  have h2 := editDist_flatMap_wrap_hit d (p.left.map (nvgA d)) B₂ (by simp [B₂]; omega)
    (fun _ h => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp h; exact nvgA_length d u)
    (fun B h => mem_rightBlocks_length (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    (i := i) (by simp [hi]) (by
      simpa only [List.getElem_map, hB₂_hit] using
        editDist_nvg_le_of_orthogonal (OV.length_le_dim_of_mem_left (List.getElem_mem hi)) horth)
  rw [show B₁.length = P - s by rw [List.length_take]; omega] at h1
  rw [show B₃.length = s by rw [List.length_drop]; omega] at h3
  simp only [List.length_map, List.flatMap_map] at h2
  set L1 := (List.replicate (P - s) (padBlock d)).flatten
  set L2 := p.left.flatMap (fun a => wrapBlock d (nvgA d a))
  set L3 := (List.replicate s (padBlock d)).flatten
  rw [hBs_eq, List.flatMap_append, List.flatMap_append]
  have ha := editDist_append_le Costs.unit (L1 ++ L2) L3
    (B₁.flatMap (wrapBlock d) ++ B₂.flatMap (wrapBlock d)) (B₃.flatMap (wrapBlock d))
  have hb := editDist_append_le Costs.unit L1 L2
    (B₁.flatMap (wrapBlock d)) (B₂.flatMap (wrapBlock d))
  have hpos : 1 ≤ p.left.length * vecLen d := Nat.mul_pos (by omega) (by simp [vecLen])
  have h3P : 3 * (P - s) * vecLen d + 3 * s * vecLen d = 3 * P * vecLen d := by
    rw [← Nat.add_mul, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

/-- Completeness of `ovToEditDist`: an orthogonal pair achieves edit distance `≤ target`. -/
theorem ovToEditDist_completeness {p : OVInstance} (hp : p ∈ OV) :
    editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd ≤ (ovToEditDist p).target := by
  obtain ⟨a, ha, b, hb, horth⟩ := hp
  have hne : (p.left.isEmpty || p.right.isEmpty) = false := by
    simp [List.ne_nil_of_mem ha, List.ne_nil_of_mem hb]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  set d := OV.dim p
  set P := p.left.length + p.right.length - 2
  set s := (p.right.length - 1 - j) + i
  have hmid := editDist_midX_le hi hj horth
  set padS := (List.replicate s (padBlock d)).flatten
  set padR := (List.replicate (P - s) (padBlock d)).flatten
  set midX := padR ++ p.left.flatMap (fun a => wrapBlock d (nvgA d a)) ++ padS
  set rB := (rightBlocks p).flatMap (wrapBlock d)
  simp only [ovToEditDist, hne, Bool.false_eq_true, ↓reduceIte]
  rw [show (List.replicate P (padBlock d)).flatten ++
        p.left.flatMap (fun a => wrapBlock d (nvgA d a)) ++
        (List.replicate P (padBlock d)).flatten ++ List.replicate (vecLen d) 5 =
      padS ++ midX ++ padR ++ List.replicate (vecLen d) 5 by
        rw [show (List.replicate P (padBlock d)).flatten = padS ++ padR by
          rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega)]]
        simp only [midX, List.append_assoc]]
  have he1 := editDist_append_le Costs.unit (padS ++ midX ++ padR) (List.replicate (vecLen d) 5)
    rB (List.replicate (vecLen d) 5)
  have he2 := editDist_append_le Costs.unit (padS ++ midX) padR rB []
  have he3 := editDist_append_le Costs.unit padS midX [] rB
  rw [editDist_unit_self] at he1
  rw [List.append_nil, editDist_del_pads] at he2
  rw [List.nil_append, editDist_del_pads] at he3
  have h4P : 4 * s * vecLen d + 4 * (P - s) * vecLen d = 4 * P * vecLen d := by
    rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h7P : (7 * P + p.left.length) * vecLen d =
      4 * P * vecLen d + (3 * P * vecLen d + p.left.length * vecLen d) := by ring
  have hpos : 1 ≤ 3 * P * vecLen d + p.left.length * vecLen d :=
    Nat.le_trans (Nat.mul_pos (by omega) (by simp [vecLen])) (Nat.le_add_left _ _)
  dsimp only [midX, rB, rightBlocks, padS, padR, P, s, d] at hmid he1 he2 he3 h4P h7P hpos ⊢
  omega

/-! ### 2. Soundness and exact equivalence -/

private theorem nvgA_no_outer (d : ℕ) (u : List Bool) {c : Fin 12} (hc : c ∈ nvgA d u) :
    c ≠ 5 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 11 := by
  simp only [nvgA, List.mem_append, List.mem_replicate] at hc
  rcases hc with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | h) | ⟨_, rfl⟩
  · decide
  · decide
  · rcases vgA_mem_vals _ h with rfl | rfl | rfl <;> decide
  · decide

private theorem rightBlock_no_outer {p : OVInstance} {B : List (Fin 12)} (hB : B ∈ rightBlocks p)
    {c : Fin 12} (hc : c ∈ B) : c ≠ 5 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 11 := by
  simp only [rightBlocks, List.mem_append, List.mem_replicate, List.mem_map] at hB
  rcases hB with (⟨_, rfl⟩ | ⟨v, _, rfl⟩) | ⟨_, rfl⟩
  · have h6 : c = 6 := List.eq_of_mem_replicate hc
    subst h6
    decide
  · simp only [nvgB, List.mem_append, List.mem_replicate] at hc
    rcases hc with ((⟨_, rfl⟩ | h) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · decide
    · rcases vgB_mem_vals _ h with rfl | rfl | rfl | rfl <;> decide
    · decide
    · decide
  · have h6 : c = 6 := List.eq_of_mem_replicate hc
    subst h6
    decide

private theorem script_wrapInner_lower {p : OVInstance} (hno : p ∉ OV) {a : List Bool}
    (ha : a ∈ p.left) {t : EditScript (Fin 12)} {l r : List (Fin 12)}
    (hsrc : t.src = List.replicate (vecLen (OV.dim p)) 10 ++ nvgA (OV.dim p) a ++
      List.replicate (vecLen (OV.dim p)) 11)
    (htgt : l ++ t.tgt ++ r =
      (rightBlocks p).flatMap (wrapBlock (OV.dim p)) ++ List.replicate (vecLen (OV.dim p)) 5) :
    vecLen (OV.dim p) ≤ t.cost Costs.unit + t.tgt.count 5 := by
  set d := OV.dim p
  by_cases h5 : vecLen d ≤ t.tgt.count 5
  · omega
  · set Ws := (rightBlocks p).map fun B =>
      List.replicate (vecLen d) (10 : Fin 12) ++ B ++ List.replicate (vecLen d) 11
    have hflat : (rightBlocks p).flatMap (wrapBlock d) =
        Ws.flatMap fun W => List.replicate (vecLen d) 5 ++ W := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun B _ => by simp [wrapBlock, List.append_assoc]
    rw [hflat] at htgt
    have hno5 : ∀ W ∈ Ws, (5 : Fin 12) ∉ W := fun W hW hmem => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hW
      simp only [List.mem_append, List.mem_replicate] at hmem
      rcases hmem with (⟨_, h⟩ | h) | ⟨_, h⟩ <;>
        first | exact absurd h (by decide) | exact (rightBlock_no_outer hB h).1 rfl
    have hsrc5 : t.src.filter (· ≠ 5) = t.src := List.filter_eq_self.mpr fun c hc => by
      rw [hsrc] at hc
      simp only [decide_eq_true_eq, List.mem_append, List.mem_replicate] at hc ⊢
      rcases hc with (⟨_, rfl⟩ | h) | ⟨_, rfl⟩ <;> first | decide | exact (nvgA_no_outer d a h).1
    have hfilt :=
      (editDist_unit_filter_le (· ≠ 5) t.src t.tgt).trans (editDist_le_cost Costs.unit t)
    rw [hsrc5] at hfilt
    have hneed (c : Fin 12) (hc : vecLen d ≤ t.src.count c) (hnot : c ∉ t.tgt.filter (· ≠ 5)) :
        vecLen d ≤ t.cost Costs.unit + t.tgt.count 5 := by
      have hsub := count_sub_le_editDist_unit c t.src (t.tgt.filter (· ≠ 5))
      rw [List.count_eq_zero.mpr hnot] at hsub
      omega
    have hc10 : vecLen d ≤ t.src.count 10 := by
      rw [hsrc, List.count_append, List.count_append, List.count_replicate_self]
      omega
    have hc11 : vecLen d ≤ t.src.count 11 := by
      rw [hsrc, List.count_append, List.count_replicate_self]
      omega
    rcases infix_sep_flatMap (5 : Fin 12) (vecLen d) Ws hno5 htgt (by omega) with
      hnil | ⟨W, hW, _, _, hZ'⟩
    · exact hneed 10 hc10 (by rw [hnil]; simp)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hW
      by_cases h10 : (10 : Fin 12) ∈ t.tgt.filter (· ≠ 5)
      · by_cases h11 : (11 : Fin 12) ∈ t.tgt.filter (· ≠ 5)
        · have hB_eq := filter_infix_of_both_guards (10 : Fin 12) 11 (vecLen d) (by decide)
            (fun h => (rightBlock_no_outer hB h).2.2.1 rfl)
            (fun h => (rightBlock_no_outer hB h).2.2.2 rfl) hZ' h10 h11
          have hA_eq := filter_eq_of_replicate_wrap (l := []) (r := [])
            (fun h => (nvgA_no_outer d a h).2.2.1 rfl) (fun h => (nvgA_no_outer d a h).2.2.2 rfl)
            (by simpa only [List.nil_append, List.append_nil] using hsrc) (by simp) (by simp)
          have hle := (editDist_unit_filter_le (fun c : Fin 12 => decide (c ≠ 10 ∧ c ≠ 11))
            t.src (t.tgt.filter (· ≠ 5))).trans hfilt
          rw [hA_eq, hB_eq] at hle
          have hB_lb : vecLen d ≤ editDist Costs.unit (nvgA d a) B := by
            simp only [rightBlocks, List.mem_append, List.mem_replicate, List.mem_map] at hB
            rcases hB with (⟨_, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨_, rfl⟩
            · rw [editDist_nvg_dummy]
            · exact editDist_nvg_ge_of_not_orthogonal (OV.length_le_dim_of_mem_left ha)
                fun horth => hno ⟨a, ha, v, hv, horth⟩
            · rw [editDist_nvg_dummy]
          omega
        · exact hneed 11 hc11 h11
      · exact hneed 10 hc10 h10

private theorem rep_count_le_cost {c : Fin 12} {m : ℕ} {s : EditScript (Fin 12)}
    (h : s.src = List.replicate m c) : m ≤ s.cost Costs.unit + s.tgt.count c := by
  have := (count_sub_le_editDist_unit c s.src s.tgt).trans (editDist_le_cost Costs.unit s)
  rw [h, List.count_replicate_self] at this
  omega

private theorem script_pads_lower {d k : ℕ} {s : EditScript (Fin 12)}
    (hsrc : s.src = (List.replicate k (padBlock d)).flatten) (hno9 : (9 : Fin 12) ∉ s.tgt) :
    4 * k * vecLen d ≤ s.cost Costs.unit + s.tgt.count 5 := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons] at hsrc
    obtain ⟨s₁, s₂, -, hs₁_src, hs₂_src, hstgt, hscost⟩ := s.exists_split_src Costs.unit hsrc
    have hno9₁ : (9 : Fin 12) ∉ s₁.tgt := fun h => hno9 (hstgt ▸ List.mem_append_left _ h)
    have hno9₂ : (9 : Fin 12) ∉ s₂.tgt := fun h => hno9 (hstgt ▸ List.mem_append_right _ h)
    obtain ⟨t₁, t₂, -, ht₁_src, ht₂_src, httgt, htcost⟩ := s₁.exists_split_src Costs.unit hs₁_src
    have h5 := rep_count_le_cost ht₁_src
    have h9 := rep_count_le_cost ht₂_src
    rw [List.count_eq_zero.mpr (fun h => hno9₁ (httgt ▸ List.mem_append_right _ h))] at h9
    have hih := ih hs₂_src hno9₂
    have hcnt : s.tgt.count 5 = t₁.tgt.count 5 + t₂.tgt.count 5 + s₂.tgt.count 5 := by
      rw [← hstgt, ← httgt, List.count_append, List.count_append]
    have h4 : 4 * (k + 1) * vecLen d = 4 * vecLen d + 4 * k * vecLen d := by ring
    omega

private theorem script_leftBlocks_lower {p : OVInstance} (hno : p ∉ OV)
    (as : List (List Bool)) (has : ∀ a ∈ as, a ∈ p.left) {s : EditScript (Fin 12)}
    {l r : List (Fin 12)}
    (hsrc : s.src = as.flatMap (fun a => wrapBlock (OV.dim p) (nvgA (OV.dim p) a)))
    (htgt : l ++ s.tgt ++ r =
      (rightBlocks p).flatMap (wrapBlock (OV.dim p)) ++ List.replicate (vecLen (OV.dim p)) 5) :
    2 * as.length * vecLen (OV.dim p) ≤ s.cost Costs.unit + s.tgt.count 5 := by
  induction as generalizing s l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨s₁, s₂, -, hs₁, hs₂, ht, hc⟩ := s.exists_split_src Costs.unit hsrc
    obtain ⟨t₁, t₂, -, ht₁, ht₂, htt, htc⟩ :=
      s₁.exists_split_src Costs.unit (by simpa only [wrapBlock, List.append_assoc] using hs₁)
    have h5 := rep_count_le_cost ht₁
    have hinner := script_wrapInner_lower hno (has a List.mem_cons_self)
      (by simpa only [List.append_assoc] using ht₂) (l := l ++ t₁.tgt) (r := s₂.tgt ++ r)
      (by simpa only [← ht, ← htt, List.append_assoc] using htgt)
    have hih := ih (fun a' h => has a' (List.mem_cons_of_mem a h)) hs₂
      (l := l ++ s₁.tgt) (by simpa only [← ht, List.append_assoc] using htgt)
    simp only [← ht, ← htt, List.count_append, List.length_cons, Nat.mul_add, Nat.add_mul]
    omega

private theorem count_five_flatMap_wrapBlock (d : ℕ) (Bs : List (List (Fin 12)))
    (hBs : ∀ B ∈ Bs, (5 : Fin 12) ∉ B) :
    (Bs.flatMap (wrapBlock d)).count 5 = Bs.length * vecLen d := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    rw [List.flatMap_cons, List.count_append, List.length_cons,
      ih fun B' h => hBs B' (List.mem_cons_of_mem B h)]
    simp only [wrapBlock, List.count_append, List.count_replicate_self, List.count_replicate,
      show ((10 : Fin 12) == 5) = false by decide,
      show ((11 : Fin 12) == 5) = false by decide,
      Bool.false_eq_true, ↓reduceIte, List.count_eq_zero.mpr (hBs B List.mem_cons_self)]
    ring

/-- Soundness of `ovToEditDist`: when `p ∉ OV`, edit distance strictly exceeds `target`. -/
theorem ovToEditDist_soundness {p : OVInstance} (hno : p ∉ OV) :
    (ovToEditDist p).target < editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · rw [ovToEditDist_of_empty hemp]
    decide
  · rw [not_or] at hemp
    have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
    simp only [ovToEditDist, hne, Bool.false_eq_true, ↓reduceIte]
    set d := OV.dim p
    set nA := p.left.length
    set P := nA + p.right.length - 2
    set Y := (rightBlocks p).flatMap (wrapBlock d) ++ List.replicate (vecLen d) 5
    have hY9 : (9 : Fin 12) ∉ Y := fun hmem => by
      simp only [Y, wrapBlock, List.mem_append, List.mem_flatMap, List.mem_replicate] at hmem
      rcases hmem with ⟨B, hB, ((⟨_, h⟩ | ⟨_, h⟩) | h) | ⟨_, h⟩⟩ | ⟨_, h⟩ <;>
        first | exact absurd h (by decide) | exact (rightBlock_no_outer hB h).2.1 rfl
    have hY5 : Y.count 5 = (P + nA + 1) * vecLen d := by
      rw [List.count_append,
        count_five_flatMap_wrapBlock d _ (fun B hB h => (rightBlock_no_outer hB h).1 rfl),
        rightBlocks_length hemp.1 hemp.2, List.count_replicate_self]
      ring
    set s := optScript Costs.unit
      ((List.replicate P (padBlock d)).flatten ++
        p.left.flatMap (fun a => wrapBlock d (nvgA d a)) ++
        (List.replicate P (padBlock d)).flatten ++ List.replicate (vecLen d) 5) Y
    obtain ⟨s₁₂₃, s₄, -, hs₁₂₃_src, hs₄_src, htgt4, hcost4⟩ :=
      s.exists_split_src Costs.unit (src_optScript _ _ _)
    obtain ⟨s₁₂, s₃, -, hs₁₂_src, hs₃_src, htgt3, hcost3⟩ :=
      s₁₂₃.exists_split_src Costs.unit hs₁₂₃_src
    obtain ⟨s₁, s₂, -, hs₁_src, hs₂_src, htgt2, hcost2⟩ := s₁₂.exists_split_src Costs.unit hs₁₂_src
    rw [tgt_optScript] at htgt4
    rw [cost_optScript] at hcost4
    have h1 := script_pads_lower hs₁_src fun h => hY9 (htgt4 ▸ List.mem_append_left _
      (htgt3 ▸ List.mem_append_left _ (htgt2 ▸ List.mem_append_left _ h)))
    have h3 := script_pads_lower hs₃_src fun h => hY9 (htgt4 ▸ List.mem_append_left _
      (htgt3 ▸ List.mem_append_right _ h))
    have h2 := script_leftBlocks_lower hno p.left (fun _ h => h) hs₂_src (l := s₁.tgt)
      (r := s₃.tgt ++ s₄.tgt) (by simp only [← List.append_assoc, htgt2, htgt3, htgt4, Y, d])
    have h4 := rep_count_le_cost hs₄_src
    have hcnt : Y.count 5 = s₁.tgt.count 5 + s₂.tgt.count 5 + s₃.tgt.count 5 + s₄.tgt.count 5 := by
      rw [← htgt4, ← htgt3, ← htgt2, List.count_append, List.count_append, List.count_append]
    have hpos : 1 ≤ (7 * P + nA) * vecLen d :=
      Nat.mul_pos (by have := List.length_pos_of_ne_nil hemp.1; omega) (by simp [vecLen])
    have halg : (7 * P + nA) * vecLen d + (P + nA + 1) * vecLen d =
        4 * P * vecLen d + 2 * nA * vecLen d + 4 * P * vecLen d + vecLen d := by ring
    dsimp only [Y, rightBlocks, P, nA, d] at h1 h2 h3 h4 hY5 hcnt hpos halg hcost2 hcost3 hcost4 ⊢
    omega

/-- **Exact equivalence (`OV → Edit Distance`).** For every `OV` instance `p`,
`editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd ≤ (ovToEditDist p).target`
holds if and only if `p ∈ OV`. -/
theorem ovToEditDist_iff (p : OVInstance) :
    editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd ≤ (ovToEditDist p).target ↔
      p ∈ OV :=
  ⟨fun h => by_contra fun hno => Nat.not_lt_of_ge h (ovToEditDist_soundness hno),
    ovToEditDist_completeness⟩

/-- Membership form of `ovToEditDist_iff`. -/
theorem ovToEditDist_mem_EditDistFin12_iff (p : OVInstance) :
    ovToEditDist p ∈ EditDistFin12 ↔ p ∈ OV := by
  rw [mem_EditDistFin12_iff]
  exact ovToEditDist_iff p

/-! ### 3. Explicit linear output-length bounds -/

private theorem length_encFin12_le : ∀ c : Fin 12, (encFinEnum (Fin 12) c).length ≤ 11 := by decide

private theorem length_encList_fin12_le (s : List (Fin 12)) :
    (encList (encFinEnum (Fin 12)) s).length ≤ 23 * s.length :=
  (length_encList_le (encFinEnum (Fin 12)) s (b := 11) fun c _ => length_encFin12_le c).trans_eq
    (Nat.mul_comm _ _)

/-- Linear length bound on `(ovToEditDist p).fst`. -/
theorem ovToEditDist_fst_length_le (p : OVInstance) :
    (ovToEditDist p).fst.length ≤ 144 * (p.left.length + p.right.length + 1) * (OV.dim p + 1) := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · rw [ovToEditDist_of_empty hemp]
    simp only [List.length_singleton]
    nlinarith
  · rw [not_or] at hemp
    have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
    simp only [ovToEditDist, hne, Bool.false_eq_true, ↓reduceIte, List.length_append,
      List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, padBlock_length,
      List.length_flatMap, List.length_replicate]
    have hmap : (p.left.map fun a => (wrapBlock (OV.dim p) (nvgA (OV.dim p) a)).length).sum =
        p.left.length * (4 * vecLen (OV.dim p)) := by
      have : (p.left.map fun a => (wrapBlock (OV.dim p) (nvgA (OV.dim p) a)).length) =
          List.replicate p.left.length (4 * vecLen (OV.dim p)) :=
        List.ext_getElem (by simp) fun i hi _ => by simp [wrapBlock_length _ (nvgA_length _ _)]
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [hmap]
    set N := p.left.length + p.right.length
    set d := OV.dim p
    have hLv : vecLen d ≤ 11 * (d + 1) := by simp only [vecLen]; omega
    have h1 : (p.left.length + p.right.length - 2) * (4 * vecLen d) ≤ 44 * N * (d + 1) :=
      (Nat.mul_le_mul (by omega : p.left.length + p.right.length - 2 ≤ N)
        (by omega : 4 * vecLen d ≤ 44 * (d + 1))).trans_eq (by ring)
    have h2 : p.left.length * (4 * vecLen d) ≤ 44 * N * (d + 1) :=
      (Nat.mul_le_mul (by omega : p.left.length ≤ N)
        (by omega : 4 * vecLen d ≤ 44 * (d + 1))).trans_eq (by ring)
    have h3 : 44 * N * (d + 1) + 44 * N * (d + 1) + 44 * N * (d + 1) + 11 * (d + 1) ≤
        144 * (N + 1) * (d + 1) := by
      have h44 : 132 * (N * (d + 1)) ≤ 144 * (N * (d + 1)) := Nat.mul_le_mul_right _ (by decide)
      rw [show 144 * (N + 1) * (d + 1) = 144 * (N * (d + 1)) + 144 * (d + 1) by ring]
      have : 44 * N * (d + 1) + 44 * N * (d + 1) + 44 * N * (d + 1) = 132 * (N * (d + 1)) := by ring
      omega
    dsimp only [N, d] at h1 h2 h3 hLv ⊢
    omega

/-- Linear length bound on `(ovToEditDist p).snd`. -/
theorem ovToEditDist_snd_length_le (p : OVInstance) :
    (ovToEditDist p).snd.length ≤ 100 * (p.left.length + p.right.length + 1) * (OV.dim p + 1) := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · rw [ovToEditDist_of_empty hemp]
    simp only [List.length_singleton]
    nlinarith
  · rw [not_or] at hemp
    have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
    simp only [ovToEditDist, hne, Bool.false_eq_true, ↓reduceIte, List.length_append,
      List.length_flatMap, List.length_replicate]
    change ((rightBlocks p).map fun B => (wrapBlock (OV.dim p) B).length).sum +
      vecLen (OV.dim p) ≤ _
    have hmap : ((rightBlocks p).map fun B => (wrapBlock (OV.dim p) B).length).sum =
        (rightBlocks p).length * (4 * vecLen (OV.dim p)) := by
      have : ((rightBlocks p).map fun B => (wrapBlock (OV.dim p) B).length) =
          List.replicate (rightBlocks p).length (4 * vecLen (OV.dim p)) :=
        List.ext_getElem (by simp) fun i hi _ => by
          simp [wrapBlock_length _ (mem_rightBlocks_length (List.getElem_mem _))]
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [hmap, rightBlocks_length hemp.1 hemp.2]
    set N := p.left.length + p.right.length
    set d := OV.dim p
    have hLv : vecLen d ≤ 11 * (d + 1) := by simp only [vecLen]; omega
    have h1 : (p.left.length + p.right.length - 2 + p.left.length) * (4 * vecLen d) ≤
        88 * N * (d + 1) :=
      (Nat.mul_le_mul (by omega : p.left.length + p.right.length - 2 + p.left.length ≤ 2 * N)
        (by omega : 4 * vecLen d ≤ 44 * (d + 1))).trans_eq (by ring)
    have h2 : 88 * N * (d + 1) + 11 * (d + 1) ≤ 100 * (N + 1) * (d + 1) := by
      have h88 : 88 * (N * (d + 1)) ≤ 100 * (N * (d + 1)) := Nat.mul_le_mul_right _ (by decide)
      rw [show 100 * (N + 1) * (d + 1) = 100 * (N * (d + 1)) + 100 * (d + 1) by ring,
        show 88 * N * (d + 1) = 88 * (N * (d + 1)) by ring]
      omega
    dsimp only [N, d] at h1 h2 hLv ⊢
    omega

/-- Linear encoded-length bound on `encEditDistFin12 (ovToEditDist p)`. -/
theorem length_encEditDistFin12_ovToEditDist_le (p : OVInstance) :
    (encEditDistFin12 (ovToEditDist p)).length ≤
      12000 * ((p.left.length + p.right.length + 1) * (OV.dim p + 1)) := by
  rw [length_encEditDistFin12_eq]
  set M := (p.left.length + p.right.length + 1) * (OV.dim p + 1)
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hX : (encList (encFinEnum (Fin 12)) (ovToEditDist p).fst).length ≤ 3312 * M :=
    (length_encList_fin12_le _).trans (by
      have h0 := ovToEditDist_fst_length_le p
      rw [Nat.mul_assoc] at h0
      dsimp only [M]
      omega)
  have hY : (encList (encFinEnum (Fin 12)) (ovToEditDist p).snd).length ≤ 2300 * M :=
    (length_encList_fin12_le _).trans (by
      have h0 := ovToEditDist_snd_length_le p
      rw [Nat.mul_assoc] at h0
      dsimp only [M]
      omega)
  have hT : (ovToEditDist p).target.size ≤ 88 * M := by
    refine (Nat.size_le_self _).trans ?_
    by_cases hemp : p.left = [] ∨ p.right = []
    · rw [ovToEditDist_of_empty hemp]
      simp
    · rw [not_or] at hemp
      have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
      simp only [ovToEditDist, hne, Bool.false_eq_true, ↓reduceIte]
      have hLv : vecLen (OV.dim p) ≤ 11 * (OV.dim p + 1) := by simp only [vecLen]; omega
      have hN : 7 * (p.left.length + p.right.length - 2) + p.left.length ≤
          8 * (p.left.length + p.right.length + 1) := by omega
      have hprod : (7 * (p.left.length + p.right.length - 2) + p.left.length) * vecLen (OV.dim p) ≤
          88 * M := (Nat.mul_le_mul hN hLv).trans_eq (by dsimp only [M]; ring)
      omega
  omega

/-! ### 4. `MultiTapeTM` `ComputableInOWithOutput` bound for `ovToEditDist` -/

private abbrev encF12 : Fin 12 ↪ List Bool := encFinEnum (Fin 12)
private def wSym12 (c : Fin 12) : List Bool := delimit (encF12 c)

private theorem encList_fin12_replicate (c : Fin 12) (k : ℕ) :
    encList encF12 (List.replicate k c) = (List.replicate k (wSym12 c)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, encList_cons, ih, List.replicate_succ, List.flatten_cons]
    rfl

private theorem computableInPolyTime_repSym12 (c : Fin 12) (a b : ℕ) :
    ComputableInPolyTime (fun d : ℕ => encList encF12 (List.replicate (a * d + b) c))
      encUnary encBits := by
  have hlin : ComputableInPolyTime (fun d : ℕ => a * d + b) encUnary encUnary := by polytime
  convert (OV.computableInPolyTime_repWord (wSym12 c)).comp hlin using 1
  funext d
  exact encList_fin12_replicate c (a * d + b)

private theorem encList_vgCore (cg : Bool → List (Fin 12)) (u : List Bool) :
    encList encF12 (vgCore cg u) =
      (u.flatMap fun b => if b then encList encF12 ([3, 3] ++ cg true)
        else encList encF12 ([3, 3] ++ cg false)) ++ encList encF12 [3, 3] := by
  induction u with
  | nil => simp [vgCore]
  | cons b u ih =>
    cases b <;> simp only [vgCore, List.flatMap_cons, encList_append, ih, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_wrapSide (isLeft : Bool) :
    ComputableInPolyTime
      (fun q : ℕ × List Bool => encList encF12
        (wrapBlock q.1 (if isLeft then nvgA q.1 q.2 else nvgB q.1 q.2)))
      (encProd encUnary (encDelimited encBits)) encBits := by
  have hd : ComputableInPolyTime (fun q : ℕ × List Bool => q.1)
      (encProd encUnary (encDelimited encBits)) encUnary := by polytime
  have hu := OV.computableInPolyTime_undelimitSnd encUnary
  have hpad : ComputableInPolyTime (fun q : ℕ × List Bool => OV.padVec q.1 q.2)
      (encProd encUnary (encDelimited encBits)) encBits :=
    OV.computableInPolyTime_padVec.comp (hd.prod hu)
  have h5 := (computableInPolyTime_repSym12 5 11 7).comp hd
  have h10 := (computableInPolyTime_repSym12 10 11 7).comp hd
  have h4 := (computableInPolyTime_repSym12 4 5 3).comp hd
  have h7 := (computableInPolyTime_repSym12 7 1 1).comp hd
  have h8 := (computableInPolyTime_repSym12 8 1 1).comp hd
  have h11 := (computableInPolyTime_repSym12 11 11 7).comp hd
  let cg := if isLeft then cgA else cgB
  have hmap := (OV.computableInPolyTime_mapBitsConst
    (encList encF12 ([3, 3] ++ cg false)) (encList encF12 ([3, 3] ++ cg true))).comp hpad
  have hvg : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        ((OV.padVec q.1 q.2).flatMap fun b =>
          if b then encList encF12 ([3, 3] ++ cg true)
          else encList encF12 ([3, 3] ++ cg false)) ++ encList encF12 [3, 3])
      (encProd encUnary (encDelimited encBits)) encBits := by polytime
  cases isLeft
  · have hall : ComputableInPolyTime
        (fun q : ℕ × List Bool =>
          encList encF12 (List.replicate (11 * q.1 + 7) 5) ++
            encList encF12 (List.replicate (11 * q.1 + 7) 10) ++
            encList encF12 (List.replicate (1 * q.1 + 1) 7) ++
            (((OV.padVec q.1 q.2).flatMap fun b =>
              if b then encList encF12 ([3, 3] ++ cg true)
              else encList encF12 ([3, 3] ++ cg false)) ++ encList encF12 [3, 3]) ++
            encList encF12 (List.replicate (1 * q.1 + 1) 8) ++
            encList encF12 (List.replicate (5 * q.1 + 3) 4) ++
            encList encF12 (List.replicate (11 * q.1 + 7) 11))
        (encProd encUnary (encDelimited encBits)) encBits := by polytime
    convert hall using 1
    funext ⟨d, v⟩
    simp only [cg, Bool.false_eq_true, ↓reduceIte, wrapBlock, nvgB, vecLen, encList_append,
      encList_vgCore, Nat.one_mul, List.append_assoc]
  · have hall : ComputableInPolyTime
        (fun q : ℕ × List Bool =>
          encList encF12 (List.replicate (11 * q.1 + 7) 5) ++
            encList encF12 (List.replicate (11 * q.1 + 7) 10) ++
            encList encF12 (List.replicate (5 * q.1 + 3) 4) ++
            encList encF12 (List.replicate (1 * q.1 + 1) 7) ++
            (((OV.padVec q.1 q.2).flatMap fun b =>
              if b then encList encF12 ([3, 3] ++ cg true)
              else encList encF12 ([3, 3] ++ cg false)) ++ encList encF12 [3, 3]) ++
            encList encF12 (List.replicate (1 * q.1 + 1) 8) ++
            encList encF12 (List.replicate (11 * q.1 + 7) 11))
        (encProd encUnary (encDelimited encBits)) encBits := by polytime
    convert hall using 1
    funext ⟨d, u⟩
    simp only [cg, ↓reduceIte, wrapBlock, nvgA, vecLen, encList_append, encList_vgCore,
      Nat.one_mul, List.append_assoc]

private theorem computableInPolyTime_padBlock :
    ComputableInPolyTime (fun d : ℕ => encList encF12 (padBlock d)) encUnary encBits := by
  have h5 := computableInPolyTime_repSym12 5 11 7
  have h9 := computableInPolyTime_repSym12 9 33 21
  have hcat : ComputableInPolyTime
      (fun d : ℕ => encList encF12 (List.replicate (11 * d + 7) 5) ++
        encList encF12 (List.replicate (33 * d + 21) 9)) encUnary encBits := by polytime
  convert hcat using 1
  funext d
  simp only [padBlock, vecLen, encList_append, show 3 * (11 * d + 7) = 33 * d + 21 by omega]

private theorem computableInPolyTime_wrapDummy :
    ComputableInPolyTime (fun d : ℕ => encList encF12 (wrapBlock d (dummyB d)))
      encUnary encBits := by
  have h5 := computableInPolyTime_repSym12 5 11 7
  have h10 := computableInPolyTime_repSym12 10 11 7
  have h6 := computableInPolyTime_repSym12 6 11 7
  have h11 := computableInPolyTime_repSym12 11 11 7
  have hcat : ComputableInPolyTime
      (fun d : ℕ => encList encF12 (List.replicate (11 * d + 7) 5) ++
        encList encF12 (List.replicate (11 * d + 7) 10) ++
        encList encF12 (List.replicate (11 * d + 7) 6) ++
        encList encF12 (List.replicate (11 * d + 7) 11)) encUnary encBits := by polytime
  convert hcat using 1
  funext d
  simp only [wrapBlock, dummyB, vecLen, encList_append]

private theorem exists_computableInO_ovTarget :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => targetEditDist p.left.length p.right.length (OV.dim p)) encOV encNat
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  let encT := encProd (encProd encNat encNat) encNat
  have hpt : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => targetEditDist q.1.1 q.1.2 q.2) encT encNat := by
    polytime [targetEditDist, vecLen]
  obtain ⟨k, hk⟩ := hpt.exists_computableInO_pow
  obtain ⟨Kk, hKk⟩ := exists_pow_length_encNat_le k
  have hlenA_b : ComputableInOWithOutput (fun p : OVInstance => p.left.length) encOV encNat
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    ((ComputableInOWithOutput.listLengthBin encBits).comp encOV_left_inO).mono 2
      (fun p => by simp only [encOV_apply, encOVFields, length_encProd]; omega)
      (fun p => by simp only [encOV_apply, encOVFields, length_encProd]; omega)
  have hlenB_b : ComputableInOWithOutput (fun p : OVInstance => p.right.length) encOV encNat
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    ((ComputableInOWithOutput.listLengthBin encBits).comp encOV_right_inO).mono 2
      (fun p => by simp only [encOV_apply, encOVFields, length_encProd]; omega)
      (fun p => by simp only [encOV_apply, encOVFields, length_encProd]; omega)
  refine ⟨1, (hk.comp ((hlenA_b.prod hlenB_b).prod
    (ComputableInOWithOutput.unaryToNat.comp OV.computableInO_dim))).mono (20 + 2 * 7 ^ k * Kk)
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := p.left.length + p.right.length
    set d := OV.dim p
    set s := N + d
    have hA : p.left.length.size ≤ s.size := Nat.size_le_size (by omega)
    have hB : p.right.length.size ≤ s.size := Nat.size_le_size (by omega)
    have hD : d.size ≤ s.size := Nat.size_le_size (by omega)
    have hlenT : (encT ((p.left.length, p.right.length), d)).length + 1 ≤
        7 * ((encNat s).length + 1) := by enc_len [encT, length_encNat_eq_size]
    set M := (N + 1) * (d + 1)
    have hM_ge : s + 1 ≤ 2 * M := by dsimp only [s, M]; nlinarith
    have hpow : ((encT ((p.left.length, p.right.length), d)).length + 1) ^ k ≤
        2 * 7 ^ k * Kk * M := by
      calc _ ≤ (7 * ((encNat s).length + 1)) ^ k := Nat.pow_le_pow_left hlenT k
        _ = 7 ^ k * ((encNat s).length + 1) ^ k := mul_pow _ _ _
        _ ≤ 7 ^ k * (Kk * (s + 1)) := Nat.mul_le_mul_left _ (hKk s)
        _ ≤ 7 ^ k * (Kk * (2 * M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_ge)
        _ = 2 * 7 ^ k * Kk * M := by ring
    have henc : (encOV p).length ≤ 6 * M + 1 := by
      simpa only [pow_one] using OV.length_encOV_le_polyDim p (le_refl 1)
    have hdim_le : N * (d + 1) + d ≤ 2 * M := by dsimp only [M]; nlinarith
    have hfin : (20 + 2 * 7 ^ k * Kk) * (M + 1) =
        (20 * M + 20 + 2 * 7 ^ k * Kk * M) + 2 * 7 ^ k * Kk := by ring
    simp only [pow_one, Function.comp_apply]
    dsimp only [N, d, M] at hpow henc hdim_le hfin ⊢
    omega

private theorem exists_computableInO_ovEditSide {cnt : OVInstance → ℕ}
    {side : OVInstance → List (List Bool)} {pad : ℕ → List (Fin 12)}
    {isLeft : Bool}
    (hcnt_le : ∀ p, cnt p ≤ 1 * (p.left.length + p.right.length + 1))
    (hcnt : ComputableInOWithOutput cnt encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    (hpad : ComputableInPolyTime (fun d => encList encF12 (pad d)) encUnary encBits)
    (hlen : ∀ p, (side p).length ≤ p.left.length + p.right.length)
    (hmax : ∀ p, listMax List.length (side p) ≤ OV.dim p)
    (hside : ComputableInOWithOutput side encOV (encList encBits)
      (fun p => (encOV p).length) (fun p => (encOV p).length)) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => encList encF12
        ((List.replicate (cnt p) (pad (OV.dim p))).flatten ++
          (side p).flatMap (fun v =>
            wrapBlock (OV.dim p) (if isLeft then nvgA (OV.dim p) v else nvgB (OV.dim p) v)) ++
          (List.replicate (cnt p) (pad (OV.dim p))).flatten ++
          List.replicate (vecLen (OV.dim p)) 5)) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Ep, hpads⟩ := OV.exists_computableInO_repBlock hcnt_le hcnt hpad
  obtain ⟨Em, hmid⟩ := OV.exists_computableInO_streamOV hlen hmax hside
    (computableInPolyTime_wrapSide isLeft)
  obtain ⟨E5, htail⟩ := OV.exists_computableInO_of_dim (computableInPolyTime_repSym12 5 11 7)
  have hall := OV.computableInO_bitsAppend_polyDim
    (OV.computableInO_bitsAppend_polyDim (OV.computableInO_bitsAppend_polyDim hpads hmid) hpads)
    htail
  refine ⟨_, hall.of_enc_eq (encC := encBits) fun p => ?_⟩
  simp only [encBits_apply, encList_append, encList_flatten_replicate, encList_flatMap, vecLen]

end EditDistReduction

/-- **`MultiTapeTM` time and space bound for `ovToEditDist`.** `ovToEditDist` is computable in
`ComputableInOWithOutput` time and charged workspace
`O((|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E)`. -/
theorem OV.exists_computableInO_ovToEditDist :
    ∃ E : ℕ, ComputableInOWithOutput EditDistReduction.ovToEditDist encOV encEditDistFin12
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  have hP : ComputableInOWithOutput (fun p : OVInstance => p.left.length + p.right.length - 2)
      encOV encUnary (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    (ComputableInOWithOutput.unaryPred'.comp (ComputableInOWithOutput.unaryPred'.comp
      (OV.computableInO_unaryAdd OV.computableInO_lenA OV.computableInO_lenB))).mono 8
      (fun p => by
        have hL := OV.left_length_le_encOV p
        have hR := OV.right_length_le_encOV p
        enc_len [Function.comp_apply])
      (fun p => by
        have hL := OV.left_length_le_encOV p
        have hR := OV.right_length_le_encOV p
        enc_len [Function.comp_apply])
  have hAm1 : ComputableInOWithOutput (fun p : OVInstance => p.left.length - 1) encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    (ComputableInOWithOutput.unaryPred'.comp OV.computableInO_lenA).mono 4
      (fun p => by have hL := OV.left_length_le_encOV p; enc_len [])
      (fun p => by have hL := OV.left_length_le_encOV p; enc_len [])
  obtain ⟨E₁, hX⟩ := EditDistReduction.exists_computableInO_ovEditSide (isLeft := true)
    (fun _ => by omega) hP EditDistReduction.computableInPolyTime_padBlock (fun _ => by omega)
    (fun p => listMax_le fun v hv =>
      le_listMax (f := List.length) (List.mem_append_left p.right hv))
    encOV_left_inO
  obtain ⟨E₂, hY⟩ := EditDistReduction.exists_computableInO_ovEditSide (isLeft := false)
    (fun _ => by omega) hAm1 EditDistReduction.computableInPolyTime_wrapDummy (fun _ => by omega)
    (fun p => listMax_le fun v hv =>
      le_listMax (f := List.length) (List.mem_append_right p.left hv))
    encOV_right_inO
  obtain ⟨E₃, hT⟩ := EditDistReduction.exists_computableInO_ovTarget
  have hcomb := OV.computableInO_isEmpty.ite
    (ComputableInOWithOutput.const (encMid := encProd encBits (encProd encBits encNat))
      (encList (encFinEnum (Fin 12)) [0], (encList (encFinEnum (Fin 12)) [1], 0)))
    (hX.prod (hY.prod hT))
  set E := max (max E₁ E₂) E₃ + 1
  refine ⟨E, (hcomb.of_enc_eq (g := EditDistReduction.ovToEditDist) (encC := encEditDistFin12)
    fun p => by
      by_cases h : p.left.isEmpty || p.right.isEmpty <;>
        simp [h, EditDistReduction.ovToEditDist, EditDistReduction.targetEditDist,
          encEditDistFin12_apply, encEditDistFin12Fields, encProd_apply, List.flatMap_append,
          List.flatMap_replicate, List.flatMap_map]).mono 16 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := p.left.length + p.right.length
    set d := OV.dim p
    have henc := OV.length_encOV_le_polyDim p (by omega : 1 ≤ E)
    have hE1 := Nat.mul_le_mul_left (N + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ d + 1) (by omega : E₁ ≤ E))
    have hE2 := Nat.mul_le_mul_left (N + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ d + 1) (by omega : E₂ ≤ E))
    have hE3 := Nat.mul_le_mul_left (N + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ d + 1) (by omega : E₃ ≤ E))
    dsimp only [N, d] at henc hE1 hE2 hE3 ⊢
    split_ifs <;> omega

/-! ### 5. Unconditional transfer, conditional `OVH` lower bounds, and word-RAM lift -/

/-- **Unconditional subquadratic Edit Distance → subquadratic `OV`.** Any `L ^ (2 - ε)`-time
decider for unit-cost `EditDistFin12` yields a strongly subquadratic decider for `OV`. -/
theorem DecidableInTimeO.decidableInTimeO_OV_of_editDistFin12 {ε : ℝ} (hε : 0 < ε)
    (hED : DecidableInTimeO EditDistFin12 encEditDistFin12 fun inst =>
      ((encEditDistFin12 inst).length : ℝ) ^ (2 - ε)) :
    ∃ e : ℕ, DecidableInTimeO OV encOV fun p =>
      ((p.left.length + p.right.length : ℕ) : ℝ) ^ (2 - min ε 1) * (OV.dim p + 1) ^ e := by
  obtain ⟨E, hred⟩ := OV.exists_computableInO_ovToEditDist
  exact ⟨2 * E, OV.decidableInTimeO_of_reduction
    EditDistReduction.ovToEditDist_mem_EditDistFin12_iff hred hε hED⟩

/-- **Conditional `OVH` hardness of unit-cost Edit Distance (`EditDistFin12`, encoding-length form,
original 12-symbol gadget construction inspired by [BackursIndyk2015]).** Under moderate-dimension
`OVH`, for every `ε > 0`, `EditDistFin12` is not decidable in time
`O(|encEditDistFin12 inst| ^ (2 - ε))`. -/
theorem not_decidableInTimeO_editDistFin12_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO EditDistFin12 encEditDistFin12 fun inst =>
      ((encEditDistFin12 inst).length : ℝ) ^ (2 - ε) := by
  obtain ⟨E, hred⟩ := OV.exists_computableInO_ovToEditDist
  exact OV.not_decidableInTimeO_of_OVH_reduction
    EditDistReduction.ovToEditDist_mem_EditDistFin12_iff hred hOVH hε

/-- **String-length-parameterized `OVH` hardness of unit-cost Edit Distance (`EditDistFin12`).**
Under moderate-dimension `OVH`, for every `ε > 0`, `EditDistFin12` is not decidable in time
`O((|fst| + |snd|) ^ (2 - ε) + |encEditDistFin12 inst|)`. -/
theorem not_decidableInTimeO_editDistFin12_size_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO EditDistFin12 encEditDistFin12 fun inst =>
      ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ^ (2 - ε) +
        (encEditDistFin12 inst).length :=
  DecidableInTimeO.not_decidableInTimeO_size_of_length length_fst_add_snd_le_encEditDistFin12
    (fun hε' => not_decidableInTimeO_editDistFin12_of_OVH hOVH hε') hε

/-- **Word-RAM transducer lift for `OV → Edit Distance`.** A single fixed `Basis.additive`
word-RAM program computes the encoded reduction `encEditDistFin12 (ovToEditDist p)` as a
length-prefixed bit array at logarithmic word size within
`O((|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E + |encOV p|)` instructions. -/
theorem OV.exists_computesListInTime_ovToEditDist :
    ∃ (E C k' r : ℕ) (prog : Cslib.WordRAM.Program .additive r), 0 < k' ∧
      prog.ComputesListInTime (fun _ p => (encOV p).map Bool.toNat)
        (fun p _ => C * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) +
          C * (encOV p).length + C)
        (fun p w => Cslib.WordRAM.logWidth k' (encOV p).length ≤ w)
        (fun p => (encEditDistFin12 (EditDistReduction.ovToEditDist p)).map Bool.toNat) := by
  obtain ⟨E, hred⟩ := OV.exists_computableInO_ovToEditDist
  obtain ⟨C, k', r, prog, hk', hprog⟩ := OV.computesListInTime_of_reduction hred
  exact ⟨E, C, k', r, prog, hk', hprog⟩

end Cslib.Complexity
