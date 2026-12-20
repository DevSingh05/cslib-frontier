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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.ReplicateGuard
import CslibFrontier.Foundations.Data.List.SumBounds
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
`dummyB`, `padBlock`, `wrapBlock`) are defined in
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

This is an original formalization inspired by [BackursIndyk2015] rather than a line-by-line
reproduction of a specific paper edition's gadget construction or alphabet reduction (exact
proceedings matching remains open in `#18763` and `#3037`). All hardness statements are scoped to
the fixed 12-symbol alphabet `Fin 12` (which lifts directly to any alphabet of size `≥ 12`) and
use moderate-dimension `OVH` (`Cslib.Complexity.OVH`, [Williams2005]) directly, because fixed-width
`SETH` is refuted on the repository's native machines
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

/-- The right-side sequence of normalized vector and dummy blocks for `ovToEditDist`. -/
@[expose] def rightBlocks (p : OVInstance) : List (List (Fin 12)) :=
  let d := OV.dim p
  List.replicate (p.left.length - 1) (dummyB d) ++
    p.right.map (nvgB d) ++
    List.replicate (p.left.length - 1) (dummyB d)

/-- The edit-distance threshold formula for nonempty `OV` instances of sizes `nA`, `nB` and
dimension `d`. -/
@[expose] def targetEditDist (nA nB d : ℕ) : ℕ :=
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
    { fst := pads ++ p.left.flatMap (fun a => wrapBlock d (nvgA d a)) ++ pads ++
        List.replicate (vecLen d) 5
      snd := (rightBlocks p).flatMap (wrapBlock d) ++ List.replicate (vecLen d) 5
      target := targetEditDist p.left.length p.right.length d }

private theorem ovToEditDist_of_empty {p : OVInstance} (h : p.left = [] ∨ p.right = []) :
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
  have h := (editDist_flatten_le_sum_zipWith Costs.unit
    (xs := List.replicate Bs.length (padBlock d)) (ys := Bs.map (wrapBlock d)) (by simp)).trans <|
    (List.sum_le_length_nsmul _ (3 * vecLen d) fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      simp only [List.getElem_zipWith, List.getElem_replicate, List.getElem_map]
      exact editDist_pad_wrap d (hBs _ (List.getElem_mem _))).trans_eq (smul_eq_mul ..)
  simpa only [List.flatMap_def, List.length_zipWith, List.length_replicate,
    List.length_map, min_self, Nat.mul_left_comm, ← Nat.mul_assoc] using h

private theorem editDist_flatMap_wrap_le (d : ℕ) {As Bs : List (List (Fin 12))}
    (hlen : As.length = Bs.length) (hA : ∀ A ∈ As, A.length = vecLen d)
    (hB : ∀ B ∈ Bs, B.length = vecLen d) :
    editDist Costs.unit (As.flatMap (wrapBlock d)) (Bs.flatMap (wrapBlock d)) ≤
      As.length * vecLen d := by
  have h := (editDist_flatten_le_sum_zipWith Costs.unit
    (xs := As.map (wrapBlock d)) (ys := Bs.map (wrapBlock d)) (by simp [hlen])).trans <|
    (List.sum_le_length_nsmul _ (vecLen d) fun z hz => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      have hkA : k < As.length := by
        simp only [List.length_zipWith, List.length_map, hlen, min_self] at hk
        exact hlen.symm ▸ hk
      have hle := (editDist_wrap_wrap d As[k] (Bs[k]'(hlen ▸ hkA))).trans
        (editDist_unit_le_max_length _ _)
      simpa [hA _ (List.getElem_mem _), hB _ (List.getElem_mem _)] using hle).trans_eq
      (smul_eq_mul ..)
  simpa [List.flatMap_def, hlen] using h

private theorem editDist_flatMap_wrap_hit (d : ℕ) :
    ∀ {As Bs : List (List (Fin 12))} (_ : As.length = Bs.length)
      (_ : ∀ A ∈ As, A.length = vecLen d) (_ : ∀ B ∈ Bs, B.length = vecLen d)
      {i : ℕ} (hi : i < As.length),
      editDist Costs.unit As[i] (Bs[i]'(by omega)) ≤ vecLen d - 1 →
      editDist Costs.unit (As.flatMap (wrapBlock d)) (Bs.flatMap (wrapBlock d)) + 1 ≤
        As.length * vecLen d
  | a :: As, b :: Bs, hlen, hA, hB, 0, _, hhit => by
    have h1 := (editDist_wrap_wrap d a b).trans hhit
    have h2 := editDist_flatMap_wrap_le d (Nat.succ.inj hlen)
      (fun _ h => hA _ (List.mem_cons_of_mem _ h)) (fun _ h => hB _ (List.mem_cons_of_mem _ h))
    have hpos : 1 ≤ vecLen d := Nat.le_add_left 1 (11 * d + 6)
    have := editDist_append_le Costs.unit (wrapBlock d a) (As.flatMap (wrapBlock d))
      (wrapBlock d b) (Bs.flatMap (wrapBlock d))
    simp only [List.flatMap_cons, List.length_cons, Nat.succ_mul]
    omega
  | a :: As, b :: Bs, hlen, hA, hB, i + 1, hi, hhit => by
    have h1 := (editDist_wrap_wrap d a b).trans (editDist_unit_le_max_length a b)
    rw [hA a List.mem_cons_self, hB b List.mem_cons_self, max_self] at h1
    have h2 := editDist_flatMap_wrap_hit d (Nat.succ.inj hlen)
      (fun _ h => hA _ (List.mem_cons_of_mem _ h)) (fun _ h => hB _ (List.mem_cons_of_mem _ h))
      (Nat.lt_of_succ_lt_succ hi) hhit
    have := editDist_append_le Costs.unit (wrapBlock d a) (As.flatMap (wrapBlock d))
      (wrapBlock d b) (Bs.flatMap (wrapBlock d))
    simp only [List.flatMap_cons, List.length_cons, Nat.succ_mul]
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
      ((rightBlocks p).flatMap (wrapBlock d)) + 1 ≤
      3 * P * vecLen d + p.left.length * vecLen d := by
  intro d P s
  set Bs := rightBlocks p
  have hBs_len : Bs.length = P + p.left.length :=
    rightBlocks_length (List.ne_nil_of_length_pos (by omega)) (List.ne_nil_of_length_pos (by omega))
  set B₁ := Bs.take (P - s)
  set B₂ := (Bs.drop (P - s)).take p.left.length
  set B₃ := Bs.drop (P - s + p.left.length)
  have hB₂_len : B₂.length = p.left.length := by simp [B₂, hBs_len]; omega
  have h1 := (show B₁.length = P - s by simp [B₁, hBs_len]; omega) ▸
    editDist_flatMap_pad_le d B₁ fun _ h => mem_rightBlocks_length (List.mem_of_mem_take h)
  have h3 := (show B₃.length = s by simp [B₃, hBs_len]; omega) ▸
    editDist_flatMap_pad_le d B₃ fun _ h => mem_rightBlocks_length (List.mem_of_mem_drop h)
  have h2 := editDist_flatMap_wrap_hit d (As := p.left.map (nvgA d)) (Bs := B₂) (by simp [hB₂_len])
    (fun _ h => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp h; exact nvgA_length d u)
    (fun _ h => mem_rightBlocks_length (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    (i := i) (by simp [hi]) (by
      have hhit : B₂[i]'(hB₂_len.symm ▸ hi) = nvgB d p.right[j] := by
        simp only [B₂, List.getElem_take, List.getElem_drop, Bs, rightBlocks,
          show P - s + i = (p.left.length - 1) + j by omega, List.append_assoc]
        rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [hj])]
        simp [d]
      simpa only [List.getElem_map, hhit] using editDist_nvg_le_of_orthogonal (d := d) horth)
  simp only [List.length_map, List.flatMap_map] at h2
  rw [show Bs = B₁ ++ B₂ ++ B₃ by
    simp only [B₁, B₂, B₃, List.append_assoc, ← List.drop_drop, List.take_append_drop],
    List.flatMap_append, List.flatMap_append]
  have h3P : 3 * (P - s) * vecLen d + 3 * s * vecLen d = 3 * P * vecLen d := by
    rw [← Nat.add_mul, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  exact (Nat.add_le_add_right ((editDist_append_le Costs.unit _ _ _ _).trans
    (Nat.add_le_add_right (editDist_append_le Costs.unit _ _ _ _) _)) 1).trans (by omega)

private theorem ovToEditDist_completeness {p : OVInstance} (hp : p ∈ OV) :
    editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd ≤ (ovToEditDist p).target := by
  obtain ⟨_, ha, _, hb, horth⟩ := hp
  have hne : (p.left.isEmpty || p.right.isEmpty) = false := by
    simp [List.ne_nil_of_mem ha, List.ne_nil_of_mem hb]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  simp only [ovToEditDist, targetEditDist, hne, Bool.false_eq_true, ↓reduceIte]
  set d := OV.dim p
  set P := p.left.length + p.right.length - 2
  set s := (p.right.length - 1 - j) + i
  set padS := (List.replicate s (padBlock d)).flatten
  set padR := (List.replicate (P - s) (padBlock d)).flatten
  rw [show (List.replicate P (padBlock d)).flatten = padS ++ padR by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega)]]
  set midX := padR ++ p.left.flatMap (fun a => wrapBlock d (nvgA d a)) ++ padS
  set rB := (rightBlocks p).flatMap (wrapBlock d)
  have hmid : editDist Costs.unit midX rB + 1 ≤ 3 * P * vecLen d + p.left.length * vecLen d :=
    editDist_midX_le hi hj horth
  rw [show (padS ++ padR) ++ _ ++ (padS ++ padR) ++ List.replicate (vecLen d) 5 =
      padS ++ midX ++ padR ++ List.replicate (vecLen d) 5 by simp only [midX, List.append_assoc]]
  refine (editDist_append_le Costs.unit (padS ++ midX ++ padR) _ rB _).trans ?_
  have h2 := editDist_append_le Costs.unit (padS ++ midX) padR rB []
  have h3 := editDist_append_le Costs.unit padS midX [] rB
  simp only [editDist_unit_self, List.append_nil, List.nil_append, padS, padR,
    editDist_del_pads] at h2 h3 ⊢
  have hsum : 4 * s * vecLen d + 4 * (P - s) * vecLen d +
      (3 * P * vecLen d + p.left.length * vecLen d) = (7 * P + p.left.length) * vecLen d := by
    nlinarith [Nat.add_sub_of_le (show s ≤ P by omega)]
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
    subst h6; decide
  · simp only [nvgB, List.mem_append, List.mem_replicate] at hc
    rcases hc with ((⟨_, rfl⟩ | h) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · decide
    · rcases vgB_mem_vals _ h with rfl | rfl | rfl | rfl <;> decide
    · decide
    · decide
  · have h6 : c = 6 := List.eq_of_mem_replicate hc
    subst h6; decide

private theorem not_mem_triple {a b c : Fin 12} {m : ℕ} {B : List (Fin 12)}
    (ha : c ≠ a) (hb : c ≠ b) (hB : c ∉ B) :
    c ∉ List.replicate m a ++ B ++ List.replicate m b := by
  simp only [List.mem_append, List.mem_replicate]
  rintro ((⟨_, rfl⟩ | h) | ⟨_, rfl⟩)
  · exact ha rfl
  · exact hB h
  · exact hb rfl

private theorem not_mem_wrapBlock {d : ℕ} {B : List (Fin 12)} {c : Fin 12}
    (h5 : c ≠ 5) (h10 : c ≠ 10) (h11 : c ≠ 11) (hB : c ∉ B) : c ∉ wrapBlock d B := by
  simp only [wrapBlock, List.append_assoc, List.mem_append, List.mem_replicate]
  rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | h | ⟨_, rfl⟩)
  · exact h5 rfl
  · exact h10 rfl
  · exact hB h
  · exact h11 rfl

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
    rw [show (rightBlocks p).flatMap (wrapBlock d) =
        Ws.flatMap fun W => List.replicate (vecLen d) 5 ++ W by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun B _ => by simp [wrapBlock, List.append_assoc]] at htgt
    have hno5 : ∀ W ∈ Ws, (5 : Fin 12) ∉ W := fun W hW => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hW
      exact not_mem_triple (by decide) (by decide) fun h => (rightBlock_no_outer hB h).1 rfl
    have hfilt : editDist Costs.unit t.src (t.tgt.filter (· ≠ 5)) ≤ t.cost Costs.unit := by
      have hsrc5 : t.src.filter (· ≠ 5) = t.src := List.filter_eq_self.mpr fun c hc =>
        decide_eq_true fun h => not_mem_triple (by decide) (by decide)
          (fun h' => (nvgA_no_outer d a h').1 rfl) (hsrc ▸ h ▸ hc)
      simpa only [hsrc5] using
        (editDist_unit_filter_le (· ≠ 5) t.src t.tgt).trans (editDist_le_cost Costs.unit t)
    have hneed (c : Fin 12) (hc : c = 10 ∨ c = 11) (hnot : c ∉ t.tgt.filter (· ≠ 5)) :
        vecLen d ≤ t.cost Costs.unit + t.tgt.count 5 := by
      have hsub := (List.count_eq_zero.mpr hnot ▸ count_sub_le_editDist_unit c t.src _).trans hfilt
      rcases hc with rfl | rfl <;>
        (simp only [hsrc, List.count_append, List.count_replicate_self] at hsub; omega)
    rcases ForMathlib.List.infix_sep_flatMap (5 : Fin 12) (vecLen d) Ws hno5 htgt (by omega) with
      hnil | ⟨W, hW, _, _, hZ'⟩
    · exact hneed 10 (Or.inl rfl) (by rw [hnil]; simp)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hW
      by_cases h10 : (10 : Fin 12) ∈ t.tgt.filter (· ≠ 5)
      · by_cases h11 : (11 : Fin 12) ∈ t.tgt.filter (· ≠ 5)
        · have hB_eq := ForMathlib.List.filter_infix_of_both_guards (10 : Fin 12) 11 (vecLen d)
            (by decide) (fun h => (rightBlock_no_outer hB h).2.2.1 rfl)
            (fun h => (rightBlock_no_outer hB h).2.2.2 rfl) hZ' h10 h11
          have hA_eq := ForMathlib.List.filter_eq_of_replicate_wrap (l := []) (r := [])
            (fun h => (nvgA_no_outer d a h).2.2.1 rfl) (fun h => (nvgA_no_outer d a h).2.2.2 rfl)
            (by simpa only [List.nil_append, List.append_nil] using hsrc) (by simp) (by simp)
          have hle := (editDist_unit_filter_le (fun c : Fin 12 => decide (c ≠ 10 ∧ c ≠ 11))
            t.src (t.tgt.filter (· ≠ 5))).trans hfilt
          rw [hA_eq, hB_eq] at hle
          simp only [rightBlocks, List.mem_append, List.mem_replicate, List.mem_map] at hB
          rcases hB with (⟨_, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨_, rfl⟩
          · exact Nat.le_trans (editDist_nvg_dummy d a).ge (hle.trans (Nat.le_add_right _ _))
          · exact Nat.le_trans (editDist_nvg_ge_of_not_orthogonal (OV.length_le_dim_of_mem_left ha)
              fun horth => hno ⟨a, ha, v, hv, horth⟩) (hle.trans (Nat.le_add_right _ _))
          · exact Nat.le_trans (editDist_nvg_dummy d a).ge (hle.trans (Nat.le_add_right _ _))
        · exact hneed 11 (Or.inr rfl) h11
      · exact hneed 10 (Or.inl rfl) h10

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
    obtain ⟨t₁, t₂, -, ht₁_src, ht₂_src, httgt, htcost⟩ := s₁.exists_split_src Costs.unit hs₁_src
    have h5 := rep_count_le_cost ht₁_src
    have h9 := rep_count_le_cost ht₂_src
    rw [List.count_eq_zero.mpr fun h =>
      hno9 (hstgt ▸ List.mem_append_left _ (httgt ▸ List.mem_append_right _ h))] at h9
    have hih := ih hs₂_src fun h => hno9 (hstgt ▸ List.mem_append_right _ h)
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

private theorem ovToEditDist_soundness {p : OVInstance} (hno : p ∉ OV) :
    (ovToEditDist p).target < editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · exact ovToEditDist_of_empty hemp ▸ by decide
  · obtain ⟨hl, hr⟩ := not_or.mp hemp
    have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hl, hr]
    rw [← cost_optScript Costs.unit]
    set s := optScript Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd
    have hsrc : s.src = (ovToEditDist p).fst := src_optScript ..
    have htgt : s.tgt = (ovToEditDist p).snd := tgt_optScript ..
    simp only [ovToEditDist, targetEditDist, hne, Bool.false_eq_true, ↓reduceIte] at hsrc htgt ⊢
    set d := OV.dim p
    set nA := p.left.length
    set P := nA + p.right.length - 2
    set Y := (rightBlocks p).flatMap (wrapBlock d) ++ List.replicate (vecLen d) 5
    have hY9 : (9 : Fin 12) ∉ Y := by
      simp only [Y, List.mem_append, List.mem_flatMap, List.mem_replicate, not_or, not_exists,
        not_and]
      exact ⟨fun B hB => not_mem_wrapBlock (by decide) (by decide) (by decide)
        fun h => (rightBlock_no_outer hB h).2.1 rfl, fun _ h => absurd h (by decide)⟩
    have hY5 : Y.count 5 = (P + nA + 1) * vecLen d := by
      rw [List.count_append, count_five_flatMap_wrapBlock d _ fun B hB h =>
        (rightBlock_no_outer hB h).1 rfl, rightBlocks_length hl hr, List.count_replicate_self]
      ring
    obtain ⟨s₁₂₃, s₄, -, hs₁₂₃, hs₄, ht4, hc4⟩ := s.exists_split_src Costs.unit hsrc
    obtain ⟨s₁₂, s₃, -, hs₁₂, hs₃, ht3, hc3⟩ := s₁₂₃.exists_split_src Costs.unit hs₁₂₃
    obtain ⟨s₁, s₂, -, hs₁, hs₂, ht2, hc2⟩ := s₁₂.exists_split_src Costs.unit hs₁₂
    have hY_eq : Y = s₁.tgt ++ s₂.tgt ++ s₃.tgt ++ s₄.tgt := by simp only [ht2, ht3, ht4, htgt]
    have h1 := script_pads_lower hs₁ fun h => hY9 (by simp [hY_eq, h])
    have h3 := script_pads_lower hs₃ fun h => hY9 (by simp [hY_eq, h])
    have h2 : 2 * nA * vecLen d ≤ s₂.cost Costs.unit + s₂.tgt.count 5 :=
      script_leftBlocks_lower hno p.left (fun _ h => h) hs₂ (l := s₁.tgt) (r := s₃.tgt ++ s₄.tgt)
        (by simpa only [List.append_assoc, Y, d] using hY_eq.symm)
    have h4 := rep_count_le_cost hs₄
    have hcnt : Y.count 5 = s₁.tgt.count 5 + s₂.tgt.count 5 + s₃.tgt.count 5 + s₄.tgt.count 5 := by
      simp [hY_eq, List.count_append, Nat.add_assoc]
    have hpos : 1 ≤ (7 * P + nA) * vecLen d :=
      Nat.mul_pos (by have := List.length_pos_of_ne_nil hl; omega) (by simp [vecLen])
    have halg : (7 * P + nA) * vecLen d + (P + nA + 1) * vecLen d =
        4 * P * vecLen d + 2 * nA * vecLen d + 4 * P * vecLen d + vecLen d := by ring
    omega

/-- **Exact equivalence (`OV → Edit Distance`).** For every `OV` instance `p`,
`editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd ≤ (ovToEditDist p).target`
holds if and only if `p ∈ OV`. -/
theorem ovToEditDist_iff (p : OVInstance) :
    editDist Costs.unit (ovToEditDist p).fst (ovToEditDist p).snd ≤ (ovToEditDist p).target ↔
      p ∈ OV :=
  ⟨fun h => by_contra fun hno => Nat.not_lt_of_ge h (ovToEditDist_soundness hno),
    ovToEditDist_completeness⟩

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
    rw [List.sum_map_eq_length_mul fun a _ => wrapBlock_length _ (nvgA_length _ a), Nat.cast_id]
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
    rw [List.sum_map_eq_length_mul fun B hB => wrapBlock_length _ (mem_rightBlocks_length hB),
      Nat.cast_id, rightBlocks_length hemp.1 hemp.2]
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
      simp only [ovToEditDist, targetEditDist, hne, Bool.false_eq_true, ↓reduceIte]
      have hLv : vecLen (OV.dim p) ≤ 11 * (OV.dim p + 1) := by simp only [vecLen]; omega
      have hN : 7 * (p.left.length + p.right.length - 2) + p.left.length ≤
          8 * (p.left.length + p.right.length + 1) := by omega
      have hprod : (7 * (p.left.length + p.right.length - 2) + p.left.length) * vecLen (OV.dim p) ≤
          88 * M := (Nat.mul_le_mul hN hLv).trans_eq (by dsimp only [M]; ring)
      omega
  omega

/-! ### 4. `MultiTapeTM` `ComputableInOWithOutput` bound for `ovToEditDist` -/

private abbrev encF12 : Fin 12 ↪ List Bool := encFinEnum (Fin 12)

private theorem computableInPolyTime_repSym12 (c : Fin 12) (a b : ℕ) :
    ComputableInPolyTime (fun d : ℕ => List.replicate (a * d + b) c) encUnary (encList encF12) := by
  have hrep : ComputableInPolyTime (fun m : ℕ => List.replicate m c) encUnary (encList encF12) :=
    (OV.computableInO_replicateConst encF12 c).computableInPolyTime
      ⟨id, by fun_prop, fun m => by simp [encUnary_apply]⟩
      ⟨id, by fun_prop, fun m => by simp [encUnary_apply]⟩
  have hlin : ComputableInPolyTime (fun d : ℕ => a * d + b) encUnary encUnary := by polytime
  exact hrep.comp hlin

private theorem encList_vgCore (cg : Bool → List (Fin 12)) (u : List Bool) :
    encList encF12 (vgCore cg u) =
      (u.flatMap fun b => if b then encList encF12 ([3, 3] ++ cg true)
        else encList encF12 ([3, 3] ++ cg false)) ++ encList encF12 [3, 3] := by
  induction u with
  | nil => simp [vgCore]
  | cons b u ih =>
    cases b <;> simp only [vgCore, List.flatMap_cons, encList_append, ih, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_vgCore (cg : Bool → List (Fin 12)) :
    ComputableInPolyTime (vgCore cg) encBits (encList encF12) := by
  have hmap : ComputableInPolyTime
      (fun u : List Bool => u.flatMap fun b =>
        if b then encList encF12 ([3, 3] ++ cg true)
        else encList encF12 ([3, 3] ++ cg false)) encBits encBits :=
    (OV.computableInO_mapBitsConst _ _).computableInPolyTime
      ⟨id, by fun_prop, fun u => by simp [encBits_apply]⟩
      ⟨id, by fun_prop, fun u => by simp [encBits_apply]⟩
  have hcat : ComputableInPolyTime
      (fun u : List Bool => (u.flatMap fun b =>
        if b then encList encF12 ([3, 3] ++ cg true)
        else encList encF12 ([3, 3] ++ cg false)) ++ encList encF12 [3, 3]) encBits encBits := by
    polytime
  exact hcat.of_enc_eq (encD := encList encF12) (g := vgCore cg) fun u => by
    rw [encBits_apply, encList_vgCore]

private theorem computableInPolyTime_wrapSide (isLeft : Bool) :
    ComputableInPolyTime
      (fun q : ℕ × List Bool => wrapBlock q.1 (if isLeft then nvgA q.1 q.2 else nvgB q.1 q.2))
      (encProd encUnary encBits) (encList encF12) := by
  let cg := if isLeft then cgA else cgB
  have hd : ComputableInPolyTime (fun q : ℕ × List Bool => q.1)
      (encProd encUnary encBits) encUnary := by polytime
  have hvg := (computableInPolyTime_vgCore cg).comp OV.computableInPolyTime_padVec
  have h5 := (computableInPolyTime_repSym12 5 11 7).comp hd
  have h10 := (computableInPolyTime_repSym12 10 11 7).comp hd
  have h4 := (computableInPolyTime_repSym12 4 5 3).comp hd
  have h7 := (computableInPolyTime_repSym12 7 1 1).comp hd
  have h8 := (computableInPolyTime_repSym12 8 1 1).comp hd
  have h11 := (computableInPolyTime_repSym12 11 11 7).comp hd
  have hmid : ComputableInPolyTime (fun q : ℕ × List Bool =>
      List.replicate (1 * q.1 + 1) 7 ++ vgCore cg (OV.padVec q.1 q.2) ++
        List.replicate (1 * q.1 + 1) 8)
      (encProd encUnary encBits) (encList encF12) := by polytime
  have hnvg : ComputableInPolyTime
      (fun q : ℕ × List Bool => if isLeft then nvgA q.1 q.2 else nvgB q.1 q.2)
      (encProd encUnary encBits) (encList encF12) := by
    cases isLeft
    · exact ((ComputableInPolyTime.listAppend encF12).comp (hmid.prod h4)).of_enc_eq
        fun ⟨d, v⟩ => by simp [cg, nvgB, List.append_assoc]
    · exact ((ComputableInPolyTime.listAppend encF12).comp (h4.prod hmid)).of_enc_eq
        fun ⟨d, u⟩ => by simp [cg, nvgA, List.append_assoc]
  exact (by polytime : ComputableInPolyTime (fun q : ℕ × List Bool =>
      List.replicate (11 * q.1 + 7) 5 ++ List.replicate (11 * q.1 + 7) 10 ++
        (if isLeft then nvgA q.1 q.2 else nvgB q.1 q.2) ++
        List.replicate (11 * q.1 + 7) 11)
      (encProd encUnary encBits) (encList encF12)).of_enc_eq fun ⟨d, v⟩ => by
    simp [wrapBlock, vecLen]

private theorem computableInPolyTime_padBlock :
    ComputableInPolyTime padBlock encUnary (encList encF12) := by
  have h5 := computableInPolyTime_repSym12 5 11 7
  have h9 := computableInPolyTime_repSym12 9 33 21
  exact (by polytime : ComputableInPolyTime
    (fun d : ℕ => List.replicate (11 * d + 7) 5 ++ List.replicate (33 * d + 21) 9)
    encUnary (encList encF12)).of_enc_eq fun d => by
    simp [padBlock, vecLen, show 3 * (11 * d + 7) = 33 * d + 21 by omega]

private theorem computableInPolyTime_wrapDummy :
    ComputableInPolyTime (fun d => wrapBlock d (dummyB d)) encUnary (encList encF12) := by
  have h5 := computableInPolyTime_repSym12 5 11 7
  have h10 := computableInPolyTime_repSym12 10 11 7
  have h6 := computableInPolyTime_repSym12 6 11 7
  have h11 := computableInPolyTime_repSym12 11 11 7
  exact (by polytime : ComputableInPolyTime
    (fun d : ℕ => List.replicate (11 * d + 7) 5 ++ List.replicate (11 * d + 7) 10 ++
      List.replicate (11 * d + 7) 6 ++ List.replicate (11 * d + 7) 11)
    encUnary (encList encF12)).of_enc_eq fun d => by
    simp [wrapBlock, dummyB, vecLen]

private theorem exists_computableInO_ovEditSide {cnt : OVInstance → ℕ}
    {side : OVInstance → List (List Bool)} {pad : ℕ → List (Fin 12)} {isLeft : Bool}
    (hcnt : ComputableInOWithOutput cnt encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length))
    (hpad : ComputableInPolyTime pad encUnary (encList encF12))
    (hmax : ∀ p, listMax List.length (side p) ≤ OV.dim p)
    (hside : ComputableInOWithOutput side encOV (encList encBits)
      (fun p => (encOV p).length) (fun p => (encOV p).length)) :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance =>
        (List.replicate (cnt p) (pad (OV.dim p))).flatten ++
          (side p).flatMap (fun v =>
            wrapBlock (OV.dim p) (if isLeft then nvgA (OV.dim p) v else nvgB (OV.dim p) v)) ++
          (List.replicate (cnt p) (pad (OV.dim p))).flatten ++
          List.replicate (vecLen (OV.dim p)) 5) encOV (encList encF12)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Ep, hpads⟩ := OV.exists_computableInO_repBlock hcnt hpad
  obtain ⟨Em, hmid⟩ := OV.exists_computableInO_streamOV hmax hside
    (computableInPolyTime_wrapSide isLeft)
  obtain ⟨E5, htail⟩ := OV.exists_computableInO_of_dim (computableInPolyTime_repSym12 5 11 7)
  exact ⟨_, OV.computableInO_listAppend_polyDim
    (OV.computableInO_listAppend_polyDim (OV.computableInO_listAppend_polyDim hpads hmid) hpads)
    htail⟩

end EditDistReduction

/-- **`MultiTapeTM` time and space bound for `ovToEditDist`.** `ovToEditDist` is computable in
`ComputableInOWithOutput` time and charged workspace
`O((|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E)`. -/
theorem OV.exists_computableInO_ovToEditDist :
    ∃ E : ℕ, ComputableInOWithOutput EditDistReduction.ovToEditDist encOV encEditDistFin12
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  have hP_bd (p : OVInstance) :
      (encOV p).length + (encOV p).length +
        (encUnary (p.left.length + p.right.length)).length +
        (encUnary (p.left.length + p.right.length - 1)).length ≤ 8 * ((encOV p).length + 1) := by
    have hL := OV.left_length_le_encOV p
    have hR := OV.right_length_le_encOV p
    enc_len []
  have hP : ComputableInOWithOutput (fun p : OVInstance => p.left.length + p.right.length - 2)
      encOV encUnary (fun p => (encOV p).length) (fun p => (encOV p).length) :=
    (ComputableInOWithOutput.unaryPred'.comp (ComputableInOWithOutput.unaryPred'.comp
      (OV.computableInO_unaryAdd OV.computableInO_lenA OV.computableInO_lenB))).mono 8
      (fun p => by simpa only [Function.comp_apply] using hP_bd p)
      (fun p => by simpa only [Function.comp_apply] using hP_bd p)
  have hAm1 : ComputableInOWithOutput (fun p : OVInstance => p.left.length - 1) encOV encUnary
      (fun p => (encOV p).length) (fun p => (encOV p).length) := by
    refine (ComputableInOWithOutput.unaryPred'.comp OV.computableInO_lenA).mono 4
      (fun p => ?_) (fun p => ?_)
    all_goals
      have hL := OV.left_length_le_encOV p
      enc_len []
  obtain ⟨E₁, hX⟩ := EditDistReduction.exists_computableInO_ovEditSide (isLeft := true)
    hP EditDistReduction.computableInPolyTime_padBlock OV.listMax_left_le_dim encOV_left_inO
  obtain ⟨E₂, hY⟩ := EditDistReduction.exists_computableInO_ovEditSide (isLeft := false)
    hAm1 EditDistReduction.computableInPolyTime_wrapDummy OV.listMax_right_le_dim encOV_right_inO
  have hT : ComputableInOWithOutput
      (fun p : OVInstance =>
        EditDistReduction.targetEditDist p.left.length p.right.length (OV.dim p))
      encOV encNat
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ 1)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ 1) :=
    (OV.computableInO_of_ovStatsBin (f := fun q => EditDistReduction.targetEditDist q.1.1 q.1.2 q.2)
      (by polytime [EditDistReduction.targetEditDist, EditDistReduction.vecLen])).mono 1
      (fun p => by simp only [pow_one]; nlinarith)
      (fun p => by simp only [pow_one]; nlinarith)
  have hcomb := OV.computableInO_isEmpty.ite
    (ComputableInOWithOutput.const
      (encMid := encProd (encList (encFinEnum (Fin 12)))
        (encProd (encList (encFinEnum (Fin 12))) encNat))
      (([0] : List (Fin 12)), (([1] : List (Fin 12)), 0)))
    (hX.prod (hY.prod hT))
  set E := max E₁ E₂ + 1
  refine ⟨E, (hcomb.of_enc_eq (g := EditDistReduction.ovToEditDist) (encC := encEditDistFin12)
    fun p => by
      by_cases h : p.left.isEmpty || p.right.isEmpty <;>
        simp [h, EditDistReduction.ovToEditDist, EditDistReduction.rightBlocks,
          encEditDistFin12_apply, encEditDistFin12Fields, encProd_apply, List.flatMap_append,
          List.flatMap_replicate, List.flatMap_map]).mono 16 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := p.left.length + p.right.length
    set d := OV.dim p
    have henc := OV.length_encOV_le_polyDim p (by omega : 1 ≤ E)
    have hEp (Ei : ℕ) (h : Ei ≤ E) : (N + 1) * (d + 1) ^ Ei ≤ (N + 1) * (d + 1) ^ E :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
    have hE1 := hEp E₁ (by omega)
    have hE2 := hEp E₂ (by omega)
    have hE3 := hEp 1 (by omega)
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
    (fun p => (mem_EditDistFin12_iff _).trans (EditDistReduction.ovToEditDist_iff p))
    hred hε.le hED⟩

/-- **Conditional `OVH` hardness of unit-cost Edit Distance (`EditDistFin12`, encoding-length form,
original 12-symbol gadget construction inspired by [BackursIndyk2015]).** Under moderate-dimension
`OVH`, for every `ε > 0`, `EditDistFin12` is not decidable in time
`O(|encEditDistFin12 inst| ^ (2 - ε))`. -/
theorem not_decidableInTimeO_editDistFin12_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO EditDistFin12 encEditDistFin12 fun inst =>
      ((encEditDistFin12 inst).length : ℝ) ^ (2 - ε) := by
  obtain ⟨E, hred⟩ := OV.exists_computableInO_ovToEditDist
  exact OV.not_decidableInTimeO_of_OVH_reduction
    (fun p => (mem_EditDistFin12_iff _).trans (EditDistReduction.ovToEditDist_iff p))
    hred hOVH hε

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
