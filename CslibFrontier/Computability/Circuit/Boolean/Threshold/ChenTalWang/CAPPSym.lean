/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.CAPPSymAlg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic `2 ^ (n - n ^ (ε / 100))`-Time CAPP for `⊕₂ ∘ SYM ∘ THR` (Theorem 5.4)

Formalizes [Chen, Tal, Wang, Section 5.2, Theorem 5.4, pp. 16–18][ChenTalWang2026] on native
deterministic multi-tape Turing machines (`Turing.MultiTapeTM`): for every `0 < ε < 1`, constant
`K₀ : ℝ`, and polynomial weight-bit exponent `d_w : ℕ`, there is a deterministic algorithm running
in time and space `≤ 2 ^ (n - n ^ (ε / 100))` that approximates the acceptance probability of any
`⊕₂ ∘ SYM^{≤ K₀ n^{2.5 - ε}} ∘ THR` circuit to additive error `≤ n ^ (-ε / 4) = o(1)`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.symCappEstTime_le_of_regime`: explicit `MultiTapeTM` runtime
  and space bound in the Theorem 5.4 parameter regime.
* `Cslib.Circuits.Boolean.ChenTalWang.exists_capp_xor_symThr`: **Theorem 5.4** of
  [ChenTalWang2026].

## References

* [L. Chen, A. Tal, Y. Wang, *Super-Quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  STOC 2026 / ECCC TR26-039, Section 5.2, Theorem 5.4, pp. 16–18][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Filter Finset Cslib Cslib.BitString
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM

/-! ### 1. Encoding-size, bad-column, and per-step trajectory bounds -/

/-- `ctwPartK p q n` never exceeds `n`. -/
theorem ctwPartK_le (p q n : ℕ) : ctwPartK p q n ≤ n := min_le_left _ _

/-- Polynomial upper bound on `(encXorSymThrCircuit C).length` from gate count, arity, and
weight-bit bounds. -/
theorem encXorSymThrCircuit_length_le {C : XorSymThrCircuit} {d_w : ℕ}
    (ht1 : C.leftTable.length ≤ C.leftGates.length + 1)
    (ht2 : C.rightTable.length ≤ C.rightGates.length + 1)
    (hlen : ∀ L ∈ C.leftGates ++ C.rightGates, L.weights.length ≤ C.n)
    (hW : C.maxWeightBits ≤ C.n ^ d_w) :
    (encXorSymThrCircuit C).length ≤
      32 * (C.leftGates.length + C.rightGates.length + 1) * (C.n + 1) * (C.n ^ d_w + 1) := by
  have hgates (gs : List IntLTFCode) (hsub : ∀ L ∈ gs, L ∈ C.leftGates ++ C.rightGates)
      (hwb : listMax ltfWeightBits gs ≤ C.n ^ d_w) :
      (encList encIntLTFCode gs).length ≤
        gs.length * (2 * ((4 * C.n + 1) * (C.n ^ d_w + 1)) + 1) :=
    length_encList_le_mul encIntLTFCode le_rfl fun L hL =>
      length_encIntLTFCode_le_of_bits (hlen L (hsub L hL)) ((le_listMax hL).trans hwb)
  have hG1 := hgates C.leftGates (fun L hL => List.mem_append_left _ hL)
    ((le_max_left _ _).trans hW)
  have hG2 := hgates C.rightGates (fun L hL => List.mem_append_right _ hL)
    ((le_max_right _ _).trans hW)
  rw [encXorSymThrCircuit_apply, encXorSymThrCircuitFields]
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
  have hprod1 : (4 * C.n + 1) * (C.n ^ d_w + 1) ≤ 4 * (C.n + 1) * (C.n ^ d_w + 1) := by nlinarith
  have hm1 : C.leftGates.length * (2 * ((4 * C.n + 1) * (C.n ^ d_w + 1)) + 1) ≤
      9 * C.leftGates.length * (C.n + 1) * (C.n ^ d_w + 1) := by nlinarith
  have hm2 : C.rightGates.length * (2 * ((4 * C.n + 1) * (C.n ^ d_w + 1)) + 1) ≤
      9 * C.rightGates.length * (C.n + 1) * (C.n ^ d_w + 1) := by nlinarith
  have h1 : 1 ≤ (C.n + 1) * (C.n ^ d_w + 1) := by nlinarith
  nlinarith

/-- Explicit power-of-two upper bound on `singlePolyBoxN p q n m`. -/
theorem singlePolyBoxN_le_two_pow {p q n m : ℕ}
    (hm : m + 1 ≤ 2 ^ ctwL n) (hw : 2 * ctwW p q n + 1 ≤ 2 ^ ctwL n) :
    singlePolyBoxN p q n m ≤ 2 ^ (ctwL n * (2 * ctwW p q n + 2) * (ctwK n + 1)) := by
  unfold singlePolyBoxN
  have hbase : (m + 1) * (2 * ctwW p q n + 1) * (m + 1) ^ (2 * ctwW p q n) ≤
      2 ^ (ctwL n * (2 * ctwW p q n + 2)) := by
    calc _ ≤ 2 ^ ctwL n * 2 ^ ctwL n * (2 ^ ctwL n) ^ (2 * ctwW p q n) :=
          Nat.mul_le_mul (Nat.mul_le_mul hm hw) (Nat.pow_le_pow_left hm _)
      _ = 2 ^ (ctwL n * (2 * ctwW p q n + 2)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  calc _ ≤ (2 ^ (ctwL n * (2 * ctwW p q n + 2))) ^ (ctwK n + 1) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (ctwL n * (2 * ctwW p q n + 2) * (ctwK n + 1)) := (pow_mul _ _ _).symm

/-- Bad-column fraction bound for Theorem 5.4 via `countP_badColumns_findGoodPartition_le`. -/
theorem symCapp_badCols_frac_le {p q : ℕ} {C : XorSymThrCircuit} {K₀ ε : ℝ}
    (hn : 0 < C.n)
    (hm1 : (C.leftGates.length : ℝ) ≤ max K₀ 1 * (C.n : ℝ) ^ (5 / 2 - ε))
    (hm2 : (C.rightGates.length : ℝ) ≤ max K₀ 1 * (C.n : ℝ) ^ (5 / 2 - ε))
    (hk_hi : (ctwPartK p q C.n : ℝ) ≤ 2 * (C.n : ℝ) ^ (((p : ℝ) / q) / 20))
    (hT_lo : (C.n : ℝ) ^ (2 - 3 * ((p : ℝ) / q) / 5) / 2 ≤ ((ctwFreeT p q C.n + 1 : ℕ) : ℝ))
    (hdom : 32 * max K₀ 1 * (C.n : ℝ) ^ (13 / 20 * ((p : ℝ) / q) - ε) ≤
      (1 / 2) * (C.n : ℝ) ^ (-ε / 4)) :
    (((classifyAllColumns C.n (findGoodPartition C.n (ctwPartK p q C.n)
          (C.leftGates ++ C.rightGates)) (C.leftGates ++ C.rightGates)).countP
        fun ρ => decide (ctwFreeT p q C.n < ρ.countP Option.isNone)) : ℝ) /
      (2 : ℝ) ^ (C.n - ctwPartK p q C.n) ≤ (1 / 2) * (C.n : ℝ) ^ (-ε / 4) := by
  set gs := C.leftGates ++ C.rightGates
  set k := ctwPartK p q C.n
  set I := findGoodPartition C.n k gs
  set cols := classifyAllColumns C.n I gs
  have hcnt_eq : (cols.countP fun ρ => decide (ctwFreeT p q C.n < ρ.countP Option.isNone)) =
      (cols.countP fun ρ =>
        decide (ctwFreeT p q C.n < #(partialAssignmentOfList (m := gs.length) ρ).free)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1; refine List.filter_congr fun ρ hρ => ?_
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hρ
    rw [card_free_partialAssignmentOfList_eq_countP (length_classifyColumn C.n I gs z)]
  rw [hcnt_eq]
  have hmk := countP_badColumns_findGoodPartition_le hn (ctwPartK_le p q C.n) gs (ctwFreeT p q C.n)
  set X : ℝ := (C.n : ℝ)
  set α : ℝ := (p : ℝ) / q
  have hX0 : 0 < X := Nat.cast_pos.mpr hn
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (C.n - k) := by positivity
  have hT_pos : (0 : ℝ) < ((ctwFreeT p q C.n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ h2_pos]
  have hgs_le : (gs.length : ℝ) ≤ 2 * max K₀ 1 * X ^ (5 / 2 - ε) := by
    simp only [gs, List.length_append, Nat.cast_add]; linarith
  have hsqrt : (4 * ((k : ℝ) / X) * Real.sqrt X) ≤ 8 * X ^ (α / 20 - 1 / 2) := by
    rw [Real.sqrt_eq_rpow]
    have hdiv : (k : ℝ) / X * X ^ (1 / 2 : ℝ) ≤ 2 * X ^ (α / 20) / X * X ^ (1 / 2 : ℝ) := by gcongr
    have heq : 2 * X ^ (α / 20) / X * X ^ (1 / 2 : ℝ) = 2 * X ^ (α / 20 - 1 / 2) := by
      rw [show (2 * X ^ (α / 20)) / X * X ^ (1 / 2 : ℝ) =
          2 * (X ^ (α / 20) / X ^ (1 : ℝ) * X ^ (1 / 2 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_sub hX0, ← Real.rpow_add hX0]
      congr 2; ring
    linarith
  have hnum : (gs.length : ℝ) * (4 * ((k : ℝ) / X) * Real.sqrt X) ≤
      16 * max K₀ 1 * X ^ (5 / 2 - ε + (α / 20 - 1 / 2)) := by
    calc _ ≤ (2 * max K₀ 1 * X ^ (5 / 2 - ε)) * (8 * X ^ (α / 20 - 1 / 2)) :=
          mul_le_mul hgs_le hsqrt (by positivity) (by positivity)
      _ = 16 * max K₀ 1 * (X ^ (5 / 2 - ε) * X ^ (α / 20 - 1 / 2)) := by ring
      _ = _ := by rw [← Real.rpow_add hX0]
  have hdiv2 : (gs.length : ℝ) * (4 * ((k : ℝ) / X) * Real.sqrt X) /
      ((ctwFreeT p q C.n + 1 : ℕ) : ℝ) ≤ 32 * max K₀ 1 * X ^ (13 / 20 * α - ε) := by
    refine (div_le_div₀ (by positivity) hnum (by positivity) hT_lo).trans_eq ?_
    rw [div_div_eq_mul_div,
      show 16 * max K₀ 1 * X ^ (5 / 2 - ε + (α / 20 - 1 / 2)) * 2 / X ^ (2 - 3 * α / 5) =
        32 * max K₀ 1 * (X ^ (5 / 2 - ε + (α / 20 - 1 / 2)) / X ^ (2 - 3 * α / 5)) by ring,
      ← Real.rpow_sub hX0]
    congr 2; ring
  have hbad' : ((cols.countP fun ρ =>
      decide (ctwFreeT p q C.n < #(partialAssignmentOfList (m := gs.length) ρ).free)) : ℝ) ≤
      (2 : ℝ) ^ (C.n - k) * ((gs.length : ℝ) * (4 * ((k : ℝ) / X) * Real.sqrt X) /
        ((ctwFreeT p q C.n + 1 : ℕ) : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hT_pos]; exact hmk.trans_eq (by ring)
  calc _ ≤ (2 : ℝ) ^ (C.n - k) * (32 * max K₀ 1 * X ^ (13 / 20 * α - ε)) :=
        hbad'.trans (mul_le_mul_of_nonneg_left hdiv2 h2_pos.le)
    _ ≤ (2 : ℝ) ^ (C.n - k) * ((1 / 2) * X ^ (-ε / 4)) :=
        mul_le_mul_of_nonneg_left hdom h2_pos.le
    _ = (1 / 2) * X ^ (-ε / 4) * (2 : ℝ) ^ (C.n - k) := by ring

/-- State-size and width bounds along every trajectory iterate `j ≤ symCappTotalSteps p q C`. -/
theorem symCapp_step_state_enc_le {p q E_deg : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg)
    (hsteps_lt : symCappTotalSteps p q C + 1 ≤ 2 ^ C.n)
    (hRL_le : 2 * ctwR p q C.n * ctwL C.n ≤ C.n)
    (j : ℕ) (hj : j ≤ symCappTotalSteps p q C) :
    let st := (symCappStep p q)^[j] (symCappInit p q C)
    (encNat st.acc).length ≤ 3 * C.n ∧
    (encSymCappState st).length ≤ 64 * 2 ^ (C.n - ctwPartK p q C.n) * (C.n ^ (E_deg + 2) + 1) ∧
    symCappStepW p q st ≤ 50 * (C.n ^ (E_deg + 2) + 1) := by
  intro st
  set gs := C.leftGates ++ C.rightGates
  set k := ctwPartK p q C.n
  set I := findGoodPartition C.n k gs
  have hI := sublistsOfLen_range_props
    (findGoodPartition_mem_sublistsOfLen (ctwPartK_le p q C.n) gs)
  have hI_len : I.length = k := hI.1
  obtain ⟨hstC, hstI, hstCols, hstIdx, hstAcc⟩ := symCappStep_iter_spec p q C j
  change st.C = C at hstC
  change st.I = I at hstI
  change st.cols = classifyAllColumns C.n I gs at hstCols
  change st.idx = j at hstIdx
  change st.acc = _ at hstAcc
  have hcols_len : st.cols.length = 2 ^ (C.n - k) := by
    rw [hstCols, length_classifyAllColumns, hI_len]
  have hn_pos : 1 ≤ C.n := by omega
  have hI_enc : (encList encNat I).length ≤ 3 * C.n ^ 2 := by
    refine (length_encList_le_mul encNat (b := C.n) (hI_len.le.trans (ctwPartK_le p q C.n))
      fun i hi => by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_self i).trans (hI.2.2 i hi).le).trans ?_
    nlinarith
  have hcol_row : ∀ ρ ∈ st.cols,
      (encList (encSilentOption encBool) ρ).length ≤ 10 * C.n ^ E_deg := by
    intro ρ hρ
    rw [hstCols] at hρ
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hρ
    refine (length_encList_le_mul (encSilentOption encBool) (b := 2) (by rw [length_classifyColumn])
      fun o _ => by cases o with | none => simp | some b => simp [encBool_apply]).trans ?_
    have hm1 := (xorSymThrCircuit_field_le_enc C).2.1
    have hm2 := (xorSymThrCircuit_field_le_enc C).2.2.1
    simp only [gs, List.length_append]; omega
  have hcols_enc : (encList (encList (encSilentOption encBool)) st.cols).length ≤
      2 ^ (C.n - k) * (20 * C.n ^ E_deg + 1) := by
    rw [← hcols_len]
    exact (length_encList_le_mul _ le_rfl hcol_row).trans_eq (by ring)
  have hidx_enc : (encNat st.idx).length ≤ C.n := by
    rw [hstIdx, length_encNat_eq_size]; exact Nat.size_le.mpr (by omega)
  have hacc_enc : (encNat st.acc).length ≤ 3 * C.n := by
    rw [length_encNat_eq_size]
    have hsum_le : st.acc ≤ j * (2 ^ (C.n - k) * 2 ^ (k + 1)) := by
      rw [hstAcc]
      calc _ ≤ ∑ _t ∈ Finset.range j, (2 ^ (C.n - k) * 2 ^ (k + 1)) :=
            Finset.sum_le_sum fun t _ => by
              rcases symCappDecode p q C t with ⟨seed, a₁, a₂⟩
              dsimp only
              have hle := sumMatchingCounts_le_mul (symCappInit p q C).cols
                (polyThrColumnCounts C.n (symCappInit p q C).I (C.leftGates ++ C.rightGates)
                  (symCappTuplePoly p q C seed a₁ a₂))
                (symCappKeep p q C seed a₁ a₂) (M := 2 ^ (I.length + 1)) fun v hv => by
                  simp only [polyThrColumnCounts, List.mem_map] at hv
                  obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ (Nat.two_pow_pos _)
              have hcl : (symCappInit p q C).cols.length = 2 ^ (C.n - k) := by
                simp only [symCappInit, length_classifyAllColumns]
                exact congrArg (fun m => 2 ^ (C.n - m)) hI_len
              simpa only [hcl, hI_len] using hle
        _ = j * (2 ^ (C.n - k) * 2 ^ (k + 1)) := by simp
    have hk_le : k ≤ C.n := ctwPartK_le p q C.n
    have h1 : 2 ^ (C.n - k) * 2 ^ (k + 1) = 2 ^ (C.n + 1) := by
      rw [← pow_add, show C.n - k + (k + 1) = C.n + 1 by omega]
    rw [h1] at hsum_le
    have hlt : st.acc < 2 ^ (3 * C.n) := calc
      st.acc ≤ j * 2 ^ (C.n + 1) := hsum_le
      _ < 2 ^ C.n * 2 ^ (C.n + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (2 * C.n + 1) := (pow_add 2 C.n (C.n + 1)).symm.trans (by congr 1; omega)
      _ ≤ 2 ^ (3 * C.n) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.size_le.mpr hlt
  have hEe : C.n ^ E_deg ≤ C.n ^ (E_deg + 2) := Nat.pow_le_pow_right hn_pos (by omega)
  have hnp : C.n ^ 2 ≤ C.n ^ (E_deg + 2) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn1 : C.n ≤ C.n ^ (E_deg + 2) := Nat.le_self_pow (by omega) _
  have h2 : 1 ≤ 2 ^ (C.n - k) := Nat.one_le_two_pow
  refine ⟨hacc_enc, ?_, ?_⟩
  · rw [encSymCappState_apply, encSymCappStateFields]
    simp only [length_encProd, hstC, hstI]
    nlinarith
  · unfold symCappStepW
    rw [hstC, hstI]
    have hlm := listMax_le hcol_row
    have hcs : st.cols.length.size ≤ C.n + 1 := by
      rw [hcols_len]; exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
    nlinarith

/-! ### 2. Batch-evaluator and total-runtime bounds in the Theorem 5.4 regime -/

/-- The `𝔽₂`-polynomial compiled at iterate `j` of `symCappStep p q` on `C`. -/
@[expose] noncomputable def symCappIterPoly (p q : ℕ) (C : XorSymThrCircuit) (j : ℕ) : F2Poly :=
  let st := (symCappStep p q)^[j] (symCappInit p q C)
  let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
  symCappTuplePoly p q st.C seed a₁ a₂

/-- Term-count and degree bounds on `symCappIterPoly p q C j`. -/
theorem symCappIterPoly_terms_degree_le {p q : ℕ} {C : XorSymThrCircuit}
    (hm1L : C.leftGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hm2L : C.rightGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hwL : 2 * ctwW p q C.n + 1 ≤ 2 ^ ctwL C.n) (j : ℕ) :
    let P := symCappIterPoly p q C j
    let L0 := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1)
    P.terms.length ≤ 2 ^ (L0 + 1) ∧ P.degree ≤ (ctwK C.n + 1) * (2 * ctwW p q C.n) := by
  intro P L0
  set st := (symCappStep p q)^[j] (symCappInit p q C)
  have hstC : st.C = C := (symCappStep_iter_spec p q C j).1
  have hsp1 := singlePolyBoxN_le_two_pow (p := p) (q := q) hm1L hwL
  have hsp2 := singlePolyBoxN_le_two_pow (p := p) (q := q) hm2L hwL
  have hP_def : P = let (seed, a₁, a₂) := symCappDecode p q C st.idx
      symCappTuplePoly p q C seed a₁ a₂ := by
    dsimp only [P, symCappIterPoly]; rw [hstC]
  rcases hdec : symCappDecode p q C st.idx with ⟨seed, a₁, a₂⟩
  rw [hdec] at hP_def
  dsimp only at hP_def
  constructor
  · have hb1 := (listApproxPolyFor_bounds (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
      C.leftGates.length (ctwW p q C.n) seed a₁).1
    have hb2 := (listApproxPolyFor_bounds (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
      C.rightGates.length (ctwW p q C.n) seed a₂).1
    have hP_eq : P.terms.length ≤ (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
        C.leftGates.length (ctwW p q C.n) seed a₁).length +
        (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
        C.rightGates.length (ctwW p q C.n) seed a₂).length := by
      rw [hP_def]; unfold symCappTuplePoly
      simp only [List.length_append, List.length_map]
      exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)
    unfold singlePolyBoxN at hsp1 hsp2
    exact hP_eq.trans ((Nat.add_le_add (hb1.trans hsp1) (hb2.trans hsp2)).trans
      (by dsimp only [L0]; rw [pow_succ]; omega))
  · exact listMax_le fun mon hmon => by
      rw [hP_def] at hmon; unfold symCappTuplePoly at hmon
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hmon
      rcases hmon with ⟨e, ⟨he, _⟩, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩
      · exact ((listApproxPolyFor_bounds _ _ _ _ _ _ _).2 e he).2.1
      · simp only [List.length_map]; exact ((listApproxPolyFor_bounds _ _ _ _ _ _ _).2 e he).2.1

/-- Power-of-two upper bound on `dorMaxLen C.n (C.leftGates ++ C.rightGates) + 1`. -/
theorem symCapp_dorMaxLen_le_two_pow {d_w : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hW_bd : C.maxWeightBits ≤ C.n ^ d_w) :
    dorMaxLen C.n (C.leftGates ++ C.rightGates) + 1 ≤
      2 ^ ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) := by
  set gs := C.leftGates ++ C.rightGates
  have hn_pos : 1 ≤ C.n := by omega
  have hmx : listMax ltfWeightBits gs ≤ C.n ^ d_w := listMax_le fun L hL => by
    simp only [gs, List.mem_append] at hL
    rcases hL with hL | hL
    · exact ((le_listMax hL).trans (le_max_left _ _)).trans hW_bd
    · exact ((le_listMax hL).trans (le_max_right _ _)).trans hW_bd
  have hn2 : C.n < 2 ^ (Nat.log 2 C.n + 1) := Nat.lt_pow_succ_log_self one_lt_two C.n
  have h1 : dorMaxLen C.n gs + 1 ≤ 16 * C.n ^ (d_w + 2) := by
    unfold dorMaxLen
    have hmul := Nat.mul_le_mul hmx
      (show (C.n + 1) * (C.n + 2) ≤ 4 * C.n ^ 2 by nlinarith only [h8n])
    have hpow : C.n ^ d_w * (4 * C.n ^ 2) = 4 * C.n ^ (d_w + 2) := by rw [pow_add]; ring
    have hone : 1 ≤ C.n ^ (d_w + 2) := Nat.one_le_pow _ _ hn_pos
    omega
  calc dorMaxLen C.n gs + 1 ≤ 2 ^ 4 * (2 ^ (Nat.log 2 C.n + 1)) ^ (d_w + 2) :=
        h1.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn2.le _))
    _ = 2 ^ ((d_w + 2) * (Nat.log 2 C.n + 1) + 4) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) :=
        Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 4)

/-- Term-count, degree, batch-size, and Coppersmith-regime bounds for the `symCappStep` batch
evaluation input at iterate `j`. -/
theorem symCapp_polyThr_batchN_le {p q d_w : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hW_bd : C.maxWeightBits ≤ C.n ^ d_w)
    (hm1L : C.leftGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hm2L : C.rightGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hwL : 2 * ctwW p q C.n + 1 ≤ 2 ^ ctwL C.n)
    (hreg_exp :
      let Pexp := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) +
        (ctwK C.n + 1) * (2 * ctwW p q C.n) * ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) + 8
      27 * ((2 * ctwPartK p q C.n + 3) * (Pexp + 2 * ctwPartK p q C.n + 4)) + 54 ≤
        (C.n - ctwPartK p q C.n + 1) / 2)
    (j : ℕ) :
    let st := (symCappStep p q)^[j] (symCappInit p q C)
    let P := symCappIterPoly p q C j
    let bIn : PolyThrBatchIn := ((st.C.n, st.I), (st.C.leftGates ++ st.C.rightGates, P))
    let L0 := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1)
    let Pexp := L0 +
      (ctwK C.n + 1) * (2 * ctwW p q C.n) * ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) + 8
    let Bexp := (2 * ctwPartK p q C.n + 3) * (Pexp + 2 * ctwPartK p q C.n + 4)
    P.terms.length ≤ 2 ^ (L0 + 1) ∧
    P.degree ≤ (ctwK C.n + 1) * (2 * ctwW p q C.n) ∧
    polyThrBatchN bIn ≤ 2 ^ Bexp ∧
    (let inst := polyThrBatchInst st.C.n st.I (st.C.leftGates ++ st.C.rightGates) P
     (4 * inst.gates.length * (max 1 (inst.gates.length * 2)) ^ 2) ^ 9 ≤
       2 ^ (((compIndices st.C.n st.I).length + 1) / 2)) := by
  intro st P bIn L0 Pexp Bexp
  set gs := C.leftGates ++ C.rightGates
  set k := ctwPartK p q C.n
  set I := findGoodPartition C.n k gs
  have hI := sublistsOfLen_range_props
    (findGoodPartition_mem_sublistsOfLen (ctwPartK_le p q C.n) gs)
  have hI_len : I.length = k := hI.1
  have hm' : (compIndices C.n I).length = C.n - k := by
    rw [(length_compIndices hI.2.1 hI.2.2).1, hI_len]
  obtain ⟨hstC, hstI, _, _, _⟩ := symCappStep_iter_spec p q C j
  change st.C = C at hstC
  change st.I = I at hstI
  obtain ⟨hP_len, hP_deg⟩ := symCappIterPoly_terms_degree_le hm1L hm2L hwL j
  change P.terms.length ≤ 2 ^ (L0 + 1) at hP_len
  change P.degree ≤ (ctwK C.n + 1) * (2 * ctwW p q C.n) at hP_deg
  have hdor := symCapp_dorMaxLen_le_two_pow h8n hW_bd
  have hes : polyThrEsMaxLen C.n gs P + 1 ≤ 2 ^ Pexp := by
    unfold polyThrEsMaxLen
    have h1 : (P.terms.length + 1) * (dorMaxLen C.n gs + 1) ^ P.degree ≤
        2 ^ (L0 + 2) * (2 ^ ((d_w + 4) * (Nat.log 2 C.n + 1) + 4)) ^
          ((ctwK C.n + 1) * (2 * ctwW p q C.n)) :=
      Nat.mul_le_mul (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L0 + 1); omega)
        ((Nat.pow_le_pow_left hdor _).trans (Nat.pow_le_pow_right Nat.one_le_two_pow hP_deg))
    rw [← pow_mul, ← pow_add] at h1
    have h2 : 2 ^ (L0 + 2 + ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) *
        ((ctwK C.n + 1) * (2 * ctwW p q C.n))) + 1 ≤
        2 ^ (L0 + 2 + ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) *
          ((ctwK C.n + 1) * (2 * ctwW p q C.n)) + 1) := by
      have hone : 1 ≤ 2 ^ (L0 + 2 + ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) *
          ((ctwK C.n + 1) * (2 * ctwW p q C.n))) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hexp : L0 + 2 + ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) *
        ((ctwK C.n + 1) * (2 * ctwW p q C.n)) + 1 ≤ Pexp := by
      rw [Nat.mul_comm ((d_w + 4) * (Nat.log 2 C.n + 1) + 4)]; dsimp only [Pexp]; omega
    exact (Nat.add_le_add_right h1 1).trans (h2.trans (Nat.pow_le_pow_right (by decide) hexp))
  have hBN : polyThrBatchN bIn ≤ 2 ^ Bexp := by
    dsimp only [bIn]; rw [hstC, hstI]; unfold polyThrBatchN; dsimp only; rw [hI_len]
    have h1 : 2 * k + 2 ≤ 2 ^ (2 * k + 2) := (Nat.lt_two_pow_self (n := 2 * k + 2)).le
    have h2 : (polyThrEsMaxLen C.n gs P + 1) ^ (2 * k + 2) ≤ 2 ^ (Pexp * (2 * k + 2)) :=
      (Nat.pow_le_pow_left hes _).trans_eq (pow_mul _ _ _).symm
    have hBexp : (2 * k + 2) + (2 * k + 2) + Pexp * (2 * k + 2) ≤ Bexp := by
      calc (2 * k + 2) + (2 * k + 2) + Pexp * (2 * k + 2)
          = (2 * k + 2) * (Pexp + 2) := by ring
        _ ≤ (2 * k + 3) * (Pexp + 2 * k + 4) :=
          Nat.mul_le_mul (Nat.le_succ _) (by omega)
    calc _ ≤ 2 ^ (2 * k + 2) * 2 ^ (2 * k + 2) * 2 ^ (Pexp * (2 * k + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
      _ = 2 ^ ((2 * k + 2) + (2 * k + 2) + Pexp * (2 * k + 2)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ Bexp := Nat.pow_le_pow_right (by decide) hBexp
  refine ⟨hP_len, hP_deg, hBN, ?_⟩
  intro inst
  have hM2 : inst.gates.length ≤ 2 ^ Bexp :=
    ((gates_length_polyThrBatchInst_le _ _ _ _).trans (by
      unfold polyThrBatchN
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans hBN
  have hmax : max 1 (inst.gates.length * 2) ≤ 2 ^ (Bexp + 1) :=
    max_le Nat.one_le_two_pow (by rw [pow_succ]; omega)
  have hbase : 4 * inst.gates.length * (max 1 (inst.gates.length * 2)) ^ 2 ≤ 2 ^ (3 * Bexp + 4) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hM2) (Nat.pow_le_pow_left hmax 2)).trans_eq
      (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring)
  rw [hstC, hstI, hm']
  have hreg_b : 27 * Bexp + 36 ≤ (C.n - k + 1) / 2 :=
    (Nat.add_le_add_left (by decide : 36 ≤ 54) (27 * Bexp)).trans hreg_exp
  calc _ ≤ (2 ^ (3 * Bexp + 4)) ^ 9 := Nat.pow_le_pow_left hbase 9
    _ = 2 ^ (27 * Bexp + 36) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2 ^ ((C.n - k + 1) / 2) := Nat.pow_le_pow_right (by decide) hreg_b

/-- Polynomial width bound on `polyThrBatchBaseW` at iterate `j` of `symCappStep`. -/
theorem symCapp_polyThr_batchBaseW_only_le {p q E_deg : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg) (j : ℕ)
    (hP_len : (symCappIterPoly p q C j).terms.length ≤
      2 ^ (ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1))
    (hP_deg : (symCappIterPoly p q C j).degree ≤ (ctwK C.n + 1) * (2 * ctwW p q C.n)) :
    let st := (symCappStep p q)^[j] (symCappInit p q C)
    polyThrBatchBaseW ((st.C.n, st.I), (st.C.leftGates ++ st.C.rightGates,
      symCappIterPoly p q C j)) ≤ 170 * (C.n ^ (E_deg + 4) + 1) := by
  intro st
  set P := symCappIterPoly p q C j
  set gs := C.leftGates ++ C.rightGates
  set k := ctwPartK p q C.n
  set I := findGoodPartition C.n k gs
  have hI := sublistsOfLen_range_props
    (findGoodPartition_mem_sublistsOfLen (ctwPartK_le p q C.n) gs)
  obtain ⟨hstC, hstI, _, _, _⟩ := symCappStep_iter_spec p q C j
  change st.C = C at hstC
  change st.I = I at hstI
  have hn_pos : 1 ≤ C.n := by omega
  rw [hstC, hstI]; unfold polyThrBatchBaseW; dsimp only
  have hI_enc : (encList encNat I).length ≤ 3 * C.n ^ 2 :=
    (length_encList_le_mul encNat (b := C.n) (hI.1.le.trans (ctwPartK_le p q C.n))
      fun i hi => by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_self i).trans (hI.2.2 i hi).le).trans (by nlinarith only [h8n])
  have hgs_enc : (encList encIntLTFCode gs).length ≤ C.n ^ E_deg :=
    (xorSymThrCircuit_field_le_enc C).2.2.2.2.2.trans hE_bd
  have hKW : ctwK C.n + 1 ≤ 4 * C.n := by unfold ctwK; have := Nat.log_le_self 2 C.n; omega
  have hwW : ctwW p q C.n ≤ C.n + 3 := by
    unfold ctwW; have := Nat.div_le_self C.n (max 1 ⌈(C.n : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊); omega
  have hdeg_le : P.degree ≤ 12 * C.n ^ 2 :=
    hP_deg.trans (by
      have hmul := Nat.mul_le_mul hKW (show 2 * ctwW p q C.n ≤ 2 * C.n + 6 by omega)
      nlinarith only [hmul, h8n])
  have hPlen_sz : P.terms.length.size ≤ 74 * C.n ^ 3 := by
    have hL : ctwL C.n ≤ 6 * C.n := by unfold ctwL; have := Nat.log_le_self 2 C.n; omega
    have hL0 : ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1 < 74 * C.n ^ 3 := by
      have hmul := Nat.mul_le_mul
        (Nat.mul_le_mul hL (show 2 * ctwW p q C.n + 2 ≤ 2 * C.n + 8 by omega)) hKW
      have h23 : 8 * C.n ^ 2 ≤ C.n ^ 3 := by
        rw [show C.n ^ 3 = C.n * C.n ^ 2 by ring]; exact Nat.mul_le_mul_right _ h8n
      have hone : 1 ≤ C.n ^ 3 := Nat.one_le_pow _ _ hn_pos
      nlinarith only [hmul, h23, hone]
    exact Nat.size_le.mpr (hP_len.trans_lt (Nat.pow_lt_pow_right (by decide) hL0))
  have hmon_max : listMax (fun mon => (encList encNat mon).length) P.terms ≤
      64 * (C.n ^ (E_deg + 3) + 1) := listMax_le fun mon hmon => by
    have hml : mon.length ≤ 12 * C.n ^ 2 := (le_listMax (f := List.length) hmon).trans hdeg_le
    have hbd : ∀ i ∈ mon, (encNat i).length ≤ 2 * C.n ^ E_deg := fun i hi => by
      rw [length_encNat_eq_size]
      have hi_lt : i < C.leftGates.length + C.rightGates.length := by
        dsimp only [P, symCappIterPoly] at hmon
        rw [hstC] at hmon
        generalize symCappDecode p q C st.idx = dec at hmon
        rcases dec with ⟨s, a1, a2⟩
        dsimp only at hmon
        unfold symCappTuplePoly at hmon
        simp only [List.mem_append, List.mem_map, List.mem_filter] at hmon
        rcases hmon with ⟨e, ⟨he, _⟩, rfl⟩ | ⟨e, ⟨he, _⟩, rfl⟩
        · exact (((listApproxPolyFor_bounds _ _ _ _ _ _ _).2 e he).2.2 i hi).trans_le (by omega)
        · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hi
          have := ((listApproxPolyFor_bounds _ _ _ _ _ _ _).2 e he).2.2 j' hj'; omega
      have hm1 := (xorSymThrCircuit_field_le_enc C).2.1
      have hm2 := (xorSymThrCircuit_field_le_enc C).2.2.1
      exact (Nat.size_le_self i).trans (by omega : i ≤ 2 * C.n ^ E_deg)
    have hmul : 12 * C.n ^ 2 * (2 * (2 * C.n ^ E_deg) + 1) ≤
        48 * C.n ^ (E_deg + 2) + 12 * C.n ^ 2 := by rw [pow_add]; ring_nf; omega
    have h1 := Nat.pow_le_pow_right hn_pos (show E_deg + 2 ≤ E_deg + 3 by omega)
    have h2 := Nat.pow_le_pow_right hn_pos (show 2 ≤ E_deg + 3 by omega)
    exact (length_encList_le_mul encNat hml hbd).trans (hmul.trans (by omega))
  have h1 := Nat.pow_le_pow_right hn_pos (show E_deg ≤ E_deg + 4 by omega)
  have h2 := Nat.pow_le_pow_right hn_pos (show E_deg + 3 ≤ E_deg + 4 by omega)
  have h3 := Nat.pow_le_pow_right hn_pos (show 3 ≤ E_deg + 4 by omega)
  have h4 := Nat.pow_le_pow_right hn_pos (show 2 ≤ E_deg + 4 by omega)
  have h5 := Nat.le_self_pow (show E_deg + 4 ≠ 0 by omega) C.n
  dsimp only [gs] at hgs_enc; omega

/-- Width and encoded-input-length bounds for the `symCappStep` batch evaluation input at
iterate `j`. -/
theorem symCapp_polyThr_batchBaseW_le {p q E_deg Bexp : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg) (j : ℕ)
    (hP_len : (symCappIterPoly p q C j).terms.length ≤
      2 ^ (ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1))
    (hP_deg : (symCappIterPoly p q C j).degree ≤ (ctwK C.n + 1) * (2 * ctwW p q C.n))
    (hLB : ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1 ≤ Bexp) :
    let st := (symCappStep p q)^[j] (symCappInit p q C)
    let P := symCappIterPoly p q C j
    let bIn : PolyThrBatchIn := ((st.C.n, st.I), (st.C.leftGates ++ st.C.rightGates, P))
    polyThrBatchBaseW bIn ≤ 170 * (C.n ^ (E_deg + 4) + 1) ∧
    (encPolyThrBatchIn bIn).length ≤ 2 ^ (Bexp + 3) * (200 * (C.n ^ (E_deg + 4) + 1)) := by
  intro st P bIn
  set gs := C.leftGates ++ C.rightGates
  set I := findGoodPartition C.n (ctwPartK p q C.n) gs
  obtain ⟨hstC, hstI, _, _, _⟩ := symCappStep_iter_spec p q C j
  change st.C = C at hstC
  change st.I = I at hstI
  have hB_batch : polyThrBatchBaseW bIn ≤ 170 * (C.n ^ (E_deg + 4) + 1) :=
    symCapp_polyThr_batchBaseW_only_le h8n hE_bd j hP_len hP_deg
  refine ⟨hB_batch, ?_⟩
  have hP_enc : (encF2Poly P).length ≤ P.terms.length * (2 * polyThrBatchBaseW bIn + 1) := by
    change (encList (encList encNat) P.terms).length ≤ _
    exact length_encList_le_mul (encList encNat) le_rfl fun mon hmon => by
      have hlm := le_listMax (f := fun m => (encList encNat m).length) hmon
      dsimp only [bIn]; unfold polyThrBatchBaseW; dsimp only; omega
  have hPt : P.terms.length ≤ 2 ^ Bexp := hP_len.trans (Nat.pow_le_pow_right (by decide) hLB)
  have hB0 : C.n + (encList encNat I).length + (encList encIntLTFCode gs).length ≤
      polyThrBatchBaseW bIn := by
    dsimp only [bIn, gs]; rw [hstC, hstI]; unfold polyThrBatchBaseW; dsimp only; omega
  rw [encPolyThrBatchIn, length_encProd, length_encProd, length_encProd]
  dsimp only [bIn]; rw [hstC, hstI, encUnary_apply, List.length_replicate]
  have hone : 1 ≤ 2 ^ Bexp := Nat.one_le_two_pow
  dsimp only [gs] at hB0
  have hmul : P.terms.length * (2 * polyThrBatchBaseW bIn + 1) ≤
      2 ^ Bexp * (2 * polyThrBatchBaseW bIn + 1) := Nat.mul_le_mul_right _ hPt
  have hlin : 2 * (2 * C.n + 1 + (encList encNat I).length) + 1 +
      (2 * (encList encIntLTFCode (C.leftGates ++ C.rightGates)).length + 1 +
        (encF2Poly P).length) ≤
      (4 * polyThrBatchBaseW bIn + 4) + 2 ^ Bexp * (2 * polyThrBatchBaseW bIn + 1) := by omega
  have hlift : 4 * polyThrBatchBaseW bIn + 4 ≤ 2 ^ Bexp * (4 * polyThrBatchBaseW bIn + 4) :=
    Nat.le_mul_of_pos_left _ hone
  have hfac : 6 * polyThrBatchBaseW bIn + 5 ≤ 8 * (200 * (C.n ^ (E_deg + 4) + 1)) := by omega
  have hpow : 2 ^ (Bexp + 3) = 8 * 2 ^ Bexp := by rw [pow_add]; ring
  calc _ ≤ (4 * polyThrBatchBaseW bIn + 4) + 2 ^ Bexp * (2 * polyThrBatchBaseW bIn + 1) := hlin
    _ ≤ 2 ^ Bexp * (4 * polyThrBatchBaseW bIn + 4) +
          2 ^ Bexp * (2 * polyThrBatchBaseW bIn + 1) := Nat.add_le_add_right hlift _
    _ = 2 ^ Bexp * (6 * polyThrBatchBaseW bIn + 5) := by ring
    _ ≤ 2 ^ Bexp * (8 * (200 * (C.n ^ (E_deg + 4) + 1))) := Nat.mul_le_mul_left _ hfac
    _ = 2 ^ (Bexp + 3) * (200 * (C.n ^ (E_deg + 4) + 1)) := by rw [hpow]; ring

/-- Batch-evaluator regime and runtime bound for one `symCappStep` iterate. -/
theorem symCapp_polyThr_batch_le {p q c_b d_w E_deg : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg)
    (hW_bd : C.maxWeightBits ≤ C.n ^ d_w)
    (hm1L : C.leftGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hm2L : C.rightGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hwL : 2 * ctwW p q C.n + 1 ≤ 2 ^ ctwL C.n)
    (hreg_exp :
      let Pexp := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) +
        (ctwK C.n + 1) * (2 * ctwW p q C.n) * ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) + 8
      27 * ((2 * ctwPartK p q C.n + 3) * (Pexp + 2 * ctwPartK p q C.n + 4)) + 54 ≤
        (C.n - ctwPartK p q C.n + 1) / 2)
    (j : ℕ) :
    let st := (symCappStep p q)^[j] (symCappInit p q C)
    let P := symCappIterPoly p q C j
    let Pexp := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) +
      (ctwK C.n + 1) * (2 * ctwW p q C.n) * ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) + 8
    let Bexp := (2 * ctwPartK p q C.n + 3) * (Pexp + 2 * ctwPartK p q C.n + 4)
    polyThrColumnCountsTime c_b ((st.C.n, st.I), (st.C.leftGates ++ st.C.rightGates, P)) ≤
      (46 * 11 ^ c_b * 80 ^ (c_b + 1) + 1) *
        ((2 ^ (C.n - ctwPartK p q C.n) + 2 ^ (Bexp + 4)) *
          (200 * (C.n ^ (E_deg + 4) + 1)) ^ (3 * c_b + 4)) := by
  intro st P Pexp Bexp
  set gs := C.leftGates ++ C.rightGates
  set k := ctwPartK p q C.n
  set I := findGoodPartition C.n k gs
  have hI := sublistsOfLen_range_props
    (findGoodPartition_mem_sublistsOfLen (ctwPartK_le p q C.n) gs)
  have hI_len : I.length = k := hI.1
  have hm' : (compIndices C.n I).length = C.n - k := by
    rw [(length_compIndices hI.2.1 hI.2.2).1, hI_len]
  obtain ⟨hstC, hstI, _, _, _⟩ := symCappStep_iter_spec p q C j
  change st.C = C at hstC
  change st.I = I at hstI
  set bIn : PolyThrBatchIn := ((st.C.n, st.I), (st.C.leftGates ++ st.C.rightGates, P))
  obtain ⟨hP_len, hP_deg, hBN, hreg⟩ :=
    symCapp_polyThr_batchN_le h8n hW_bd hm1L hm2L hwL hreg_exp j
  obtain ⟨hB_batch, hEnc_batch⟩ := symCapp_polyThr_batchBaseW_le (Bexp := Bexp) h8n hE_bd j
    hP_len hP_deg (by
      have hk1 : 1 ≤ 2 * ctwPartK p q C.n + 3 := by omega
      have hP1 : ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1 ≤
          Pexp + 2 * ctwPartK p q C.n + 4 := by dsimp only [Pexp]; omega
      exact hP1.trans (Nat.le_mul_of_pos_left _ hk1))
  have hcol_t := polyThrColumnCountsTime_le_of_regime c_b
    (n := st.C.n) (I := st.I) (gs := st.C.leftGates ++ st.C.rightGates) (P := P)
    (by rw [hstC, hstI, hI_len]; exact ctwPartK_le p q C.n) hreg
  set M_W := 200 * (C.n ^ (E_deg + 4) + 1)
  refine hcol_t.trans (Nat.mul_le_mul_left _ ?_)
  have hcomp_eq : (compIndices st.C.n st.I).length = C.n - k := by rw [hstC, hstI, hm']
  rw [hcomp_eq]
  have hE_b : (encPolyThrBatchIn bIn).length ≤ 2 ^ (Bexp + 3) * M_W ^ (3 * c_b + 4) :=
    hEnc_batch.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
  have hN_b : (polyThrBatchN bIn + 2 ^ (C.n - k) + 1) *
      (polyThrBatchBaseW bIn + 1) ^ (3 * c_b + 3) ≤
      (2 ^ (C.n - k) + 2 ^ (Bexp + 2)) * M_W ^ (3 * c_b + 4) := by
    have h1 : polyThrBatchN bIn + 2 ^ (C.n - k) + 1 ≤ 2 ^ (C.n - k) + 2 ^ (Bexp + 2) := by
      have hBN' : polyThrBatchN bIn ≤ 2 ^ Bexp := hBN
      rw [pow_add]; norm_num; have := Nat.one_le_two_pow (n := Bexp); omega
    have h2 : (polyThrBatchBaseW bIn + 1) ^ (3 * c_b + 3) ≤ M_W ^ (3 * c_b + 4) := by
      have hB' : polyThrBatchBaseW bIn + 1 ≤ M_W := by
        have hB0 : polyThrBatchBaseW bIn ≤ 170 * (C.n ^ (E_deg + 4) + 1) := hB_batch
        dsimp only [M_W]; omega
      exact (Nat.pow_le_pow_left hB' _).trans
        (Nat.pow_le_pow_right (by dsimp only [M_W]; omega) (by omega))
    exact Nat.mul_le_mul h1 h2
  have h24 : 2 ^ (Bexp + 3) + 2 ^ (Bexp + 2) ≤ 2 ^ (Bexp + 4) := by
    rw [pow_add, pow_add, pow_add]; norm_num; omega
  exact (Nat.add_le_add hE_b hN_b).trans
    ((by ring : 2 ^ (Bexp + 3) * M_W ^ (3 * c_b + 4) +
        (2 ^ (C.n - k) + 2 ^ (Bexp + 2)) * M_W ^ (3 * c_b + 4) =
      (2 ^ (C.n - k) + (2 ^ (Bexp + 3) + 2 ^ (Bexp + 2))) * M_W ^ (3 * c_b + 4)).le.trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left h24 _)))

/-- Single-step `symCappStepTime` upper bound along any trajectory iterate in the Theorem 5.4
regime. -/
theorem symCapp_stepTime_le_of_regime {p q d_i d_s c_b d_p d_w E_deg : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg)
    (hW_bd : C.maxWeightBits ≤ C.n ^ d_w)
    (hm1L : C.leftGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hm2L : C.rightGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hwL : 2 * ctwW p q C.n + 1 ≤ 2 ^ ctwL C.n)
    (hsteps_lt : symCappTotalSteps p q C + 1 ≤ 2 ^ C.n)
    (hRL_le : 2 * ctwR p q C.n * ctwL C.n ≤ C.n)
    (hreg_exp :
      let Pexp := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) +
        (ctwK C.n + 1) * (2 * ctwW p q C.n) * ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) + 8
      27 * ((2 * ctwPartK p q C.n + 3) * (Pexp + 2 * ctwPartK p q C.n + 4)) + 54 ≤
        (C.n - ctwPartK p q C.n + 1) / 2)
    (j : ℕ) (hj : j ≤ symCappTotalSteps p q C) :
    let D_all := max (max d_i d_s) (max (3 * c_b + 4) d_p) + 1
    symCappStepTime p q d_s c_b ((symCappStep p q)^[j] (symCappInit p q C)) ≤
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 20) *
        (2 ^ (C.n - ctwPartK p q C.n) * (200 * (C.n ^ (E_deg + 4) + 1)) ^ D_all) := by
  intro D_all
  set st := (symCappStep p q)^[j] (symCappInit p q C)
  set gs := C.leftGates ++ C.rightGates
  set k := ctwPartK p q C.n
  set I := findGoodPartition C.n k gs
  have hI := sublistsOfLen_range_props
    (findGoodPartition_mem_sublistsOfLen (ctwPartK_le p q C.n) gs)
  have hI_len : I.length = k := hI.1
  set Pexp := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) +
    (ctwK C.n + 1) * (2 * ctwW p q C.n) * ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) + 8
  set Bexp := (2 * k + 3) * (Pexp + 2 * k + 4)
  set M_W := 200 * (C.n ^ (E_deg + 4) + 1)
  have hn_pos : 1 ≤ C.n := by omega
  have hM_ge : 1 ≤ M_W := by dsimp only [M_W]; omega
  have h2B_le : 2 ^ (Bexp + 4) ≤ 2 ^ (C.n - k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hE24 : C.n ^ (E_deg + 2) ≤ C.n ^ (E_deg + 4) := Nat.pow_le_pow_right hn_pos (by omega)
  obtain ⟨_, hst_enc, hW_st⟩ := symCapp_step_state_enc_le h8n hE_bd hsteps_lt hRL_le j hj
  change (encSymCappState st).length ≤ _ at hst_enc
  change symCappStepW p q st ≤ _ at hW_st
  have hbt := symCapp_polyThr_batch_le (c_b := c_b) h8n hE_bd hW_bd hm1L hm2L hwL hreg_exp j
  change polyThrColumnCountsTime c_b _ ≤
    (46 * 11 ^ c_b * 80 ^ (c_b + 1) + 1) *
      ((2 ^ (C.n - k) + 2 ^ (Bexp + 4)) * M_W ^ (3 * c_b + 4)) at hbt
  have hbt2 : polyThrColumnCountsTime c_b _ ≤
      (46 * 11 ^ c_b * 80 ^ (c_b + 1) + 1) * (2 * 2 ^ (C.n - k) * M_W ^ D_all) :=
    hbt.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right hM_ge (by dsimp only [D_all]; omega))))
  have hsp1 := singlePolyBoxN_le_two_pow (p := p) (q := q) hm1L hwL
  have hsp2 := singlePolyBoxN_le_two_pow (p := p) (q := q) hm2L hwL
  obtain ⟨hstC, hstI, hstCols, _, _⟩ := symCappStep_iter_spec p q C j
  change st.C = C at hstC
  change st.I = I at hstI
  change st.cols = classifyAllColumns C.n I gs at hstCols
  have hm' : (compIndices C.n I).length = C.n - k := by
    rw [(length_compIndices hI.2.1 hI.2.2).1, hI_len]
  have hN_le : symCappStepN p q st + 1 ≤ 4 * 2 ^ (C.n - k) := by
    unfold symCappStepN; rw [hstC, hstI, hstCols, hm', length_classifyAllColumns, hI_len]
    have hL0 : ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1 ≤ Bexp :=
      (by dsimp only [Pexp]; omega :
        ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1 ≤ Pexp + 2 * k + 4).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * k + 3))
    have h12 : singlePolyBoxN p q C.n C.leftGates.length +
        singlePolyBoxN p q C.n C.rightGates.length ≤ 2 ^ (Bexp + 4) := by
      have hsum : 2 ^ (ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1)) +
          2 ^ (ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1)) =
          2 ^ (ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) + 1) := by rw [pow_succ]; ring
      exact (Nat.add_le_add hsp1 hsp2).trans
        (hsum.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have : 1 ≤ 2 ^ (C.n - k) := Nat.one_le_two_pow
    omega
  have hW_M : symCappStepW p q st + 1 ≤ M_W := by
    have h1 : 50 * (C.n ^ (E_deg + 2) + 1) + 1 ≤ M_W := by dsimp only [M_W]; omega
    exact (Nat.add_le_add_right hW_st 1).trans h1
  have hbox_le : linearPolyBox (encSymCappState st).length (symCappStepN p q st)
      (symCappStepW p q st) d_s ≤ 5 * (2 ^ (C.n - k) * M_W ^ D_all) := by
    unfold linearPolyBox
    have h1 : (encSymCappState st).length ≤ 2 ^ (C.n - k) * M_W ^ D_all := by
      have h64 : 64 * (C.n ^ (E_deg + 2) + 1) ≤ M_W := by dsimp only [M_W]; omega
      have hst2 : (encSymCappState st).length ≤ 2 ^ (C.n - k) * M_W :=
        hst_enc.trans ((by ring : 64 * 2 ^ (C.n - k) * (C.n ^ (E_deg + 2) + 1) =
          2 ^ (C.n - k) * (64 * (C.n ^ (E_deg + 2) + 1))).le.trans (Nat.mul_le_mul_left _ h64))
      exact hst2.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by dsimp only [D_all]; omega) _))
    have h2 : (symCappStepN p q st + 1) * (symCappStepW p q st + 1) ^ d_s ≤
        4 * (2 ^ (C.n - k) * M_W ^ D_all) :=
      (Nat.mul_le_mul hN_le ((Nat.pow_le_pow_left hW_M _).trans
        (Nat.pow_le_pow_right hM_ge (show d_s ≤ D_all by dsimp only [D_all]; omega)))).trans_eq
        (by ring)
    exact (Nat.add_le_add h1 h2).trans_eq (by ring)
  unfold symCappStepTime; dsimp only
  have h2_eq : (46 * 11 ^ c_b * 80 ^ (c_b + 1) + 1) * (2 * 2 ^ (C.n - k) * M_W ^ D_all) =
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 2) * (2 ^ (C.n - k) * M_W ^ D_all) := by ring
  rw [h2_eq] at hbt2
  exact (Nat.add_le_add hbox_le hbt2).trans
    ((by ring : 5 * (2 ^ (C.n - k) * M_W ^ D_all) +
        (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 2) * (2 ^ (C.n - k) * M_W ^ D_all) =
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 7) * (2 ^ (C.n - k) * M_W ^ D_all)).le.trans
      (Nat.mul_le_mul_right _ (by omega)))

/-- Initialization time bound `symCappInitTime` in the Theorem 5.4 parameter regime. -/
theorem symCapp_initTime_le_of_regime {p q d_i E_deg D_all : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg)
    (hfp_le : findPartBoxN C.n (ctwPartK p q C.n) (C.leftGates ++ C.rightGates) ≤
      2 ^ (C.n - ctwPartK p q C.n))
    (hd_i : d_i ≤ D_all) (hD_pos : 1 ≤ D_all) :
    symCappInitTime p q d_i C ≤
      4 * (2 ^ (C.n - ctwPartK p q C.n) * (200 * (C.n ^ (E_deg + 4) + 1)) ^ D_all) := by
  set gs := C.leftGates ++ C.rightGates
  set k := ctwPartK p q C.n
  set I := findGoodPartition C.n k gs
  have hI := sublistsOfLen_range_props
    (findGoodPartition_mem_sublistsOfLen (ctwPartK_le p q C.n) gs)
  set M_W := 200 * (C.n ^ (E_deg + 4) + 1)
  have hn_pos : 1 ≤ C.n := by omega
  have hM_ge : 1 ≤ M_W := by dsimp only [M_W]; omega
  have hE04 : C.n ^ E_deg ≤ C.n ^ (E_deg + 4) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn24 : C.n ^ 2 ≤ C.n ^ (E_deg + 4) := Nat.pow_le_pow_right hn_pos (by omega)
  unfold symCappInitTime linearPolyBox
  have hI_enc : (encList encNat I).length ≤ 3 * C.n ^ 2 :=
    (length_encList_le_mul encNat (b := C.n) (hI.1.le.trans (ctwPartK_le p q C.n))
      fun i hi => by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_self i).trans (hI.2.2 i hi).le).trans (by nlinarith only [h8n])
  have hW1 : (encXorSymThrCircuit C).length + (encList encNat I).length + 1 + 1 ≤ M_W := by
    dsimp only [M_W]; omega
  have hN1 : findPartBoxN C.n k gs + 2 ^ (C.n - I.length) + 1 ≤ 3 * 2 ^ (C.n - k) := by
    rw [hI.1]; change findPartBoxN C.n k gs + 2 ^ (C.n - k) + 1 ≤ 3 * 2 ^ (C.n - k)
    have : 1 ≤ 2 ^ (C.n - k) := Nat.one_le_two_pow; omega
  have h1 : (encXorSymThrCircuit C).length ≤ 2 ^ (C.n - k) * M_W ^ D_all := by
    have hle : (encXorSymThrCircuit C).length ≤ M_W := by dsimp only [M_W]; omega
    exact (hle.trans (Nat.le_self_pow (by omega) _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have h2 : (findPartBoxN C.n k gs + 2 ^ (C.n - I.length) + 1) *
      ((encXorSymThrCircuit C).length + (encList encNat I).length + 1 + 1) ^ d_i ≤
      3 * (2 ^ (C.n - k) * M_W ^ D_all) :=
    (Nat.mul_le_mul hN1 ((Nat.pow_le_pow_left hW1 _).trans
      (Nat.pow_le_pow_right hM_ge hd_i))).trans_eq (by ring)
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

/-- Total `symCappEstTime` upper bound in the Theorem 5.4 parameter regime. -/
theorem symCappEstTime_le_of_regime {p q d_i d_s c_b d_p d_w E_deg : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n) (hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg)
    (hW_bd : C.maxWeightBits ≤ C.n ^ d_w)
    (hm1L : C.leftGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hm2L : C.rightGates.length + 1 ≤ 2 ^ ctwL C.n)
    (hwL : 2 * ctwW p q C.n + 1 ≤ 2 ^ ctwL C.n)
    (hsteps_lt : symCappTotalSteps p q C + 1 ≤ 2 ^ C.n)
    (hRL_le : 2 * ctwR p q C.n * ctwL C.n ≤ C.n)
    (hfp_le : findPartBoxN C.n (ctwPartK p q C.n) (C.leftGates ++ C.rightGates) ≤
      2 ^ (C.n - ctwPartK p q C.n))
    (hreg_exp :
      let Pexp := ctwL C.n * (2 * ctwW p q C.n + 2) * (ctwK C.n + 1) +
        (ctwK C.n + 1) * (2 * ctwW p q C.n) * ((d_w + 4) * (Nat.log 2 C.n + 1) + 4) + 8
      27 * ((2 * ctwPartK p q C.n + 3) * (Pexp + 2 * ctwPartK p q C.n + 4)) + 54 ≤
        (C.n - ctwPartK p q C.n + 1) / 2) :
    let D_all := max (max d_i d_s) (max (3 * c_b + 4) d_p) + 1
    symCappEstTime p q d_i d_s c_b d_p C ≤
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64) * (symCappTotalSteps p q C + 1) *
        2 ^ (C.n - ctwPartK p q C.n) * (200 * (C.n ^ (E_deg + 4) + 1)) ^ D_all := by
  intro D_all
  set k := ctwPartK p q C.n
  set M_W := 200 * (C.n ^ (E_deg + 4) + 1)
  have hn_pos : 1 ≤ C.n := by omega
  have hM_ge : 1 ≤ M_W := by dsimp only [M_W]; omega
  have hE24 : C.n ^ (E_deg + 2) ≤ C.n ^ (E_deg + 4) := Nat.pow_le_pow_right hn_pos (by omega)
  have hE04 : C.n ^ E_deg ≤ C.n ^ (E_deg + 4) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn24 : C.n ^ 2 ≤ C.n ^ (E_deg + 4) := Nat.pow_le_pow_right hn_pos (by omega)
  have hn14 : C.n ≤ C.n ^ (E_deg + 4) := Nat.le_self_pow (by omega) _
  have hR_bd : listMax (fun j => symCappStepTime p q d_s c_b
      ((symCappStep p q)^[j] (symCappInit p q C))) (List.range (symCappTotalSteps p q C + 1)) ≤
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 20) * (2 ^ (C.n - k) * M_W ^ D_all) :=
    listMax_le fun j hj => symCapp_stepTime_le_of_regime (d_i := d_i) (d_s := d_s) (c_b := c_b)
      (d_p := d_p) h8n hE_bd hW_bd hm1L hm2L hwL hsteps_lt hRL_le hreg_exp j
      (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
  have hB_bd : listMax (fun j =>
      (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length)
      (List.range (symCappTotalSteps p q C + 1)) ≤ 2 ^ (C.n - k) * M_W ^ D_all :=
    listMax_le fun j hj => by
      have h1 : (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length ≤
          64 * 2 ^ (C.n - k) * (C.n ^ (E_deg + 2) + 1) :=
        (symCapp_step_state_enc_le h8n hE_bd hsteps_lt hRL_le j
          (Nat.lt_succ_iff.mp (List.mem_range.mp hj))).2.1
      have h64 : 64 * (C.n ^ (E_deg + 2) + 1) ≤ M_W := by dsimp only [M_W]; omega
      have h2 : (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length ≤
          2 ^ (C.n - k) * M_W :=
        h1.trans ((by ring : 64 * 2 ^ (C.n - k) * (C.n ^ (E_deg + 2) + 1) =
          2 ^ (C.n - k) * (64 * (C.n ^ (E_deg + 2) + 1))).le.trans (Nat.mul_le_mul_left _ h64))
      exact h2.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by dsimp only [D_all]; omega) _))
  have hinit_bd : symCappInitTime p q d_i C ≤ 4 * (2 ^ (C.n - k) * M_W ^ D_all) :=
    symCapp_initTime_le_of_regime h8n hE_bd hfp_le (by dsimp only [D_all]; omega)
      (by dsimp only [D_all]; omega)
  have hS_bd : ((encNat (symCappTotalSteps p q C)).length + 1) ^ 2 ≤
      2 ^ (C.n - k) * M_W ^ D_all := by
    have hsz : (encNat (symCappTotalSteps p q C)).length ≤ C.n := by
      rw [length_encNat_eq_size]; exact Nat.size_le.mpr (by omega)
    have hsq : ((encNat (symCappTotalSteps p q C)).length + 1) ^ 2 ≤ M_W := by
      dsimp only [M_W]; nlinarith only [hsz, hn24, hn14]
    exact (hsq.trans (Nat.le_self_pow (by dsimp only [D_all]; omega) _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hpre_bd : ((encXorSymThrCircuit C).length + 1) ^ d_p ≤ 2 ^ (C.n - k) * M_W ^ D_all :=
    ((Nat.pow_le_pow_left (by dsimp only [M_W]; omega) _).trans
      (Nat.pow_le_pow_right hM_ge (show d_p ≤ D_all by dsimp only [D_all]; omega))).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hpost_bd : (((symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)).C.n +
      (encNat ((symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)).acc).length + 1) ^
        d_p ≤ 2 ^ (C.n - k) * M_W ^ D_all := by
    have hCeq := (symCappStep_iter_spec p q C (symCappTotalSteps p q C)).1
    have hacc : (encNat ((symCappStep p q)^[symCappTotalSteps p q C]
        (symCappInit p q C)).acc).length ≤ 3 * C.n :=
      (symCapp_step_state_enc_le h8n hE_bd hsteps_lt hRL_le (symCappTotalSteps p q C) le_rfl).1
    rw [hCeq]
    have hbase : C.n + (encNat ((symCappStep p q)^[symCappTotalSteps p q C]
        (symCappInit p q C)).acc).length + 1 ≤ M_W :=
      (Nat.add_le_add_right (Nat.add_le_add_left hacc C.n) 1).trans (by dsimp only [M_W]; omega)
    exact ((Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right hM_ge (show d_p ≤ D_all by dsimp only [D_all]; omega))).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  unfold symCappEstTime; dsimp only
  set S := symCappTotalSteps p q C + 1
  set U := 2 ^ (C.n - k) * M_W ^ D_all
  have h1S : 1 ≤ S := Nat.succ_pos _
  have hmid_in : listMax (fun j => symCappStepTime p q d_s c_b
      ((symCappStep p q)^[j] (symCappInit p q C))) (List.range S) +
      listMax (fun j => (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length)
        (List.range S) + ((encNat (symCappTotalSteps p q C)).length + 1) ^ 2 ≤
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 22) * U :=
    (Nat.add_le_add (Nat.add_le_add hR_bd hB_bd) hS_bd).trans_eq (by ring)
  have hmid : S * (listMax (fun j => symCappStepTime p q d_s c_b
      ((symCappStep p q)^[j] (symCappInit p q C))) (List.range S) +
      listMax (fun j => (encSymCappState ((symCappStep p q)^[j] (symCappInit p q C))).length)
        (List.range S) + ((encNat (symCappTotalSteps p q C)).length + 1) ^ 2) ≤
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 22) * (S * U) :=
    (Nat.mul_le_mul_left S hmid_in).trans_eq (by ring)
  have hU_le : U ≤ S * U := Nat.le_mul_of_pos_left U h1S
  have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (hpre_bd.trans hU_le) (hinit_bd.trans (Nat.mul_le_mul_left 4 hU_le))) hmid)
    (hpost_bd.trans hU_le)
  have hcoeff : 92 * 11 ^ c_b * 80 ^ (c_b + 1) + 28 ≤ 92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64 := by
    omega
  exact htot.trans ((by ring : S * U + 4 * (S * U) +
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 22) * (S * U) + S * U =
    (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 28) * (S * U)).le.trans
    ((Nat.mul_le_mul_right (S * U) hcoeff).trans_eq (by dsimp only [U]; ring)))

/-! ### 3. Asymptotic parameter inequalities and Theorem 5.4 -/

/-- For any real exponents `a < b` and constant `C`, `C * n ^ a ≤ n ^ b` eventually for `n : ℕ`. -/
private theorem eventually_nat_mul_rpow_le_rpow {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (max C 0)),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hX0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc C * (n : ℝ) ^ a
      ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right ((le_max_left C 0).trans hn) (Real.rpow_nonneg hX0.le a)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hX0, sub_add_cancel]

/-- For any `a < b`, `k : ℕ`, and `C : ℝ`, `C * (log n) ^ k * n ^ a ≤ n ^ b` eventually. -/
private theorem eventually_nat_mul_log_rpow_le_rpow {a b : ℝ} (k : ℕ) (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_log_rpow_le_rpow C (k : ℝ) (sub_pos.mpr hab)),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hX0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_natCast] at hn
  calc C * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ a
      ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hX0.le a)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hX0, sub_add_cancel]

/-- Asymptotic exponent-dominance inequalities for the Theorem 5.4 runtime budget. -/
theorem symCapp_eventually_exp_bounds {ε : ℝ} (hε1 : ε < 1)
    (d_w E_deg D_all : ℕ) (C_const : ℝ) {p q : ℕ}
    (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε) :
    ∀ᶠ n : ℕ in atTop,
      let X : ℝ := (n : ℝ); let α : ℝ := (p : ℝ) / q
      (10000 * ((d_w : ℝ) + 6)) * (Real.logb 2 X + 3) ^ 2 * X ^ (1 - 3 * α / 20) + 4000 ≤
        (X - 2 * X ^ (α / 20)) / 4 ∧
      (2 * X ^ (α / 20) + 3) * (Real.logb 2 X + 3) + X / 2 + 10 ≤ X - 2 * X ^ (α / 20) ∧
      2 * X ^ (ε / 100) + 20 * (Real.logb 2 X + 3) ^ 2 +
        ((E_deg + 4) * D_all + 20 : ℝ) * (Real.logb 2 X + 3) +
        Real.logb 2 (max C_const 1 + 16) + 20 ≤ X ^ (α / 20) - X ^ (ε / 100) ∧
      2 * X ^ (ε / 100) + 20 * (Real.logb 2 X + 3) ^ 2 + 4 ≤ X ∧
      6 * ((Nat.log 2 n : ℝ) + 1) ≤ X ^ (ε / 200) := by
  set α : ℝ := (p : ℝ) / q
  filter_upwards [eventually_ge_atTop (16 : ℕ),
    eventually_nat_mul_log_rpow_le_rpow (a := 1 - 3 * α / 20) (b := 1) 2 (by linarith)
      (2560000 * ((d_w : ℝ) + 6)),
    eventually_nat_mul_log_rpow_le_rpow (a := α / 20) (b := 1) 1 (by linarith) (80 : ℝ),
    eventually_nat_mul_rpow_le_rpow (a := α / 20) (b := 1) (by linarith) (16 : ℝ),
    eventually_nat_mul_rpow_le_rpow (a := 0) (b := 1) (by norm_num) (64000 : ℝ),
    eventually_nat_mul_rpow_le_rpow (a := ε / 100) (b := α / 20) (by linarith) (6 : ℝ),
    eventually_nat_mul_log_rpow_le_rpow (a := 0) (b := α / 20) 2 (by linarith)
      (64 * (((E_deg + 4) * D_all : ℝ) + 60)),
    eventually_nat_mul_rpow_le_rpow (a := 0) (b := α / 20) (by linarith)
      (8 * (|Real.logb 2 (max C_const 1 + 16)| + 30)),
    eventually_nat_mul_log_rpow_le_rpow (a := 0) (b := ε / 200) 1 (by linarith) (24 : ℝ)]
    with n hn hL1 hL2 hL3 hL4 hT1 hT2 hT3 hE8
  have hX1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hX0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  have hlg : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    (by exact_mod_cast Nat.le_log_of_pow_le one_lt_two hn : (4 : ℝ) ≤ Nat.log 2 n).trans
      (Real.natLog_le_logb n 2)
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have hlg_ln : Real.logb 2 (n : ℝ) + 3 ≤ 4 * Real.log (n : ℝ) := by
    rw [hlog_eq]; nlinarith
  have hsq : (Real.logb 2 (n : ℝ) + 3) ^ 2 ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hlin : Real.logb 2 (n : ℝ) + 3 ≤ (Real.logb 2 (n : ℝ) + 3) ^ 2 := by nlinarith
  rw [Real.rpow_one] at hL1 hL2 hL3 hL4
  rw [Real.rpow_zero, mul_one] at hL4 hT2 hT3 hE8
  simp only [pow_one] at hL2 hE8
  have hA : (10000 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 *
      (n : ℝ) ^ (1 - 3 * α / 20) ≤ (n : ℝ) / 16 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
      (show (0 : ℝ) ≤ 10000 * ((d_w : ℝ) + 6) by positivity))
      (Real.rpow_nonneg hX0.le (1 - 3 * α / 20))
    have h2 : 10000 * ((d_w : ℝ) + 6) * (16 * (Real.log (n : ℝ)) ^ 2) *
        (n : ℝ) ^ (1 - 3 * α / 20) =
        (2560000 * ((d_w : ℝ) + 6) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (1 - 3 * α / 20)) / 16 := by
      ring
    linarith
  have hB : (2 * (n : ℝ) ^ (α / 20) + 3) * (Real.logb 2 (n : ℝ) + 3) ≤ (n : ℝ) / 4 := by
    have h1p : (1 : ℝ) ≤ (n : ℝ) ^ (α / 20) := Real.one_le_rpow hX1 (by linarith)
    have h1 := mul_le_mul (show 2 * (n : ℝ) ^ (α / 20) + 3 ≤ 5 * (n : ℝ) ^ (α / 20) by linarith)
      hlg_ln (by positivity) (by positivity)
    have h2 : 5 * (n : ℝ) ^ (α / 20) * (4 * Real.log (n : ℝ)) =
        (80 * Real.log (n : ℝ) * (n : ℝ) ^ (α / 20)) / 4 := by ring
    linarith
  have hC : 20 * (Real.logb 2 (n : ℝ) + 3) ^ 2 +
      ((E_deg + 4) * D_all + 20 : ℝ) * (Real.logb 2 (n : ℝ) + 3) ≤ (n : ℝ) ^ (α / 20) / 4 := by
    have := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ (E_deg + 4) * D_all + 20 by positivity)
    nlinarith
  have hD : Real.logb 2 (max C_const 1 + 16) + 20 ≤ (n : ℝ) ^ (α / 20) / 8 := by
    have := le_abs_self (Real.logb 2 (max C_const 1 + 16)); linarith
  have hC_pos : 0 ≤ ((E_deg + 4) * D_all + 20 : ℝ) * (Real.logb 2 (n : ℝ) + 3) := by positivity
  have hE8' : 6 * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ (ε / 200) := by
    have hnl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by simpa using Real.natLog_le_logb n 2
    linarith only [hnl, hlg_ln, hE8]
  exact ⟨by linarith, by linarith, by linarith, by linarith, hE8'⟩

/-- Asymptotic parameter bundle for Theorem 5.4 (`exists_capp_xor_symThr`). -/
theorem symCapp_eventually_params {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (K₀ : ℝ)
    (d_w E_deg D_all : ℕ) (C_const : ℝ) {p q : ℕ}
    (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε)
    (hE_deg : d_w + 5 ≤ E_deg) :
    ∀ᶠ n : ℕ in atTop,
      let X : ℝ := (n : ℝ); let α : ℝ := (p : ℝ) / q
      (1 : ℝ) ≤ X ^ (α / 20) ∧ 2 * X ^ (α / 20) ≤ X / 4 ∧
      (1 : ℝ) ≤ X ^ (3 * α / 5) ∧ X ^ (2 - 3 * α / 5) ≤ X ^ (2 - ε / 2) ∧
      32 * max K₀ 1 * X ^ (13 / 20 * α - ε) ≤ (1 / 2) * X ^ (-ε / 4) ∧
      2 * (2 : ℝ) ^ (-X ^ (ε / 500)) ≤ (1 / 2) * X ^ (-ε / 4) ∧
      512 * max K₀ 1 * X ^ (d_w + 4 : ℝ) ≤ X ^ (E_deg : ℝ) ∧
      (10000 * ((d_w : ℝ) + 6)) * (Real.logb 2 X + 3) ^ 2 * X ^ (1 - 3 * α / 20) + 4000 ≤
        (X - 2 * X ^ (α / 20)) / 4 ∧
      (2 * X ^ (α / 20) + 3) * (Real.logb 2 X + 3) + X / 2 + 10 ≤ X - 2 * X ^ (α / 20) ∧
      2 * X ^ (ε / 100) + 20 * (Real.logb 2 X + 3) ^ 2 +
        ((E_deg + 4) * D_all + 20 : ℝ) * (Real.logb 2 X + 3) +
        Real.logb 2 (max C_const 1 + 16) + 20 ≤ X ^ (α / 20) - X ^ (ε / 100) ∧
      2 * X ^ (ε / 100) + 20 * (Real.logb 2 X + 3) ^ 2 + 4 ≤ X ∧
      6 * ((Nat.log 2 n : ℝ) + 1) ≤ X ^ (ε / 200) := by
  set α : ℝ := (p : ℝ) / q
  have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) ^ (α / 20) ∧
      2 * (n : ℝ) ^ (α / 20) ≤ (n : ℝ) / 4 ∧
      (1 : ℝ) ≤ (n : ℝ) ^ (3 * α / 5) ∧
      (n : ℝ) ^ (2 - 3 * α / 5) ≤ (n : ℝ) ^ (2 - ε / 2) ∧
      32 * max K₀ 1 * (n : ℝ) ^ (13 / 20 * α - ε) ≤ (1 / 2) * (n : ℝ) ^ (-ε / 4) ∧
      512 * max K₀ 1 * (n : ℝ) ^ (d_w + 4 : ℝ) ≤ (n : ℝ) ^ (E_deg : ℝ) := by
    filter_upwards [eventually_ge_atTop (16 : ℕ),
      eventually_nat_mul_rpow_le_rpow (a := α / 20) (b := 1) (by linarith) (8 : ℝ),
      eventually_nat_mul_rpow_le_rpow (a := 13 / 20 * α - ε) (b := -ε / 4) (by linarith)
        (64 * max K₀ 1),
      eventually_nat_mul_rpow_le_rpow (a := (d_w + 4 : ℝ)) (b := (E_deg : ℝ))
        (by exact_mod_cast (by omega : d_w + 4 < E_deg)) (512 * max K₀ 1)]
      with n hn hk2 hbad hE
    have hX1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [Real.rpow_one] at hk2
    exact ⟨Real.one_le_rpow hX1 (by linarith), by linarith,
      Real.one_le_rpow hX1 (by linarith), Real.rpow_le_rpow_of_exponent_le hX1 (by linarith),
      by linarith, hE⟩
  have h2 : ∀ᶠ n : ℕ in atTop,
      2 * (2 : ℝ) ^ (-(n : ℝ) ^ (ε / 500)) ≤ (1 / 2) * (n : ℝ) ^ (-ε / 4) := by
    filter_upwards [eventually_ge_atTop (8 : ℕ),
      tendsto_natCast_atTop_atTop.eventually
        (Real.eventually_logb_le_mul_rpow (r := 2) one_lt_two (by linarith : (0 : ℝ) < ε / 500)
          (show (0 : ℝ) < (4 / ε)⁻¹ by positivity)),
      eventually_nat_mul_rpow_le_rpow (a := 0) (b := ε / 500) (by linarith) (4 : ℝ)]
      with n hn hlg h4
    have hX0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_zero, mul_one] at h4
    have hexp : ε / 4 * Real.logb 2 (n : ℝ) + 2 ≤ (n : ℝ) ^ (ε / 500) := by
      have hmul := mul_le_mul_of_nonneg_left hlg (show (0 : ℝ) ≤ ε / 4 by positivity)
      have hinv : ε / 4 * (4 / ε)⁻¹ ≤ 1 / 2 := by
        rw [show (4 / ε)⁻¹ = ε / 4 by field_simp]; nlinarith
      nlinarith [Real.rpow_nonneg hX0.le (ε / 500)]
    have hpow : (2 : ℝ) ^ (ε / 4 * Real.logb 2 (n : ℝ) + 2) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (ε / 500)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h2eq : (2 : ℝ) ^ (ε / 4 * Real.logb 2 (n : ℝ) + 2) = 4 * (n : ℝ) ^ (ε / 4) := by
      rw [Real.rpow_add two_pos, mul_comm (ε / 4), Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos (by norm_num) hX0]
      norm_num; ring
    rw [h2eq] at hpow
    rw [show (-ε / 4 : ℝ) = -(ε / 4) by ring, Real.rpow_neg two_pos.le, Real.rpow_neg hX0.le,
      show 2 * ((2 : ℝ) ^ ((n : ℝ) ^ (ε / 500)))⁻¹ = 2 / (2 : ℝ) ^ ((n : ℝ) ^ (ε / 500)) by ring,
      show 1 / 2 * ((n : ℝ) ^ (ε / 4))⁻¹ = 1 / (2 * (n : ℝ) ^ (ε / 4)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  filter_upwards [h1, h2, symCapp_eventually_exp_bounds hε1 d_w E_deg D_all C_const hα_lo hα_hi]
    with n h1' h2' h3'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h1'
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := h3'
  exact ⟨ha1, ha2, ha3, ha4, ha5, h2', ha6, hb1, hb2, hb3, hb4, hb5⟩

/-- Lower and upper bounds on `ctwPartK p q n` and `ctwFreeT p q n`. -/
theorem ctwPartK_freeT_bounds {p q n : ℕ} {ε : ℝ}
    (h8n : 8 ≤ n)
    (hk1 : (1 : ℝ) ≤ (n : ℝ) ^ (((p : ℝ) / q) / 20))
    (hk2 : 2 * (n : ℝ) ^ (((p : ℝ) / q) / 20) ≤ (n : ℝ) / 4)
    (hT1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 * ((p : ℝ) / q) / 5))
    (hT2 : (n : ℝ) ^ (2 - 3 * ((p : ℝ) / q) / 5) ≤ (n : ℝ) ^ (2 - ε / 2)) :
    let α : ℝ := (p : ℝ) / q
    (n : ℝ) ^ (α / 20) ≤ (ctwPartK p q n : ℝ) ∧
    (ctwPartK p q n : ℝ) ≤ 2 * (n : ℝ) ^ (α / 20) ∧
    (ctwFreeT p q n : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) ∧
    (n : ℝ) ^ (2 - 3 * α / 5) / 2 ≤ ((ctwFreeT p q n + 1 : ℕ) : ℝ) := by
  set α : ℝ := (p : ℝ) / q
  have hX0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpowK : (p : ℝ) / (20 * (q : ℝ)) = α / 20 := by dsimp only [α]; ring
  have hpowT : 3 * (p : ℝ) / (5 * (q : ℝ)) = 3 * α / 5 := by dsimp only [α]; ring
  have hk_lo : (n : ℝ) ^ (α / 20) ≤ (ctwPartK p q n : ℝ) := by
    have hceil_lt : (⌈(n : ℝ) ^ (α / 20)⌉₊ : ℝ) < (n : ℝ) ^ (α / 20) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax_le : max 1 ⌈(n : ℝ) ^ (α / 20)⌉₊ ≤ n :=
      max_le (by omega) (Nat.ceil_le.mpr (by linarith))
    unfold ctwPartK; rw [hpowK, min_eq_right hmax_le]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hk_hi : (ctwPartK p q n : ℝ) ≤ 2 * (n : ℝ) ^ (α / 20) := by
    have hceil_lt : (⌈(n : ℝ) ^ (α / 20)⌉₊ : ℝ) < (n : ℝ) ^ (α / 20) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    unfold ctwPartK; rw [hpowK]
    have h1 : ((min n (max 1 ⌈(n : ℝ) ^ (α / 20)⌉₊) : ℕ) : ℝ) ≤
        ((max 1 ⌈(n : ℝ) ^ (α / 20)⌉₊ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have h2 : ((max 1 ⌈(n : ℝ) ^ (α / 20)⌉₊ : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (α / 20) := by
      push_cast; exact max_le (by linarith) (by linarith)
    exact h1.trans h2
  set den := max 1 ⌈(n : ℝ) ^ (3 * α / 5)⌉₊
  have hden_nat : 0 < den := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_nat
  have hT_hi : (ctwFreeT p q n : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) := by
    have hden_ge : (n : ℝ) ^ (3 * α / 5) ≤ (den : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hdiv : ctwFreeT p q n * den ≤ n ^ 2 := by
      unfold ctwFreeT; rw [hpowT]; exact Nat.div_mul_le_self (n ^ 2) den
    have h1 : (ctwFreeT p q n : ℝ) ≤ (n : ℝ) ^ 2 / (den : ℝ) :=
      (le_div_iff₀ hden_pos).mpr (by exact_mod_cast hdiv)
    have h2 : (n : ℝ) ^ 2 / (den : ℝ) ≤ (n : ℝ) ^ (2 - 3 * α / 5) := by
      rw [Real.rpow_sub hX0,
        show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (n : ℝ) 2]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hX0 _) hden_ge
    exact (h1.trans h2).trans hT2
  have hT_lo : (n : ℝ) ^ (2 - 3 * α / 5) / 2 ≤ ((ctwFreeT p q n + 1 : ℕ) : ℝ) := by
    have hden_le : (den : ℝ) ≤ 2 * (n : ℝ) ^ (3 * α / 5) := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (3 * α / 5) by positivity)
      push_cast [den]; exact max_le (by linarith) (by linarith)
    have hlt : n ^ 2 < (ctwFreeT p q n + 1) * den := by
      unfold ctwFreeT; rw [hpowT, Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add (a := n ^ 2) hden_nat
    have h1 : (n : ℝ) ^ 2 / (den : ℝ) ≤ ((ctwFreeT p q n + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hden_pos).mpr (by exact_mod_cast hlt.le)
    rw [Real.rpow_sub hX0,
      show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (n : ℝ) 2,
      div_div, mul_comm]
    exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans h1
  exact ⟨hk_lo, hk_hi, hT_hi, hT_lo⟩

/-- Pointwise schedule, gate-count, encoding-size, and seed-length inequalities for Theorem 5.4. -/
theorem symCapp_schedule_bounds {p q d_w E_deg : ℕ} {C : XorSymThrCircuit} {ε K₀ : ℝ}
    (hε1 : ε < 1)
    (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε)
    (h8n : 8 ≤ C.n) (hC1 : 4 * max K₀ 1 * (C.n : ℝ) ^ (5 / 2 - ε) + 1 ≤ (C.n : ℝ) ^ 3)
    (hr_le : (ctwR p q C.n : ℝ) ≤ (C.n : ℝ) ^ (ε / 200))
    (hw_hi : (ctwW p q C.n : ℝ) ≤ (C.n : ℝ) ^ (1 - ((p : ℝ) / q) / 5))
    (hE8 : 6 * ((Nat.log 2 C.n : ℝ) + 1) ≤ (C.n : ℝ) ^ (ε / 200))
    (hk1 : (1 : ℝ) ≤ (C.n : ℝ) ^ (((p : ℝ) / q) / 20))
    (hk2 : 2 * (C.n : ℝ) ^ (((p : ℝ) / q) / 20) ≤ (C.n : ℝ) / 4)
    (hT1 : (1 : ℝ) ≤ (C.n : ℝ) ^ (3 * ((p : ℝ) / q) / 5))
    (hT2 : (C.n : ℝ) ^ (2 - 3 * ((p : ℝ) / q) / 5) ≤ (C.n : ℝ) ^ (2 - ε / 2))
    (hE_dom : 512 * max K₀ 1 * (C.n : ℝ) ^ (d_w + 4 : ℝ) ≤ (C.n : ℝ) ^ (E_deg : ℝ))
    (hm1 : (C.leftGates.length : ℝ) ≤ K₀ * (C.n : ℝ) ^ (5 / 2 - ε))
    (hm2 : (C.rightGates.length : ℝ) ≤ K₀ * (C.n : ℝ) ^ (5 / 2 - ε))
    (ht1 : C.leftTable.length ≤ C.leftGates.length + 1)
    (ht2 : C.rightTable.length ≤ C.rightGates.length + 1)
    (hlen : ∀ L ∈ C.leftGates ++ C.rightGates, L.weights.length ≤ C.n)
    (hW : C.maxWeightBits ≤ C.n ^ d_w) :
    let α : ℝ := (p : ℝ) / q
    4 * C.leftGates.length + 1 ≤ 2 ^ ctwL C.n ∧
    4 * C.rightGates.length + 1 ≤ 2 ^ ctwL C.n ∧
    2 * ctwW p q C.n + 1 ≤ 2 ^ ctwL C.n ∧
    (C.n : ℝ) ^ (α / 20) ≤ (ctwPartK p q C.n : ℝ) ∧
    (ctwPartK p q C.n : ℝ) ≤ 2 * (C.n : ℝ) ^ (α / 20) ∧
    (ctwFreeT p q C.n : ℝ) ≤ (C.n : ℝ) ^ (2 - ε / 2) ∧
    (C.n : ℝ) ^ (2 - 3 * α / 5) / 2 ≤ ((ctwFreeT p q C.n + 1 : ℕ) : ℝ) ∧
    (encXorSymThrCircuit C).length ≤ C.n ^ E_deg ∧
    2 * (ctwR p q C.n : ℝ) * (ctwL C.n : ℝ) ≤ (C.n : ℝ) ^ (ε / 100) := by
  have hX1 : (1 : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast (by omega : 1 ≤ C.n)
  have hX0 : (0 : ℝ) < (C.n : ℝ) := by linarith
  have hn2 : C.n < 2 ^ (Nat.log 2 C.n + 1) := Nat.lt_pow_succ_log_self one_lt_two C.n
  have hm1_K : (C.leftGates.length : ℝ) ≤ max K₀ 1 * (C.n : ℝ) ^ (5 / 2 - ε) :=
    hm1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _))
  have hm2_K : (C.rightGates.length : ℝ) ≤ max K₀ 1 * (C.n : ℝ) ^ (5 / 2 - ε) :=
    hm2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _))
  have h4m1_X3 : 4 * (C.leftGates.length : ℝ) + 1 ≤ (C.n : ℝ) ^ 3 := by linarith
  have h4m2_X3 : 4 * (C.rightGates.length : ℝ) + 1 ≤ (C.n : ℝ) ^ 3 := by linarith
  have h4m1_L : 4 * C.leftGates.length + 1 ≤ 2 ^ ctwL C.n := by
    unfold ctwL; rw [Nat.mul_comm 3, pow_mul]
    exact (by exact_mod_cast h4m1_X3 : 4 * C.leftGates.length + 1 ≤ C.n ^ 3).trans
      (Nat.pow_le_pow_left hn2.le 3)
  have h4m2_L : 4 * C.rightGates.length + 1 ≤ 2 ^ ctwL C.n := by
    unfold ctwL; rw [Nat.mul_comm 3, pow_mul]
    exact (by exact_mod_cast h4m2_X3 : 4 * C.rightGates.length + 1 ≤ C.n ^ 3).trans
      (Nat.pow_le_pow_left hn2.le 3)
  have hwL : 2 * ctwW p q C.n + 1 ≤ 2 ^ ctwL C.n := by
    have hwn : ctwW p q C.n ≤ C.n := by
      exact_mod_cast (hw_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans_eq
        (Real.rpow_one _)))
    unfold ctwL; rw [Nat.mul_comm 3, pow_mul]
    have : C.n ≤ C.n ^ 2 := Nat.le_self_pow (by decide) C.n
    exact (by nlinarith : 2 * ctwW p q C.n + 1 ≤ C.n ^ 3).trans (Nat.pow_le_pow_left hn2.le 3)
  obtain ⟨hk_lo, hk_hi, hT_hi, hT_lo⟩ := ctwPartK_freeT_bounds h8n hk1 hk2 hT1 hT2
  have hE_bd : (encXorSymThrCircuit C).length ≤ C.n ^ E_deg := by
    have h1 : ((encXorSymThrCircuit C).length : ℝ) ≤
        32 * ((C.leftGates.length : ℝ) + (C.rightGates.length : ℝ) + 1) * ((C.n : ℝ) + 1) *
          ((C.n : ℝ) ^ d_w + 1) := by exact_mod_cast encXorSymThrCircuit_length_le ht1 ht2 hlen hW
    have h3 : (C.leftGates.length : ℝ) + (C.rightGates.length : ℝ) + 1 ≤
        4 * max K₀ 1 * (C.n : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (C.n : ℝ) ^ 3 := one_le_pow₀ hX1
      have : (1 : ℝ) ≤ max K₀ 1 := le_max_right _ _
      nlinarith
    have hX1d : (C.n : ℝ) ^ d_w + 1 ≤ 2 * (C.n : ℝ) ^ d_w := by
      have := one_le_pow₀ hX1 (n := d_w); linarith
    have hmul : 32 * ((C.leftGates.length : ℝ) + (C.rightGates.length : ℝ) + 1) * ((C.n : ℝ) + 1) *
        ((C.n : ℝ) ^ d_w + 1) ≤ 512 * max K₀ 1 * (C.n : ℝ) ^ (d_w + 4 : ℝ) := by
      have hbd := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 32))
        (show (C.n : ℝ) + 1 ≤ 2 * (C.n : ℝ) by linarith) (by positivity) (by positivity)) hX1d
        (by positivity) (by positivity)
      refine hbd.trans_eq ?_
      rw [show (d_w + 4 : ℝ) = ((d_w + 4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_add]
      ring
    have hcast : ((encXorSymThrCircuit C).length : ℝ) ≤ ((C.n ^ E_deg : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]; exact (h1.trans hmul).trans hE_dom
    exact_mod_cast hcast
  have hrL_le : 2 * (ctwR p q C.n : ℝ) * (ctwL C.n : ℝ) ≤ (C.n : ℝ) ^ (ε / 100) := by
    have hAA : (C.n : ℝ) ^ (ε / 100) = (C.n : ℝ) ^ (ε / 200) * (C.n : ℝ) ^ (ε / 200) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    rw [hAA]; unfold ctwL; push_cast; nlinarith [Real.rpow_nonneg hX0.le (ε / 200)]
  exact ⟨h4m1_L, h4m2_L, hwL, hk_lo, hk_hi, hT_hi, hT_lo, hE_bd, hrL_le⟩

/-- Step-count and seed-length bounds for Theorem 5.4. -/
theorem symCapp_steps_le {p q : ℕ} {C : XorSymThrCircuit} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (h8n : 8 ≤ C.n)
    (h4m1_X3 : 4 * (C.leftGates.length : ℝ) + 1 ≤ (C.n : ℝ) ^ 3)
    (h4m2_X3 : 4 * (C.rightGates.length : ℝ) + 1 ≤ (C.n : ℝ) ^ 3)
    (hrL_le : 2 * (ctwR p q C.n : ℝ) * (ctwL C.n : ℝ) ≤ (C.n : ℝ) ^ (ε / 100))
    (hst_dom : 2 * (C.n : ℝ) ^ (ε / 100) + 20 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2 + 4 ≤ (C.n : ℝ)) :
    ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (C.n : ℝ) ^ (ε / 100) + 20 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) ∧
    symCappTotalSteps p q C + 1 ≤ 2 ^ C.n ∧
    2 * ctwR p q C.n * ctwL C.n ≤ C.n := by
  have hX1 : (1 : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast (by omega : 1 ≤ C.n)
  have hX0 : (0 : ℝ) < (C.n : ℝ) := by linarith
  have hlog_le : (Nat.log 2 C.n : ℝ) ≤ Real.logb 2 (C.n : ℝ) := Real.natLog_le_logb C.n 2
  have hlg0 : 0 ≤ Real.logb 2 (C.n : ℝ) := Real.logb_nonneg one_lt_two hX1
  have hX2 : (C.n : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) := by
    calc (C.n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ)) :=
          (Real.rpow_logb two_pos (by norm_num) hX0).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hX3 : (C.n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * (Real.logb 2 (C.n : ℝ) + 3)) := by
    calc (C.n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3)) ^ 3 :=
          pow_le_pow_left₀ hX0.le hX2 3
      _ = _ := by
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
  have hsteps_exp : ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (C.n : ℝ) ^ (ε / 100) + 20 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) := by
    have hA (m : ℕ) (hm : 4 * (m : ℝ) + 1 ≤ (C.n : ℝ) ^ 3) :
        ((symCappNumA C.n m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (9 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) := by
      unfold symCappNumA; push_cast
      have hK : (ctwK C.n : ℝ) + 1 ≤ 3 * (Real.logb 2 (C.n : ℝ) + 3) := by
        unfold ctwK; push_cast; linarith
      calc (4 * (m : ℝ) + 1) ^ (ctwK C.n + 1)
          ≤ ((2 : ℝ) ^ (3 * (Real.logb 2 (C.n : ℝ) + 3))) ^ (ctwK C.n + 1) :=
            pow_le_pow_left₀ (by positivity) (hm.trans hX3) _
        _ = (2 : ℝ) ^ (3 * (Real.logb 2 (C.n : ℝ) + 3) * ((ctwK C.n : ℝ) + 1)) := by
            rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (9 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hS : (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤ (2 : ℝ) ^ ((C.n : ℝ) ^ (ε / 100)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hrL_le)
    have hprod : ((symCappTotalSteps p q C : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C.n : ℝ) ^ (ε / 100) + 18 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) := by
      unfold symCappTotalSteps; push_cast
      calc (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) *
            ((symCappNumA C.n C.leftGates.length : ℝ) *
              (symCappNumA C.n C.rightGates.length : ℝ))
          ≤ (2 : ℝ) ^ ((C.n : ℝ) ^ (ε / 100)) *
            ((2 : ℝ) ^ (9 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) *
              (2 : ℝ) ^ (9 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2)) :=
            mul_le_mul hS (mul_le_mul (hA _ h4m1_X3) (hA _ h4m2_X3) (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((C.n : ℝ) ^ (ε / 100) + 18 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (2 : ℝ) ^ ((C.n : ℝ) ^ (ε / 100) + 18 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) + 1 ≤
        (2 : ℝ) ^ ((C.n : ℝ) ^ (ε / 100) + 18 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2 + 1) := by
      rw [Real.rpow_add_one two_pos.ne']; linarith
    push_cast
    exact (by linarith : (symCappTotalSteps p q C : ℝ) + 1 ≤ _).trans
      (h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [Real.rpow_nonneg hX0.le (ε / 100)])))
  have hsteps_lt : symCappTotalSteps p q C + 1 ≤ 2 ^ C.n := by
    have : ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C.n : ℝ) :=
      hsteps_exp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [Real.rpow_natCast] at this; exact_mod_cast this
  have hRL_le : 2 * ctwR p q C.n * ctwL C.n ≤ C.n := by
    have h1 : (C.n : ℝ) ^ (ε / 100) ≤ (C.n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans_eq (Real.rpow_one _)
    exact_mod_cast hrL_le.trans h1
  exact ⟨hsteps_exp, hsteps_lt, hRL_le⟩

/-- Partition-finder box bound `findPartBoxN ≤ 2 ^ (n - k)` for Theorem 5.4. -/
theorem symCapp_findPartBoxN_le {p q : ℕ} {C : XorSymThrCircuit}
    (h8n : 8 ≤ C.n)
    (h4m1_X3 : 4 * (C.leftGates.length : ℝ) + 1 ≤ (C.n : ℝ) ^ 3)
    (h4m2_X3 : 4 * (C.rightGates.length : ℝ) + 1 ≤ (C.n : ℝ) ^ 3)
    (hk_hi : (ctwPartK p q C.n : ℝ) ≤ 2 * (C.n : ℝ) ^ (((p : ℝ) / q) / 20))
    (hfp_dom : (2 * (C.n : ℝ) ^ (((p : ℝ) / q) / 20) + 3) * (Real.logb 2 (C.n : ℝ) + 3) +
      (C.n : ℝ) / 2 + 10 ≤ (C.n : ℝ) - 2 * (C.n : ℝ) ^ (((p : ℝ) / q) / 20)) :
    findPartBoxN C.n (ctwPartK p q C.n) (C.leftGates ++ C.rightGates) ≤
      2 ^ (C.n - ctwPartK p q C.n) := by
  set α : ℝ := (p : ℝ) / q
  have hX1 : (1 : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast (by omega : 1 ≤ C.n)
  have hX0 : (0 : ℝ) < (C.n : ℝ) := by linarith
  have hlg0 : 0 ≤ Real.logb 2 (C.n : ℝ) := Real.logb_nonneg one_lt_two hX1
  have hX2 : (C.n : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) := by
    calc (C.n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ)) :=
          (Real.rpow_logb two_pos (by norm_num) hX0).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hX3 : (C.n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * (Real.logb 2 (C.n : ℝ) + 3)) := by
    calc (C.n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3)) ^ 3 :=
          pow_le_pow_left₀ hX0.le hX2 3
      _ = _ := by
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
  have h1 : (findPartBoxN C.n (ctwPartK p q C.n) (C.leftGates ++ C.rightGates) : ℝ) ≤
      (2 : ℝ) ^ ((2 * (C.n : ℝ) ^ (α / 20) + 3) * (Real.logb 2 (C.n : ℝ) + 3) +
        (C.n : ℝ) / 2 + 10) := by
    unfold findPartBoxN
    have hA : ((min ((C.n + 1) ^ ctwPartK p q C.n) (2 ^ C.n) + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((2 * (C.n : ℝ) ^ (α / 20)) * (Real.logb 2 (C.n : ℝ) + 3) + 1) := by
      have hmin : ((min ((C.n + 1) ^ ctwPartK p q C.n) (2 ^ C.n) : ℕ) : ℝ) ≤
          ((C.n : ℝ) + 1) ^ (ctwPartK p q C.n) := by
        exact_mod_cast (min_le_left _ _ : min _ _ ≤ (C.n + 1) ^ ctwPartK p q C.n)
      have hX1l : (C.n : ℝ) + 1 ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) := by
        have : (C.n : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ)) := by
          rw [Real.rpow_logb two_pos (by norm_num) hX0]
        have : (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) = 8 * (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ)) := by
          rw [Real.rpow_add two_pos]; norm_num; ring
        linarith
      have hp1 : ((C.n : ℝ) + 1) ^ (ctwPartK p q C.n) ≤
          (2 : ℝ) ^ ((2 * (C.n : ℝ) ^ (α / 20)) * (Real.logb 2 (C.n : ℝ) + 3)) := by
        calc _ ≤ ((2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3)) ^ (ctwPartK p q C.n) :=
              pow_le_pow_left₀ (by positivity) hX1l _
          _ = (2 : ℝ) ^ ((ctwPartK p q C.n : ℝ) * (Real.logb 2 (C.n : ℝ) + 3)) := by
              rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le, mul_comm]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hk_hi (by linarith))
      have h1ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * (C.n : ℝ) ^ (α / 20)) * (Real.logb 2 (C.n : ℝ) + 3)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_add_one two_pos.ne']; linarith
    have hB : (((C.leftGates ++ C.rightGates).length + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (3 * (Real.logb 2 (C.n : ℝ) + 3) + 1) := by
      have hgs : ((C.leftGates ++ C.rightGates).length : ℝ) + 1 ≤ (C.n : ℝ) ^ 3 := by
        simp only [List.length_append, Nat.cast_add]; linarith
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_add_one two_pos.ne']
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (Real.logb 2 (C.n : ℝ) + 3)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hC : ((2 ^ ((C.n - ctwPartK p q C.n + 1) / 2) + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C.n : ℝ) / 2 + 2) := by
      have hdiv : (((C.n - ctwPartK p q C.n + 1) / 2 : ℕ) : ℝ) ≤ (C.n : ℝ) / 2 + 1 := by
        have : (C.n - ctwPartK p q C.n + 1) / 2 * 2 ≤ C.n + 1 := by omega
        have : (((C.n - ctwPartK p q C.n + 1) / 2 : ℕ) : ℝ) * 2 ≤ (C.n : ℝ) + 1 := by
          exact_mod_cast this
        linarith
      have hpow : (2 : ℝ) ^ ((C.n - ctwPartK p q C.n + 1) / 2 : ℕ) ≤
          (2 : ℝ) ^ ((C.n : ℝ) / 2 + 1) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        show (C.n : ℝ) / 2 + 2 = ((C.n : ℝ) / 2 + 1) + 1 by ring, Real.rpow_add_one two_pos.ne']
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((C.n : ℝ) / 2 + 1) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    rw [Nat.cast_mul, Nat.cast_mul]
    calc _ ≤ (2 : ℝ) ^ ((2 * (C.n : ℝ) ^ (α / 20)) * (Real.logb 2 (C.n : ℝ) + 3) + 1) *
          (2 : ℝ) ^ (3 * (Real.logb 2 (C.n : ℝ) + 3) + 1) * (2 : ℝ) ^ ((C.n : ℝ) / 2 + 2) :=
          mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) hC
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((2 * (C.n : ℝ) ^ (α / 20) + 3) * (Real.logb 2 (C.n : ℝ) + 3) +
            (C.n : ℝ) / 2 + 4) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ ((2 * (C.n : ℝ) ^ (α / 20) + 3) * (Real.logb 2 (C.n : ℝ) + 3) +
      (C.n : ℝ) / 2 + 10) ≤ (2 : ℝ) ^ ((C.n - ctwPartK p q C.n : ℕ) : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub (ctwPartK_le p q C.n)]; linarith
  rw [Real.rpow_natCast] at h2; exact_mod_cast h1.trans h2

/-- Coppersmith-batch regime exponent inequality for Theorem 5.4. -/
theorem symCapp_reg_exp_le {p q d_w n : ℕ} {ε : ℝ}
    (hε1 : ε < 1)
    (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε)
    (h8n : 8 ≤ n)
    (hw_hi : (ctwW p q n : ℝ) ≤ (n : ℝ) ^ (1 - ((p : ℝ) / q) / 5))
    (hk1 : (1 : ℝ) ≤ (n : ℝ) ^ (((p : ℝ) / q) / 20))
    (hk_hi : (ctwPartK p q n : ℝ) ≤ 2 * (n : ℝ) ^ (((p : ℝ) / q) / 20))
    (hreg_dom : (10000 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 *
      (n : ℝ) ^ (1 - 3 * ((p : ℝ) / q) / 20) + 4000 ≤
        ((n : ℝ) - 2 * (n : ℝ) ^ (((p : ℝ) / q) / 20)) / 4) :
    let Pexp := ctwL n * (2 * ctwW p q n + 2) * (ctwK n + 1) +
      (ctwK n + 1) * (2 * ctwW p q n) * ((d_w + 4) * (Nat.log 2 n + 1) + 4) + 8
    27 * ((2 * ctwPartK p q n + 3) * (Pexp + 2 * ctwPartK p q n + 4)) + 54 ≤
      (n - ctwPartK p q n + 1) / 2 := by
  intro Pexp
  set α : ℝ := (p : ℝ) / q
  have hX1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hX0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := Real.natLog_le_logb n 2
  have hL : (ctwL n : ℝ) ≤ 3 * (Real.logb 2 (n : ℝ) + 3) := by unfold ctwL; push_cast; linarith
  have hK : (ctwK n : ℝ) + 1 ≤ 3 * (Real.logb 2 (n : ℝ) + 3) := by unfold ctwK; push_cast; linarith
  have hlg0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hX1
  have h1w : (1 : ℝ) ≤ (n : ℝ) ^ (1 - α / 5) := Real.one_le_rpow hX1 (by linarith)
  have hdw0 : (0 : ℝ) ≤ (d_w : ℝ) := Nat.cast_nonneg _
  have hPexp_le : (Pexp : ℝ) + 2 * (ctwPartK p q n : ℝ) + 4 ≤
      (30 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - α / 5) + 20 := by
    have hterm1 : (ctwL n : ℝ) * (2 * (ctwW p q n : ℝ) + 2) * ((ctwK n : ℝ) + 1) ≤
        36 * (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - α / 5) := by
      have := mul_le_mul (mul_le_mul hL (show 2 * (ctwW p q n : ℝ) + 2 ≤ 4 * (n : ℝ) ^ (1 - α / 5)
        by linarith) (by positivity) (by positivity)) hK (by positivity) (by positivity)
      linarith
    have hterm2 : ((ctwK n : ℝ) + 1) * (2 * (ctwW p q n : ℝ)) *
        (((d_w : ℝ) + 4) * ((Nat.log 2 n : ℝ) + 1) + 4) ≤
        (12 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - α / 5) := by
      have ha : ((d_w : ℝ) + 4) * ((Nat.log 2 n : ℝ) + 1) + 4 ≤
          ((d_w : ℝ) + 6) * (Real.logb 2 (n : ℝ) + 3) := by nlinarith
      have hmul := mul_le_mul (mul_le_mul hK (show 2 * (ctwW p q n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - α / 5)
        by linarith) (by positivity) (by positivity)) ha (by positivity) (by positivity)
      have heq : 3 * (Real.logb 2 (n : ℝ) + 3) * (2 * (n : ℝ) ^ (1 - α / 5)) *
          (((d_w : ℝ) + 6) * (Real.logb 2 (n : ℝ) + 3)) =
          (6 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - α / 5) := by ring
      rw [heq] at hmul
      nlinarith [mul_nonneg (sq_nonneg (Real.logb 2 (n : ℝ) + 3))
        (Real.rpow_nonneg hX0.le (1 - α / 5))]
    have hk_w : 2 * (ctwPartK p q n : ℝ) ≤ 4 * (n : ℝ) ^ (1 - α / 5) := by
      have : (n : ℝ) ^ (α / 20) ≤ (n : ℝ) ^ (1 - α / 5) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      linarith
    have hsq1 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ) + 3) ^ 2 := by nlinarith
    have h4_le : 4 * (n : ℝ) ^ (1 - α / 5) ≤
        4 * (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - α / 5) := by
      nlinarith [mul_le_mul_of_nonneg_right hsq1 (Real.rpow_nonneg hX0.le (1 - α / 5))]
    have hpos := mul_nonneg (sq_nonneg (Real.logb 2 (n : ℝ) + 3))
      (Real.rpow_nonneg hX0.le (1 - α / 5))
    dsimp only [Pexp]; push_cast; nlinarith
  have hk_fac : 2 * (ctwPartK p q n : ℝ) + 3 ≤ 7 * (n : ℝ) ^ (α / 20) := by linarith
  have hprod_le : 27 * ((2 * (ctwPartK p q n : ℝ) + 3) *
      ((Pexp : ℝ) + 2 * (ctwPartK p q n : ℝ) + 4)) + 54 ≤
      (10000 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - 3 * α / 20) +
        4000 := by
    have hmul := mul_le_mul hk_fac hPexp_le (by positivity) (by positivity)
    have hexp : (n : ℝ) ^ (α / 20) * (n : ℝ) ^ (1 - α / 5) = (n : ℝ) ^ (1 - 3 * α / 20) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have hxa : (n : ℝ) ^ (α / 20) ≤ (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - 3 * α / 20) := by
      have h1 : (n : ℝ) ^ (α / 20) ≤ (n : ℝ) ^ (1 - 3 * α / 20) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have h2 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ) + 3) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX0.le (1 - 3 * α / 20))]
    have hfac : 7 * (n : ℝ) ^ (α / 20) *
        ((30 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ (1 - α / 5) + 20) =
        (210 * ((d_w : ℝ) + 6)) * (Real.logb 2 (n : ℝ) + 3) ^ 2 *
          ((n : ℝ) ^ (α / 20) * (n : ℝ) ^ (1 - α / 5)) + 140 * (n : ℝ) ^ (α / 20) := by ring
    have hpos := mul_nonneg (sq_nonneg (Real.logb 2 (n : ℝ) + 3))
      (Real.rpow_nonneg hX0.le (1 - 3 * α / 20))
    rw [hfac, hexp] at hmul; nlinarith
  have hfin : (27 * ((2 * ctwPartK p q n + 3) * (Pexp + 2 * ctwPartK p q n + 4)) + 54 : ℝ) ≤
      ((n - ctwPartK p q n : ℕ) : ℝ) / 4 := by
    rw [Nat.cast_sub (ctwPartK_le p q n)]; linarith
  have hnat : 2 * (27 * ((2 * ctwPartK p q n + 3) * (Pexp + 2 * ctwPartK p q n + 4)) + 54) ≤
      n - ctwPartK p q n := by
    have : (2 * (27 * ((2 * ctwPartK p q n + 3) * (Pexp + 2 * ctwPartK p q n + 4)) + 54) : ℝ) ≤
        ((n - ctwPartK p q n : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- Collapse the regime runtime bound of `symCappEstTime_le_of_regime` into
`2 ^ (n - n ^ (ε / 100))`. -/
theorem symCapp_runtime_le_subexp {p q d_i d_s c_b d_p E_deg : ℕ} {C : XorSymThrCircuit} {ε : ℝ}
    (h8n : 8 ≤ C.n)
    (hT : symCappEstTime p q d_i d_s c_b d_p C ≤
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64) * (symCappTotalSteps p q C + 1) *
        2 ^ (C.n - ctwPartK p q C.n) *
        (200 * (C.n ^ (E_deg + 4) + 1)) ^ (max (max d_i d_s) (max (3 * c_b + 4) d_p) + 1))
    (hk_lo : (C.n : ℝ) ^ (((p : ℝ) / q) / 20) ≤ (ctwPartK p q C.n : ℝ))
    (hsteps_exp : ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (C.n : ℝ) ^ (ε / 100) + 20 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2))
    (htime_dom :
      let D_all := max (max d_i d_s) (max (3 * c_b + 4) d_p) + 1
      let C_const : ℝ := (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64) * (400 : ℝ) ^ D_all
      2 * (C.n : ℝ) ^ (ε / 100) + 20 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2 +
        ((E_deg + 4) * D_all + 20 : ℝ) * (Real.logb 2 (C.n : ℝ) + 3) +
        Real.logb 2 (max C_const 1 + 16) + 20 ≤
          (C.n : ℝ) ^ (((p : ℝ) / q) / 20) - (C.n : ℝ) ^ (ε / 100)) :
    (symCappEstTime p q d_i d_s c_b d_p C : ℝ) ≤ (2 : ℝ) ^ ((C.n : ℝ) - (C.n : ℝ) ^ (ε / 100)) := by
  set α : ℝ := (p : ℝ) / q
  set D_all := max (max d_i d_s) (max (3 * c_b + 4) d_p) + 1
  set C_const : ℝ := (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64) * (400 : ℝ) ^ D_all
  have hX1 : (1 : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast (by omega : 1 ≤ C.n)
  have hX0 : (0 : ℝ) < (C.n : ℝ) := by linarith
  have hlg0 : 0 ≤ Real.logb 2 (C.n : ℝ) := Real.logb_nonneg one_lt_two hX1
  have hTR : (symCappEstTime p q d_i d_s c_b d_p C : ℝ) ≤
      (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64 : ℝ) * ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (C.n - ctwPartK p q C.n) * (200 * ((C.n : ℝ) ^ (E_deg + 4) + 1)) ^ D_all := by
    exact_mod_cast hT
  have hM_le : (200 * ((C.n : ℝ) ^ (E_deg + 4) + 1)) ^ D_all ≤
      (400 : ℝ) ^ D_all * (2 : ℝ) ^ (((E_deg + 4) * D_all : ℝ) * (Real.logb 2 (C.n : ℝ) + 3)) := by
    have h1 : 200 * ((C.n : ℝ) ^ (E_deg + 4) + 1) ≤ 400 * (C.n : ℝ) ^ (E_deg + 4) := by
      have := one_le_pow₀ hX1 (n := E_deg + 4); linarith
    have hX2 : (C.n : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) := by
      calc (C.n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ)) :=
            (Real.rpow_logb two_pos (by norm_num) hX0).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (200 * ((C.n : ℝ) ^ (E_deg + 4) + 1)) ^ D_all
        ≤ (400 * (C.n : ℝ) ^ (E_deg + 4)) ^ D_all := pow_le_pow_left₀ (by positivity) h1 _
      _ = (400 : ℝ) ^ D_all * ((C.n : ℝ) ^ (E_deg + 4)) ^ D_all := mul_pow _ _ _
      _ ≤ (400 : ℝ) ^ D_all * ((2 : ℝ) ^ (Real.logb 2 (C.n : ℝ) + 3)) ^ ((E_deg + 4) * D_all) := by
          rw [← pow_mul]; gcongr
      _ = _ := by
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le]
          congr 2; push_cast; ring
  have hC2 : C_const ≤ (2 : ℝ) ^ (Real.logb 2 (max C_const 1 + 16)) := by
    rw [Real.rpow_logb two_pos (by norm_num) (by linarith [le_max_right C_const 1])]
    linarith [le_max_left C_const 1]
  have h2nk : (2 : ℝ) ^ (C.n - ctwPartK p q C.n) ≤
      (2 : ℝ) ^ ((C.n : ℝ) - (C.n : ℝ) ^ (α / 20)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub (ctwPartK_le p q C.n)]; linarith
  have hcomb : (symCappEstTime p q d_i d_s c_b d_p C : ℝ) ≤
      C_const * ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ ((C.n : ℝ) - (C.n : ℝ) ^ (α / 20)) *
        (2 : ℝ) ^ (((E_deg + 4) * D_all : ℝ) * (Real.logb 2 (C.n : ℝ) + 3)) := by
    calc _ ≤ (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64 : ℝ) *
          ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ ((C.n : ℝ) - (C.n : ℝ) ^ (α / 20)) *
          ((400 : ℝ) ^ D_all *
            (2 : ℝ) ^ (((E_deg + 4) * D_all : ℝ) * (Real.logb 2 (C.n : ℝ) + 3))) := by
          refine hTR.trans ?_
          have hstep1 := mul_le_mul_of_nonneg_left hM_le (show (0 : ℝ) ≤
            (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64 : ℝ) *
              ((symCappTotalSteps p q C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (C.n - ctwPartK p q C.n) by
            positivity)
          exact hstep1.trans (by gcongr)
      _ = _ := by dsimp only [C_const]; ring
  dsimp only at htime_dom
  calc (symCappEstTime p q d_i d_s c_b d_p C : ℝ)
      ≤ (2 : ℝ) ^ (Real.logb 2 (max C_const 1 + 16)) *
          (2 : ℝ) ^ (2 * (C.n : ℝ) ^ (ε / 100) + 20 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) *
          (2 : ℝ) ^ ((C.n : ℝ) - (C.n : ℝ) ^ (α / 20)) *
          (2 : ℝ) ^ (((E_deg + 4) * D_all : ℝ) * (Real.logb 2 (C.n : ℝ) + 3)) :=
        hcomb.trans (by gcongr)
    _ = (2 : ℝ) ^ (Real.logb 2 (max C_const 1 + 16) +
          (2 * (C.n : ℝ) ^ (ε / 100) + 20 * (Real.logb 2 (C.n : ℝ) + 3) ^ 2) +
          ((C.n : ℝ) - (C.n : ℝ) ^ (α / 20)) +
          ((E_deg + 4) * D_all : ℝ) * (Real.logb 2 (C.n : ℝ) + 3)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    _ ≤ (2 : ℝ) ^ ((C.n : ℝ) - (C.n : ℝ) ^ (ε / 100)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Theorem 5.4** ([Chen, Tal, Wang, Section 5.2, Theorem 5.4, pp. 16–18][ChenTalWang2026]):
for every `0 < ε < 1`, size constant `K₀ : ℝ`, and polynomial weight-bit exponent `d_w : ℕ`,
there is a deterministic `MultiTapeTM` estimator `est : XorSymThrCircuit → ℚ` running in time and
space `T` such that for all sufficiently large `n` and every `⊕₂ ∘ SYM^{≤ K₀ n^{2.5 - ε}} ∘ THR`
circuit `C` on `n` inputs with weight bit-width `≤ n ^ d_w`:
1. `(T C : ℝ) ≤ 2 ^ (n - n ^ (ε / 100))`, and
2. `|(est C : ℝ) - C.accProb| ≤ n ^ (-ε / 4)`. -/
theorem exists_capp_xor_symThr {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (K₀ : ℝ) (d_w : ℕ) :
    ∃ (est : XorSymThrCircuit → ℚ) (T : XorSymThrCircuit → ℕ),
      ComputableInOWithOutput est encXorSymThrCircuit encRat T T ∧
      ∀ᶠ n : ℕ in atTop, ∀ C : XorSymThrCircuit, C.n = n →
        (C.leftGates.length : ℝ) ≤ K₀ * (n : ℝ) ^ (5 / 2 - ε) →
        (C.rightGates.length : ℝ) ≤ K₀ * (n : ℝ) ^ (5 / 2 - ε) →
        C.leftTable.length ≤ C.leftGates.length + 1 →
        C.rightTable.length ≤ C.rightGates.length + 1 →
        (∀ L ∈ C.leftGates ++ C.rightGates, L.weights.length ≤ n) →
        C.maxWeightBits ≤ n ^ d_w →
        (T C : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (ε / 100)) ∧
        |(est C : ℝ) - C.accProb| ≤ (n : ℝ) ^ (-ε / 4) := by
  obtain ⟨rQ, hrQ_lo, hrQ_hi⟩ := exists_rat_btwn (show 99 / 100 * ε < ε by linarith)
  have hrQ_pos : (0 : ℚ) < rQ := by exact_mod_cast (by linarith : (0 : ℝ) < (rQ : ℝ))
  let p : ℕ := rQ.num.toNat
  let q : ℕ := rQ.den
  have hq : q ≠ 0 := rQ.den_nz
  have hpq_eq : ((p : ℝ) / (q : ℝ)) = (rQ : ℝ) := by
    rw [Rat.cast_def]
    have hnum : (p : ℤ) = rQ.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hrQ_pos).le
    rw [(by exact_mod_cast hnum : (p : ℝ) = (rQ.num : ℝ))]
  obtain ⟨d_i, d_s, c_b, d_p, hest_o⟩ := computableInO_symCappEst p q hq
  refine ⟨symCappEst p q, symCappEstTime p q d_i d_s c_b d_p, hest_o, ?_⟩
  set α : ℝ := (p : ℝ) / (q : ℝ)
  have hα_lo : 99 / 100 * ε < α := hpq_eq.symm ▸ hrQ_lo
  have hα_hi : α < ε := hpq_eq.symm ▸ hrQ_hi
  let E_deg : ℕ := d_w + 5
  let D_all : ℕ := max (max d_i d_s) (max (3 * c_b + 4) d_p) + 1
  let C_const : ℝ := (92 * 11 ^ c_b * 80 ^ (c_b + 1) + 64) * (400 : ℝ) ^ D_all
  filter_upwards [ctwParams_eventually_bounds hε (by linarith) K₀ 1 p q hq hα_lo hα_hi,
    symCapp_eventually_params hε hε1 K₀ d_w E_deg D_all C_const hα_lo hα_hi le_rfl]
    with n hctw hpar C hCn hm1 hm2 ht1 ht2 hlen hW
  subst hCn
  obtain ⟨h8n, hC1, hE1, hr_ge, hr_le2, hr_le, hr_500, hw_lo, hw_hi, _, hE8⟩ := hctw
  obtain ⟨hk1, hk2, hT1, hT2, hbad_dom, herr_dom, hE_dom, hreg_dom, hfp_dom, htime_dom, hst_dom,
    hlog_dom⟩ := hpar
  have hX0 : (0 : ℝ) < (C.n : ℝ) := by exact_mod_cast (by omega : 0 < C.n)
  obtain ⟨h4m1_L, h4m2_L, hwL, hk_lo, hk_hi, hT_hi, hT_lo, hE_bd, hrL_le⟩ :=
    symCapp_schedule_bounds hε1 hα_lo hα_hi h8n hC1 hr_le hw_hi hlog_dom hk1 hk2 hT1 hT2 hE_dom
      hm1 hm2 ht1 ht2 hlen hW
  have hm1_K : (C.leftGates.length : ℝ) ≤ max K₀ 1 * (C.n : ℝ) ^ (5 / 2 - ε) :=
    hm1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _))
  have hm2_K : (C.rightGates.length : ℝ) ≤ max K₀ 1 * (C.n : ℝ) ^ (5 / 2 - ε) :=
    hm2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _))
  obtain ⟨hsteps_exp, hsteps_lt, hRL_le⟩ :=
    symCapp_steps_le hε hε1 h8n (by linarith) (by linarith) hrL_le hst_dom
  have hfp_le := symCapp_findPartBoxN_le h8n (by linarith) (by linarith) hk_hi hfp_dom
  have hreg_exp := symCapp_reg_exp_le (d_w := d_w) hε1 hα_lo hα_hi h8n hw_hi hk1 hk_hi hreg_dom
  refine ⟨?_, ?_⟩
  · have hT := symCappEstTime_le_of_regime (d_i := d_i) (d_s := d_s) (c_b := c_b) (d_p := d_p)
      h8n hE_bd hW (by omega) (by omega) hwL hsteps_lt hRL_le hfp_le hreg_exp
    exact symCapp_runtime_le_subexp h8n hT hk_lo hsteps_exp htime_dom
  · have hbad := symCapp_badCols_frac_le (p := p) (q := q) (K₀ := K₀) (ε := ε) (by omega)
      hm1_K hm2_K hk_hi hT_lo hbad_dom
    have herr_half : ∀ (m : ℕ), m ≤ 2 ^ ctwL C.n →
        ∀ ρ : List (Option Bool), ρ.length = m →
          #(partialAssignmentOfList (m := m) ρ).free ≤ ctwFreeT p q C.n →
          ∀ y : BitString m, (partialAssignmentOfList ρ).Agrees y →
            (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
              decide (∃ s ≤ m,
                (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n) m
                  (ctwW p q C.n) seed (ctwSubcubeAdvice p q C.n ρ seed)) s).eval y ≠
                decide (weight y = s))) : ℝ) / (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤
              (2 : ℝ) ^ (-(C.n : ℝ) ^ (ε / 500)) := fun m hmL ρ hρ hfr y hy => by
      have hlenS : ((allMasks (2 * ctwR p q C.n * ctwL C.n)).length : ℝ) =
          (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) := by simp [allMasks_eq]
      rw [← hlenS]
      exact ctw_subcube_error_bound (by linarith) hα_lo hα_hi h8n hmL hE1 hr_ge hr_le2 hr_500 hw_lo
        hE8 ρ hρ ((Nat.cast_le.mpr hfr).trans hT_hi) y hy
    exact (symCappEst_error_le hbad (herr_half C.leftGates.length (by omega))
      (herr_half C.rightGates.length (by omega))).trans (by linarith)

/-! ### 4. Checked non-vacuity witnesses -/

private example :
    let C : XorSymThrCircuit := ⟨2, [⟨[1, 0], 1⟩], [false, true], [⟨[0, 1], 1⟩], [false, true]⟩
    C.satCount = 2 ∧ C.maxWeightBits = 2 := by
  decide

private example :
    let C : XorSymThrCircuit := ⟨3, [⟨[1, 1, 0], 2⟩, ⟨[0, 1, 1], 2⟩], [false, true, false],
      [⟨[1, 0, 1], 1⟩], [false, true]⟩
    C.satCount = 4 ∧ C.leftTable.length = C.leftGates.length + 1 := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
