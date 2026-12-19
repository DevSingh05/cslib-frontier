/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.CAPPBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming `⊕₂ ∘ SYM ∘ THR` CAPP Specification & Error Analysis (Theorem 5.4)

Defines the deterministic streaming acceptance-probability estimator `symCappEst` for
`⊕₂ ∘ SYM ∘ THR` circuits ([Chen, Tal, Wang, Section 5.2, Theorem 5.4, pp. 16–18][ChenTalWang2026])
and proves its exact sum characterization and additive error bound combining Theorem 4.5 (Markov
bad-column bound) and Lemma 5.1 (subcube list-approximation error bound).

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.SymCappState`, `.encSymCappState`: loop state for iterating
  over `(seed, a₁, a₂)` tuples without materializing a lookup table.
* `Cslib.Circuits.Boolean.ChenTalWang.symCappTuplePoly`, `.symCappStep`, `.symCappInit`,
  `.symCappEst`: explicit deterministic CAPP estimator for `XorSymThrCircuit`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.eval_symCappTuplePoly`: pointwise exactness when both
  `1hotSUM` list-approximating polynomials succeed.
* `Cslib.Circuits.Boolean.ChenTalWang.symCappStep_total_acc_eq`: exact tuple-sum collapse onto good
  columns and their canonical subcube advice.
* `Cslib.Circuits.Boolean.ChenTalWang.symCappEst_error_le`: explicit additive error bound
  `|(symCappEst p q C : ℝ) - C.accProb| ≤ δ_bad + 2 * δ_err`.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-Quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  STOC 2026 / ECCC TR26-039, Section 5.2, Theorem 5.4, pp. 16–18][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib Cslib.BitString Cslib.BitString.PartialAssignment
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM

/-! ### 1. Streaming `⊕₂ ∘ SYM ∘ THR` CAPP algorithm -/

/-- Advice alphabet cardinality `(4 m + 1) ^ (K + 1)` for `m` bottom threshold gates. -/
@[expose] def symCappNumA (n m : ℕ) : ℕ :=
  (4 * m + 1) ^ (ctwK n + 1)

/-- Total number of `(seed, a₁, a₂)` loop steps for `C : XorSymThrCircuit`. -/
@[expose] noncomputable def symCappTotalSteps (p q : ℕ) (C : XorSymThrCircuit) : ℕ :=
  2 ^ (2 * ctwR p q C.n * ctwL C.n) *
    (symCappNumA C.n C.leftGates.length * symCappNumA C.n C.rightGates.length)

/-- Decode iteration index `idx` into `(seed, a₁, a₂)`. -/
@[expose] noncomputable def symCappDecode (p q : ℕ) (C : XorSymThrCircuit) (idx : ℕ) :
    List Bool × (List ℕ × List ℕ) :=
  let numA1 := symCappNumA C.n C.leftGates.length
  let numA2 := symCappNumA C.n C.rightGates.length
  let rIdx := idx / (numA1 * numA2)
  let rem := idx % (numA1 * numA2)
  let a1Idx := rem / numA2
  let a2Idx := rem % numA2
  (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx,
    (baseDigits (ctwK C.n + 1) (4 * C.leftGates.length + 1) a1Idx,
      baseDigits (ctwK C.n + 1) (4 * C.rightGates.length + 1) a2Idx))

/-- Combined `𝔽₂`-polynomial `Q^{(1)}_{r, a₁} ⊕ Q^{(2)}_{r, a₂}` over `C.leftGates ++ C.rightGates`
for a fixed tuple `(seed, a₁, a₂)`. -/
@[expose] noncomputable def symCappTuplePoly (p q : ℕ) (C : XorSymThrCircuit)
    (seed : List Bool) (a₁ a₂ : List ℕ) : F2Poly :=
  let P₁ := listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
    C.leftGates.length (ctwW p q C.n) seed a₁
  let P₂ := listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
    C.rightGates.length (ctwW p q C.n) seed a₂
  let Q₁ := (P₁.filter fun e => C.leftTable.getD e.1 false).map Prod.snd
  let Q₂ := (P₂.filter fun e => C.rightTable.getD e.1 false).map fun e =>
    e.2.map (· + C.leftGates.length)
  ⟨Q₁ ++ Q₂⟩

/-- Column-matching predicate: column `ρ` is good (`≤ ctwFreeT p q C.n` free gates) and its left
and right subcube advice codes under `seed` equal `(a₁, a₂)`. -/
@[expose] noncomputable def symCappKeep (p q : ℕ) (C : XorSymThrCircuit)
    (seed : List Bool) (a₁ a₂ : List ℕ) (ρ : List (Option Bool)) : Bool :=
  decide (ρ.countP Option.isNone ≤ ctwFreeT p q C.n) &&
    (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) seed == a₁) &&
    (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) seed == a₂)

/-- Streaming accumulator state for iterating over `(seed, a₁, a₂)` tuples. -/
structure SymCappState where
  /-- Input `⊕₂ ∘ SYM ∘ THR` circuit. -/
  C : XorSymThrCircuit
  /-- Good live-coordinate subset `I` from Theorem 4.5. -/
  I : List ℕ
  /-- Column subcube classifications from Theorem 4.4 (`length = 2 ^ (C.n - I.length)`). -/
  cols : List (List (Option Bool))
  /-- Current tuple index `0 ≤ idx ≤ totalSteps`. -/
  idx : ℕ
  /-- Accumulated good-column acceptance count over all processed tuples. -/
  acc : ℕ
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `SymCappState`. -/
enc_structure encSymCappState : SymCappState where
  C : encXorSymThrCircuit, I : (encList encNat),
  cols : (encList (encList (encSilentOption encBool))), idx : encNat, acc : encNat

/-- One streaming step of the `⊕₂ ∘ SYM ∘ THR` CAPP estimator. -/
@[expose] noncomputable def symCappStep (p q : ℕ) (st : SymCappState) : SymCappState :=
  let (seed, a₁, a₂) := symCappDecode p q st.C st.idx
  let P := symCappTuplePoly p q st.C seed a₁ a₂
  let cnts := polyThrColumnCounts st.C.n st.I (st.C.leftGates ++ st.C.rightGates) P
  let delta := sumMatchingCounts st.cols cnts (symCappKeep p q st.C seed a₁ a₂)
  ⟨st.C, st.I, st.cols, st.idx + 1, st.acc + delta⟩

/-- Initial `SymCappState` computing `findGoodPartition` and `classifyAllColumns` once. -/
@[expose] noncomputable def symCappInit (p q : ℕ) (C : XorSymThrCircuit) : SymCappState :=
  let gs := C.leftGates ++ C.rightGates
  let I := findGoodPartition C.n (ctwPartK p q C.n) gs
  ⟨C, I, classifyAllColumns C.n I gs, 0, 0⟩

/-- Deterministic rational acceptance-probability estimator for `⊕₂ ∘ SYM ∘ THR`
([ChenTalWang2026], Theorem 5.4). -/
@[expose] noncomputable def symCappEst (p q : ℕ) (C : XorSymThrCircuit) : ℚ :=
  let st := (symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)
  Rat.divInt (st.acc : ℤ) ((2 ^ C.n * 2 ^ (2 * ctwR p q C.n * ctwL C.n) : ℕ) : ℤ)

/-! ### 2. Exactness and error bound for `symCappEst` -/

/-- Filtering a tagged `𝔽₂`-polynomial by a Boolean table `tab` evaluates to `tab.getD w false`
whenever `layerPolyCoord T s` equals `decide (w = s)` on `y`. -/
theorem eval_filtered_taggedPoly {m : ℕ} (T : List (ℕ × List ℕ)) (tab : List Bool)
    (y : BitString m) {w : ℕ} (hT_val : ∀ e ∈ T, e.1 ≤ m)
    (hagree : ∀ s ≤ m, (layerPolyCoord T s).eval y = decide (w = s)) (hw : w ≤ m) :
    (⟨(T.filter fun e => tab.getD e.1 false).map Prod.snd⟩ : F2Poly).eval y =
      tab.getD w false := by
  apply bitEquiv.symm.injective
  unfold F2Poly.eval
  rw [F2Poly.foldl_evalMonomial_eq_map, bitEquiv_symm_foldl_xor]
  have hfilt : ∀ L : List (ℕ × List ℕ),
      (((L.filter fun e => tab.getD e.1 false).map Prod.snd).map
        (F2Poly.evalMonomial y) |>.map bitEquiv.symm).sum =
      (L.map fun e => (if tab.getD e.1 false then (1 : ZMod 2) else 0) *
        bitEquiv.symm (F2Poly.evalMonomial y e.2)).sum := fun L => by
    induction L with
    | nil => simp
    | cons e t ih =>
      rw [List.filter_cons]
      cases ht : tab.getD e.1 false <;>
        simp only [ht, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, ih, one_mul,
          zero_mul, zero_add]
  rw [hfilt T, sum_tagWeighted_eq_finset T y (fun s => if tab.getD s false then 1 else 0)]
  have hw_mem : w ∈ (T.map Prod.fst).toFinset := by
    by_contra hnot
    have hz : bitEquiv.symm ((layerPolyCoord T w).eval y) = 0 := by
      rw [bitEquiv_eval_layerPolyCoord]
      have h0 : ∀ e ∈ T,
          (if e.1 = w then bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0) = 0 :=
        fun e he => ite_eq_right fun (h : e.1 = w) =>
          hnot (List.mem_toFinset.mpr (h ▸ List.mem_map_of_mem (f := Prod.fst) he))
      rw [List.map_congr_left h0]; simp
    rw [hagree w hw] at hz; simp at hz
  rw [Finset.sum_eq_single w]
  · rw [hagree w hw]; cases tab.getD w false <;> simp
  · intro s hs hne
    have hsl : s ≤ m := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact hT_val e he
    rw [hagree s hsl, decide_eq_false (Ne.symm hne)]; simp
  · intro h; exact absurd hw_mem h

/-- Pointwise exactness of `symCappTuplePoly`: whenever the left and right `listApproxPolyFor`
polynomials agree with `1hotSUM` on `C.leftGates(x)` and `C.rightGates(x)`, `symCappTuplePoly`
evaluates to `C.eval x`. -/
theorem eval_symCappTuplePoly (p q : ℕ) (C : XorSymThrCircuit) (seed : List Bool)
    (a₁ a₂ : List ℕ) (x : BitString C.n)
    (h1 : ∀ s ≤ C.leftGates.length,
      (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
          C.leftGates.length (ctwW p q C.n) seed a₁) s).eval
        (fun j : Fin C.leftGates.length => evalIntLTFCode C.n C.leftGates[j.val] x) =
      decide (weight (fun j : Fin C.leftGates.length =>
        evalIntLTFCode C.n C.leftGates[j.val] x) = s))
    (h2 : ∀ s ≤ C.rightGates.length,
      (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
          C.rightGates.length (ctwW p q C.n) seed a₂) s).eval
        (fun j : Fin C.rightGates.length => evalIntLTFCode C.n C.rightGates[j.val] x) =
      decide (weight (fun j : Fin C.rightGates.length =>
        evalIntLTFCode C.n C.rightGates[j.val] x) = s)) :
    (symCappTuplePoly p q C seed a₁ a₂).eval
      (fun j : Fin (C.leftGates ++ C.rightGates).length =>
        evalIntLTFCode C.n (C.leftGates ++ C.rightGates)[j.val] x) = C.eval x := by
  set gs := C.leftGates ++ C.rightGates
  set y : BitString gs.length := fun j => evalIntLTFCode C.n gs[j.val] x
  set y₁ : BitString C.leftGates.length := fun j => evalIntLTFCode C.n C.leftGates[j.val] x
  set y₂ : BitString C.rightGates.length := fun j => evalIntLTFCode C.n C.rightGates[j.val] x
  set P₁ := listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
    C.leftGates.length (ctwW p q C.n) seed a₁
  set P₂ := listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
    C.rightGates.length (ctwW p q C.n) seed a₂
  have hb1 := (listApproxPolyFor_bounds (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
    C.leftGates.length (ctwW p q C.n) seed a₁).2
  have hb2 := (listApproxPolyFor_bounds (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
    C.rightGates.length (ctwW p q C.n) seed a₂).2
  have hcnt : ∀ (l : List IntLTFCode),
      weight (fun j : Fin l.length => evalIntLTFCode C.n l[j.val] x) =
        l.countP (fun L => evalIntLTFCode C.n L x) := fun l => by
    induction l with
    | nil => simp [BitString.weight]
    | cons a t ih =>
      simp only [BitString.weight, Finset.card_filter] at ih ⊢
      change (∑ j : Fin (t.length + 1), _) = _
      rw [Fin.sum_univ_succ, List.countP_cons]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
      exact add_comm _ _
  have hQ1 : (⟨(P₁.filter fun e => C.leftTable.getD e.1 false).map Prod.snd⟩ : F2Poly).eval y =
      evalSymThr C.n C.leftGates C.leftTable x := by
    have heq : (⟨(P₁.filter fun e => C.leftTable.getD e.1 false).map Prod.snd⟩ : F2Poly).eval y =
        (⟨(P₁.filter fun e => C.leftTable.getD e.1 false).map Prod.snd⟩ : F2Poly).eval y₁ := by
      unfold F2Poly.eval; rw [F2Poly.foldl_evalMonomial_eq_map, F2Poly.foldl_evalMonomial_eq_map]
      congr 1; refine List.map_congr_left fun mon hmon => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmon
      have hlt := (hb1 e (List.mem_filter.mp he).1).2.2
      unfold F2Poly.evalMonomial
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      have hi1 : i < C.leftGates.length := hlt i hi
      have hig : i < C.leftGates.length + C.rightGates.length := by omega
      simp [hi1, hig, y, y₁, gs, List.getElem_append_left hi1]
    rw [heq, eval_filtered_taggedPoly P₁ C.leftTable y₁ (fun e he => (hb1 e he).1) h1
      (weight_le_length y₁)]
    unfold evalSymThr; congr 1; exact hcnt C.leftGates
  have hQ2 : (⟨(P₂.filter fun e => C.rightTable.getD e.1 false).map
      fun e => e.2.map (· + C.leftGates.length)⟩ : F2Poly).eval y =
      evalSymThr C.n C.rightGates C.rightTable x := by
    have heq : (⟨(P₂.filter fun e => C.rightTable.getD e.1 false).map
        fun e => e.2.map (· + C.leftGates.length)⟩ : F2Poly).eval y =
        (⟨(P₂.filter fun e => C.rightTable.getD e.1 false).map Prod.snd⟩ : F2Poly).eval y₂ := by
      unfold F2Poly.eval
      rw [F2Poly.foldl_evalMonomial_eq_map, F2Poly.foldl_evalMonomial_eq_map, List.map_map,
        List.map_map]
      congr 1; refine List.map_congr_left fun e he => ?_
      have hlt := (hb2 e (List.mem_filter.mp he).1).2.2
      simp only [Function.comp_def, F2Poly.evalMonomial, List.all_map]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      have hi2 : i < C.rightGates.length := hlt i hi
      have hig : i + C.leftGates.length < C.leftGates.length + C.rightGates.length := by omega
      have hge : C.leftGates.length ≤ i + C.leftGates.length := by omega
      simp [hi2, hig, y, y₂, gs, List.getElem_append_right hge]
    rw [heq, eval_filtered_taggedPoly P₂ C.rightTable y₂ (fun e he => (hb2 e he).1) h2
      (weight_le_length y₂)]
    unfold evalSymThr; congr 1; exact hcnt C.rightGates
  change (F2Poly.add ⟨(P₁.filter fun e => C.leftTable.getD e.1 false).map Prod.snd⟩
    ⟨(P₂.filter fun e => C.rightTable.getD e.1 false).map
      fun e => e.2.map (· + C.leftGates.length)⟩).eval y = _
  rw [F2Poly.eval_add, hQ1, hQ2]; rfl

/-- Invariants of `(symCappStep p q)^[j] (symCappInit p q C)` for all `j : ℕ`. -/
theorem symCappStep_iter_spec (p q : ℕ) (C : XorSymThrCircuit) (j : ℕ) :
    let st0 := symCappInit p q C
    let st := (symCappStep p q)^[j] st0
    st.C = C ∧ st.I = st0.I ∧ st.cols = st0.cols ∧ st.idx = j ∧
    st.acc = ∑ t ∈ Finset.range j,
      let (seed, a₁, a₂) := symCappDecode p q C t
      let P := symCappTuplePoly p q C seed a₁ a₂
      sumMatchingCounts st0.cols
        (polyThrColumnCounts C.n st0.I (C.leftGates ++ C.rightGates) P)
        (symCappKeep p q C seed a₁ a₂) := by
  induction j with
  | zero => simp [symCappInit]
  | succ k ih =>
    dsimp only at ih ⊢
    obtain ⟨hC, hI, hcols, hidx, hacc⟩ := ih
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    simp only [symCappStep, hC, hI, hcols, hidx, hacc, true_and]

/-- Block-decoding identity for `symCappDecode` at `rIdx * (numA1 * numA2) + rem`. -/
theorem symCappDecode_block_eq (p q : ℕ) (C : XorSymThrCircuit) (rIdx rem : ℕ)
    (hrem : rem < symCappNumA C.n C.leftGates.length * symCappNumA C.n C.rightGates.length) :
    let numA1 := symCappNumA C.n C.leftGates.length
    let numA2 := symCappNumA C.n C.rightGates.length
    symCappDecode p q C (rIdx * (numA1 * numA2) + rem) =
      (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx,
        (baseDigits (ctwK C.n + 1) (4 * C.leftGates.length + 1) (rem / numA2),
          baseDigits (ctwK C.n + 1) (4 * C.rightGates.length + 1) (rem % numA2))) := by
  intro numA1 numA2
  have hpos : 0 < numA1 * numA2 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  unfold symCappDecode
  have hd : (rIdx * (numA1 * numA2) + rem) / (numA1 * numA2) = rIdx := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, add_zero]
  have hm : (rIdx * (numA1 * numA2) + rem) % (numA1 * numA2) = rem := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  dsimp only [numA1, numA2] at hd hm ⊢
  rw [hd, hm]

/-- Collapsing the inner `(a₁, a₂)` advice sum for a single column `ρ` and seed `seed` selects the
unique pair `(ctwSubcubeAdvice … (ρ.take …) seed, ctwSubcubeAdvice … (ρ.drop …) seed)` on good
columns and vanishes on bad columns. -/
theorem symCapp_sum_advice_block (p q : ℕ) (C : XorSymThrCircuit)
    (ρ : List (Option Bool)) (hρ_len : ρ.length = C.leftGates.length + C.rightGates.length)
    (rIdx : ℕ) (val : List ℕ → List ℕ → ℕ) :
    let numA1 := symCappNumA C.n C.leftGates.length
    let numA2 := symCappNumA C.n C.rightGates.length
    let seed := lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx
    (∑ rem ∈ Finset.range (numA1 * numA2),
      let (s, a₁, a₂) := symCappDecode p q C (rIdx * (numA1 * numA2) + rem)
      if symCappKeep p q C s a₁ a₂ ρ then val a₁ a₂ else 0) =
      if ρ.countP Option.isNone ≤ ctwFreeT p q C.n then
        val (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) seed)
          (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) seed)
      else 0 := by
  intro numA1 numA2 seed
  have hA2_pos : 0 < numA2 := Nat.pow_pos (by omega)
  by_cases hgood : ρ.countP Option.isNone ≤ ctwFreeT p q C.n
  · rw [ite_eq_left hgood]
    set a₁ := ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) seed
    set a₂ := ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) seed
    obtain ⟨i1, ⟨hi1_lt, hi1_eq⟩, hi1_uniq⟩ := exists_unique_baseDigits_eq (len := ctwK C.n + 1)
      (base := 4 * C.leftGates.length + 1) (by omega) (a := a₁)
      (length_subcubeAdviceCode _ _ _ _ _ _)
      (fun u hu => by
        simpa [List.length_take, hρ_len] using mem_subcubeAdviceCode_lt _ _ _ _ _ _ hu)
    obtain ⟨i2, ⟨hi2_lt, hi2_eq⟩, hi2_uniq⟩ := exists_unique_baseDigits_eq (len := ctwK C.n + 1)
      (base := 4 * C.rightGates.length + 1) (by omega) (a := a₂)
      (length_subcubeAdviceCode _ _ _ _ _ _)
      (fun u hu => by
        simpa [List.length_drop, hρ_len] using mem_subcubeAdviceCode_lt _ _ _ _ _ _ hu)
    change i1 < numA1 at hi1_lt
    change i2 < numA2 at hi2_lt
    set rem0 := i1 * numA2 + i2
    have hrem0_lt : rem0 < numA1 * numA2 := by
      have : (i1 + 1) * numA2 ≤ numA1 * numA2 := Nat.mul_le_mul_right numA2 hi1_lt
      dsimp only [rem0]; nlinarith
    rw [Finset.sum_eq_single rem0]
    · rw [symCappDecode_block_eq p q C rIdx rem0 hrem0_lt]
      have hd0 : rem0 / numA2 = i1 := by
        dsimp only [rem0]
        rw [Nat.mul_comm, Nat.mul_add_div hA2_pos, Nat.div_eq_of_lt hi2_lt, add_zero]
      have hm0 : rem0 % numA2 = i2 := by
        dsimp only [rem0]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2_lt]
      dsimp only; rw [hd0, hm0, hi1_eq, hi2_eq]
      simp [symCappKeep, hgood, seed, a₁, a₂]
    · intro rem hrem hne
      have hrem_lt : rem < numA1 * numA2 := Finset.mem_range.mp hrem
      rw [symCappDecode_block_eq p q C rIdx rem hrem_lt]
      dsimp only
      refine ite_eq_right fun hk => hne ?_
      simp only [symCappKeep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
      have hq : rem / numA2 = i1 :=
        hi1_uniq (rem / numA2) ⟨(Nat.div_lt_iff_lt_mul hA2_pos).mpr hrem_lt, hk.1.2.symm⟩
      have hr : rem % numA2 = i2 :=
        hi2_uniq (rem % numA2) ⟨Nat.mod_lt rem hA2_pos, hk.2.symm⟩
      dsimp only [rem0]; rw [← hq, ← hr, Nat.mul_comm, Nat.div_add_mod]
    · intro hnot; exact absurd (Finset.mem_range.mpr hrem0_lt) hnot
  · rw [ite_eq_right hgood]
    refine Finset.sum_eq_zero fun rem _ => ?_
    rcases symCappDecode p q C (rIdx * (numA1 * numA2) + rem) with ⟨s, a₁, a₂⟩
    refine ite_eq_right fun hk => hgood ?_
    simp only [symCappKeep, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1.1

/-- Exact sum characterization of
`((symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)).acc`: reordering the tuple sum
over `(seed, a₁, a₂)` collapses to the sum over all seeds `r ∈ S` and all good columns `z`
evaluated at their exact subcube advice `(adv₁(ρ₁, r), adv₂(ρ₂, r))`. -/
theorem symCappStep_total_acc_eq (p q : ℕ) (C : XorSymThrCircuit) :
    let gs := C.leftGates ++ C.rightGates
    let I := findGoodPartition C.n (ctwPartK p q C.n) gs
    let hI := sublistsOfLen_range_props
      (findGoodPartition_mem_sublistsOfLen (k := ctwPartK p q C.n) (min_le_left C.n _) gs)
    let cols := classifyAllColumns C.n I gs
    ((symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)).acc =
      ∑ rIdx ∈ Finset.range (2 ^ (2 * ctwR p q C.n * ctwL C.n)),
        let seed := lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx
        ∑ zIdx : Fin (2 ^ (compIndices C.n I).length),
          let ρ := cols[zIdx.val]'(by
            rw [length_classifyAllColumns]
            exact lt_of_lt_of_eq zIdx.isLt (congrArg (2 ^ ·) (length_compIndices hI.2.1 hI.2.2).1))
          if ρ.countP Option.isNone ≤ ctwFreeT p q C.n then
            #(Finset.univ.filter fun y : BitString I.length =>
              (symCappTuplePoly p q C seed
                (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) seed)
                (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) seed)).eval
                  (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val]
                    (mergeAssign C.n I hI.2.1 hI.2.2 y
                      ((BitString.equivFin (compIndices C.n I).length).symm zIdx))) = true)
          else 0 := by
  intro gs I hI cols
  have hlen_cols : cols.length = 2 ^ (compIndices C.n I).length := by
    rw [length_classifyAllColumns, (length_compIndices hI.2.1 hI.2.2).1]
  have hsp := (symCappStep_iter_spec p q C (symCappTotalSteps p q C)).2.2.2.2
  rw [hsp]
  dsimp only [symCappInit]
  have hterm (t : ℕ) :
      (let (seed, a₁, a₂) := symCappDecode p q C t
      sumMatchingCounts cols
        (polyThrColumnCounts C.n I gs (symCappTuplePoly p q C seed a₁ a₂))
        (symCappKeep p q C seed a₁ a₂)) =
      ∑ zIdx : Fin (2 ^ (compIndices C.n I).length),
        let ρ := cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)
        let (seed, a₁, a₂) := symCappDecode p q C t
        if symCappKeep p q C seed a₁ a₂ ρ then
          #(Finset.univ.filter fun y : BitString I.length =>
            (symCappTuplePoly p q C seed a₁ a₂).eval (fun j : Fin gs.length =>
              evalIntLTFCode C.n gs[j.val]
                (mergeAssign C.n I hI.2.1 hI.2.2 y
                  ((BitString.equivFin (compIndices C.n I).length).symm zIdx))) = true)
        else 0 := by
    rcases symCappDecode p q C t with ⟨seed, a₁, a₂⟩
    dsimp only
    rw [sumMatchingCounts_eq_sum_fin (by rw [hlen_cols, length_polyThrColumnCounts])]
    rw [← Equiv.sum_comp (finCongr hlen_cols).symm]
    refine Finset.sum_congr rfl fun zIdx _ => ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    rw [getElem_polyThrColumnCounts hI.2.1 hI.2.2]
  change (∑ t ∈ Finset.range (symCappTotalSteps p q C),
    let (seed, a₁, a₂) := symCappDecode p q C t
    sumMatchingCounts cols
      (polyThrColumnCounts C.n I gs (symCappTuplePoly p q C seed a₁ a₂))
      (symCappKeep p q C seed a₁ a₂)) = _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  set numS := 2 ^ (2 * ctwR p q C.n * ctwL C.n)
  set numA1 := symCappNumA C.n C.leftGates.length
  set numA2 := symCappNumA C.n C.rightGates.length
  have hsplit_t : ∀ (f : ℕ → ℕ),
      ∑ t ∈ Finset.range (numS * (numA1 * numA2)), f t =
        ∑ rIdx ∈ Finset.range numS, ∑ rem ∈ Finset.range (numA1 * numA2),
          f (rIdx * (numA1 * numA2) + rem) := fun f => by
    induction numS with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zIdx _ => ?_
  set ρ := cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)
  have hρ_len : ρ.length = C.leftGates.length + C.rightGates.length := by
    obtain ⟨z, _, hz⟩ := List.mem_map.mp
      (List.getElem_mem (l := cols) (lt_of_lt_of_eq zIdx.isLt hlen_cols.symm))
    rw [show ρ = classifyColumn C.n I gs z from hz.symm]; simp [classifyColumn, gs]
  rw [show symCappTotalSteps p q C = numS * (numA1 * numA2) from rfl, hsplit_t]
  refine Finset.sum_congr rfl fun rIdx _ => ?_
  set seed := lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx
  have hblk := symCapp_sum_advice_block p q C ρ hρ_len rIdx fun a₁ a₂ =>
    #(Finset.univ.filter fun y : BitString I.length =>
      (symCappTuplePoly p q C seed a₁ a₂).eval (fun j : Fin gs.length =>
        evalIntLTFCode C.n gs[j.val]
          (mergeAssign C.n I hI.2.1 hI.2.2 y
            ((BitString.equivFin (compIndices C.n I).length).symm zIdx))) = true)
  refine (Finset.sum_congr rfl fun rem hrem => ?_).trans hblk
  have hdec_eq := symCappDecode_block_eq p q C rIdx rem (Finset.mem_range.mp hrem)
  dsimp only [numA1, numA2] at hdec_eq ⊢
  simp only [hdec_eq, seed]

/-- Cast `((allMasks m).countP f : ℝ)` to a `Finset.range (2 ^ m)` indicator sum. -/
theorem countP_allMasks_cast_eq_sum (m : ℕ) (f : List Bool → Bool) :
    (((allMasks m).countP f : ℕ) : ℝ) =
      ∑ rIdx ∈ Finset.range (2 ^ m), if f (lowBits m rIdx) then (1 : ℝ) else 0 := by
  rw [allMasks_eq, List.countP_map, List.countP_eq_length_filter]
  have h1 : ∀ (l : List ℕ) (g : ℕ → Bool),
      ((l.filter g).length : ℝ) = (l.map fun u => if g u then (1 : ℝ) else 0).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases g a <;> simp [ih, add_comm]
  rw [h1]
  have h2 : ∀ (N : ℕ) (g : ℕ → ℝ), ((List.range N).map g).sum = ∑ i ∈ Finset.range N, g i := by
    intro N g
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, Finset.sum_range_succ]
  exact h2 (2 ^ m) _

/-- Pointwise seed-averaging error bound on a single input `x` agreeing with a good subcube `ρ`. -/
theorem symCappEst_point_diff_le {p q : ℕ} {C : XorSymThrCircuit} {δ_err : ℝ}
    {ρ : List (Option Bool)} (hρ_len : ρ.length = C.leftGates.length + C.rightGates.length)
    (hρ_free : ρ.countP Option.isNone ≤ ctwFreeT p q C.n)
    (x : BitString C.n)
    (hx_ag : (partialAssignmentOfList (m := (C.leftGates ++ C.rightGates).length) ρ).Agrees
      (fun j => evalIntLTFCode C.n (C.leftGates ++ C.rightGates)[j.val] x))
    (herr1 : ∀ ρ₁ : List (Option Bool), ρ₁.length = C.leftGates.length →
      #(partialAssignmentOfList (m := C.leftGates.length) ρ₁).free ≤ ctwFreeT p q C.n →
      ∀ y : BitString C.leftGates.length, (partialAssignmentOfList ρ₁).Agrees y →
        (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
          decide (∃ s ≤ C.leftGates.length,
            (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
              C.leftGates.length (ctwW p q C.n) seed (ctwSubcubeAdvice p q C.n ρ₁ seed)) s).eval y ≠
            decide (weight y = s))) : ℝ) / (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤ δ_err)
    (herr2 : ∀ ρ₂ : List (Option Bool), ρ₂.length = C.rightGates.length →
      #(partialAssignmentOfList (m := C.rightGates.length) ρ₂).free ≤ ctwFreeT p q C.n →
      ∀ y : BitString C.rightGates.length, (partialAssignmentOfList ρ₂).Agrees y →
        (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
          decide (∃ s ≤ C.rightGates.length,
            (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
              C.rightGates.length (ctwW p q C.n) seed
              (ctwSubcubeAdvice p q C.n ρ₂ seed)) s).eval y ≠
            decide (weight y = s))) : ℝ) / (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤ δ_err) :
    let numS := 2 ^ (2 * ctwR p q C.n * ctwL C.n)
    let gs := C.leftGates ++ C.rightGates
    |(∑ rIdx ∈ Finset.range numS,
        if (symCappTuplePoly p q C (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx)
            (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length)
              (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))
            (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length)
              (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))).eval
          (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val] x) = true
        then (1 : ℝ) else 0) -
      (if C.eval x = true then (1 : ℝ) else 0) * (numS : ℝ)| ≤ 2 * δ_err * (numS : ℝ) := by
  intro numS gs
  have hnumS_eq : (numS : ℝ) = (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) := by
    dsimp only [numS]; push_cast; rfl
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) := by positivity
  have hfree : #(partialAssignmentOfList (m := C.leftGates.length + C.rightGates.length) ρ).free ≤
      ctwFreeT p q C.n := by
    rw [card_free_partialAssignmentOfList_eq_countP hρ_len]; exact hρ_free
  have htake := partialAssignment_take_props hρ_len
  have hdrop := partialAssignment_drop_props hρ_len
  set yAll : BitString (C.leftGates.length + C.rightGates.length) :=
    fun j => evalIntLTFCode C.n (gs[j.val]'(by simp [gs])) x
  have hyAll_ag : (partialAssignmentOfList (m := C.leftGates.length + C.rightGates.length)
      ρ).Agrees yAll := fun j b hb => by
    simpa [yAll, gs] using hx_ag ⟨j.val, by simp⟩ b hb
  have hy1_ag : (partialAssignmentOfList (m := C.leftGates.length)
      (ρ.take C.leftGates.length)).Agrees
      (fun j : Fin C.leftGates.length => evalIntLTFCode C.n C.leftGates[j.val] x) := by
    convert htake.2 yAll hyAll_ag using 1
    funext j; simp [yAll, gs, List.getElem_append_left j.isLt]
  have hy2_ag : (partialAssignmentOfList (m := C.rightGates.length)
      (ρ.drop C.leftGates.length)).Agrees
      (fun j : Fin C.rightGates.length => evalIntLTFCode C.n C.rightGates[j.val] x) := by
    convert hdrop.2 yAll hyAll_ag using 1
    funext j; simp [yAll, gs, List.getElem_append_right (Nat.le_add_right C.leftGates.length j.val)]
  have he1 := (div_le_iff₀ h2S_pos).mp (herr1 (ρ.take C.leftGates.length) (by simp [hρ_len])
    (htake.1.trans hfree) _ hy1_ag)
  have he2 := (div_le_iff₀ h2S_pos).mp (herr2 (ρ.drop C.leftGates.length) (by simp [hρ_len])
    (hdrop.1.trans hfree) _ hy2_ag)
  rw [← hnumS_eq] at he1 he2
  have hconst : (if C.eval x = true then (1 : ℝ) else 0) * (numS : ℝ) =
      ∑ _rIdx ∈ Finset.range numS, if C.eval x = true then (1 : ℝ) else 0 := by simp [mul_comm]
  rw [hconst, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_bd : (∑ rIdx ∈ Finset.range numS,
      |(if (symCappTuplePoly p q C (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx)
          (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length)
            (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))
          (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length)
            (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))).eval
        (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val] x) = true then (1 : ℝ) else 0) -
        (if C.eval x = true then (1 : ℝ) else 0)|) ≤
      (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
        decide (∃ s ≤ C.leftGates.length,
          (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
            C.leftGates.length (ctwW p q C.n) seed
            (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) seed)) s).eval
            (fun j : Fin C.leftGates.length => evalIntLTFCode C.n C.leftGates[j.val] x) ≠
          decide (weight (fun j : Fin C.leftGates.length =>
            evalIntLTFCode C.n C.leftGates[j.val] x) = s))) : ℝ) +
      (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
        decide (∃ s ≤ C.rightGates.length,
          (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
            C.rightGates.length (ctwW p q C.n) seed
            (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) seed)) s).eval
            (fun j : Fin C.rightGates.length => evalIntLTFCode C.n C.rightGates[j.val] x) ≠
          decide (weight (fun j : Fin C.rightGates.length =>
            evalIntLTFCode C.n C.rightGates[j.val] x) = s))) : ℝ) := by
    rw [countP_allMasks_cast_eq_sum, countP_allMasks_cast_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun rIdx _ => ?_
    set s0 := lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx
    by_cases hbad1 : ∃ s ≤ C.leftGates.length,
        (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
          C.leftGates.length (ctwW p q C.n) s0
          (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) s0)) s).eval
          (fun j : Fin C.leftGates.length => evalIntLTFCode C.n C.leftGates[j.val] x) ≠
        decide (weight (fun j : Fin C.leftGates.length =>
          evalIntLTFCode C.n C.leftGates[j.val] x) = s)
    · simp only [decide_eq_true hbad1, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hbad2 : ∃ s ≤ C.rightGates.length,
          (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
            C.rightGates.length (ctwW p q C.n) s0
            (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) s0)) s).eval
            (fun j : Fin C.rightGates.length => evalIntLTFCode C.n C.rightGates[j.val] x) ≠
          decide (weight (fun j : Fin C.rightGates.length =>
            evalIntLTFCode C.n C.rightGates[j.val] x) = s)
      · simp only [decide_eq_true hbad2, ↓reduceIte]; split_ifs <;> norm_num
      · push Not at hbad1 hbad2
        rw [eval_symCappTuplePoly p q C s0 _ _ x hbad1 hbad2, sub_self, abs_zero]; positivity
  linarith

/-- Total mass of `exactCol` on bad columns (`countP isNone > ctwFreeT p q C.n`) is at most
`δ_bad * 2 ^ C.n`. -/
theorem symCappEst_badCols_sum_le {p q : ℕ} {C : XorSymThrCircuit} {δ_bad : ℝ}
    (hbad :
      (((classifyAllColumns C.n (findGoodPartition C.n (ctwPartK p q C.n)
            (C.leftGates ++ C.rightGates)) (C.leftGates ++ C.rightGates)).countP
          fun ρ => decide (ctwFreeT p q C.n < ρ.countP Option.isNone)) : ℝ) /
        (2 : ℝ) ^ (C.n - ctwPartK p q C.n) ≤ δ_bad) :
    let gs := C.leftGates ++ C.rightGates
    let I := findGoodPartition C.n (ctwPartK p q C.n) gs
    let hI := sublistsOfLen_range_props
      (findGoodPartition_mem_sublistsOfLen (k := ctwPartK p q C.n) (min_le_left C.n _) gs)
    let m' := (compIndices C.n I).length
    let cols := classifyAllColumns C.n I gs
    have hlen_cols : cols.length = 2 ^ m' := by
      dsimp only [m']; rw [length_classifyAllColumns, (length_compIndices hI.2.1 hI.2.2).1]
    (∑ zIdx : Fin (2 ^ m'),
      if (cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)).countP Option.isNone ≤
          ctwFreeT p q C.n then
        (0 : ℝ)
      else
        (#(Finset.univ.filter fun y : BitString I.length =>
          C.eval (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx)) = true) :
          ℝ)) ≤ δ_bad * (2 : ℝ) ^ C.n := by
  intro gs I hI m' cols hlen_cols
  have hI_len : I.length = ctwPartK p q C.n := hI.1
  have hk_le : ctwPartK p q C.n ≤ C.n := min_le_left _ _
  have hm' : m' = C.n - ctwPartK p q C.n := by
    dsimp only [m']; rw [(length_compIndices hI.2.1 hI.2.2).1, hI_len]
  have h2k_mul : (2 : ℝ) ^ m' * (2 : ℝ) ^ I.length = (2 : ℝ) ^ C.n := by
    rw [← pow_add, hm', hI_len, Nat.sub_add_cancel hk_le]
  have h1 : ∀ zIdx : Fin (2 ^ m'),
      (if (cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)).countP Option.isNone ≤
            ctwFreeT p q C.n then
          (0 : ℝ)
        else
          (#(Finset.univ.filter fun y : BitString I.length =>
            C.eval (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx)) = true) :
            ℝ)) ≤
      (if (cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)).countP Option.isNone ≤
            ctwFreeT p q C.n then
          (0 : ℝ) else (2 : ℝ) ^ I.length) := fun zIdx => by
    split_ifs
    · exact le_rfl
    · exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  refine (Finset.sum_le_sum fun zIdx _ => h1 zIdx).trans ?_
  have hgen : ∀ (l : List (List (Option Bool))),
      (∑ idx : Fin l.length, if l[idx.val].countP Option.isNone ≤ ctwFreeT p q C.n then
          (0 : ℝ) else 1) =
        ((l.filter fun ρ => decide (ctwFreeT p q C.n < ρ.countP Option.isNone)).length : ℝ) := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      change (∑ idx : Fin (t.length + 1), _) = _
      rw [Fin.sum_univ_succ, List.filter_cons]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
      by_cases hle : a.countP Option.isNone ≤ ctwFreeT p q C.n
      · simp [hle, Nat.not_lt.mpr hle]
      · have hlt : ctwFreeT p q C.n < a.countP Option.isNone := Nat.lt_of_not_ge hle
        simp [hle, hlt, add_comm]
  have hcnt : (∑ zIdx : Fin (2 ^ m'),
      if (cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)).countP Option.isNone ≤
        ctwFreeT p q C.n then (0 : ℝ) else (2 : ℝ) ^ I.length) =
      ((cols.countP fun ρ => decide (ctwFreeT p q C.n < ρ.countP Option.isNone) : ℕ) : ℝ) *
        (2 : ℝ) ^ I.length := by
    have hmul : (∑ zIdx : Fin (2 ^ m'),
        if (cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)).countP Option.isNone ≤
          ctwFreeT p q C.n then (0 : ℝ) else (2 : ℝ) ^ I.length) =
        (∑ zIdx : Fin (2 ^ m'),
          if (cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)).countP Option.isNone ≤
            ctwFreeT p q C.n then (0 : ℝ) else 1) * (2 : ℝ) ^ I.length := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun zIdx _ => by split_ifs <;> ring
    rw [hmul, List.countP_eq_length_filter, ← hgen cols, ← Equiv.sum_comp (finCongr hlen_cols).symm]
    congr 1
  rw [hcnt, ← h2k_mul, mul_comm ((2 : ℝ) ^ m'), ← mul_assoc]
  have hb' := (div_le_iff₀
    (show (0 : ℝ) < (2 : ℝ) ^ (C.n - ctwPartK p q C.n) by positivity)).mp hbad
  rw [← hm'] at hb'
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ I.length by positivity]

/-- Per-column error bound between the seed-summed estimator count and `numS` times the exact
column count on good columns (and `0` on bad columns). -/
theorem symCappEst_col_diff_le {p q : ℕ} {C : XorSymThrCircuit} {δ_err : ℝ}
    (herr1 : ∀ ρ₁ : List (Option Bool), ρ₁.length = C.leftGates.length →
      #(partialAssignmentOfList (m := C.leftGates.length) ρ₁).free ≤ ctwFreeT p q C.n →
      ∀ y : BitString C.leftGates.length, (partialAssignmentOfList ρ₁).Agrees y →
        (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
          decide (∃ s ≤ C.leftGates.length,
            (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
              C.leftGates.length (ctwW p q C.n) seed (ctwSubcubeAdvice p q C.n ρ₁ seed)) s).eval y ≠
            decide (weight y = s))) : ℝ) / (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤ δ_err)
    (herr2 : ∀ ρ₂ : List (Option Bool), ρ₂.length = C.rightGates.length →
      #(partialAssignmentOfList (m := C.rightGates.length) ρ₂).free ≤ ctwFreeT p q C.n →
      ∀ y : BitString C.rightGates.length, (partialAssignmentOfList ρ₂).Agrees y →
        (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
          decide (∃ s ≤ C.rightGates.length,
            (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
              C.rightGates.length (ctwW p q C.n) seed
              (ctwSubcubeAdvice p q C.n ρ₂ seed)) s).eval y ≠
            decide (weight y = s))) : ℝ) / (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤ δ_err)
    (zIdx : Fin (2 ^ (compIndices C.n (findGoodPartition C.n (ctwPartK p q C.n)
      (C.leftGates ++ C.rightGates))).length)) :
    let gs := C.leftGates ++ C.rightGates
    let I := findGoodPartition C.n (ctwPartK p q C.n) gs
    let hI := sublistsOfLen_range_props
      (findGoodPartition_mem_sublistsOfLen (k := ctwPartK p q C.n) (min_le_left C.n _) gs)
    let m' := (compIndices C.n I).length
    let cols := classifyAllColumns C.n I gs
    let numS := 2 ^ (2 * ctwR p q C.n * ctwL C.n)
    have hlen_cols : cols.length = 2 ^ m' := by
      dsimp only [m']; rw [length_classifyAllColumns, (length_compIndices hI.2.1 hI.2.2).1]
    let ρ := cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)
    let estCol : ℕ := ∑ rIdx ∈ Finset.range numS,
      let seed := lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx
      if ρ.countP Option.isNone ≤ ctwFreeT p q C.n then
        #(Finset.univ.filter fun y : BitString I.length =>
          (symCappTuplePoly p q C seed
            (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) seed)
            (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) seed)).eval
              (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val]
                (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx))) = true)
      else 0
    let exactCol : ℕ := #(Finset.univ.filter fun y : BitString I.length =>
      C.eval (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx)) = true)
    |(estCol : ℝ) -
        (if ρ.countP Option.isNone ≤ ctwFreeT p q C.n then (exactCol : ℝ) else 0) * (numS : ℝ)| ≤
      2 * δ_err * ((2 : ℝ) ^ I.length * (numS : ℝ)) := by
  intro gs I hI m' cols numS hlen_cols ρ estCol exactCol
  by_cases hg : ρ.countP Option.isNone ≤ ctwFreeT p q C.n
  · rw [ite_eq_left hg]
    have hρ_len : ρ.length = C.leftGates.length + C.rightGates.length := by
      obtain ⟨z, _, hz⟩ := List.mem_map.mp
        (List.getElem_mem (l := cols) (lt_of_lt_of_eq zIdx.isLt hlen_cols.symm))
      rw [show ρ = classifyColumn C.n I gs z from hz.symm]; simp [classifyColumn, gs]
    have hcol_agrees : ∀ y : BitString I.length,
        (partialAssignmentOfList (m := gs.length) ρ).Agrees
          (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val]
            (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx))) := by
      intro y
      have hm_eq : C.n - I.length = m' := (length_compIndices hI.2.1 hI.2.2).1.symm
      have hρ_eq : ρ = classifyColumn C.n I gs (lowBits m' zIdx.val) := by
        simp only [ρ, cols, classifyAllColumns, hm_eq, allMasks_eq, List.map_map,
          List.getElem_map, List.getElem_range]; rfl
      rw [hρ_eq]
      have hfn :
          (fun b : Fin (compIndices C.n I).length => (lowBits m' zIdx.val).getD b.val false) =
            (BitString.equivFin m').symm zIdx := by
        funext b; simp [m', lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, b.isLt]
      have hag := agrees_partialAssignmentOfList_classifyColumn hI.2.1 hI.2.2 gs
        (lowBits m' zIdx.val) y
      dsimp only at hag
      rw [hfn] at hag
      exact hag
    have hswap : (estCol : ℝ) - (exactCol : ℝ) * (numS : ℝ) =
        ∑ y : BitString I.length,
          ((∑ rIdx ∈ Finset.range numS,
            if (symCappTuplePoly p q C (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx)
                (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length)
                  (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))
                (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length)
                  (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))).eval
              (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val]
                (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx))) = true
            then (1 : ℝ) else 0) -
          (if C.eval (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx)) = true
            then (1 : ℝ) else 0) * (numS : ℝ)) := by
      dsimp only [estCol, exactCol]
      simp_rw [ite_eq_left hg, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_mul]
    rw [hswap]
    calc |∑ y : BitString I.length, _|
        ≤ ∑ y : BitString I.length, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : BitString I.length, (2 * δ_err * (numS : ℝ)) :=
          Finset.sum_le_sum fun y _ => symCappEst_point_diff_le hρ_len hg _ (hcol_agrees y)
            herr1 herr2
      _ = 2 * δ_err * ((2 : ℝ) ^ I.length * (numS : ℝ)) := by simp; ring
  · have h0 : estCol = 0 := Finset.sum_eq_zero fun _ _ => ite_eq_right hg
    rw [h0, ite_eq_right hg, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
    have hδ : 0 ≤ δ_err := by
      have h := herr1 (List.replicate C.leftGates.length (some false)) (by simp) (by
        rw [card_free_partialAssignmentOfList_eq_countP (by simp), List.countP_replicate]
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.zero_le])
        (fun _ => false) (fun i b hb => by
          change (List.replicate C.leftGates.length (some false)).getD i.val none = some b at hb
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            List.getElem_replicate] at hb
          exact Option.some.inj hb)
      exact le_trans (by positivity) h
    positivity

/-- Combine per-column good-column approximation error and bad-column mass into an additive error
bound for a normalized estimator. -/
theorem abs_capp_error_of_split {ι : Type*} [Fintype ι] {P : ι → Prop} [DecidablePred P]
    {estCol exactCol : ι → ℕ} {D S δ_bad δ_err : ℝ} (hD : 0 < D) (hS : 0 < S)
    (h1 : |∑ z : ι, ((estCol z : ℝ) - (if P z then (exactCol z : ℝ) else 0) * S)| ≤
      2 * δ_err * (D * S))
    (h2 : (∑ z : ι, if P z then (0 : ℝ) else (exactCol z : ℝ)) ≤ δ_bad * D) :
    |(∑ z : ι, (estCol z : ℝ)) / (D * S) - ((∑ z : ι, exactCol z : ℕ) : ℝ) / D| ≤
      δ_bad + 2 * δ_err := by
  have hden_pos : 0 < D * S := mul_pos hD hS
  have hsplit : ((∑ z : ι, exactCol z : ℕ) : ℝ) =
      (∑ z : ι, if P z then (exactCol z : ℝ) else 0) +
      (∑ z : ι, if P z then (0 : ℝ) else (exactCol z : ℝ)) := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [show (∑ z : ι, (estCol z : ℝ)) / (D * S) - ((∑ z : ι, exactCol z : ℕ) : ℝ) / D =
      ((∑ z : ι, ((estCol z : ℝ) - (if P z then (exactCol z : ℝ) else 0) * S)) -
        (∑ z : ι, if P z then (0 : ℝ) else (exactCol z : ℝ)) * S) / (D * S) by
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp
    ring]
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have h2_nn : 0 ≤ (∑ z : ι, if P z then (0 : ℝ) else (exactCol z : ℝ)) * S :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hS.le
  have h2' : |(∑ z : ι, if P z then (0 : ℝ) else (exactCol z : ℝ)) * S| ≤ δ_bad * (D * S) := by
    rw [abs_of_nonneg h2_nn]
    nlinarith
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ 2 * δ_err * (D * S) + δ_bad * (D * S) := add_le_add h1 h2'
    _ = (δ_bad + 2 * δ_err) * (D * S) := by ring

/-- Quantitative additive error bound for `symCappEst p q C`: if every good column (`#free ≤ T`)
has per-seed list-approximation error `≤ δ_err` on both halves and the bad-column fraction is
`≤ δ_bad`, then `|(symCappEst p q C : ℝ) - C.accProb| ≤ δ_bad + 2 * δ_err`. -/
theorem symCappEst_error_le {p q : ℕ} {C : XorSymThrCircuit} {δ_bad δ_err : ℝ}
    (hbad :
      (((classifyAllColumns C.n (findGoodPartition C.n (ctwPartK p q C.n)
            (C.leftGates ++ C.rightGates)) (C.leftGates ++ C.rightGates)).countP
          fun ρ => decide (ctwFreeT p q C.n < ρ.countP Option.isNone)) : ℝ) /
        (2 : ℝ) ^ (C.n - ctwPartK p q C.n) ≤ δ_bad)
    (herr1 : ∀ ρ : List (Option Bool), ρ.length = C.leftGates.length →
      #(partialAssignmentOfList (m := C.leftGates.length) ρ).free ≤ ctwFreeT p q C.n →
      ∀ y : BitString C.leftGates.length, (partialAssignmentOfList ρ).Agrees y →
        (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
          decide (∃ s ≤ C.leftGates.length,
            (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
              C.leftGates.length (ctwW p q C.n) seed (ctwSubcubeAdvice p q C.n ρ seed)) s).eval y ≠
            decide (weight y = s))) : ℝ) / (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤ δ_err)
    (herr2 : ∀ ρ : List (Option Bool), ρ.length = C.rightGates.length →
      #(partialAssignmentOfList (m := C.rightGates.length) ρ).free ≤ ctwFreeT p q C.n →
      ∀ y : BitString C.rightGates.length, (partialAssignmentOfList ρ).Agrees y →
        (((allMasks (2 * ctwR p q C.n * ctwL C.n)).countP fun seed =>
          decide (∃ s ≤ C.rightGates.length,
            (layerPolyCoord (listApproxPolyFor (ctwL C.n) (ctwR p q C.n) (ctwK C.n)
              C.rightGates.length (ctwW p q C.n) seed
              (ctwSubcubeAdvice p q C.n ρ seed)) s).eval y ≠
            decide (weight y = s))) : ℝ) / (2 : ℝ) ^ (2 * ctwR p q C.n * ctwL C.n) ≤ δ_err) :
    |(symCappEst p q C : ℝ) - C.accProb| ≤ δ_bad + 2 * δ_err := by
  set gs := C.leftGates ++ C.rightGates
  set I := findGoodPartition C.n (ctwPartK p q C.n) gs
  have hI := sublistsOfLen_range_props
    (findGoodPartition_mem_sublistsOfLen (k := ctwPartK p q C.n) (min_le_left C.n _) gs)
  set m' := (compIndices C.n I).length
  have hm' : m' = C.n - ctwPartK p q C.n := by
    dsimp only [m']
    rw [(length_compIndices hI.2.1 hI.2.2).1, hI.1]
  set cols := classifyAllColumns C.n I gs
  have hlen_cols : cols.length = 2 ^ m' := by
    dsimp only [m']
    rw [length_classifyAllColumns, (length_compIndices hI.2.1 hI.2.2).1]
  set numS := 2 ^ (2 * ctwR p q C.n * ctwL C.n)
  have h2k_mul : (2 : ℝ) ^ m' * (2 : ℝ) ^ I.length = (2 : ℝ) ^ C.n := by
    rw [← pow_add, hm', hI.1, Nat.sub_add_cancel (show ctwPartK p q C.n ≤ C.n from min_le_left _ _)]
  have hest_cast : (symCappEst p q C : ℝ) =
      (((symCappStep p q)^[symCappTotalSteps p q C] (symCappInit p q C)).acc : ℝ) /
        ((2 : ℝ) ^ C.n * (numS : ℝ)) := by
    unfold symCappEst
    rw [Rat.cast_divInt]
    dsimp only [numS]
    push_cast
    rfl
  rw [hest_cast, symCappStep_total_acc_eq, XorSymThrCircuit.accProb, XorSymThrCircuit.satCount,
    satCount_eq_sum_columns hI.2.1 hI.2.2 C.eval]
  let isGood (zIdx : Fin (2 ^ m')) : Prop :=
    (cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)).countP Option.isNone ≤
      ctwFreeT p q C.n
  let exactCol (zIdx : Fin (2 ^ m')) : ℕ :=
    #(Finset.univ.filter fun y : BitString I.length =>
      C.eval (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx)) = true)
  let estCol (zIdx : Fin (2 ^ m')) : ℕ :=
    ∑ rIdx ∈ Finset.range numS,
      let seed := lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx
      let ρ := cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)
      if isGood zIdx then
        #(Finset.univ.filter fun y : BitString I.length =>
          (symCappTuplePoly p q C seed
            (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length) seed)
            (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length) seed)).eval
              (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val]
                (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx))) = true)
      else 0
  have hnum_eq :
      ((∑ rIdx ∈ Finset.range numS, ∑ zIdx : Fin (2 ^ m'),
        let ρ := cols[zIdx.val]'(lt_of_lt_of_eq zIdx.isLt hlen_cols.symm)
        if ρ.countP Option.isNone ≤ ctwFreeT p q C.n then
          #(Finset.univ.filter fun y : BitString I.length =>
            (symCappTuplePoly p q C (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx)
              (ctwSubcubeAdvice p q C.n (ρ.take C.leftGates.length)
                (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))
              (ctwSubcubeAdvice p q C.n (ρ.drop C.leftGates.length)
                (lowBits (2 * ctwR p q C.n * ctwL C.n) rIdx))).eval
              (fun j : Fin gs.length => evalIntLTFCode C.n gs[j.val]
                (mergeAssign C.n I hI.2.1 hI.2.2 y ((BitString.equivFin m').symm zIdx))) = true)
        else 0 : ℕ) : ℝ) = ∑ zIdx : Fin (2 ^ m'), (estCol zIdx : ℝ) := by
    rw [Finset.sum_comm]
    simp only [estCol, isGood, Nat.cast_sum]
  rw [hnum_eq]
  refine abs_capp_error_of_split (P := isGood) (estCol := estCol) (exactCol := exactCol)
    (by positivity) (by positivity) ?_ (symCappEst_badCols_sum_le hbad)
  calc |∑ zIdx : Fin (2 ^ m'), ((estCol zIdx : ℝ) -
          (if isGood zIdx then (exactCol zIdx : ℝ) else 0) * (numS : ℝ))|
      ≤ ∑ zIdx : Fin (2 ^ m'), |(estCol zIdx : ℝ) -
            (if isGood zIdx then (exactCol zIdx : ℝ) else 0) * (numS : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _zIdx : Fin (2 ^ m'), 2 * δ_err * ((2 : ℝ) ^ I.length * (numS : ℝ)) :=
          Finset.sum_le_sum fun zIdx _ => symCappEst_col_diff_le herr1 herr2 zIdx
    _ = (2 : ℝ) ^ m' * (2 * δ_err * ((2 : ℝ) ^ I.length * (numS : ℝ))) := by simp
    _ = 2 * δ_err * (((2 : ℝ) ^ m' * (2 : ℝ) ^ I.length) * (numS : ℝ)) := by ring
    _ = 2 * δ_err * ((2 : ℝ) ^ C.n * (numS : ℝ)) := by rw [h2k_mul]

end Cslib.Circuits.Boolean.ChenTalWang
