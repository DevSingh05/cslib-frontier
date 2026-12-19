/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.AlgorithmicListApprox
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.FindPartition
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolyThrBatchEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Circuit Encodings and Streaming Primitives for `⊕₂ ∘ SYM ∘ THR` CAPP

Provides the `⊕₂ ∘ SYM ∘ THR` circuit encoding (`XorSymThrCircuit`), column-partition identities,
single-`(seed, adv)` streaming polynomial builders (`listApproxPolyFor`), good-column count
summation (`sumMatchingCounts`), and the computable CAPP parameter schedule (`ctwPartK`, `ctwFreeT`)
used by `CAPPSymSpec`, `CAPPSymAlg`, and `CAPPSym` (intermediate helpers toward `#16252`, after
[ChenTalWang2026], Section 5.2).

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.XorSymThrCircuit`, `.encXorSymThrCircuit`:
  `⊕₂ ∘ SYM ∘ THR` circuit code, evaluation, and acceptance probability.
* `Cslib.Circuits.Boolean.ChenTalWang.singlePolyBoxN`, `.sumMatchingCounts`: streaming polynomial
  count envelope and filtered column-count summation.
* `Cslib.Circuits.Boolean.ChenTalWang.ctwPartK`, `.ctwFreeT`: computable CAPP parameter schedule.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.satCount_eq_sum_columns`: exact column-partition identity.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_listApproxPolyFor_box`,
  `Cslib.Circuits.Boolean.ChenTalWang.computableInO_sumMatchingCounts_box`:
  native `MultiTapeTM` `linearPolyBox` certificates.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Sections 4–5][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib Cslib.BitString Cslib.BitString.PartialAssignment Cslib.BinaryField
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. `⊕₂ ∘ SYM ∘ THR` circuit codes and encodings -/

/-- Evaluate a `SYM ∘ THR` layer `(gs, tab)` on `x : BitString n`: look up the number of
satisfied bottom threshold gates in the symmetric truth table `tab` (default `false`). -/
@[expose] def evalSymThr (n : ℕ) (gs : List IntLTFCode) (tab : List Bool)
    (x : BitString n) : Bool :=
  tab.getD (gs.countP fun L => evalIntLTFCode n L x) false

/-- Code of a `⊕₂ ∘ SYM ∘ THR` circuit on `n` Boolean inputs: XOR of two `SYM ∘ THR` subcircuits
`(leftGates, leftTable)` and `(rightGates, rightTable)`. -/
structure XorSymThrCircuit where
  /-- Number of Boolean inputs. -/
  n : ℕ
  /-- Bottom linear threshold gates feeding the left `SYM` gate. -/
  leftGates : List IntLTFCode
  /-- Truth table of the left `SYM` gate indexed by Hamming weight. -/
  leftTable : List Bool
  /-- Bottom linear threshold gates feeding the right `SYM` gate. -/
  rightGates : List IntLTFCode
  /-- Truth table of the right `SYM` gate indexed by Hamming weight. -/
  rightTable : List Bool
  deriving DecidableEq, Inhabited

/-- Weight-counting binary-tape encoding of `XorSymThrCircuit` with unary input length `n`. -/
enc_structure encXorSymThrCircuit : XorSymThrCircuit where
  n : encUnary, leftGates : (encList encIntLTFCode), leftTable : encBits,
  rightGates : (encList encIntLTFCode), rightTable : encBits

namespace XorSymThrCircuit

/-- Boolean evaluation of a `⊕₂ ∘ SYM ∘ THR` circuit. -/
@[expose] def eval (C : XorSymThrCircuit) (x : BitString C.n) : Bool :=
  evalSymThr C.n C.leftGates C.leftTable x ^^ evalSymThr C.n C.rightGates C.rightTable x

/-- Exact number of accepting inputs of `C`. -/
@[expose] def satCount (C : XorSymThrCircuit) : ℕ :=
  #(Finset.univ.filter fun x : BitString C.n => C.eval x = true)

/-- Exact acceptance probability of `C` over uniform `x ∈ {0, 1}^n`. -/
@[expose] noncomputable def accProb (C : XorSymThrCircuit) : ℝ :=
  (C.satCount : ℝ) / (2 : ℝ) ^ C.n

/-- Maximum weight bit-width across all bottom threshold gates of `C`. -/
@[expose] def maxWeightBits (C : XorSymThrCircuit) : ℕ :=
  max (listMax ltfBits C.leftGates) (listMax ltfBits C.rightGates)

end XorSymThrCircuit

/-! ### 2. Column partition identities and subcube slicing -/

/-- Exact column-partition counting identity: the accepting-input count of `f : BitString n → Bool`
equals the sum over all `2 ^ (compIndices n I).length` columns (in `BitString.equivFin` order) of
the column-local accepting counts. -/
theorem satCount_eq_sum_columns {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (f : BitString n → Bool) :
    #(Finset.univ.filter fun x : BitString n => f x = true) =
      ∑ idx : Fin (2 ^ (compIndices n I).length),
        #(Finset.univ.filter fun y : BitString I.length =>
          f (mergeAssign n I hnd hlt y
            ((BitString.equivFin (compIndices n I).length).symm idx)) = true) := by
  simp_rw [Finset.card_filter]
  rw [← Equiv.sum_comp (mergeAssignEquiv n I hnd hlt), Fintype.sum_prod_type_right]
  rw [← Equiv.sum_comp (BitString.equivFin (compIndices n I).length).symm]
  rfl

private theorem partialAssignment_slice_props {m m' : ℕ} {ρ ρ' : List (Option Bool)}
    (embed : Fin m' → Fin m) (hinj : Function.Injective embed)
    (hget : ∀ i : Fin m', ρ'.getD i.val none = ρ.getD (embed i).val none) :
    #(partialAssignmentOfList (m := m') ρ').free ≤
      #(partialAssignmentOfList (m := m) ρ).free ∧
    ∀ x : BitString m, (partialAssignmentOfList (m := m) ρ).Agrees x →
      (partialAssignmentOfList (m := m') ρ').Agrees (fun i : Fin m' => x (embed i)) := by
  refine ⟨?_, fun x hx i b hi => ?_⟩
  · refine Finset.card_le_card_of_injOn embed (fun i hi => ?_) (fun _ _ _ _ h => hinj h)
    rw [Finset.mem_coe, mem_free] at hi ⊢
    change ρ'.getD i.val none = none at hi
    change ρ.getD (embed i).val none = none
    rw [← hget i]
    exact hi
  · change ρ'.getD i.val none = some b at hi
    rw [hget i] at hi
    exact hx (embed i) b hi

/-- Taking a prefix of a partial-assignment list preserves agreement and bounds free count. -/
theorem partialAssignment_take_props {m₁ m₂ : ℕ} {ρ : List (Option Bool)}
    (hρ : ρ.length = m₁ + m₂) :
    #(partialAssignmentOfList (m := m₁) (ρ.take m₁)).free ≤
      #(partialAssignmentOfList (m := m₁ + m₂) ρ).free ∧
    ∀ x : BitString (m₁ + m₂), (partialAssignmentOfList (m := m₁ + m₂) ρ).Agrees x →
      (partialAssignmentOfList (m := m₁) (ρ.take m₁)).Agrees
        (fun i : Fin m₁ => x (Fin.castAdd m₂ i)) :=
  partialAssignment_slice_props (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂) fun i => by
    have h1 : i.val < (ρ.take m₁).length := by simp [hρ]
    have h2 : (Fin.castAdd m₂ i).val < ρ.length := by simp [hρ]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    rfl

/-- Dropping a prefix of a partial-assignment list preserves agreement and bounds free count. -/
theorem partialAssignment_drop_props {m₁ m₂ : ℕ} {ρ : List (Option Bool)}
    (hρ : ρ.length = m₁ + m₂) :
    #(partialAssignmentOfList (m := m₂) (ρ.drop m₁)).free ≤
      #(partialAssignmentOfList (m := m₁ + m₂) ρ).free ∧
    ∀ x : BitString (m₁ + m₂), (partialAssignmentOfList (m := m₁ + m₂) ρ).Agrees x →
      (partialAssignmentOfList (m := m₂) (ρ.drop m₁)).Agrees
        (fun i : Fin m₂ => x (Fin.natAdd m₁ i)) :=
  partialAssignment_slice_props (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁) fun i => by
    have h1 : i.val < (ρ.drop m₁).length := by simp [hρ]
    have h2 : (Fin.natAdd m₁ i).val < ρ.length := by simp [hρ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    rfl

/-- Free-coordinate cardinality of `partialAssignmentOfList ρ` equals `ρ.countP Option.isNone`. -/
theorem card_free_partialAssignmentOfList_eq_countP {m : ℕ} {ρ : List (Option Bool)}
    (hρ : ρ.length = m) :
    #(partialAssignmentOfList (m := m) ρ).free = ρ.countP Option.isNone := by
  subst hρ
  unfold PartialAssignment.free
  rw [Finset.card_filter, List.countP_eq_length_filter]
  have hsum : (∑ i : Fin ρ.length, if partialAssignmentOfList ρ i = none then 1 else 0) =
      ∑ i ∈ Finset.range ρ.length, if ρ.getD i none = none then 1 else 0 := by
    have h1 : (∑ i : Fin ρ.length, if partialAssignmentOfList ρ i = none then 1 else 0) =
        ∑ i : Fin ρ.length, if ρ.getD i.val none = none then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => if ρ.getD i none = none then 1 else 0)]
  rw [hsum]
  have hgen : ∀ l : List (Option Bool),
      (∑ i ∈ Finset.range l.length, if l.getD i none = none then 1 else 0) =
      (l.filter Option.isNone).length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
      have h0 : (a :: t).getD 0 none = a := rfl
      have hshift : ∀ k, (a :: t).getD (k + 1) none = t.getD k none := fun _ => rfl
      simp_rw [h0, hshift, ih]
      cases a <;> simp [Nat.add_comm]
  exact hgen ρ

/-! ### 3. Single-`(seed, adv)` `listApproxPolyFor` streaming builder -/

/-- Entry-count upper bound for a single `(seed, adv)` call to `listApproxPolyFor`. -/
@[expose] noncomputable def singlePolyBoxN (p q n m : ℕ) : ℕ :=
  ((m + 1) * (2 * ctwW p q n + 1) * (m + 1) ^ (2 * ctwW p q n)) ^ (ctwK n + 1)

/-- Length and element bounds on `listApproxPolyFor L r K m w seed adv`. -/
theorem listApproxPolyFor_bounds (L r K m w : ℕ) (seed : List Bool) (adv : List ℕ) :
    (listApproxPolyFor L r K m w seed adv).length ≤
      ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1) ∧
    ∀ e ∈ listApproxPolyFor L r K m w seed adv,
      e.1 ≤ m ∧ e.2.length ≤ (K + 1) * (2 * w) ∧ ∀ i ∈ e.2, i < m := by
  have hpr := polyHashLayerList_props L r K m (fieldTable L) seed
  set ctx : LayerBuildCtx :=
    ⟨m, w, (polyHashLayerList L r K m (fieldTable L) seed).reverse,
      (decodeAdviceList m adv).reverse⟩
  have hlenL : ∀ lay ∈ ctx.layersRev, lay.length ≤ ctx.m := fun lay hl =>
    hpr.2.1 lay (List.mem_reverse.mp hl)
  have helemL : ∀ lay ∈ ctx.layersRev, ∀ i ∈ lay, i < ctx.m := fun lay hl =>
    hpr.2.2 lay (List.mem_reverse.mp hl)
  have hcl : ctx.layersRev.length = K + 1 := by simp [ctx]
  have hb := layerBuildStep_iter_bounds ctx hlenL helemL ((K + 1) * (2 * w + 1))
  have hdiv : ((K + 1) * (2 * w + 1) + 2 * w) / (2 * w + 1) = K + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  rw [hdiv] at hb
  have heq : listApproxPolyFor L r K m w seed adv =
      ((fun M => M.flatMap layerBuildStep)^[(K + 1) * (2 * w + 1)]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]).map fun st => (st.s, st.mon) := by
    simp [listApproxPolyFor, layerPolyTagged, ctx]
  rw [heq]
  refine ⟨by rw [List.length_map]; exact hb.1, fun e he => ?_⟩
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, _, _, _, hs, _, _, hmon_len, hmon_lt⟩ := hb.2 st hst
  exact ⟨hs, hmon_len, hmon_lt⟩

private theorem computableInPolyTime_ctwLayerBuildCtx (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime
      (fun r : (ℕ × ℕ) × (List Bool × List ℕ) =>
        (⟨r.1.2, ctwW p q r.1.1,
          (polyHashLayerList (ctwL r.1.1) (ctwR p q r.1.1) (ctwK r.1.1) r.1.2
            (fieldTable (ctwL r.1.1)) r.2.1).reverse,
          (decodeAdviceList r.1.2 r.2.2).reverse⟩ : LayerBuildCtx))
      (encProd (encProd encUnary encUnary) (encProd encBits (encList encNat)))
      encLayerBuildCtx := by
  obtain ⟨_, _, _, _⟩ := computableInPolyTime_ctwParams p q hq
  have _ := computableInPolyTime_ctwFieldTable
  let Q := (ℕ × ℕ) × (List Bool × List ℕ)
  let encR := encProd (encProd encUnary encUnary) (encProd encBits (encList encNat))
  have _ := computableInPolyTime_polyHashLayerList.comp (by polytime : ComputableInPolyTime
    (fun r : Q => (((ctwL r.1.1, ctwR p q r.1.1), (ctwK r.1.1, r.1.2)),
      (fieldTable (ctwL r.1.1), r.2.1))) encR _)
  have hmk := computableInPolyTime_mkCollectionInitState.comp (by polytime : ComputableInPolyTime
    (fun r : Q => (SeedLayerSpec.mk r.1.2 (ctwW p q r.1.1) r.2.1
      (polyHashLayerList (ctwL r.1.1) (ctwR p q r.1.1) (ctwK r.1.1) r.1.2
        (fieldTable (ctwL r.1.1)) r.2.1), r.2.2)) encR _)
  exact ((by polytime : ComputableInPolyTime (fun st : CollectionBuildState => st.inner.ctx)
    encCollectionBuildState encLayerBuildCtx).comp hmk).of_enc_eq fun _ => rfl

/-- Native `MultiTapeTM` `linearPolyBox` certificate for computing a single `listApproxPolyFor`
tagged polynomial from `(n, m, seed, adv)`. -/
theorem computableInO_listApproxPolyFor_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dn dm ds da : ℕ} (p q : ℕ) (hq : q ≠ 0)
    {nFn mFn : ι → ℕ} {seedFn : ι → List Bool} {advFn : ι → List ℕ}
    (hn : ComputableInOWithOutput nFn encIn encUnary
      (fun x => linearPolyBox (E x) (N x) (W x) dn)
      (fun x => linearPolyBox (E x) (N x) (W x) dn))
    (hm : ComputableInOWithOutput mFn encIn encUnary
      (fun x => linearPolyBox (E x) (N x) (W x) dm)
      (fun x => linearPolyBox (E x) (N x) (W x) dm))
    (hseed : ComputableInOWithOutput seedFn encIn encBits
      (fun x => linearPolyBox (E x) (N x) (W x) ds)
      (fun x => linearPolyBox (E x) (N x) (W x) ds))
    (hadv : ComputableInOWithOutput advFn encIn (encList encNat)
      (fun x => linearPolyBox (E x) (N x) (W x) da)
      (fun x => linearPolyBox (E x) (N x) (W x) da))
    (hn_le : nFn ≼ W) (hm_le : mFn ≼ W)
    (hseed_le : (fun x => (seedFn x).length) ≼ W)
    (hadv_sz : (fun x => (encList encNat (advFn x)).length) ≼ W)
    (hadv_len : ∀ x, (advFn x).length = ctwK (nFn x) + 1)
    (hadv_lt : ∀ x, ∀ u ∈ advFn x, u < 4 * mFn x + 1)
    (hN_bound : ∃ c, ∀ x, singlePolyBoxN p q (nFn x) (mFn x) ≤ c * (N x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => listApproxPolyFor (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
        (mFn x) (ctwW p q (nFn x)) (seedFn x) (advFn x))
      encIn (encList (encProd encNat (encList encNat)))
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  let W4 (x : ι) := (W x + 1) ^ 4
  have hW_W4 (x : ι) : W x ≤ W4 x := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨cn, hcn⟩ := hn_le
  obtain ⟨cm, hcm⟩ := hm_le
  obtain ⟨cs, hcs⟩ := hseed_le
  obtain ⟨ca, hca⟩ := hadv_sz
  have harg := computableInO_prod_box (computableInO_prod_box hn hm)
    (computableInO_prod_box hseed hadv)
  obtain ⟨_, hctx0⟩ := computableInO_comp_polyTime_box harg
    (computableInPolyTime_ctwLayerBuildCtx p q hq)
    ⟨8 * cn + 8 * cm + 8 * cs + 8 * ca + 16, fun x => by
      simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
      nlinarith [hcn x, hcm x, hcs x, hca x]⟩
  have hK_W (x : ι) : ctwK (nFn x) + 1 ≤ 4 * (cn + 1) * (W x + 1) := by
    unfold ctwK
    have := Nat.log_le_self 2 (nFn x)
    nlinarith [hcn x]
  have hW_ctw (x : ι) : ctwW p q (nFn x) ≤ (cn + 3) * (W x + 1) := by
    unfold ctwW
    exact (max_le_max_left 3 (Nat.div_le_self _ _)).trans
      (max_le (by nlinarith) (by nlinarith [hcn x]))
  have hctx_sz : (fun x => (encLayerBuildCtx ⟨mFn x, ctwW p q (nFn x),
      (polyHashLayerList (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x)) (mFn x)
        (fieldTable (ctwL (nFn x))) (seedFn x)).reverse,
      (decodeAdviceList (mFn x) (advFn x)).reverse⟩).length) ≼ W4 :=
    ⟨2048 * (cn + cm + 4) ^ 3, fun x => by
      have h1 := encLayerBuildCtx_collection_le (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
        (mFn x) (ctwW p q (nFn x)) (fieldTable (ctwL (nFn x))) (seedFn x) (advFn x)
        (hadv_len x) (hadv_lt x)
      set C := cn + cm + 4
      have hK_C : ctwK (nFn x) + 1 + 1 ≤ 5 * C * (W x + 1) :=
        (Nat.add_le_add_right (hK_W x) 1).trans
          ((Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _).trans
            ((by ring : 4 * (cn + 1) * (W x + 1) + (W x + 1) =
              (4 * cn + 5) * (W x + 1)).le.trans (Nat.mul_le_mul_right _ (by omega))))
      have hm_C : mFn x + 1 ≤ C * (W x + 1) :=
        (Nat.add_le_add_right (hcm x) 1).trans
          ((Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _).trans
            ((by ring : cm * (W x + 1) + (W x + 1) = (cm + 1) * (W x + 1)).le.trans
              (Nat.mul_le_mul_right _ (by omega))))
      have hprod : (ctwK (nFn x) + 1 + 1) * (mFn x + 1) ^ 2 ≤ 5 * C ^ 3 * (W x + 1) ^ 3 :=
        (Nat.mul_le_mul hK_C ((Nat.pow_le_pow_left hm_C 2).trans_eq (mul_pow _ _ 2))).trans_eq
          (by ring)
      have hpow3 : (W x + 1) ^ 3 ≤ W4 x := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hCW : C ^ 3 * (W x + 1) ^ 3 ≤ C ^ 3 * W4 x := Nat.mul_le_mul_left _ hpow3
      have hW_C : ctwW p q (nFn x) ≤ C ^ 3 * W4 x :=
        (hW_ctw x).trans ((Nat.mul_le_mul ((by omega : cn + 3 ≤ C).trans
          (Nat.le_self_pow (by decide) _)) (Nat.le_self_pow (by decide) _)).trans hCW)
      have h1_C : 1 ≤ C ^ 3 * W4 x := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      have hCW' : C ^ 3 * W4 x ≤ C ^ 3 * (W4 x + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      dsimp only
      rw [mul_assoc 256] at h1
      rw [mul_assoc 5] at hprod
      rw [mul_assoc 2048]
      omega⟩
  have hcnt_le : (fun x => (polyHashLayerList (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
      (mFn x) (fieldTable (ctwL (nFn x))) (seedFn x)).reverse.length *
      (2 * ctwW p q (nFn x) + 1)) ≼ W4 :=
    ⟨32 * (cn + 4) ^ 2, fun x => by
      simp only [List.length_reverse, length_polyHashLayerList]
      have hK' : ctwK (nFn x) + 1 ≤ 4 * (cn + 4) * (W x + 1) :=
        (hK_W x).trans (Nat.mul_le_mul_right _ (by omega))
      have hW' : 2 * ctwW p q (nFn x) + 1 ≤ 3 * (cn + 4) * (W x + 1) :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hW_ctw x)) 1).trans
          ((Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _).trans
            ((by ring : 2 * ((cn + 3) * (W x + 1)) + (W x + 1) =
              (2 * cn + 7) * (W x + 1)).le.trans (Nat.mul_le_mul_right _ (by omega))))
      have h3 : (ctwK (nFn x) + 1) * (2 * ctwW p q (nFn x) + 1) ≤
          12 * (cn + 4) ^ 2 * (W x + 1) ^ 2 :=
        (Nat.mul_le_mul hK' hW').trans_eq (by ring)
      have hsq : (W x + 1) ^ 2 ≤ W4 x := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      exact h3.trans ((Nat.mul_le_mul_left _ hsq).trans
        (Nat.mul_le_mul (by omega) (Nat.le_succ _)))⟩
  obtain ⟨d0, hpoly⟩ := computableInO_layerPolyTagged_box (hctx0.weaken_linearPolyBox_width hW_W4)
    hctx_sz hcnt_le
    (fun x lay hl => (polyHashLayerList_props _ _ _ _ _ _).2.1 lay (List.mem_reverse.mp hl))
    (fun x lay hl => (polyHashLayerList_props _ _ _ _ _ _).2.2 lay (List.mem_reverse.mp hl))
    (by
      obtain ⟨cN, hcN⟩ := hN_bound
      exact ⟨cN, fun x => by
        simp only [List.length_reverse, length_polyHashLayerList]
        exact hcN x⟩)
  have hcol := BigOLe.linearPolyBox_of_pow_width (E₁ := E) (E₂ := E) (N₁ := N) (N₂ := N)
    (W₁ := W4) (W₂ := W) (k := 4) (d := d0) (D := 4 * d0 + 1)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl W4) (by omega)
  refine ⟨4 * d0 + 1, (hpoly.weaken hcol hcol).of_enc_eq fun x => ?_⟩
  simp only [listApproxPolyFor, List.reverse_reverse]

/-! ### 5. Tagged-polynomial `ZMod 2` identities and matching-column summation -/

/-- Helper expressing `bitEquiv.symm ((layerPolyCoord T a).eval y)` as a `ZMod 2` sum over `T`. -/
theorem bitEquiv_eval_layerPolyCoord {m : ℕ} (T : List (ℕ × List ℕ)) (a : ℕ) (y : BitString m) :
    bitEquiv.symm ((layerPolyCoord T a).eval y) =
      (T.map fun e => if e.1 = a then bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0).sum := by
  unfold layerPolyCoord F2Poly.eval
  rw [F2Poly.foldl_evalMonomial_eq_map, bitEquiv_symm_foldl_xor]
  induction T with
  | nil => simp
  | cons e t ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases he : e.1 = a
    · simp only [he, decide_true, List.map_cons, List.sum_cons, ↓reduceIte, ih]
    · simp only [he, decide_false, ite_false, zero_add]
      exact ih

/-- Partition a tag-weighted `ZMod 2` sum over `L` by its distinct tag values. -/
theorem sum_tagWeighted_eq_finset {m : ℕ} (L : List (ℕ × List ℕ)) (y : BitString m)
    (f : ℕ → ZMod 2) :
    (L.map fun e => f e.1 * bitEquiv.symm (F2Poly.evalMonomial y e.2)).sum =
      ∑ a ∈ (L.map Prod.fst).toFinset, f a * bitEquiv.symm ((layerPolyCoord L a).eval y) := by
  have hsplit : ∀ e ∈ L,
      f e.1 * bitEquiv.symm (F2Poly.evalMonomial y e.2) =
        ∑ a ∈ (L.map Prod.fst).toFinset,
          if e.1 = a then f a * bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0 := fun e he => by
    rw [Finset.sum_eq_single e.1]
    · simp
    · intro a _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) he)) h
  rw [List.map_congr_left hsplit]
  have hswap : ∀ (xs : List (ℕ × List ℕ)) (g : ℕ × List ℕ → ℕ → ZMod 2) (S : Finset ℕ),
      (xs.map fun e => ∑ a ∈ S, g e a).sum = ∑ a ∈ S, (xs.map fun e => g e a).sum := by
    intro xs g S
    induction xs with
    | nil => simp
    | cons x xs' ih => simp [ih, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bitEquiv_eval_layerPolyCoord]
  have hmul : ∀ (xs : List (ℕ × List ℕ)),
      (xs.map fun e => if e.1 = a then f a * bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0).sum =
        f a * (xs.map fun e =>
          if e.1 = a then bitEquiv.symm (F2Poly.evalMonomial y e.2) else 0).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs' ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
      split_ifs <;> simp
  exact hmul L

/-- Sum those entries of `cnts` whose aligned column subcube `ρ ∈ cols` satisfies `keep ρ`. -/
@[expose] def sumMatchingCounts (cols : List (List (Option Bool))) (cnts : List ℕ)
    (keep : List (Option Bool) → Bool) : ℕ :=
  (List.zipWith (fun ρ c => if keep ρ then c else 0) cols cnts).sum

/-- Exact `Fin`-indexed sum formula for `sumMatchingCounts`. -/
theorem sumMatchingCounts_eq_sum_fin {cols : List (List (Option Bool))} {cnts : List ℕ}
    (hlen : cols.length = cnts.length) (keep : List (Option Bool) → Bool) :
    sumMatchingCounts cols cnts keep =
      ∑ idx : Fin cols.length,
        if keep cols[idx.val] then cnts[idx.val]'(hlen ▸ idx.isLt) else 0 := by
  unfold sumMatchingCounts
  induction cols generalizing cnts with
  | nil => cases cnts with | nil => simp | cons _ _ => simp at hlen
  | cons ρ t ih =>
    cases cnts with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.zipWith_cons_cons, List.sum_cons, ih hlen]
      symm
      change (∑ idx : Fin (t.length + 1),
        if keep (ρ :: t)[idx.val] then
          (c :: cs)[idx.val]'(by rw [List.length_cons, ← hlen]; exact idx.isLt)
        else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rfl

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `sumMatchingCounts` with parameterized
polynomial-time predicate `keepFn`. -/
theorem computableInO_sumMatchingCounts_box {ι σ : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool}
    {E N W : ι → ℕ} {dP d1 d2 : ℕ}
    {pFn : ι → σ} {colsFn : ι → List (List (Option Bool))} {cntsFn : ι → List ℕ}
    {keepFn : σ × List (Option Bool) → Bool}
    (hP : ComputableInOWithOutput pFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dP)
      (fun x => linearPolyBox (E x) (N x) (W x) dP))
    (hcols : ComputableInOWithOutput colsFn encIn (encList (encList (encSilentOption encBool)))
      (fun x => linearPolyBox (E x) (N x) (W x) d1)
      (fun x => linearPolyBox (E x) (N x) (W x) d1))
    (hcnts : ComputableInOWithOutput cntsFn encIn (encList encNat)
      (fun x => linearPolyBox (E x) (N x) (W x) d2)
      (fun x => linearPolyBox (E x) (N x) (W x) d2))
    (hkeep : ComputableInPolyTime keepFn
      (encProd encS (encList (encSilentOption encBool))) encBool)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ W)
    (hNsz : (fun x => (N x).size) ≼ W)
    (hcols_len : (fun x => (colsFn x).length) ≼ N)
    (hcnts_len : (fun x => (cntsFn x).length) ≼ N)
    (hcols_mem : ∃ c, ∀ x, ∀ ρ ∈ colsFn x,
      (encList (encSilentOption encBool) ρ).length ≤ c * (W x + 1))
    (hcnts_mem : ∃ c, ∀ x, ∀ cval ∈ cntsFn x, (encNat cval).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => sumMatchingCounts (colsFn x) (cntsFn x) (fun ρ => keepFn (pFn x, ρ)))
      encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  let encRow := encList (encSilentOption encBool)
  have hstep : ComputableInPolyTime
      (fun q : σ × (List (Option Bool) × ℕ) => if keepFn (q.1, q.2.1) then q.2.2 else 0)
      (encProd encS (encProd encRow encNat)) encNat :=
    ComputableInPolyTime.ite (hkeep.comp (by polytime)) (by polytime) (const 0)
  obtain ⟨_, hzip⟩ := computableInO_zipWithPar_box hP hcols hcnts hstep
    hNsz hP_sz hcols_len hcols_mem hcnts_len hcnts_mem
  have hzip_len : (fun x => (List.zipWith (fun ρ c =>
      if keepFn (pFn x, ρ) then c else 0) (colsFn x) (cntsFn x)).length) ≼ N :=
    (BigOLe.of_le fun x => by rw [List.length_zipWith]; exact min_le_left _ _).trans hcols_len
  obtain ⟨cC, hcC⟩ := hcnts_mem
  have hzip_mem : ∃ c, ∀ x, ∀ v ∈ List.zipWith (fun ρ c =>
      if keepFn (pFn x, ρ) then c else 0) (colsFn x) (cntsFn x),
      (encNat v).length ≤ c * (W x + 1) :=
    ⟨cC + 1, fun x v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      rw [List.getElem_zipWith]
      split_ifs
      · exact (hcC x _ (List.getElem_mem (by rw [List.length_zipWith] at hj; omega))).trans
          (Nat.mul_le_mul_right _ (by omega))
      · simp⟩
  exact computableInO_streamSum_box hzip hzip_len (BigOLe.size_of_le_bound hzip_len hNsz) hzip_mem

/-! ### 6. Computable CAPP parameter schedule -/

/-- Partition size `k(n) = min n (max 1 ⌈n^(p / (20 q))⌉₊)` (`≈ n^(ε/20)`). -/
@[expose] noncomputable def ctwPartK (p q n : ℕ) : ℕ :=
  min n (max 1 ⌈(n : ℝ) ^ ((p : ℝ) / (20 * q))⌉₊)

/-- Good-column free-gate threshold `T(n) = n^2 / max 1 ⌈n^(3p / (5q))⌉₊` (`≈ n^(2 - 0.6 ε)`). -/
@[expose] noncomputable def ctwFreeT (p q n : ℕ) : ℕ :=
  n ^ 2 / max 1 ⌈(n : ℝ) ^ ((3 * p : ℝ) / (5 * q))⌉₊

/-- Polynomial-time computability of `ctwPartK` and `ctwFreeT` in unary `n`. -/
theorem computableInPolyTime_cappSchedule (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime (ctwPartK p q) encUnary encUnary ∧
    ComputableInPolyTime (ctwFreeT p q) encUnary encNat := by
  have hk0 : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / (20 * q))⌉₊)
      encUnary encUnary :=
    (unary_ceil_rpow p (20 * q) (by omega)).of_enc_eq fun n => by congr 1; push_cast; rfl
  have ht0 : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((3 * p : ℝ) / (5 * q))⌉₊)
      encUnary encUnary :=
    (unary_ceil_rpow (3 * p) (5 * q) (by omega)).of_enc_eq fun n => by congr 1; push_cast; rfl
  refine ⟨by have _ := hk0; unfold ctwPartK; polytime, ?_⟩
  have hnum : ComputableInPolyTime (fun n : ℕ => n ^ 2) encUnary encNat := by
    have hnB : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := unary_to_binary
    exact (binary_mul.comp (hnB.prod hnB)).of_enc_eq fun n =>
      congrArg encNat (by dsimp only [Function.comp_def]; ring)
  have hden : ComputableInPolyTime (fun n : ℕ => max 1 ⌈(n : ℝ) ^ ((3 * p : ℝ) / (5 * q))⌉₊)
      encUnary encNat := unary_to_binary.comp (by have _ := ht0; polytime)
  exact (binary_div.comp (hnum.prod hden)).of_enc_eq fun _ => rfl

/-! ### Checked concrete non-vacuity witness -/

private example :
    sumMatchingCounts [[some true], [none], [some false]] [3, 5, 7]
      (fun ρ => ρ.all Option.isSome) = 10 := by decide

end Cslib.Circuits.Boolean.ChenTalWang
