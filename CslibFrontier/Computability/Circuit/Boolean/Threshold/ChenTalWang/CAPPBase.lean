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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Circuit Encodings and Streaming Primitives for `⊕₂ ∘ SYM ∘ THR` CAPP

Provides the `⊕₂ ∘ SYM ∘ THR` circuit encoding (`XorSymThrCircuit`), column-partition identities,
bijective base-`B` tuple decoding (`baseDigits`), single-`(seed, adv)` streaming polynomial
builders (`listApproxPolyFor`), good-column count summation (`sumMatchingCounts`), and the
computable CAPP parameter schedule (`ctwPartK`, `ctwFreeT`) used by `CAPPSymSpec`, `CAPPSymAlg`,
and `CAPPSym` ([ChenTalWang2026], Section 5.2, Theorem 5.4).

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.XorSymThrCircuit`, `.encXorSymThrCircuit`:
  `⊕₂ ∘ SYM ∘ THR` circuit code, evaluation, and acceptance probability.
* `Cslib.Circuits.Boolean.ChenTalWang.baseDigits`: bijective polynomial-time index decoder for
  fixed-length base-`B` advice tuples.
* `Cslib.Circuits.Boolean.ChenTalWang.singlePolyBoxN`, `.sumMatchingCounts`: streaming polynomial
  count envelope and filtered column-count summation.
* `Cslib.Circuits.Boolean.ChenTalWang.ctwPartK`, `.ctwFreeT`: computable CAPP parameter schedule.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.satCount_eq_sum_columns`: exact column-partition identity.
* `Cslib.Circuits.Boolean.ChenTalWang.exists_unique_baseDigits_eq`: bijectivity of `baseDigits`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_listApproxPolyFor_box`,
  `Cslib.Circuits.Boolean.ChenTalWang.computableInO_sumMatchingCounts_box`:
  native `MultiTapeTM` `linearPolyBox` certificates.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-Quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  STOC 2026 / ECCC TR26-039, Sections 4–5][ChenTalWang2026]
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
  max (listMax ltfWeightBits C.leftGates) (listMax ltfWeightBits C.rightGates)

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

/-! ### 3. Bijective `baseDigits` tuple decoder -/

/-- Decode `idx` into a length-`len` base-`base` digit list (most-significant digit first). -/
@[expose] def baseDigits (len base idx : ℕ) : List ℕ :=
  ((List.range len).foldl
    (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (idx, [])).2

private theorem baseDigits_spec (len base idx : ℕ) :
    let st := (List.range len).foldl
      (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (idx, [])
    st.1 = idx / base ^ len ∧ st.2.length = len ∧
    (0 < base → ∀ d ∈ st.2, d < base) ∧
    (0 < base → st.2.foldl (fun acc d => acc * base + d) 0 + st.1 * base ^ len = idx) := by
  induction len with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_concat]
    obtain ⟨hq, hlen, hlt, hval⟩ := ih
    refine ⟨by rw [hq, Nat.div_div_eq_div_mul, ← pow_succ], by simp [hlen], fun hb d hd => ?_,
      fun hb => ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hdt
      · exact Nat.mod_lt _ hb
      · exact hlt hb d hdt
    · set st := (List.range k).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (idx, [])
      have hfold : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun acc d => acc * base + d) a =
            a * base ^ l.length + l.foldl (fun acc d => acc * base + d) 0 := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x xs ihx =>
          intro a
          simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
          rw [ihx (a * base + x), ihx x]
          have : (a * base + x) * base ^ xs.length =
              a * base ^ (xs.length + 1) + x * base ^ xs.length := by rw [pow_succ']; ring
          omega
      rw [List.foldl_cons, zero_mul, zero_add, hfold, hlen]
      have hdm : st.1 % base + (st.1 / base) * base = st.1 := by
        have := Nat.div_add_mod st.1 base
        nlinarith
      calc (st.1 % base) * base ^ k + st.2.foldl (fun acc d => acc * base + d) 0 +
            (st.1 / base) * base ^ (k + 1)
          = st.2.foldl (fun acc d => acc * base + d) 0 +
              (st.1 % base + (st.1 / base) * base) * base ^ k := by rw [pow_succ']; ring
        _ = st.2.foldl (fun acc d => acc * base + d) 0 + st.1 * base ^ k := by rw [hdm]
        _ = idx := hval hb

@[simp, scoped grind =]
theorem length_baseDigits (len base idx : ℕ) : (baseDigits len base idx).length = len :=
  (baseDigits_spec len base idx).2.1

/-- Every digit returned by `baseDigits len base idx` is strictly less than `base` when
`0 < base`. -/
theorem mem_baseDigits_lt {len base idx d : ℕ} (hb : 0 < base) (hd : d ∈ baseDigits len base idx) :
    d < base :=
  (baseDigits_spec len base idx).2.2.1 hb d hd

private theorem baseDigits_injOn {len base i₁ i₂ : ℕ} (hb : 0 < base)
    (h₁ : i₁ < base ^ len) (h₂ : i₂ < base ^ len)
    (heq : baseDigits len base i₁ = baseDigits len base i₂) : i₁ = i₂ := by
  have s1 := baseDigits_spec len base i₁
  have s2 := baseDigits_spec len base i₂
  have hq1 : i₁ / base ^ len = 0 := Nat.div_eq_of_lt h₁
  have hq2 : i₂ / base ^ len = 0 := Nat.div_eq_of_lt h₂
  have hv1 := s1.2.2.2 hb
  have hv2 := s2.2.2.2 hb
  rw [s1.1, hq1, zero_mul, add_zero] at hv1
  rw [s2.1, hq2, zero_mul, add_zero] at hv2
  dsimp only [baseDigits] at heq
  rw [← hv1, ← hv2, heq]

/-- Every list `a` of length `len` with entries `< base` has a unique preimage `idx < base ^ len`
under `baseDigits len base`. -/
theorem exists_unique_baseDigits_eq {len base : ℕ} (hb : 0 < base) {a : List ℕ}
    (hlen : a.length = len) (hlt : ∀ d ∈ a, d < base) :
    ∃! idx, idx < base ^ len ∧ baseDigits len base idx = a := by
  set idx := a.foldl (fun acc d => acc * base + d) 0
  have hidx_lt : idx < base ^ len := by
    subst hlen
    have hgen : ∀ l : List ℕ, (∀ d ∈ l, d < base) →
        l.foldl (fun acc d => acc * base + d) 0 < base ^ l.length := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l d ih =>
        rw [List.foldl_concat, List.length_append, List.length_singleton, pow_succ]
        have h1 := ih fun u hu => hl u (List.mem_append_left _ hu)
        have h2 := hl d (List.mem_append_right _ (List.mem_singleton_self d))
        nlinarith
    exact hgen a hlt
  have hmap (m : ℕ) (init : ℕ × List ℕ) :
      ((List.range m).map (· + 1)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) init =
      (List.range m).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) init := by
    rw [List.foldl_map]
  have hshift : ∀ (m q0 : ℕ) (acc : List ℕ),
      ((List.range m).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (q0, acc)).2 =
      ((List.range m).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / base, (st.1 % base) :: st.2)) (q0, [])).2 ++ acc := by
    intro m
    induction m with
    | zero =>
      intro q0 acc
      simp
    | succ m ihm =>
      intro q0 acc
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [hmap, hmap, ihm, ihm (q0 / base) [q0 % base], List.append_assoc]
      rfl
  have hbd_eq : baseDigits len base idx = a := by
    have hrec : ∀ (l : List ℕ) (k : ℕ), l.length = k → (∀ d ∈ l, d < base) →
        baseDigits k base (l.foldl (fun acc d => acc * base + d) 0) = l := by
      intro l k hk hl
      induction l using List.reverseRecOn generalizing k with
      | nil =>
        cases hk
        rfl
      | append_singleton l d ih =>
        rw [List.length_append, List.length_singleton] at hk
        subst hk
        have hd : d < base := hl d (List.mem_append_right _ (List.mem_singleton_self d))
        have hl' : ∀ u ∈ l, u < base := fun u hu => hl u (List.mem_append_left _ hu)
        set q := l.foldl (fun acc u => acc * base + u) 0
        have hstep : baseDigits (l.length + 1) base (q * base + d) =
            baseDigits l.length base q ++ [d] := by
          unfold baseDigits
          rw [List.range_succ_eq_map, List.foldl_cons]
          dsimp only
          have hdiv : (q * base + d) / base = q := by
            rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hd, add_zero]
          have hmod : (q * base + d) % base = d := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
          rw [hmap, hdiv, hmod, hshift l.length q [d]]
        rw [List.foldl_concat, hstep, ih l.length rfl hl']
    exact hrec a len hlen hlt
  exact ⟨idx, ⟨hidx_lt, hbd_eq⟩, fun j ⟨hj_lt, hj_eq⟩ =>
    baseDigits_injOn hb hj_lt hidx_lt (hj_eq.trans hbd_eq.symm)⟩

/-- Polynomial-time computability of `baseDigits` in unary `len`, binary `base`, binary `idx`. -/
@[fun_prop]
theorem computableInPolyTime_baseDigits :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => baseDigits q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encNat) encNat) (encList encNat) := by
  let encQ := encProd (encProd encUnary encNat) encNat
  let encSt := encProd encNat (encList encNat)
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × List ℕ)) × ℕ => (r.1.2.1 / r.1.1, (r.1.2.1 % r.1.1) :: r.1.2.2))
      (encProd (encProd encNat encSt) encUnary) encSt := by polytime
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => (List.range q.1.1).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / q.1.2, (st.1 % q.1.2) :: st.2)) (q.2, []))
      encQ encSt := by
    refine foldlWith (encP := encNat) (encA := encUnary) (encB := encSt) (encL := encList encUnary)
      (par := fun q : (ℕ × ℕ) × ℕ => q.1.2) (list := fun q => List.range q.1.1)
      (init := fun q => (q.2, []))
      (step := fun base st _ => (st.1 / base, (st.1 % base) :: st.2))
      (by polytime) (ComputableInPolyTime.range.comp (by polytime)) (by polytime) hstep
      (B := fun q => 2 * (encNat q.2).length + 1 + q.1.1 * (2 * (encNat q.2).length + 1))
      (PolyBounded.of_forall_le 16 2 fun q => by
        have hlen : (encQ q).length =
            2 * (2 * q.1.1 + 1 + (encNat q.1.2).length) + 1 + (encNat q.2).length := by
          dsimp only [encQ]
          simp only [length_encProd, encUnary_apply, List.length_replicate]
        nlinarith)
      fun q k hk => ?_
    have hinv : ∀ j,
        let st := ((List.range q.1.1).take j).foldl
          (fun (st : ℕ × List ℕ) _ => (st.1 / q.1.2, (st.1 % q.1.2) :: st.2)) (q.2, [])
        st.1 ≤ q.2 ∧ st.2.length ≤ j ∧ ∀ d ∈ st.2, d ≤ q.2 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        by_cases hj : j < (List.range q.1.1).length
        · rw [List.take_succ_eq_append_getElem hj, List.foldl_concat]
          refine ⟨(Nat.div_le_self _ _).trans ih.1, ?_, fun d hd => ?_⟩
          · dsimp only
            rw [List.length_cons]
            omega
          · rcases List.mem_cons.mp hd with rfl | hdt
            · exact (Nat.mod_le _ _).trans ih.1
            · exact ih.2.2 d hdt
        · rw [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.le_of_not_lt hj)]
          exact ⟨ih.1, ih.2.1.trans (by omega), ih.2.2⟩
    have h1 := hinv k
    have hk_le : k ≤ q.1.1 := by simp at hk; omega
    have hs1 : (encNat (((List.range q.1.1).take k).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / q.1.2, (st.1 % q.1.2) :: st.2)) (q.2, [])).1).length ≤
        (encNat q.2).length := by
      rw [length_encNat_eq_size, length_encNat_eq_size]
      exact Nat.size_le_size h1.1
    have hs2 := length_encList_le_mul encNat (b := (encNat q.2).length) (h1.2.1.trans hk_le)
      fun d hd => by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        exact Nat.size_le_size (h1.2.2 d hd)
    enc_len [encSt]
  exact ((snd encNat (encList encNat)).comp hfold).of_enc_eq fun _ => rfl

/-! ### 4. Single-`(seed, adv)` `listApproxPolyFor` streaming builder -/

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
  obtain ⟨hK, hL, hR, hWpt⟩ := computableInPolyTime_ctwParams p q hq
  have htab := computableInPolyTime_ctwFieldTable
  have _ := hK; have _ := hL; have _ := hR; have _ := hWpt; have _ := htab
  let Q := (ℕ × ℕ) × (List Bool × List ℕ)
  let encR := encProd (encProd encUnary encUnary) (encProd encBits (encList encNat))
  have hph : ComputableInPolyTime
      (fun r : Q =>
        polyHashLayerList (ctwL r.1.1) (ctwR p q r.1.1) (ctwK r.1.1) r.1.2
          (fieldTable (ctwL r.1.1)) r.2.1)
      encR (encList (encList encNat)) :=
    computableInPolyTime_polyHashLayerList.comp (by polytime : ComputableInPolyTime
      (fun r : Q => (((ctwL r.1.1, ctwR p q r.1.1), (ctwK r.1.1, r.1.2)),
        (fieldTable (ctwL r.1.1), r.2.1)))
      encR (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encTable encBits)))
  have _ := hph
  have hmk : ComputableInPolyTime
      (fun r : Q =>
        (⟨r.2.1, r.2.2,
          ⟨⟨r.1.2, ctwW p q r.1.1,
            (polyHashLayerList (ctwL r.1.1) (ctwR p q r.1.1) (ctwK r.1.1) r.1.2
              (fieldTable (ctwL r.1.1)) r.2.1).reverse,
            (decodeAdviceList r.1.2 r.2.2).reverse⟩,
            0, 0, 0, 0, [], []⟩⟩ : CollectionBuildState))
      encR encCollectionBuildState :=
    computableInPolyTime_mkCollectionInitState.comp (by polytime : ComputableInPolyTime
      (fun r : Q => (SeedLayerSpec.mk r.1.2 (ctwW p q r.1.1) r.2.1
        (polyHashLayerList (ctwL r.1.1) (ctwR p q r.1.1) (ctwK r.1.1) r.1.2
          (fieldTable (ctwL r.1.1)) r.2.1), r.2.2))
      encR (encProd encSeedLayerSpec (encList encNat)))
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
  have harg := computableInO_prod_box (computableInO_prod_box hn hm)
    (computableInO_prod_box hseed hadv)
  have harg_sz : (fun x => (encProd (encProd encUnary encUnary) (encProd encBits (encList encNat))
      ((nFn x, mFn x), (seedFn x, advFn x))).length) ≼ W := by
    obtain ⟨cn, hcn⟩ := hn_le
    obtain ⟨cm, hcm⟩ := hm_le
    obtain ⟨cs, hcs⟩ := hseed_le
    obtain ⟨ca, hca⟩ := hadv_sz
    refine ⟨8 * cn + 8 * cm + 8 * cs + 8 * ca + 16, fun x => ?_⟩
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    have := hcn x
    have := hcm x
    have := hcs x
    have := hca x
    nlinarith
  obtain ⟨_, hctx0⟩ := computableInO_comp_polyTime_box harg
    (computableInPolyTime_ctwLayerBuildCtx p q hq) harg_sz
  have hctx := hctx0.weaken_linearPolyBox_width hW_W4
  obtain ⟨cn, hcn⟩ := hn_le
  obtain ⟨cm, hcm⟩ := hm_le
  have hK_W (x : ι) : ctwK (nFn x) + 1 ≤ 4 * (cn + 1) * (W x + 1) := by
    unfold ctwK
    have hlog : Nat.log 2 (nFn x) ≤ nFn x := Nat.log_le_self 2 _
    have := hcn x
    nlinarith
  have hW_ctw (x : ι) : ctwW p q (nFn x) ≤ (cn + 3) * (W x + 1) := by
    unfold ctwW
    have hdiv : nFn x / max 1 ⌈(nFn x : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊ ≤ nFn x := Nat.div_le_self _ _
    have h1 := hcn x
    have h2 : max 3 (nFn x / max 1 ⌈(nFn x : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊) ≤ max 3 (nFn x) :=
      max_le_max_left 3 hdiv
    exact h2.trans (max_le (by nlinarith) (by nlinarith))
  have hctx_sz : (fun x => (encLayerBuildCtx ⟨mFn x, ctwW p q (nFn x),
      (polyHashLayerList (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x)) (mFn x)
        (fieldTable (ctwL (nFn x))) (seedFn x)).reverse,
      (decodeAdviceList (mFn x) (advFn x)).reverse⟩).length) ≼ W4 :=
    ⟨2048 * (cn + cm + 4) ^ 3, fun x => by
      have h1 := encLayerBuildCtx_collection_le (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
        (mFn x) (ctwW p q (nFn x)) (fieldTable (ctwL (nFn x))) (seedFn x) (advFn x)
        (hadv_len x) (hadv_lt x)
      set C := cn + cm + 4
      have hK1 : ctwK (nFn x) + 1 + 1 ≤ 5 * C * (W x + 1) := by
        have := hK_W x
        dsimp only [C]
        nlinarith
      have hm1 : mFn x + 1 ≤ C * (W x + 1) := by
        have := hcm x
        dsimp only [C]
        nlinarith
      have hmsq : (mFn x + 1) ^ 2 ≤ C ^ 2 * (W x + 1) ^ 2 :=
        (Nat.pow_le_pow_left hm1 2).trans_eq (by ring)
      have hprod : (ctwK (nFn x) + 1 + 1) * (mFn x + 1) ^ 2 ≤ 5 * C ^ 3 * (W x + 1) ^ 3 :=
        (Nat.mul_le_mul hK1 hmsq).trans_eq (by ring)
      have hw1 : ctwW p q (nFn x) ≤ C * (W x + 1) := by
        have := hW_ctw x
        dsimp only [C]
        nlinarith
      have hpow1 : W x + 1 ≤ W4 x := Nat.le_self_pow (by decide) _
      have hpow3 : (W x + 1) ^ 3 ≤ W4 x := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hC1 : 1 ≤ C ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hC2 : C ≤ C ^ 3 := Nat.le_self_pow (by decide) _
      nlinarith⟩
  have hcnt_le : (fun x => (polyHashLayerList (ctwL (nFn x)) (ctwR p q (nFn x)) (ctwK (nFn x))
      (mFn x) (fieldTable (ctwL (nFn x))) (seedFn x)).reverse.length *
      (2 * ctwW p q (nFn x) + 1)) ≼ W4 :=
    ⟨32 * (cn + 4) ^ 2, fun x => by
      simp only [List.length_reverse, length_polyHashLayerList]
      have h1 : ctwK (nFn x) + 1 ≤ 4 * (cn + 4) * (W x + 1) := by
        have := hK_W x
        nlinarith
      have h2 : 2 * ctwW p q (nFn x) + 1 ≤ 3 * (cn + 4) * (W x + 1) := by
        have := hW_ctw x
        nlinarith
      have h3 : (ctwK (nFn x) + 1) * (2 * ctwW p q (nFn x) + 1) ≤
          12 * (cn + 4) ^ 2 * (W x + 1) ^ 2 := (Nat.mul_le_mul h1 h2).trans_eq (by ring)
      have hsq : (W x + 1) ^ 2 ≤ W4 x := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      nlinarith⟩
  obtain ⟨d0, hpoly⟩ := computableInO_layerPolyTagged_box hctx hctx_sz hcnt_le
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

private example : baseDigits 3 2 5 = [1, 0, 1] := by decide

end Cslib.Circuits.Boolean.ChenTalWang
