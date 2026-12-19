/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.Spec
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.AlgorithmicListApprox
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit structural transformations and parity amplification (Chen–Tal–Wang, Lemmas 3.4 & 3.12)

This module formalizes the polynomial-time deterministic circuit transformations of
[Chen, Tal, Wang, Section 3, Lemmas 3.4 and 3.12, Appendix A.1][ChenTalWang2026] on native
`Turing.MultiTapeTM` over `IntLTFCode`:

1. **`ETHR` gates and Lemma 3.4 Item 1 (`andEthrToEthr`)**: encodes exact linear threshold gates
   `∑ w_i x_i = t` (`evalIntETHRCode`), realizes each as an `AND_2` of two `IntLTFCode`s
   (`ethrToTwoLTFs`), and collapses any `AND` of `ETHR` gates into a single `ETHR` gate via
   base-`B` Horner combination (`combineEthrWithBase`, `andEthrToEthr`) in polynomial time.
2. **Lemma 3.4 Item 2 (`thrToDorEthr`)**: converts any `IntLTFCode` on `n` inputs of weight
   bit-width `W` into a disjoint OR of `2 + W (n + 1) (n + 2)` `ETHR` gates via dyadic quotients
   `Q_b(x) = ∑ (w_i / 2^b) x_i - (t / 2^b)` (monotone threshold `Q_b ≥ 2`), with exact
   `countP = (evalIntLTFCode).toNat` and polynomial-time computability.
3. **Lemma 3.4 Item 3 (`firstPrimes`, `ethrModPrime`)**: enumerates the first `P` primes via
   Chebyshev's bound (`Nat.chebyshevPrimeBound`) in unary polynomial time, certifying that any
   unsatisfied `ETHR` gate vanishes modulo at most `W + log₂(n + 1) + 1` primes.
4. **Lemma 3.4 Item 4 (`baseDigitWeight`, `expandWeightIndices`)**: base-`B` digit expansion of
   weighted modular sums into `D` unweighted `1hotSUM` gates with at most `B - 1` wires per input
   ([ChenTalWang2026], Appendix A.1).
5. **Lemma 3.12 (`parityAmpModTwoPow`)**: computes the degree-`(2ℓ - 1)` coefficients of
   `1 - Polynomial.parityAmplifier ℓ` modulo `2 ^ ℓ` in unary polynomial time, satisfying
   `∑_{k < 2ℓ} c_k y^k ≡ y % 2 [MOD 2^ℓ]` with `c_0 = 0`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.evalIntETHRCode`, `.ethrToTwoLTFs`, `.andEthrToEthr`
* `Cslib.Circuits.Boolean.ChenTalWang.thrToDorEthr`
* `Cslib.Circuits.Boolean.ChenTalWang.firstPrimes`, `.ethrModPrime`
* `Cslib.Circuits.Boolean.ChenTalWang.baseDigitWeight`, `.expandWeightIndices`
* `Cslib.Circuits.Boolean.ChenTalWang.parityAmpModTwoPow`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.evalIntETHRCode_andEthrToEthr`,
  `.computableInPolyTime_andEthrToEthr` (Lemma 3.4, Item 1)
* `Cslib.Circuits.Boolean.ChenTalWang.countP_evalIntETHRCode_thrToDorEthr`,
  `.computableInPolyTime_thrToDorEthr` (Lemma 3.4, Item 2)
* `Cslib.Circuits.Boolean.ChenTalWang.countP_ethrModPrime_firstPrimes_false_le`,
  `.computableInPolyTime_firstPrimes` (Lemma 3.4, Item 3)
* `Cslib.Circuits.Boolean.ChenTalWang.ethrModPrime_eq_digitSum_mod` (Lemma 3.4, Item 4)
* `Cslib.Circuits.Boolean.ChenTalWang.eval_parityAmpModTwoPow_mod`,
  `.computableInPolyTime_parityAmpModTwoPow` (Lemma 3.12)

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 3, Lemmas 3.4 and 3.12, Appendix A.1][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Exact threshold (`ETHR`) gates, integer division/mod, and Lemma 3.4 Item 1 -/

/-- Equivalence between `((List.range n).map f).sum` and `∑ i ∈ Finset.range n, f i`. -/
theorem sum_map_range_eq_finset {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- Evaluate an integer-weight exact linear threshold (`ETHR`) gate code on an `n`-bit input `x`:
accepts iff `∑ i, (if x i then L.weights.getD i 0 else 0) = L.threshold`. -/
@[expose] def evalIntETHRCode (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) = L.threshold)

/-- Realize an `ETHR` gate `L` as the conjunction of two `IntLTFCode`s (`≥ t` and `≤ t`). -/
@[expose] def ethrToTwoLTFs (L : IntLTFCode) : List IntLTFCode :=
  [L, ⟨L.weights.map (-·), -L.threshold⟩]

@[simp, scoped grind =]
theorem length_ethrToTwoLTFs (L : IntLTFCode) : (ethrToTwoLTFs L).length = 2 := rfl

/-- The conjunction of the two LTFs in `ethrToTwoLTFs L` equals `evalIntETHRCode n L`. -/
theorem all_evalIntLTFCode_ethrToTwoLTFs (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    (ethrToTwoLTFs L).all (fun g => evalIntLTFCode n g x) = evalIntETHRCode n L x := by
  simp only [ethrToTwoLTFs, List.all_cons, List.all_nil, Bool.and_true, evalIntLTFCode,
    evalIntETHRCode]
  have hneg : (∑ i : Fin n, if x i then (L.weights.map (-·)).getD i.val 0 else 0) =
      -(∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i
    · simp
    · simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases L.weights[i.val]? <;> simp
  rw [hneg, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Polynomial-time computability of `ethrToTwoLTFs`. -/
@[fun_prop]
theorem computableInPolyTime_ethrToTwoLTFs :
    ComputableInPolyTime ethrToTwoLTFs encIntLTFCode (encList encIntLTFCode) := by
  have hnegW : ComputableInPolyTime (fun L : IntLTFCode => L.weights.map (-·))
      encIntLTFCode (encList encIntBin) :=
    (ComputableInPolyTime.map intBin_neg).comp (by polytime)
  have hnegT : ComputableInPolyTime (fun L : IntLTFCode => -L.threshold)
      encIntLTFCode encIntBin :=
    intBin_neg.comp (by polytime)
  have _ := hnegW
  have _ := hnegT
  unfold ethrToTwoLTFs
  polytime

/-- Polynomial-time computability of Euclidean integer division `z / (d : ℤ)` for `d : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_intBin_ediv_nat :
    ComputableInPolyTime (fun p : ℤ × ℕ => p.1 / (p.2 : ℤ))
      (encProd encIntBin encNat) encIntBin := by
  let encP := encProd encIntBin encNat
  have hz : ComputableInPolyTime (fun p : ℤ × ℕ => p.1) encP encIntBin :=
    ComputableInPolyTime.fst _ _
  have hd : ComputableInPolyTime (fun p : ℤ × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd _ _
  have ha : ComputableInPolyTime (fun p : ℤ × ℕ => p.1.natAbs) encP encNat := intBin_natAbs.comp hz
  have hq : ComputableInPolyTime (fun p : ℤ × ℕ => p.1.natAbs / p.2) encP encNat :=
    binary_div.comp (ha.prod hd)
  have hr : ComputableInPolyTime (fun p : ℤ × ℕ => p.1.natAbs % p.2) encP encNat :=
    binary_mod.comp (ha.prod hd)
  have hzero : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) encP encBool := by polytime
  have hneg : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1 < 0)) encP encBool :=
    intBin_isNeg.comp hz
  have hrem0 : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1.natAbs % p.2 = 0))
      encP encBool := by
    have _ := hr; polytime
  have hq1 : ComputableInPolyTime (fun p : ℤ × ℕ => p.1.natAbs / p.2 + 1) encP encNat :=
    binary_add.comp (hq.prod (const (encOut := encNat) 1))
  have hnegBranch := ComputableInPolyTime.ite hrem0 (intBin_neg.comp (intBin_natCast.comp hq))
    (intBin_neg.comp (intBin_natCast.comp hq1))
  have hnonzero := ComputableInPolyTime.ite hneg hnegBranch (intBin_natCast.comp hq)
  exact (ComputableInPolyTime.ite hzero (const (encOut := encIntBin) (0 : ℤ)) hnonzero).of_enc_eq
    fun ⟨z, d⟩ => congrArg encIntBin <| by
      dsimp only [Function.comp_def]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · have hd0 : d ≠ 0 := hd_pos.ne'
        cases z with
        | ofNat m =>
          have h1 : ¬ ((m : ℤ) < 0) := by omega
          simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, h1,
            Int.natAbs_natCast]
          exact (Int.natCast_ediv m d).symm
        | negSucc m =>
          have h1 : (Int.negSucc m : ℤ) < 0 := Int.negSucc_lt_zero m
          simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte, h1, decide_true,
            Int.natAbs_negSucc]
          have hdiv : Int.negSucc m / (d : ℤ) = -(((m / d : ℕ) + 1 : ℕ) : ℤ) := by
            rw [Int.negSucc_ediv _ (by exact_mod_cast hd_pos)]
            change -((m : ℤ) / (d : ℤ) + 1) = _
            rw [← Int.natCast_ediv]; push_cast; ring
          by_cases hrem : (m + 1) % d = 0
          · simp only [hrem, decide_true, ↓reduceIte]
            have hm1 : (m + 1) / d = m / d + 1 := by
              rw [Nat.succ_div, ite_eq_left (Nat.dvd_iff_mod_eq_zero.mpr hrem)]
            rw [hm1, hdiv]
          · simp only [hrem, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hm1 : (m + 1) / d = m / d := by
              rw [Nat.succ_div, ite_eq_right (mt Nat.dvd_iff_mod_eq_zero.mp hrem), Nat.add_zero]
            rw [hm1, hdiv]

/-- Polynomial-time computability of Euclidean integer remainder `z % (d : ℤ)` for `d : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_intBin_emod_nat :
    ComputableInPolyTime (fun p : ℤ × ℕ => p.1 % (p.2 : ℤ))
      (encProd encIntBin encNat) encIntBin :=
  (intBin_sub.comp ((ComputableInPolyTime.fst encIntBin encNat).prod
    (intBin_mul.comp ((intBin_natCast.comp (ComputableInPolyTime.snd encIntBin encNat)).prod
      computableInPolyTime_intBin_ediv_nat)))).of_enc_eq fun ⟨z, d⟩ => congrArg encIntBin <| by
    dsimp only [Function.comp_def]
    have := Int.emod_add_mul_ediv z (d : ℤ)
    omega

/-- Sum of absolute threshold and absolute weights on indices `< n`. -/
@[expose] def ltfAbsSum (n : ℕ) (L : IntLTFCode) : ℕ :=
  L.threshold.natAbs + ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum

/-- Maximum sign-magnitude bit-width (`natAbs.size + 1`) across threshold and weights of `L`. -/
@[expose] def ltfWeightBits (L : IntLTFCode) : ℕ :=
  max (L.threshold.natAbs.size + 1) (listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)

theorem one_le_ltfWeightBits (L : IntLTFCode) : 1 ≤ ltfWeightBits L :=
  le_trans (Nat.le_add_left 1 _) (le_max_left _ _)

/-- Every weight `L.weights.getD i 0` has `natAbs < 2 ^ ltfWeightBits L`. -/
theorem natAbs_getD_lt_two_pow_ltfWeightBits (L : IntLTFCode) (i : ℕ) :
    (L.weights.getD i 0).natAbs < 2 ^ ltfWeightBits L := by
  by_cases hi : i < L.weights.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hmem : L.weights[i] ∈ L.weights := List.getElem_mem hi
    have hsz : L.weights[i].natAbs.size + 1 ≤ ltfWeightBits L :=
      (le_listMax (f := fun w : ℤ => w.natAbs.size + 1) hmem).trans (le_max_right _ _)
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_none]
    exact Nat.two_pow_pos _

/-- The threshold `L.threshold` has `natAbs < 2 ^ ltfWeightBits L`. -/
theorem natAbs_threshold_lt_two_pow_ltfWeightBits (L : IntLTFCode) :
    L.threshold.natAbs < 2 ^ ltfWeightBits L :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
    (le_trans (Nat.le_succ _) (le_max_left _ _)))

/-- Bound on `|(∑ i, if x i then w_i else 0) - t|` by `ltfAbsSum n L`. -/
theorem natAbs_ltfMargin_le_ltfAbsSum (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    ((∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold).natAbs ≤
      ltfAbsSum n L := by
  have hsum : (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0).natAbs ≤
      ∑ i : Fin n, (L.weights.getD i.val 0).natAbs := by
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    cases x i <;> simp
  have hlist : (∑ i : Fin n, (L.weights.getD i.val 0).natAbs) =
      ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (L.weights.getD i 0).natAbs),
      sum_map_range_eq_finset]
  have hsub := Int.natAbs_sub_le
    (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) L.threshold
  unfold ltfAbsSum
  omega

/-- Base `B = 2 * max_{g ∈ gs} ltfAbsSum n g + 1` for collapsing `AND` of `ETHR` gates. -/
@[expose] def andEthrBase (n : ℕ) (gs : List IntLTFCode) : ℕ :=
  2 * listMax (ltfAbsSum n) gs + 1

/-- Horner base-`B` combination of a list of `ETHR` gates into a single `ETHR` gate on `n` bits. -/
@[expose] def combineEthrWithBase (n B : ℕ) (gs : List IntLTFCode) : IntLTFCode :=
  ⟨(List.range n).map fun i => gs.foldr (fun g acc => g.weights.getD i 0 + (B : ℤ) * acc) 0,
   gs.foldr (fun g acc => g.threshold + (B : ℤ) * acc) 0⟩

/-- **Lemma 3.4 Item 1** ([ChenTalWang2026]): collapse a conjunction of `ETHR` gates into a single
`ETHR` gate on `n` inputs. -/
@[expose] def andEthrToEthr (n : ℕ) (gs : List IntLTFCode) : IntLTFCode :=
  combineEthrWithBase n (andEthrBase n gs) gs

@[simp, scoped grind =]
theorem weights_length_combineEthrWithBase (n B : ℕ) (gs : List IntLTFCode) :
    (combineEthrWithBase n B gs).weights.length = n := by
  simp [combineEthrWithBase]

@[simp, scoped grind =]
theorem weights_length_andEthrToEthr (n : ℕ) (gs : List IntLTFCode) :
    (andEthrToEthr n gs).weights.length = n :=
  weights_length_combineEthrWithBase n _ gs

/-- Exact correctness of `combineEthrWithBase` whenever `ltfAbsSum n g < B` for all `g ∈ gs`. -/
theorem evalIntETHRCode_combineEthrWithBase (n B : ℕ) (gs : List IntLTFCode)
    (hB : ∀ g ∈ gs, ltfAbsSum n g < B) (x : Fin n → Bool) :
    evalIntETHRCode n (combineEthrWithBase n B gs) x = gs.all (fun g => evalIntETHRCode n g x) := by
  have hmargin : ∀ l : List IntLTFCode,
      (∑ i : Fin n, if x i then (combineEthrWithBase n B l).weights.getD i.val 0 else 0) -
        (combineEthrWithBase n B l).threshold =
      l.foldr (fun g acc =>
        ((∑ i : Fin n, if x i then g.weights.getD i.val 0 else 0) - g.threshold) + (B : ℤ) * acc)
        0 := by
    intro l
    induction l with
    | nil => simp [combineEthrWithBase]
    | cons g l ih =>
      have hget : ∀ i : Fin n,
          (combineEthrWithBase n B (g :: l)).weights.getD i.val 0 =
            g.weights.getD i.val 0 + (B : ℤ) * (combineEthrWithBase n B l).weights.getD i.val 0 :=
        fun i => by
          simp [combineEthrWithBase, List.getD_eq_getElem?_getD, i.isLt]
      have hsum : (∑ i : Fin n, if x i then
            (combineEthrWithBase n B (g :: l)).weights.getD i.val 0 else 0) =
          (∑ i : Fin n, if x i then g.weights.getD i.val 0 else 0) +
            (B : ℤ) * (∑ i : Fin n, if x i then
              (combineEthrWithBase n B l).weights.getD i.val 0 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases x i
        · simp
        · simp only [↓reduceIte, hget i]
      rw [hsum, show (combineEthrWithBase n B (g :: l)).threshold =
        g.threshold + (B : ℤ) * (combineEthrWithBase n B l).threshold from rfl]
      rw [List.foldr_cons, ← ih]
      ring
  have hzero : ∀ l : List IntLTFCode, (∀ g ∈ l, ltfAbsSum n g < B) →
      (l.foldr (fun g acc =>
        ((∑ i : Fin n, if x i then g.weights.getD i.val 0 else 0) - g.threshold) + (B : ℤ) * acc)
        0 = 0 ↔ l.all (fun g => evalIntETHRCode n g x) = true) := by
    intro l hl
    induction l with
    | nil => simp
    | cons g l ih =>
      rw [List.foldr_cons, List.all_cons, Bool.and_eq_true, ← ih fun h hh =>
        hl h (List.mem_cons_of_mem g hh)]
      set Δ := (∑ i : Fin n, if x i then g.weights.getD i.val 0 else 0) - g.threshold
      set R := l.foldr (fun g acc =>
        ((∑ i : Fin n, if x i then g.weights.getD i.val 0 else 0) - g.threshold) + (B : ℤ) * acc) 0
      have hΔ : Δ.natAbs < B :=
        (natAbs_ltfMargin_le_ltfAbsSum n g x).trans_lt (hl g List.mem_cons_self)
      have hBpos : (0 : ℤ) < (B : ℤ) := by omega
      constructor
      · intro heq
        have hΔ0 : Δ = 0 := by
          by_contra hne
          have h1 : (B : ℤ) ∣ Δ := ⟨-R, by linarith⟩
          have h2 : B ≤ Δ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
            (Int.natCast_dvd.mp h1)
          omega
        have hR0 : R = 0 := by
          have : (B : ℤ) * R = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hBpos.ne'
        exact ⟨by simp only [evalIntETHRCode, decide_eq_true_eq]
                  dsimp only [Δ] at hΔ0; omega, hR0⟩
      · rintro ⟨hg, hR0⟩
        simp only [evalIntETHRCode, decide_eq_true_eq] at hg
        have hΔ0 : Δ = 0 := by dsimp only [Δ]; omega
        rw [hΔ0, hR0]
        ring
  rw [Bool.eq_iff_iff, evalIntETHRCode, decide_eq_true_eq, ← sub_eq_zero, hmargin gs]
  exact hzero gs hB

/-- **Lemma 3.4 Item 1 correctness**: `andEthrToEthr n gs` computes the conjunction of `gs`. -/
theorem evalIntETHRCode_andEthrToEthr (n : ℕ) (gs : List IntLTFCode) (x : Fin n → Bool) :
    evalIntETHRCode n (andEthrToEthr n gs) x = gs.all (fun g => evalIntETHRCode n g x) :=
  evalIntETHRCode_combineEthrWithBase n (andEthrBase n gs) gs
    (fun g hg => by
      have := le_listMax (f := ltfAbsSum n) hg
      unfold andEthrBase
      omega) x

/-- Magnitude bound on weights and threshold of `combineEthrWithBase n B gs`. -/
theorem natAbs_combineEthrWithBase_le (n B : ℕ) (gs : List IntLTFCode)
    (hB : ∀ g ∈ gs, ltfAbsSum n g < B) :
    (combineEthrWithBase n B gs).threshold.natAbs ≤ B ^ gs.length ∧
    ∀ w ∈ (combineEthrWithBase n B gs).weights, w.natAbs ≤ B ^ gs.length := by
  have hfold : ∀ (l : List IntLTFCode) (f : IntLTFCode → ℤ), (∀ g ∈ l, (f g).natAbs < B) →
      (l.foldr (fun g acc => f g + (B : ℤ) * acc) 0).natAbs < B ^ l.length := by
    intro l f hf
    induction l with
    | nil => simp
    | cons g l ih =>
      rw [List.foldr_cons, List.length_cons, pow_succ']
      have h1 := hf g List.mem_cons_self
      have h2 := ih fun h hh => hf h (List.mem_cons_of_mem g hh)
      have h3 := Int.natAbs_add_le (f g) ((B : ℤ) * l.foldr (fun g acc => f g + (B : ℤ) * acc) 0)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
      nlinarith
  refine ⟨(hfold gs (fun g => g.threshold) fun g hg =>
      (Nat.le_add_right _ _).trans_lt (hB g hg)).le, fun w hw => ?_⟩
  simp only [combineEthrWithBase, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  refine (hfold gs (fun g => g.weights.getD i 0) fun g hg => ?_).le
  have hmem : (g.weights.getD i 0).natAbs ∈
      (List.range n).map fun j => (g.weights.getD j 0).natAbs :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hle : (g.weights.getD i 0).natAbs ≤ ltfAbsSum n g :=
    (List.le_sum_of_mem hmem).trans (Nat.le_add_left _ _)
  exact hle.trans_lt (hB g hg)

/-- Weight bit-width bound on `andEthrToEthr n gs`. -/
theorem ltfWeightBits_andEthrToEthr_le (n : ℕ) (gs : List IntLTFCode) :
    ltfWeightBits (andEthrToEthr n gs) ≤
      gs.length * (andEthrBase n gs).size + 2 := by
  have hB : ∀ g ∈ gs, ltfAbsSum n g < andEthrBase n gs := fun g hg => by
    have := le_listMax (f := ltfAbsSum n) hg; unfold andEthrBase; omega
  obtain ⟨ht, hw⟩ := natAbs_combineEthrWithBase_le n (andEthrBase n gs) gs hB
  have hsz : ∀ z : ℤ, z.natAbs ≤ (andEthrBase n gs) ^ gs.length →
      z.natAbs.size + 1 ≤ gs.length * (andEthrBase n gs).size + 2 := fun z hz => by
    have h1 := (Nat.size_le_size hz).trans (Nat.size_pow_le (andEthrBase n gs) gs.length)
    omega
  exact max_le (hsz _ ht) (listMax_le fun w hwm => hsz w (hw w hwm))

/-- Polynomial-time computability of `ltfAbsSum`. -/
@[fun_prop]
theorem computableInPolyTime_ltfAbsSum :
    ComputableInPolyTime (fun p : ℕ × IntLTFCode => ltfAbsSum p.1 p.2)
      (encProd encUnary encIntLTFCode) encNat := by
  let encP := encProd encUnary encIntLTFCode
  have hrange : ComputableInPolyTime (fun p : ℕ × IntLTFCode => List.range p.1)
      encP (encList encNat) :=
    ((ComputableInPolyTime.map unary_to_binary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp)
  have hget : ComputableInPolyTime
      (fun q : (ℕ × IntLTFCode) × ℕ => (q.1.2.weights.getD q.2 0).natAbs)
      (encProd encP encNat) encNat := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × ℕ => q.1.2.weights.getD q.2 0)
        (encProd encP encNat) encIntBin := by
      simpa only [List.getD_eq_getElem?_getD] using
        optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin)
          (by polytime) (ComputableInPolyTime.snd encP encNat))
          (const (encOut := encIntBin) (0 : ℤ))
    exact intBin_natAbs.comp h1
  have hmap := ComputableInPolyTime.mapWithInput (encIn := encP)
    (f := fun p i => (p.2.weights.getD i 0).natAbs) hrange hget
  have hsum : ComputableInPolyTime
      (fun p : ℕ × IntLTFCode => ((List.range p.1).map fun i => (p.2.weights.getD i 0).natAbs).sum)
      encP encNat := binary_sum.comp hmap
  have hthr : ComputableInPolyTime (fun p : ℕ × IntLTFCode => p.2.threshold.natAbs) encP encNat :=
    intBin_natAbs.comp (by polytime)
  exact (binary_add.comp (hthr.prod hsum)).of_enc_eq fun _ => rfl

/-- Binary-tape encoding for an arity paired with a list of integer-weight threshold gates. -/
abbrev encArityIntLTFList : (ℕ × List IntLTFCode) ↪ List Bool :=
  encProd encUnary (encList encIntLTFCode)

/-- Exponential encoded-length upper bound on `ltfAbsSum n g` for any `g` in a list of gates. -/
theorem ltfAbsSum_lt_two_pow_enc (n : ℕ) (gs : List IntLTFCode) {g : IntLTFCode} (hg : g ∈ gs) :
    ltfAbsSum n g < 2 ^ (encArityIntLTFList (n, gs)).length := by
  have hlen_g := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) gs g hg
  have hlen_in : n + (encIntLTFCode g).length ≤
      (encProd encUnary (encList encIntLTFCode) (n, gs)).length := by
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hgw : (encList encIntBin g.weights).length ≤ (encIntLTFCode g).length ∧
      (encIntBin g.threshold).length ≤ (encIntLTFCode g).length := by
    rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]
    dsimp only; omega
  have hlt_thr : g.threshold.natAbs < 2 ^ (encIntLTFCode g).length := by
    have h1 := hgw.2; rw [length_encIntBin] at h1
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt_w : ∀ j < n, (g.weights.getD j 0).natAbs < 2 ^ (encIntLTFCode g).length := by
    intro j _
    by_cases hj : j < g.weights.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
        (encL := encList encIntBin) g.weights _ (List.getElem_mem hj)
      rw [length_encIntBin] at h1
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        Option.getD_none]
      exact Nat.two_pow_pos _
  have hs : ((List.range n).map fun j => (g.weights.getD j 0).natAbs).sum ≤
      n * 2 ^ (encIntLTFCode g).length := calc
    _ ≤ ((List.range n).map fun _ => 2 ^ (encIntLTFCode g).length).sum :=
          List.sum_le_sum fun j hj => (hlt_w j (List.mem_range.mp hj)).le
    _ = _ := by rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  have hp1 : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt n.lt_two_pow_self
  have hlt : ltfAbsSum n g < (n + 1) * 2 ^ (encIntLTFCode g).length := by
    unfold ltfAbsSum; nlinarith
  exact hlt.trans_le ((Nat.mul_le_mul_right _ hp1).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hlen_in))

/-- Binary bit-length bound on `andEthrBase n gs`. -/
theorem size_andEthrBase_le (n : ℕ) (gs : List IntLTFCode) :
    (andEthrBase n gs).size ≤ (encArityIntLTFList (n, gs)).length + 2 := by
  have hmax : listMax (ltfAbsSum n) gs <
      2 ^ (encArityIntLTFList (n, gs)).length := by
    have hlt : ∀ l : List IntLTFCode, (∀ g ∈ l, ltfAbsSum n g <
        2 ^ (encArityIntLTFList (n, gs)).length) →
        listMax (ltfAbsSum n) l <
          2 ^ (encArityIntLTFList (n, gs)).length := by
      intro l
      induction l with
      | nil => intro _; exact Nat.two_pow_pos _
      | cons g l ih =>
        intro hl
        exact max_lt (hl g List.mem_cons_self) (ih fun h hh => hl h (List.mem_cons_of_mem g hh))
    exact hlt gs fun g hg => ltfAbsSum_lt_two_pow_enc n gs hg
  exact Nat.size_le.mpr (by unfold andEthrBase; rw [pow_succ, pow_succ]; omega)

/-- Polynomial-time computability of `andEthrBase`. -/
@[fun_prop]
theorem computableInPolyTime_andEthrBase :
    ComputableInPolyTime (fun p : ℕ × List IntLTFCode => andEthrBase p.1 p.2)
      encArityIntLTFList encNat := by
  let encIn := encProd encUnary (encList encIntLTFCode)
  have hms := ComputableInPolyTime.mapWithInput (encIn := encIn)
    (f := fun p g => ltfAbsSum p.1 g) (ComputableInPolyTime.snd _ _)
    (computableInPolyTime_ltfAbsSum.comp
      ((by polytime : ComputableInPolyTime _ (encProd encIn encIntLTFCode) encUnary).prod
        (ComputableInPolyTime.snd encIn encIntLTFCode)))
  have hmax : ComputableInPolyTime (fun p : ℕ × List IntLTFCode => listMax (ltfAbsSum p.1) p.2)
      encIn encNat := by
    have hmaxStep : ComputableInPolyTime (fun q : (Unit × ℕ) × ℕ => max q.1.2 q.2)
        (encProd (encProd encUnit encNat) encNat) encNat := by
      have ha : ComputableInPolyTime (fun q : (Unit × ℕ) × ℕ => q.1.2)
          (encProd (encProd encUnit encNat) encNat) encNat :=
        (ComputableInPolyTime.snd encUnit encNat).comp (ComputableInPolyTime.fst _ _)
      have hb : ComputableInPolyTime (fun q : (Unit × ℕ) × ℕ => q.2)
          (encProd (encProd encUnit encNat) encNat) encNat :=
        ComputableInPolyTime.snd _ _
      exact (ComputableInPolyTime.ite (binary_le.comp (ha.prod hb)) hb ha).of_enc_eq fun q =>
        congrArg encNat (by by_cases h : q.1.2 ≤ q.2 <;> simp [h, le_of_not_ge])
    refine (ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
      (par := fun _ : ℕ × List IntLTFCode => ())
      (list := fun p => p.2.map (ltfAbsSum p.1)) (init := fun _ => 0)
      (step := fun _ acc a => max acc a) (const ()) hms (const (encOut := encNat) 0)
      hmaxStep (B := fun p => (encIn p).length)
      (PolyBounded.of_forall_le 1 1 fun p => by simp) fun p i _ => ?_).of_enc_eq fun p =>
        congrArg encNat ?_
    · have hle : ∀ (l : List ℕ) (acc : ℕ), acc.size ≤ (encIn p).length →
          (∀ a ∈ l, a.size ≤ (encIn p).length) → (l.foldl max acc).size ≤ (encIn p).length := by
        intro l
        induction l with
        | nil => intro acc hacc _; exact hacc
        | cons a l ih =>
          intro acc hacc hl
          refine ih (max acc a) ?_ fun b hb => hl b (List.mem_cons_of_mem a hb)
          rcases le_total acc a with h | h
          · rw [max_eq_right h]; exact hl a List.mem_cons_self
          · rw [max_eq_left h]; exact hacc
      rw [length_encNat_eq_size]
      refine hle _ 0 (by simp) fun a ha => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
      exact Nat.size_le.mpr (ltfAbsSum_lt_two_pow_enc p.1 p.2 hg)
    · have hfl : ∀ (l : List IntLTFCode) (acc : ℕ),
          (l.map (ltfAbsSum p.1)).foldl max acc = max acc (listMax (ltfAbsSum p.1) l) := by
        intro l
        induction l with
        | nil => intro acc; simp [listMax]
        | cons g l ih => intro acc; simp [listMax, ih, max_assoc]
      simpa using (hfl p.2 0).symm
  exact (binary_add.comp ((binary_mul.comp ((const (encOut := encNat) 2).prod hmax)).prod
    (const (encOut := encNat) 1))).of_enc_eq fun _ => rfl

/-- Generic polynomial-time Horner fold in base `andEthrBase` for bounded gate-wise integer
entries. -/
theorem computableInPolyTime_hornerEthr {α : Type} {encA : α ↪ List Bool}
    (proj : α → ℕ × List IntLTFCode)
    (hproj : ComputableInPolyTime proj encA encArityIntLTFList)
    (val : α → IntLTFCode → ℤ)
    (hval : ComputableInPolyTime (fun q : α × IntLTFCode => val q.1 q.2)
      (encProd encA encIntLTFCode) encIntBin)
    (hval_lt : ∀ a, ∀ g ∈ (proj a).2, (val a g).natAbs < andEthrBase (proj a).1 (proj a).2) :
    ComputableInPolyTime (fun a => (proj a).2.foldr
      (fun g acc => val a g + (andEthrBase (proj a).1 (proj a).2 : ℤ) * acc) 0)
      encA encIntBin := by
  let encIn := encProd encUnary (encList encIntLTFCode)
  have hrev : ComputableInPolyTime (fun a => (proj a).2.reverse) encA (encList encIntLTFCode) :=
    ComputableInPolyTime.listReverseWithInput ((ComputableInPolyTime.snd _ _).comp hproj)
  have hstep : ComputableInPolyTime
      (fun q : (α × ℤ) × IntLTFCode =>
        val q.1.1 q.2 + (andEthrBase (proj q.1.1).1 (proj q.1.1).2 : ℤ) * q.1.2)
      (encProd (encProd encA encIntBin) encIntLTFCode) encIntBin :=
    (intBin_add.comp
      ((hval.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))).prod
       (intBin_mul.comp
         ((intBin_natCast.comp (computableInPolyTime_andEthrBase.comp (hproj.comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))))).of_enc_eq
      fun _ => rfl
  obtain ⟨cP, dP, hcP⟩ := hproj.polyBounded_length.exists_le
  refine (ComputableInPolyTime.foldlWith (encA := encIntLTFCode) (encL := encList encIntLTFCode)
    (par := id) (list := fun a => (proj a).2.reverse) (init := fun _ => (0 : ℤ))
    (step := fun a acc g => val a g + (andEthrBase (proj a).1 (proj a).2 : ℤ) * acc)
    id' hrev (const (encOut := encIntBin) (0 : ℤ)) hstep
    (B := fun a => (proj a).2.length * ((encIn (proj a)).length + 2) + 2)
    (PolyBounded.of_forall_le ((cP + 2) ^ 2 + 2) (2 * dP) fun a => by
      have hlen : (proj a).2.length ≤ (encIn (proj a)).length := by
        have h1 := SizedListEncoding.length_le (encA := encIntLTFCode)
          (encL := encList encIntLTFCode) (proj a).2
        dsimp only [encIn]; simp only [length_encProd]; omega
      have hpow : (((encA a).length + 1) ^ dP) ^ 2 = ((encA a).length + 1) ^ (2 * dP) := by
        rw [← pow_mul, Nat.mul_comm]
      have hp1 : 1 ≤ ((encA a).length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2 : (encIn (proj a)).length + 2 ≤ (cP + 2) * ((encA a).length + 1) ^ dP := by
        nlinarith [hcP a]
      nlinarith)
    fun a i _ => by
      have hsub : ∀ l : List IntLTFCode,
          (∀ g ∈ l, (val a g).natAbs < andEthrBase (proj a).1 (proj a).2) →
          (l.foldl (fun acc g =>
            val a g + (andEthrBase (proj a).1 (proj a).2 : ℤ) * acc) 0).natAbs <
            (andEthrBase (proj a).1 (proj a).2) ^ l.length := by
        intro l hl
        induction l using List.reverseRecOn with
        | nil => simp
        | append_singleton l g ih =>
          rw [List.foldl_concat, List.length_append, List.length_singleton, pow_succ']
          have h1 := hl g (by simp)
          have h2 := ih fun h hh => hl h (by simp [hh])
          have h3 := Int.natAbs_add_le (val a g)
            ((andEthrBase (proj a).1 (proj a).2 : ℤ) *
              l.foldl (fun acc g => val a g + (andEthrBase (proj a).1 (proj a).2 : ℤ) * acc) 0)
          rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
          nlinarith
      rw [length_encIntBin]
      have hbd := (hsub ((proj a).2.reverse.take i) fun g hg =>
        hval_lt a g (List.mem_reverse.mp (List.mem_of_mem_take hg))).le
      have hsz := (Nat.size_le_size hbd).trans (Nat.size_pow_le _ _)
      have htl : ((proj a).2.reverse.take i).length ≤ (proj a).2.length := by
        rw [List.length_take, List.length_reverse]; exact Nat.min_le_right _ _
      have hBsz : (andEthrBase (proj a).1 (proj a).2).size ≤ (encIn (proj a)).length + 2 :=
        size_andEthrBase_le (proj a).1 (proj a).2
      have hmul := Nat.mul_le_mul htl hBsz
      dsimp only [id]
      omega).of_enc_eq fun a => congrArg encIntBin (by rw [← List.foldl_reverse]; rfl)

/-- Polynomial-time computability of `andEthrToEthr` (Lemma 3.4 Item 1). -/
@[fun_prop]
theorem computableInPolyTime_andEthrToEthr :
    ComputableInPolyTime (fun p : ℕ × List IntLTFCode => andEthrToEthr p.1 p.2)
      encArityIntLTFList encIntLTFCode := by
  let encIn := encProd encUnary (encList encIntLTFCode)
  have hthr0 := computableInPolyTime_hornerEthr id id' (fun _ g => g.threshold) (by polytime)
    fun p g hg => by
      have h1 : g.threshold.natAbs ≤ ltfAbsSum p.1 g := Nat.le_add_right _ _
      have h2 := le_listMax (f := ltfAbsSum p.1) hg
      dsimp only [id] at h2 ⊢; unfold andEthrBase; omega
  have hthr : ComputableInPolyTime
      (fun p : ℕ × List IntLTFCode => (andEthrToEthr p.1 p.2).threshold) encIn encIntBin :=
    hthr0.of_enc_eq fun _ => rfl
  have hrange : ComputableInPolyTime (fun p : ℕ × List IntLTFCode => List.range p.1)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)
  have hget : ComputableInPolyTime
      (fun r : ((ℕ × List IntLTFCode) × ℕ) × IntLTFCode =>
        if r.1.2 < r.1.1.1 then r.2.weights.getD r.1.2 0 else 0)
      (encProd (encProd encIn encUnary) encIntLTFCode) encIntBin := by
    have hcond : ComputableInPolyTime
        (fun r : ((ℕ × List IntLTFCode) × ℕ) × IntLTFCode => decide (r.1.2 < r.1.1.1))
        (encProd (encProd encIn encUnary) encIntLTFCode) encBool :=
      unary_lt.comp ((by polytime : ComputableInPolyTime _ _ encUnary).prod
        (by polytime : ComputableInPolyTime _ _ encUnary))
    have hthen : ComputableInPolyTime
        (fun r : ((ℕ × List IntLTFCode) × ℕ) × IntLTFCode => r.2.weights.getD r.1.2 0)
        (encProd (encProd encIn encUnary) encIntLTFCode) encIntBin :=
      ComputableInPolyTime.listGetDWithInput (by polytime)
        (by polytime : ComputableInPolyTime _ _ encUnary) (0 : ℤ)
    exact (ComputableInPolyTime.ite hcond hthen (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq
      fun r => congrArg encIntBin (by by_cases h : r.1.2 < r.1.1.1 <;> simp [h])
  have hw_i := computableInPolyTime_hornerEthr (fun q : (ℕ × List IntLTFCode) × ℕ => q.1)
    (ComputableInPolyTime.fst encIn encUnary)
    (fun q g => if q.2 < q.1.1 then g.weights.getD q.2 0 else 0) hget fun q g hg => by
      split_ifs with hi
      · have hmem : (g.weights.getD q.2 0).natAbs ∈
            (List.range q.1.1).map fun j => (g.weights.getD j 0).natAbs :=
          List.mem_map.mpr ⟨q.2, List.mem_range.mpr hi, rfl⟩
        have h1 : (g.weights.getD q.2 0).natAbs ≤ ltfAbsSum q.1.1 g :=
          (List.le_sum_of_mem hmem).trans (Nat.le_add_left _ _)
        have h2 := le_listMax (f := ltfAbsSum q.1.1) hg
        unfold andEthrBase; omega
      · unfold andEthrBase; simp
  have hwts : ComputableInPolyTime
      (fun p : ℕ × List IntLTFCode => (andEthrToEthr p.1 p.2).weights)
      encIn (encList encIntBin) :=
    (ComputableInPolyTime.mapWithInput (encIn := encIn)
      (f := fun p i => p.2.foldr (fun g acc =>
        (if i < p.1 then g.weights.getD i 0 else 0) + (andEthrBase p.1 p.2 : ℤ) * acc) 0)
      hrange hw_i).of_enc_eq fun p =>
      congrArg (encList encIntBin) (by
        unfold andEthrToEthr combineEthrWithBase
        refine List.map_congr_left fun i hi => ?_
        have him : i < p.1 := List.mem_range.mp hi
        simp [him])
  have _ := hwts; have _ := hthr
  exact (ComputableInPolyTime.of_enc_eq (f := fun p : ℕ × List IntLTFCode =>
    (⟨(andEthrToEthr p.1 p.2).weights, (andEthrToEthr p.1 p.2).threshold⟩ : IntLTFCode))
    (by polytime) fun _ => rfl)

/-! ### 2. Lemma 3.4 Item 2: `THR ⊆ DOR ∘ ETHR` (`thrToDorEthr`) -/

/-- Dyadic quotient of an `IntLTFCode`: divides weights and threshold by `2 ^ b` (`Int.ediv`). -/
@[expose] def dyadicQuotLTF (L : IntLTFCode) (b : ℕ) : IntLTFCode :=
  ⟨L.weights.map fun w => w / (2 : ℤ) ^ b, L.threshold / (2 : ℤ) ^ b⟩

/-- Shift the threshold of an `ETHR` gate by `δ`: tests `∑ w_i x_i - t = δ`. -/
@[expose] def ethrShiftThr (L : IntLTFCode) (δ : ℤ) : IntLTFCode :=
  ⟨L.weights, L.threshold + δ⟩

/-- **Lemma 3.4 Item 2** ([ChenTalWang2026]): convert an `IntLTFCode` on `n` inputs into a
disjoint OR of `2 + ltfWeightBits L * (n + 1) * (n + 2)` `ETHR` gates via dyadic quotients. -/
@[expose] def thrToDorEthr (n : ℕ) (L : IntLTFCode) : List IntLTFCode :=
  [ethrShiftThr L 0, ethrShiftThr L 1] ++
  (List.range (ltfWeightBits L)).flatMap fun b : ℕ =>
    let Lb := dyadicQuotLTF L b
    let Lb1 := dyadicQuotLTF L (b + 1)
    (List.range (n + 1)).flatMap fun uOff : ℕ =>
      (List.range (n + 2)).map fun vOff : ℕ =>
        andEthrToEthr n
          [ethrShiftThr Lb ((uOff : ℤ) + 2), ethrShiftThr Lb1 ((vOff : ℤ) - (n : ℤ))]

@[simp, scoped grind =]
theorem length_thrToDorEthr (n : ℕ) (L : IntLTFCode) :
    (thrToDorEthr n L).length = 2 + ltfWeightBits L * ((n + 1) * (n + 2)) := by
  simp [thrToDorEthr, List.length_flatMap, List.map_const', List.sum_replicate]; omega

/-- Dyadic-quotient margin `Q_b(x) = ∑ (w_i / 2^b) x_i - (t / 2^b)` of `L` at shift `b`. -/
@[expose] def dyadicQuotMargin (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) (b : ℕ) : ℤ :=
  (∑ i : Fin n, if x i then (dyadicQuotLTF L b).weights.getD i.val 0 else 0) -
    (dyadicQuotLTF L b).threshold

/-- Dyadic-quotient step bounds (`-1 ≤ Q_b - 2 Q_{b+1} ≤ n`) and terminal bound (`Q_W ≤ 1`). -/
theorem dyadicQuotMargin_bounds (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    (∀ b, -1 ≤ dyadicQuotMargin n L x b - 2 * dyadicQuotMargin n L x (b + 1) ∧
      dyadicQuotMargin n L x b - 2 * dyadicQuotMargin n L x (b + 1) ≤ (n : ℤ)) ∧
    dyadicQuotMargin n L x (ltfWeightBits L) ≤ 1 := by
  constructor
  · intro b
    have hdiv : ∀ z : ℤ, z / (2 : ℤ) ^ (b + 1) = (z / (2 : ℤ) ^ b) / 2 := fun z => by
      have h2b : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
      have h2b1 : (0 : ℤ) < (2 : ℤ) ^ (b + 1) := by positivity
      have h1 := Int.emod_add_mul_ediv z ((2 : ℤ) ^ b)
      have h1lo := Int.emod_nonneg z h2b.ne'
      have h1hi := Int.emod_lt_of_pos z h2b
      have h2 := Int.emod_add_mul_ediv (z / (2 : ℤ) ^ b) 2
      have h2lo := Int.emod_nonneg (z / (2 : ℤ) ^ b) (by decide : (2 : ℤ) ≠ 0)
      have h2hi := Int.emod_lt_of_pos (z / (2 : ℤ) ^ b) (by decide : (0 : ℤ) < 2)
      have hpow : (2 : ℤ) ^ (b + 1) = (2 : ℤ) ^ b * 2 := pow_succ _ _
      have hge : (z / (2 : ℤ) ^ b) / 2 ≤ z / (2 : ℤ) ^ (b + 1) :=
        (Int.le_ediv_iff_mul_le h2b1).mpr (by rw [hpow]; nlinarith)
      have hlt : z / (2 : ℤ) ^ (b + 1) < (z / (2 : ℤ) ^ b) / 2 + 1 :=
        (Int.ediv_lt_iff_lt_mul h2b1).mpr (by rw [hpow]; nlinarith)
      omega
    have hmod_ge : ∀ z : ℤ, 0 ≤ z / (2 : ℤ) ^ b - 2 * (z / (2 : ℤ) ^ (b + 1)) := fun z => by
      rw [hdiv]; have := Int.emod_add_mul_ediv (z / (2 : ℤ) ^ b) 2
      have := Int.emod_nonneg (z / (2 : ℤ) ^ b) (by decide : (2 : ℤ) ≠ 0); omega
    have hmod_le : ∀ z : ℤ, z / (2 : ℤ) ^ b - 2 * (z / (2 : ℤ) ^ (b + 1)) ≤ 1 := fun z => by
      rw [hdiv]; have := Int.emod_add_mul_ediv (z / (2 : ℤ) ^ b) 2
      have := Int.emod_lt_of_pos (z / (2 : ℤ) ^ b) (by decide : (0 : ℤ) < 2); omega
    have hget : ∀ (k : ℕ) (i : Fin n),
        (dyadicQuotLTF L k).weights.getD i.val 0 = (L.weights.getD i.val 0) / (2 : ℤ) ^ k :=
      fun k i => by
        simp only [dyadicQuotLTF, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases L.weights[i.val]? <;> simp
    have hdiff : dyadicQuotMargin n L x b - 2 * dyadicQuotMargin n L x (b + 1) =
        (∑ i : Fin n, if x i then
            (L.weights.getD i.val 0) / (2 : ℤ) ^ b -
              2 * ((L.weights.getD i.val 0) / (2 : ℤ) ^ (b + 1))
          else 0) - (L.threshold / (2 : ℤ) ^ b - 2 * (L.threshold / (2 : ℤ) ^ (b + 1))) := by
      have hterm : ∀ i : Fin n,
          (if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ b else 0) -
          2 * (if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ (b + 1) else 0) =
          if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ b -
            2 * (L.weights.getD i.val 0 / (2 : ℤ) ^ (b + 1)) else 0 := fun i => by
        cases x i <;> simp
      have hsum_sub :
          (∑ i : Fin n, if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ b else 0) -
          2 * (∑ i : Fin n, if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ (b + 1) else 0) =
          ∑ i : Fin n, if x i then L.weights.getD i.val 0 / (2 : ℤ) ^ b -
            2 * (L.weights.getD i.val 0 / (2 : ℤ) ^ (b + 1)) else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => hterm i
      simp only [dyadicQuotMargin, hget]
      change _ - L.threshold / (2 : ℤ) ^ b - 2 * (_ - L.threshold / (2 : ℤ) ^ (b + 1)) = _
      linarith
    have hs_ge : 0 ≤ ∑ i : Fin n, if x i then
        (L.weights.getD i.val 0) / (2 : ℤ) ^ b - 2 * ((L.weights.getD i.val 0) / (2 : ℤ) ^ (b + 1))
      else 0 := Finset.sum_nonneg fun i _ => by
      cases x i
      · simp
      · simpa only [↓reduceIte] using hmod_ge (L.weights.getD i.val 0)
    have hs_le : (∑ i : Fin n, if x i then
        (L.weights.getD i.val 0) / (2 : ℤ) ^ b - 2 * ((L.weights.getD i.val 0) / (2 : ℤ) ^ (b + 1))
      else 0) ≤ (n : ℤ) := calc
      _ ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ => by cases x i <;> simp [hmod_le]
      _ = (n : ℤ) := by simp
    have ht1 := hmod_ge L.threshold; have ht2 := hmod_le L.threshold
    omega
  · have hdiv_le : ∀ z : ℤ, z.natAbs < 2 ^ ltfWeightBits L →
        -1 ≤ z / (2 : ℤ) ^ ltfWeightBits L ∧ z / (2 : ℤ) ^ ltfWeightBits L ≤ 0 := fun z hz => by
      have h2p : (0 : ℤ) < (2 : ℤ) ^ ltfWeightBits L := by positivity
      have hzZ : -((2 : ℤ) ^ ltfWeightBits L) < z ∧ z < (2 : ℤ) ^ ltfWeightBits L :=
        abs_lt.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast hz)
      exact ⟨(Int.le_ediv_iff_mul_le h2p).mpr (by linarith),
        Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul h2p).mpr (by linarith))⟩
    have hs0 : (∑ i : Fin n,
        if x i then (dyadicQuotLTF L (ltfWeightBits L)).weights.getD i.val 0 else 0) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by
        cases x i
        · simp
        · simp only [↓reduceIte, dyadicQuotLTF, List.getD_eq_getElem?_getD, List.getElem?_map]
          have h1 := (hdiv_le (L.weights.getD i.val 0)
            (natAbs_getD_lt_two_pow_ltfWeightBits L i.val)).2
          cases h : L.weights[i.val]? with
          | none => simp
          | some v =>
            simp only [List.getD_eq_getElem?_getD, h, Option.getD_some] at h1
            simpa using h1
    have ht1 := (hdiv_le L.threshold (natAbs_threshold_lt_two_pow_ltfWeightBits L)).1
    dsimp only [dyadicQuotMargin, dyadicQuotLTF] at *; omega

/-- Single-bit-level block count for `thrToDorEthr`: equals `1` iff `2 ≤ Q_b` and `Q_{b+1} ≤ 1`. -/
theorem countP_thrToDorEthr_block (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) (b : ℕ) :
    (((List.range (n + 1)).flatMap fun uOff : ℕ =>
      (List.range (n + 2)).map fun vOff : ℕ =>
        andEthrToEthr n
          [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))]).countP
      fun g => evalIntETHRCode n g x) =
    if 2 ≤ dyadicQuotMargin n L x b ∧ dyadicQuotMargin n L x (b + 1) ≤ 1 then 1 else 0 := by
  let Q := dyadicQuotMargin n L x
  have hQstep := (dyadicQuotMargin_bounds n L x).1 b
  have hev : ∀ uOff vOff : ℕ,
      evalIntETHRCode n (andEthrToEthr n
        [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
         ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))]) x =
      (decide (Q b = (uOff : ℤ) + 2) && decide (Q (b + 1) = (vOff : ℤ) - (n : ℤ))) := by
    intro uOff vOff
    rw [evalIntETHRCode_andEthrToEthr]
    simp only [List.all_cons, List.all_nil, Bool.and_true, evalIntETHRCode, ethrShiftThr]
    congr 1 <;> rw [decide_eq_decide] <;> dsimp only [Q, dyadicQuotMargin] <;> omega
  rw [List.countP_flatMap]
  have hmap : ∀ uOff : ℕ,
      (((List.range (n + 2)).map fun vOff : ℕ =>
        andEthrToEthr n
          [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))]).countP
        fun g => evalIntETHRCode n g x) =
      (List.range (n + 2)).countP fun vOff : ℕ =>
        decide (Q b = (uOff : ℤ) + 2) && decide (Q (b + 1) = (vOff : ℤ) - (n : ℤ)) := fun uOff => by
    rw [List.countP_map]; simp only [Function.comp_def, hev]
  simp_rw [Function.comp_def, hmap]
  have hv_sum : ∀ uOff : ℕ,
      ((List.range (n + 2)).countP fun vOff : ℕ =>
        decide (Q b = (uOff : ℤ) + 2) && decide (Q (b + 1) = (vOff : ℤ) - (n : ℤ))) =
      if Q b = (uOff : ℤ) + 2 ∧ -(n : ℤ) ≤ Q (b + 1) ∧ Q (b + 1) ≤ 1 then 1 else 0 := by
    intro uOff
    by_cases hu : Q b = (uOff : ℤ) + 2
    · simp only [hu, decide_true, Bool.true_and, true_and]
      by_cases hv : -(n : ℤ) ≤ Q (b + 1) ∧ Q (b + 1) ≤ 1
      · rw [ite_eq_left hv]
        set v0 := (Q (b + 1) + (n : ℤ)).toNat
        have hv0_lt : v0 < n + 2 := by omega
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        have hset : ((List.range (n + 2)).filter fun vOff : ℕ =>
            decide (Q (b + 1) = (vOff : ℤ) - (n : ℤ))).toFinset = {v0} := by
          ext j; simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
            decide_eq_true_eq, Finset.mem_singleton]
          constructor <;> intro h <;> omega
        rw [hset, Finset.card_singleton]
      · rw [ite_eq_right hv, List.countP_eq_zero]
        intro j hj; rw [List.mem_range] at hj; simp only [decide_eq_true_eq]; omega
    · simp only [hu, decide_false, Bool.false_and, false_and, ↓reduceIte, List.countP_eq_zero]
      intro _ _; decide
  simp_rw [hv_sum]
  by_cases hcond : 2 ≤ Q b ∧ Q (b + 1) ≤ 1
  · rw [ite_eq_left hcond]
    have hQb : -1 ≤ Q b - 2 * Q (b + 1) ∧ Q b - 2 * Q (b + 1) ≤ (n : ℤ) := hQstep
    have hv_rng : -(n : ℤ) ≤ Q (b + 1) ∧ Q (b + 1) ≤ 1 := ⟨by omega, hcond.2⟩
    set u0 := (Q b - 2).toNat
    have hu0_lt : u0 < n + 1 := by omega
    rw [sum_map_range_eq_finset, Finset.sum_eq_single u0]
    · simp [u0, hv_rng]; omega
    · intro j _ hne; simp [show Q b ≠ (j : ℤ) + 2 by omega]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hu0_lt)).elim
  · rw [ite_eq_right hcond, List.sum_eq_zero]
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    split_ifs with hc
    · exfalso; exact hcond ⟨by omega, hc.2.2⟩
    · rfl

/-- **Lemma 3.4 Item 2 exactness & disjointness**: on every `x ∈ {0, 1}^n`, the number of accepting
`ETHR` gates in `thrToDorEthr n L` equals `(evalIntLTFCode n L x).toNat` (at most one accepts). -/
theorem countP_evalIntETHRCode_thrToDorEthr (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    ((thrToDorEthr n L).countP fun g => evalIntETHRCode n g x) =
      (evalIntLTFCode n L x).toNat := by
  let Q := dyadicQuotMargin n L x
  obtain ⟨hQstep, hQW⟩ := dyadicQuotMargin_bounds n L x
  have hQ0 : Q 0 = (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold := by
    simp only [Q, dyadicQuotMargin, dyadicQuotLTF, pow_zero, Int.ediv_one, List.map_id']
  have hmono_le : ∀ {a b}, a ≤ b → 2 ≤ Q b → 2 ≤ Q a := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @step k _ ih =>
      exact fun h => ih (by
        dsimp only [Q] at h ⊢; rw [Nat.succ_eq_add_one] at h; have := (hQstep k).1; omega)
  rw [thrToDorEthr, List.countP_append, List.countP_flatMap]
  have hblk : ((List.range (ltfWeightBits L)).map fun b : ℕ =>
      (((List.range (n + 1)).flatMap fun uOff : ℕ =>
        (List.range (n + 2)).map fun vOff : ℕ =>
          andEthrToEthr n
            [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
             ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))]).countP
        fun g => evalIntETHRCode n g x)).sum =
      ∑ b ∈ Finset.range (ltfWeightBits L), if 2 ≤ Q b ∧ Q (b + 1) ≤ 1 then 1 else 0 := by
    rw [← sum_map_range_eq_finset]
    congr 1; exact List.map_congr_left fun b _ => countP_thrToDorEthr_block n L x b
  simp only [Function.comp_def]
  rw [hblk]
  have hhead : ([ethrShiftThr L 0, ethrShiftThr L 1].countP fun g => evalIntETHRCode n g x) =
      (if Q 0 = 0 then 1 else 0) + (if Q 0 = 1 then 1 else 0) := by
    simp only [List.countP_cons, List.countP_nil, evalIntETHRCode, ethrShiftThr, zero_add,
      add_zero, decide_eq_true_eq]
    rw [add_comm]
    congr 1
    · exact if_congr (by omega) rfl rfl
    · exact if_congr (by omega) rfl rfl
  have hdec : (evalIntLTFCode n L x).toNat = if 0 ≤ Q 0 then 1 else 0 := by
    rw [evalIntLTFCode]
    by_cases h : L.threshold ≤ ∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0
    · simp only [h, decide_true, Bool.toNat_true, show 0 ≤ Q 0 by omega, ↓reduceIte]
    · simp only [h, decide_false, Bool.toNat_false, show ¬ 0 ≤ Q 0 by omega, ↓reduceIte]
  rw [hhead, hdec]
  by_cases h0 : Q 0 < 0
  · have hzero : ∑ b ∈ Finset.range (ltfWeightBits L),
        (if 2 ≤ Q b ∧ Q (b + 1) ≤ 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        split_ifs with hc
        · exfalso; have := hmono_le (Nat.zero_le b) hc.1; omega
        · rfl
    rw [hzero]; simp [not_le.mpr h0, show Q 0 ≠ 0 by omega, show Q 0 ≠ 1 by omega]
  · push Not at h0
    simp only [h0, ↓reduceIte]
    by_cases h01 : Q 0 = 0 ∨ Q 0 = 1
    · have hzero : ∑ b ∈ Finset.range (ltfWeightBits L),
          (if 2 ≤ Q b ∧ Q (b + 1) ≤ 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          split_ifs with hc
          · exfalso; have := hmono_le (Nat.zero_le b) hc.1; omega
          · rfl
      rw [hzero]; rcases h01 with h | h <;> simp [h]
    · have hex : ∃ b < ltfWeightBits L, 2 ≤ Q b ∧ Q (b + 1) ≤ 1 := by
        by_contra hall; push Not at hall
        have hall2 : ∀ k ≤ ltfWeightBits L, 2 ≤ Q k := by
          intro k
          induction k with
          | zero => intro _; omega
          | succ k ih => intro hk; have := hall k (by omega) (ih (by omega)); omega
        have := hall2 (ltfWeightBits L) le_rfl
        have hQW' : Q (ltfWeightBits L) ≤ 1 := hQW
        omega
      obtain ⟨b0, hb0_lt, hb0_ge, hb0_le⟩ := hex
      have huniq : ∀ b < ltfWeightBits L, b ≠ b0 → ¬ (2 ≤ Q b ∧ Q (b + 1) ≤ 1) := by
        intro b _ hne ⟨hge, hle⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmono_le (show b + 1 ≤ b0 by omega) hb0_ge; omega
        · have := hmono_le (show b0 + 1 ≤ b by omega) hge; omega
      rw [Finset.sum_eq_single b0]
      · simp [hb0_ge, hb0_le, show Q 0 ≠ 0 by omega, show Q 0 ≠ 1 by omega]
      · intro b hb hne; simp [huniq b (Finset.mem_range.mp hb) hne]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hb0_lt)).elim

/-- Every `ETHR` gate in `thrToDorEthr n L` has `weights.length ≤ max n L.weights.length`. -/
theorem weights_length_thrToDorEthr_le (n : ℕ) (L : IntLTFCode) (hL : L.weights.length ≤ n)
    {g : IntLTFCode} (hg : g ∈ thrToDorEthr n L) : g.weights.length ≤ n := by
  simp only [thrToDorEthr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at hg
  rcases hg with (rfl | rfl) | ⟨_, _, _, _, _, _, rfl⟩
  · exact hL
  · exact hL
  · simp [weights_length_andEthrToEthr]

/-- Uniform weight bit-width bound on every `ETHR` gate in `thrToDorEthr n L`. -/
theorem ltfWeightBits_thrToDorEthr_le (n : ℕ) (L : IntLTFCode) {g : IntLTFCode}
    (hg : g ∈ thrToDorEthr n L) :
    ltfWeightBits g ≤ 2 * ltfWeightBits L + 2 * (n + 4).size + 16 := by
  have hshift_bits : ∀ (M : IntLTFCode) (δ : ℤ),
      ltfWeightBits (ethrShiftThr M δ) ≤ max (ltfWeightBits M) δ.natAbs.size + 2 := fun M δ => by
    have ht : (M.threshold + δ).natAbs.size ≤ max M.threshold.natAbs.size δ.natAbs.size + 1 :=
      (Nat.size_le_size (Int.natAbs_add_le M.threshold δ)).trans (Nat.size_add_le_max _ _)
    have h1 : M.threshold.natAbs.size + 1 ≤ ltfWeightBits M := le_max_left _ _
    have h2 : listMax (fun w : ℤ => w.natAbs.size + 1) M.weights ≤ ltfWeightBits M :=
      le_max_right _ _
    rw [ltfWeightBits]; dsimp only [ethrShiftThr]
    exact max_le (by omega) (h2.trans (by omega))
  have hdiv_bits : ∀ b, ltfWeightBits (dyadicQuotLTF L b) ≤ ltfWeightBits L + 1 := fun b => by
    have hdiv_nat : ∀ z : ℤ, (z / (2 : ℤ) ^ b).natAbs ≤ z.natAbs + 1 := fun z => by
      have h2p : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
      have h1 : -((z.natAbs : ℤ) + 1) ≤ z / (2 : ℤ) ^ b := by
        refine (Int.le_ediv_iff_mul_le h2p).mpr ?_
        have hge : -(z.natAbs : ℤ) ≤ z := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
        have h2ge : (1 : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast Nat.one_le_two_pow
        nlinarith
      have h2 : z / (2 : ℤ) ^ b ≤ (z.natAbs : ℤ) := by
        refine Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul h2p).mpr ?_)
        have hle : z ≤ (z.natAbs : ℤ) := le_of_abs_le (by rw [Int.abs_eq_natAbs])
        have h2ge : (1 : ℤ) ≤ (2 : ℤ) ^ b := by exact_mod_cast Nat.one_le_two_pow
        nlinarith
      omega
    have hsz_le : ∀ z : ℤ, (z / (2 : ℤ) ^ b).natAbs.size ≤ z.natAbs.size + 1 := fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · have hpos : 1 ≤ z.natAbs.size := Nat.size_pos.mpr (Int.natAbs_pos.mpr hz)
        have h1 : (z.natAbs + 1).size ≤ max z.natAbs.size (1 : ℕ).size + 1 :=
          Nat.size_add_le_max z.natAbs 1
        have h1sz : (1 : ℕ).size = 1 := by decide
        exact (Nat.size_le_size (hdiv_nat z)).trans (by omega)
    rw [ltfWeightBits]; dsimp only [dyadicQuotLTF]
    refine max_le ?_ (listMax_le fun w hw => ?_)
    · have := hsz_le L.threshold
      have : L.threshold.natAbs.size + 1 ≤ ltfWeightBits L := le_max_left _ _; omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have := hsz_le v
      have h2 : v.natAbs.size + 1 ≤ ltfWeightBits L :=
        (le_listMax (f := fun u : ℤ => u.natAbs.size + 1) hv).trans (le_max_right _ _)
      omega
  simp only [thrToDorEthr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map, List.mem_range] at hg
  rcases hg with (rfl | rfl) | ⟨b, _, uOff, hu, vOff, hv, rfl⟩
  · have := hshift_bits L 0; simp at this; omega
  · have := hshift_bits L 1; simp at this; omega
  · refine (ltfWeightBits_andEthrToEthr_le n _).trans ?_
    simp only [List.length_cons, List.length_nil]
    have hbase_le : andEthrBase n [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
        ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))] ≤
        4 * (n + 4) * 2 ^ (ltfWeightBits L + 2) := by
      have habs : ∀ (M : IntLTFCode) (δ : ℤ), ltfWeightBits M ≤ ltfWeightBits L + 1 →
          δ.natAbs ≤ n + 2 →
          ltfAbsSum n (ethrShiftThr M δ) < 2 * (n + 4) * 2 ^ (ltfWeightBits L + 1) := by
        intro M δ hM hδ
        have ht : (M.threshold + δ).natAbs ≤ 2 ^ (ltfWeightBits L + 1) + (n + 2) := by
          have h1 := (natAbs_threshold_lt_two_pow_ltfWeightBits M).trans_le
            (Nat.pow_le_pow_right (by decide) hM)
          have h2 := Int.natAbs_add_le M.threshold δ
          omega
        have hs : ((List.range n).map fun i => (M.weights.getD i 0).natAbs).sum ≤
            n * 2 ^ (ltfWeightBits L + 1) := by
          calc _ ≤ ((List.range n).map fun _ => 2 ^ (ltfWeightBits L + 1)).sum :=
                List.sum_le_sum fun i _ => ((natAbs_getD_lt_two_pow_ltfWeightBits M i).trans_le
                  (Nat.pow_le_pow_right (by decide) hM)).le
            _ = _ := by rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        have h2ge : 1 ≤ 2 ^ (ltfWeightBits L + 1) := Nat.one_le_two_pow
        unfold ltfAbsSum ethrShiftThr; nlinarith
      have h1 := habs (dyadicQuotLTF L b) ((uOff : ℤ) + 2) (hdiv_bits b) (by omega)
      have h2 := habs (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ)) (hdiv_bits (b + 1))
        (by omega)
      have hpow : 2 ^ (ltfWeightBits L + 2) = 2 * 2 ^ (ltfWeightBits L + 1) := by
        rw [pow_succ]; ring
      have hmax_le : listMax (ltfAbsSum n)
          [ethrShiftThr (dyadicQuotLTF L b) ((uOff : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF L (b + 1)) ((vOff : ℤ) - (n : ℤ))] <
          2 * (n + 4) * 2 ^ (ltfWeightBits L + 1) := by
        unfold listMax; exact max_lt h1 (max_lt h2 (by positivity))
      unfold andEthrBase; nlinarith
    have hsz := (Nat.size_le_size hbase_le).trans
      (Nat.size_mul_le (4 * (n + 4)) (2 ^ (ltfWeightBits L + 2)))
    have hsz1 : (4 * (n + 4)).size ≤ (n + 4).size + 3 :=
      (Nat.size_mul_le 4 (n + 4)).trans (by rw [show (4 : ℕ).size = 3 by decide]; omega)
    have hsz2 : (2 ^ (ltfWeightBits L + 2)).size ≤ ltfWeightBits L + 3 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    omega

/-- Polynomial-time computability of `ltfWeightBits` (unary output). -/
@[fun_prop]
theorem computableInPolyTime_ltfWeightBits :
    ComputableInPolyTime ltfWeightBits encIntLTFCode encUnary := by
  have hthr : ComputableInPolyTime (fun L : IntLTFCode => L.threshold.natAbs.size + 1)
      encIntLTFCode encUnary :=
    unary_add.comp (((binary_size.comp (intBin_natAbs.comp (by polytime)))).prod
      (const (encOut := encUnary) 1))
  have hws : ComputableInPolyTime
      (fun L : IntLTFCode => L.weights.map fun w : ℤ => w.natAbs.size + 1)
      encIntLTFCode (encList encUnary) :=
    (ComputableInPolyTime.map (unary_add.comp ((binary_size.comp intBin_natAbs).prod
      (const (encOut := encUnary) 1)))).comp (by polytime)
  have hmax : ComputableInPolyTime
      (fun L : IntLTFCode => listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)
      encIntLTFCode encUnary :=
    ((unary_foldl_max 0).comp hws).of_enc_eq fun L => congrArg encUnary (by
      have hfl : ∀ (l : List ℤ) (acc : ℕ),
          (l.map fun w => w.natAbs.size + 1).foldl max acc =
            max acc (listMax (fun w : ℤ => w.natAbs.size + 1) l) := by
        intro l
        induction l with
        | nil => intro acc; simp [listMax]
        | cons w l ih => intro acc; simp [listMax, ih, max_assoc]
      simpa using (hfl L.weights 0).symm)
  exact (unary_max.comp (hthr.prod hmax)).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `dyadicQuotLTF` (binary gate code, unary shift `b`). -/
@[fun_prop]
theorem computableInPolyTime_dyadicQuotLTF :
    ComputableInPolyTime (fun p : IntLTFCode × ℕ => dyadicQuotLTF p.1 p.2)
      (encProd encIntLTFCode encUnary) encIntLTFCode := by
  let encP := encProd encIntLTFCode encUnary
  have h2b : ComputableInPolyTime (fun p : IntLTFCode × ℕ => 2 ^ p.2) encP encNat :=
    binary_two_pow.comp (ComputableInPolyTime.snd _ _)
  have hw := ComputableInPolyTime.mapWithInput (encIn := encP)
    (f := fun p w => w / (2 : ℤ) ^ p.2)
    (by polytime : ComputableInPolyTime (fun p : IntLTFCode × ℕ => p.1.weights)
      encP (encList encIntBin))
    ((computableInPolyTime_intBin_ediv_nat.comp
      ((ComputableInPolyTime.snd encP encIntBin).prod
        (h2b.comp (ComputableInPolyTime.fst encP encIntBin)))).of_enc_eq fun _ =>
      congrArg encIntBin rfl)
  have ht : ComputableInPolyTime (fun p : IntLTFCode × ℕ => p.1.threshold / (2 : ℤ) ^ p.2)
      encP encIntBin :=
    (computableInPolyTime_intBin_ediv_nat.comp
      ((by polytime : ComputableInPolyTime (fun p : IntLTFCode × ℕ => p.1.threshold)
        encP encIntBin).prod h2b)).of_enc_eq fun _ => congrArg encIntBin rfl
  have _ := hw; have _ := ht
  unfold dyadicQuotLTF
  polytime

/-- Polynomial-time computability of `thrToDorEthr` (Lemma 3.4 Item 2). -/
@[fun_prop]
theorem computableInPolyTime_thrToDorEthr :
    ComputableInPolyTime (fun p : ℕ × IntLTFCode => thrToDorEthr p.1 p.2)
      (encProd encUnary encIntLTFCode) (encList encIntLTFCode) := by
  let encIn := encProd encUnary encIntLTFCode
  have hshift : ComputableInPolyTime (fun q : IntLTFCode × ℤ => ethrShiftThr q.1 q.2)
      (encProd encIntLTFCode encIntBin) encIntLTFCode := by
    unfold ethrShiftThr; polytime
  have hhead : ComputableInPolyTime
      (fun p : ℕ × IntLTFCode => [ethrShiftThr p.2 0, ethrShiftThr p.2 1])
      encIn (encList encIntLTFCode) := by
    have _ := hshift
    have h0 : ComputableInPolyTime (fun p : ℕ × IntLTFCode => ethrShiftThr p.2 0)
        encIn encIntLTFCode :=
      hshift.comp ((ComputableInPolyTime.snd _ _).prod (const (encOut := encIntBin) (0 : ℤ)))
    have h1 : ComputableInPolyTime (fun p : ℕ × IntLTFCode => ethrShiftThr p.2 1)
        encIn encIntLTFCode :=
      hshift.comp ((ComputableInPolyTime.snd _ _).prod (const (encOut := encIntBin) (1 : ℤ)))
    have _ := h0; have _ := h1; polytime
  have hrangeW : ComputableInPolyTime (fun p : ℕ × IntLTFCode => List.range (ltfWeightBits p.2))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_ltfWeightBits.comp
      (ComputableInPolyTime.snd _ _))
  let encB := encProd encIn encUnary
  let encBU := encProd encB encUnary
  let encBUV := encProd encBU encUnary
  have hcell : ComputableInPolyTime
      (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ =>
        andEthrToEthr q.1.1.1.1
          [ethrShiftThr (dyadicQuotLTF q.1.1.1.2 q.1.1.2) ((q.1.2 : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF q.1.1.1.2 (q.1.1.2 + 1)) ((q.2 : ℤ) - (q.1.1.1.1 : ℤ))])
      encBUV encIntLTFCode := by
    have hIn : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => q.1.1.1)
        encBUV encIn :=
      (ComputableInPolyTime.fst encIn encUnary).comp
        ((ComputableInPolyTime.fst encB encUnary).comp (ComputableInPolyTime.fst encBU encUnary))
    have hn : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
        encBUV encUnary := (ComputableInPolyTime.fst encUnary encIntLTFCode).comp hIn
    have hL : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
        encBUV encIntLTFCode := (ComputableInPolyTime.snd encUnary encIntLTFCode).comp hIn
    have hb : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => q.1.1.2)
        encBUV encUnary :=
      (ComputableInPolyTime.snd encIn encUnary).comp
        ((ComputableInPolyTime.fst encB encUnary).comp (ComputableInPolyTime.fst encBU encUnary))
    have hu : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => q.1.2)
        encBUV encUnary :=
      (ComputableInPolyTime.snd encB encUnary).comp (ComputableInPolyTime.fst encBU encUnary)
    have hv : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => q.2)
        encBUV encUnary := ComputableInPolyTime.snd encBU encUnary
    have hb1 : ComputableInPolyTime (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ => q.1.1.2 + 1)
        encBUV encUnary := unary_add.comp (hb.prod (const (encOut := encUnary) 1))
    have hg1 : ComputableInPolyTime
        (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ =>
          ethrShiftThr (dyadicQuotLTF q.1.1.1.2 q.1.1.2) ((q.1.2 : ℤ) + 2))
        encBUV encIntLTFCode :=
      (hshift.comp ((computableInPolyTime_dyadicQuotLTF.comp (hL.prod hb)).prod
        (intBin_add.comp ((intBin_natCast_unary.comp hu).prod
          (const (encOut := encIntBin) (2 : ℤ)))))).of_enc_eq fun _ => rfl
    have hg2 : ComputableInPolyTime
        (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ =>
          ethrShiftThr (dyadicQuotLTF q.1.1.1.2 (q.1.1.2 + 1)) ((q.2 : ℤ) - (q.1.1.1.1 : ℤ)))
        encBUV encIntLTFCode :=
      (hshift.comp ((computableInPolyTime_dyadicQuotLTF.comp (hL.prod hb1)).prod
        (intBin_sub.comp ((intBin_natCast_unary.comp hv).prod
          (intBin_natCast_unary.comp hn))))).of_enc_eq fun _ => rfl
    have hlist : ComputableInPolyTime
        (fun q : (((ℕ × IntLTFCode) × ℕ) × ℕ) × ℕ =>
          [ethrShiftThr (dyadicQuotLTF q.1.1.1.2 q.1.1.2) ((q.1.2 : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF q.1.1.1.2 (q.1.1.2 + 1)) ((q.2 : ℤ) - (q.1.1.1.1 : ℤ))])
        encBUV (encList encIntLTFCode) := by
      have _ := hg1; have _ := hg2; polytime
    exact (computableInPolyTime_andEthrToEthr.comp (hn.prod hlist)).of_enc_eq fun _ => rfl
  have hinner := ComputableInPolyTime.mapWithInput (encIn := encBU)
    (f := fun q (v : ℕ) => andEthrToEthr q.1.1.1
      [ethrShiftThr (dyadicQuotLTF q.1.1.2 q.1.2) ((q.2 : ℤ) + 2),
       ethrShiftThr (dyadicQuotLTF q.1.1.2 (q.1.2 + 1)) ((v : ℤ) - (q.1.1.1 : ℤ))])
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × IntLTFCode) × ℕ) × ℕ => q.1.1.1 + 2) encBU encUnary)) hcell
  have hmid := ComputableInPolyTime.flatMapWithInput (encIn := encB)
    (f := fun q (u : ℕ) => (List.range (q.1.1 + 2)).map fun v : ℕ => andEthrToEthr q.1.1
      [ethrShiftThr (dyadicQuotLTF q.1.2 q.2) ((u : ℤ) + 2),
       ethrShiftThr (dyadicQuotLTF q.1.2 (q.2 + 1)) ((v : ℤ) - (q.1.1 : ℤ))])
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun q : (ℕ × IntLTFCode) × ℕ => q.1.1 + 1) encB encUnary)) hinner
  have hmid' : ComputableInPolyTime
      (fun q : (ℕ × IntLTFCode) × ℕ => (List.range (q.1.1 + 1)).flatMap fun u : ℕ =>
        (List.range (q.1.1 + 2)).map fun v : ℕ => andEthrToEthr q.1.1
          [ethrShiftThr (dyadicQuotLTF q.1.2 q.2) ((u : ℤ) + 2),
           ethrShiftThr (dyadicQuotLTF q.1.2 (q.2 + 1)) ((v : ℤ) - (q.1.1 : ℤ))])
      encB (encList encIntLTFCode) := hmid.of_enc_eq fun _ => rfl
  have htail := ComputableInPolyTime.flatMapWithInput (encIn := encIn)
    (f := fun p b => (List.range (p.1 + 1)).flatMap fun u : ℕ =>
      (List.range (p.1 + 2)).map fun v : ℕ => andEthrToEthr p.1
        [ethrShiftThr (dyadicQuotLTF p.2 b) ((u : ℤ) + 2),
         ethrShiftThr (dyadicQuotLTF p.2 (b + 1)) ((v : ℤ) - (p.1 : ℤ))]) hrangeW hmid'
  exact ((ComputableInPolyTime.listAppend encIntLTFCode).comp (hhead.prod htail)).of_enc_eq
    fun _ => rfl

/-! ### 3. Lemma 3.4 Item 3: Prime enumeration and `ETHR` modular collision bound -/

/-- First `P` prime numbers, computed deterministically via Chebyshev's upper bound. -/
@[expose] def firstPrimes (P : ℕ) : List ℕ :=
  ((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).take P

/-- Every entry of `firstPrimes P` is prime and at most `Nat.chebyshevPrimeBound P`. -/
theorem mem_firstPrimes_spec {P p : ℕ} (hp : p ∈ firstPrimes P) :
    p.Prime ∧ p ≤ Nat.chebyshevPrimeBound P := by
  have hm := List.mem_of_mem_take hp
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  exact ⟨hm.2, by omega⟩

/-- `firstPrimes P` is duplicate-free. -/
theorem nodup_firstPrimes (P : ℕ) : (firstPrimes P).Nodup :=
  (List.nodup_range.filter _).take

/-- `firstPrimes P` has exact length `P`. -/
@[simp, scoped grind =]
theorem length_firstPrimes (P : ℕ) : (firstPrimes P).length = P := by
  rw [firstPrimes, List.length_take, min_eq_left]
  have hcard := Nat.le_card_primesLE_mul_log P
  have hsub : Nat.primesLE (Nat.chebyshevPrimeBound P) ⊆
      ((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).toFinset := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hp.2⟩
  calc P ≤ #(Nat.primesLE (Nat.chebyshevPrimeBound P)) := hcard
    _ ≤ #(((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).toFinset) :=
        Finset.card_le_card hsub
    _ = ((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).length :=
        List.toFinset_card_of_nodup (List.nodup_range.filter _)

/-- Polynomial-time computability of `firstPrimes` (unary `P`, unary prime list). -/
@[fun_prop]
theorem computableInPolyTime_firstPrimes :
    ComputableInPolyTime firstPrimes encUnary (encList encUnary) := by
  have hlog := computableInPolyTime_log2_succ_unary
  have hcheb : ComputableInPolyTime (fun P : ℕ => Nat.chebyshevPrimeBound P + 1)
      encUnary encUnary := by
    have hlog1 : ComputableInPolyTime (fun P : ℕ => Nat.log 2 (P + 1)) encUnary encUnary :=
      (unary_sub.comp ((hlog.comp (unary_add.comp (id'.prod (const (encOut := encUnary) 1)))).prod
        (const (encOut := encUnary) 1))).of_enc_eq fun P => congrArg encUnary (by
          dsimp only [Function.comp_def]; omega)
    have _ := hlog1
    unfold Nat.chebyshevPrimeBound
    polytime
  have hfilt : ComputableInPolyTime
      (fun P : ℕ => (List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime)
      encUnary (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hcheb)
      (unary_decide_prime.comp (ComputableInPolyTime.snd encUnary encUnary))
  exact ComputableInPolyTime.listTakeWithInput hfilt id'

/-- Modular exact linear test `∑ w_i x_i ≡ t (mod p)` for `ETHR` gate `L` and modulus `p`. -/
@[expose] def ethrModPrime (n p : ℕ) (L : IntLTFCode) (x : Fin n → Bool) : Bool :=
  decide (((∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold) % (p : ℤ) = 0)

/-- If `evalIntETHRCode n L x = true`, then `ethrModPrime n p L x = true` for every prime `p`. -/
theorem countP_ethrModPrime_firstPrimes_true (n P : ℕ) (L : IntLTFCode) (x : Fin n → Bool)
    (hx : evalIntETHRCode n L x = true) :
    ((firstPrimes P).countP fun p => ethrModPrime n p L x) = P := by
  simp only [evalIntETHRCode, decide_eq_true_eq] at hx
  have hall : ∀ p ∈ firstPrimes P, ethrModPrime n p L x = true := fun p _ => by
    simp only [ethrModPrime, sub_eq_zero.mpr hx, Int.zero_emod, decide_true]
  rw [List.countP_eq_length.mpr hall, length_firstPrimes]

/-- **Lemma 3.4 Item 3 collision bound**: if `evalIntETHRCode n L x = false`, then at most
`ltfWeightBits L + Nat.log 2 (n + 1) + 1` primes in `firstPrimes P` satisfy `ethrModPrime`. -/
theorem countP_ethrModPrime_firstPrimes_false_le (n P : ℕ) (L : IntLTFCode) (x : Fin n → Bool)
    (hx : evalIntETHRCode n L x = false) :
    ((firstPrimes P).countP fun p => ethrModPrime n p L x) ≤
      ltfWeightBits L + Nat.log 2 (n + 1) + 1 := by
  simp only [evalIntETHRCode, decide_eq_false_iff_not] at hx
  set Δ : ℤ := (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hx
  have hΔ_lt : Δ.natAbs < (n + 1) * 2 ^ ltfWeightBits L := by
    have h1 := natAbs_ltfMargin_le_ltfAbsSum n L x
    have ht := natAbs_threshold_lt_two_pow_ltfWeightBits L
    have hs : ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum ≤
        n * 2 ^ ltfWeightBits L := by
      calc _ ≤ ((List.range n).map fun _ => 2 ^ ltfWeightBits L).sum :=
            List.sum_le_sum fun i _ => (natAbs_getD_lt_two_pow_ltfWeightBits L i).le
        _ = _ := by rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    unfold ltfAbsSum at h1
    nlinarith
  have hpow_lt : Δ.natAbs < 2 ^ (ltfWeightBits L + Nat.log 2 (n + 1) + 1) := by
    have hn1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 1)
    calc Δ.natAbs < (n + 1) * 2 ^ ltfWeightBits L := hΔ_lt
      _ ≤ 2 ^ (Nat.log 2 (n + 1) + 1) * 2 ^ ltfWeightBits L := Nat.mul_le_mul_right _ hn1.le
      _ = 2 ^ (ltfWeightBits L + Nat.log 2 (n + 1) + 1) := by rw [← pow_add]; congr 1; ring
  have hlog_le : Nat.log 2 Δ.natAbs ≤ ltfWeightBits L + Nat.log 2 (n + 1) + 1 :=
    (Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hΔ_ne) hpow_lt).le
  have hcoll := Nat.card_filter_prime_dvd_le_log (Q := (firstPrimes P).toFinset)
    (fun p hp => (mem_firstPrimes_spec (List.mem_toFinset.mp hp)).1) hΔ_ne
  have hcnt : ((firstPrimes P).countP fun p => ethrModPrime n p L x) =
      ((firstPrimes P).toFinset.filter fun p : ℕ => (p : ℤ) ∣ Δ).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((nodup_firstPrimes P).filter _)]
    congr 1; ext p
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, ethrModPrime,
      decide_eq_true_eq, Int.dvd_iff_emod_eq_zero, Δ]
  rw [hcnt]
  exact hcoll.trans hlog_le

/-! ### 4. Lemma 3.4 Item 4: Base-`B` digit expansion into `1hotSUM` gates (Appendix A.1) -/

/-- `d`-th base-`B` digit of natural number `a`. -/
@[expose] def baseDigitWeight (B d a : ℕ) : ℕ := (a / B ^ d) % B

/-- Exact base-`B` reconstruction for any `a < B ^ D`. -/
theorem sum_baseDigitWeight_eq {B D a : ℕ} (hB : 0 < B) (ha : a < B ^ D) :
    ∑ d ∈ Finset.range D, B ^ d * baseDigitWeight B d a = a := by
  induction D generalizing a with
  | zero => simp at ha; simp [ha]
  | succ D ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, baseDigitWeight, Nat.div_one]
    have hdiv_lt : a / B < B ^ D := by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at ha
    have hshift : ∀ d : ℕ, B ^ (d + 1) * ((a / B ^ (d + 1)) % B) =
        B * (B ^ d * baseDigitWeight B d (a / B)) := fun d => by
      simp only [baseDigitWeight, pow_succ', Nat.div_div_eq_div_mul, Nat.mul_assoc]
    simp_rw [hshift, ← Finset.mul_sum, ih hdiv_lt]
    exact Nat.div_add_mod a B

/-- Repeat each coordinate `i < m` according to its nonnegative digit multiplicity `v.getD i 0`. -/
@[expose] def expandWeightIndices (m : ℕ) (v : List ℕ) : List ℕ :=
  (List.range m).flatMap fun i => List.replicate (v.getD i 0) i

@[simp, scoped grind =]
theorem length_expandWeightIndices (m : ℕ) (v : List ℕ) :
    (expandWeightIndices m v).length = ((List.range m).map fun i => v.getD i 0).sum := by
  simp [expandWeightIndices, List.length_flatMap]

/-- Counting active expanded wires equals the weighted sum `∑_{i < m} v_i * (y i).toNat`. -/
theorem countP_expandWeightIndices (m : ℕ) (v : List ℕ) (y : Fin m → Bool) :
    ((expandWeightIndices m v).countP fun i => if h : i < m then y ⟨i, h⟩ else false) =
      ∑ i : Fin m, v.getD i.val 0 * (y i).toNat := by
  have hsum : ∑ i : Fin m, v.getD i.val 0 * (y i).toNat =
      ∑ i : Fin m, v.getD i.val 0 * (if h : i.val < m then y ⟨i.val, h⟩ else false).toNat :=
    Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [expandWeightIndices, List.countP_flatMap, hsum, Fin.sum_univ_eq_sum_range
    (fun i => v.getD i 0 * (if h : i < m then y ⟨i, h⟩ else false).toNat),
    ← sum_map_range_eq_finset]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have him : i < m := List.mem_range.mp hi
  simp only [him, ↓reduceDIte]
  cases hy : y ⟨i, him⟩ <;> simp [him, hy, List.countP_replicate]

/-- **Lemma 3.4 Item 4** ([ChenTalWang2026], Appendix A.1): for any modulus `0 < p ≤ B ^ D` and
`ETHR` gate `L` on `m` inputs, `ethrModPrime m p L y` depends only on the `D` bounded-multiplicity
unweighted sums `S_d(y) = ∑_{i < m} v_{d, i} (y i).toNat` (`v_{d, i} < B`), via
`decide ((∑_{d < D} B ^ d * S_d(y)) % p = (L.threshold % p).toNat)`. -/
theorem ethrModPrime_eq_digitSum_mod {m p B D : ℕ} (hp : 0 < p) (hB : 0 < B) (hpB : p ≤ B ^ D)
    (L : IntLTFCode) (y : Fin m → Bool) :
    let a (i : ℕ) : ℕ := (L.weights.getD i 0 % (p : ℤ)).toNat
    let S (d : ℕ) : ℕ := ∑ i : Fin m, baseDigitWeight B d (a i) * (y i).toNat
    ethrModPrime m p L y =
      decide ((∑ d ∈ Finset.range D, B ^ d * S d) % p = (L.threshold % (p : ℤ)).toNat) := by
  intro a S
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have ha_lt : ∀ i, a i < p := fun i => by
    have h1 := Int.emod_nonneg (L.weights.getD i 0) hpZ.ne'
    have h2 := Int.emod_lt_of_pos (L.weights.getD i 0) hpZ
    dsimp only [a]; omega
  have hS_eq : ∑ d ∈ Finset.range D, B ^ d * S d = ∑ i : Fin m, a i * (y i).toNat := by
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, sum_baseDigitWeight_eq hB ((ha_lt i.val).trans_le hpB)]
  rw [hS_eq, ethrModPrime, decide_eq_decide]
  have hsum_mod : ((∑ i : Fin m, if y i then L.weights.getD i.val 0 else 0) : ℤ) % (p : ℤ) =
      ((∑ i : Fin m, a i * (y i).toNat : ℕ) : ℤ) % (p : ℤ) := by
    rw [← Int.ModEq]
    have hterm : ∀ i : Fin m,
        (if y i then L.weights.getD i.val 0 else 0) ≡
          ((a i * (y i).toNat : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      intro i
      cases y i
      · simp [Int.ModEq]
      · simp only [↓reduceIte, Bool.toNat_true, mul_one, Int.ModEq]
        have h1 := Int.emod_nonneg (L.weights.getD i.val 0) hpZ.ne'
        have h2 : ((a i : ℕ) : ℤ) = L.weights.getD i.val 0 % (p : ℤ) := Int.toNat_of_nonneg h1
        rw [h2, Int.emod_emod]
    simpa [Nat.cast_sum] using Int.ModEq.sum fun i _ => hterm i
  have ht_eq : ((L.threshold % (p : ℤ)).toNat : ℤ) = L.threshold % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg L.threshold hpZ.ne')
  have hsub_iff : (((∑ i : Fin m, if y i then L.weights.getD i.val 0 else 0) - L.threshold) %
      (p : ℤ) = 0) ↔
      (∑ i : Fin m, if y i then L.weights.getD i.val 0 else 0) % (p : ℤ) =
        L.threshold % (p : ℤ) := by
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.modEq_iff_dvd, Int.ModEq, eq_comm]
  rw [hsub_iff, hsum_mod, ← ht_eq]
  have hnat_cast : (((∑ i : Fin m, a i * (y i).toNat : ℕ) % p : ℕ) : ℤ) =
      ((∑ i : Fin m, a i * (y i).toNat : ℕ) : ℤ) % (p : ℤ) :=
    Int.natCast_emod _ p
  rw [← hnat_cast]
  exact Nat.cast_inj

/-! ### 5. Lemma 3.12: Computable parity-amplifying polynomial modulo `2 ^ ℓ` -/

/-- Convolution product of two coefficient lists modulo `M`, length `p.length + q.length`. -/
@[expose] def polyMulMod (M : ℕ) (p q : List ℕ) : List ℕ :=
  (List.range (p.length + q.length)).map fun k =>
    (((List.range (k + 1)).map fun a => p.getD a 0 * q.getD (k - a) 0).sum) % M

@[simp, scoped grind =]
theorem length_polyMulMod (M : ℕ) (p q : List ℕ) :
    (polyMulMod M p q).length = p.length + q.length := by
  simp [polyMulMod]

/-- Explicit coefficient list `[c_0, …, c_{2ℓ - 1}]` modulo `2 ^ ℓ` of the odd-parity amplifier
`1 - Polynomial.parityAmplifier ℓ` (Lemma 3.12 of [ChenTalWang2026]). -/
@[expose] def parityAmpModTwoPow (ℓ : ℕ) : List ℕ :=
  let M := 2 ^ ℓ
  let oneSubPow := (List.range ℓ).foldl (fun acc _ => polyMulMod M acc [1, M - 1]) [1]
  let kern := (List.range ℓ).map fun j => Nat.choose (ℓ - 1 + j) j % M
  let pAmp := polyMulMod M oneSubPow kern
  (List.range (2 * ℓ)).map fun k =>
    if k = 0 then (M + 1 - pAmp.getD 0 0 % M) % M else (M - pAmp.getD k 0 % M) % M

@[simp, scoped grind =]
theorem length_parityAmpModTwoPow (ℓ : ℕ) : (parityAmpModTwoPow ℓ).length = 2 * ℓ := by
  simp [parityAmpModTwoPow]

/-- Every coefficient in `parityAmpModTwoPow ℓ` is strictly less than `2 ^ ℓ`. -/
theorem mem_parityAmpModTwoPow_lt (ℓ : ℕ) {c : ℕ} (hc : c ∈ parityAmpModTwoPow ℓ) : c < 2 ^ ℓ := by
  simp only [parityAmpModTwoPow, List.mem_map, List.mem_range] at hc
  obtain ⟨k, _, rfl⟩ := hc
  split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos ℓ)

/-- `polyMulMod M p q` agrees entrywise with `(P * Q).coeff k` modulo `M`. -/
theorem polyMulMod_coeff_modEq {M : ℕ} (p q : List ℕ) (P Q : Polynomial ℤ)
    (hp : ∀ k, (p.getD k 0 : ℤ) ≡ P.coeff k [ZMOD M])
    (hq : ∀ k, (q.getD k 0 : ℤ) ≡ Q.coeff k [ZMOD M])
    (hPdeg : ∀ k ≥ p.length, P.coeff k ≡ 0 [ZMOD M])
    (hQdeg : ∀ k ≥ q.length, Q.coeff k ≡ 0 [ZMOD M]) (k : ℕ) :
    ((polyMulMod M p q).getD k 0 : ℤ) ≡ (P * Q).coeff k [ZMOD M] := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => P.coeff a * Q.coeff b) k]
  by_cases hk : k < p.length + q.length
  · have hget : (polyMulMod M p q).getD k 0 =
        (((List.range (k + 1)).map fun a => p.getD a 0 * q.getD (k - a) 0).sum) % M := by
      simp [polyMulMod, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rw [hget]
    have hmod :
        (((((List.range (k + 1)).map fun a => p.getD a 0 * q.getD (k - a) 0).sum) % M : ℕ) : ℤ) ≡
        ((((List.range (k + 1)).map fun a => p.getD a 0 * q.getD (k - a) 0).sum : ℕ) : ℤ)
        [ZMOD M] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
    refine hmod.trans ?_
    rw [sum_map_range_eq_finset, Nat.cast_sum]
    exact Int.ModEq.sum fun a _ => by push_cast; exact (hp a).mul (hq (k - a))
  · have hget : (polyMulMod M p q).getD k 0 = 0 := by
      simp only [polyMulMod, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega :
          ((List.range (p.length + q.length)).map _).length ≤ k),
        Option.getD_none]
    rw [hget, Nat.cast_zero]
    symm
    have hz : ∑ a ∈ Finset.range (k + 1), P.coeff a * Q.coeff (k - a) ≡
        ∑ _a ∈ Finset.range (k + 1), (0 : ℤ) [ZMOD M] := by
      refine Int.ModEq.sum fun a _ => ?_
      by_cases hpa : a < p.length
      · simpa using (Int.ModEq.refl (P.coeff a)).mul (hQdeg (k - a) (by omega))
      · simpa using (hPdeg a (Nat.le_of_not_lt hpa)).mul (Int.ModEq.refl (Q.coeff (k - a)))
    simpa using hz

/-- Iterated `polyMulMod M · [1, M - 1]` computes the coefficients of `(1 - X) ^ j` modulo `M`. -/
theorem oneSubPow_modEq {M : ℕ} (hM : 2 ≤ M) (j : ℕ) :
    let acc := (List.range j).foldl (fun a _ => polyMulMod M a [1, M - 1]) [1]
    acc.length = 2 * j + 1 ∧
    (∀ k, (acc.getD k 0 : ℤ) ≡ ((1 - Polynomial.X : Polynomial ℤ) ^ j).coeff k [ZMOD M]) ∧
    (∀ k ≥ acc.length, ((1 - Polynomial.X : Polynomial ℤ) ^ j).coeff k = 0) := by
  induction j with
  | zero =>
    refine ⟨rfl, fun k => ?_, fun k hk => ?_⟩
    · cases k <;> simp [Polynomial.coeff_one]
    · simp only [pow_zero, Polynomial.coeff_one]
      have hk' : k ≠ 0 := by simp at hk; omega
      exact ite_eq_right hk'
  | succ j ih =>
    obtain ⟨hlen, hmod, hdeg⟩ := ih
    rw [List.range_succ, List.foldl_concat]
    have hlin : ∀ k, (([1, M - 1] : List ℕ).getD k 0 : ℤ) ≡
        (1 - Polynomial.X : Polynomial ℤ).coeff k [ZMOD M] := fun k => by
      match k with
      | 0 => simp [Polynomial.coeff_X]
      | 1 =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_X]
        rw [Int.ModEq, Nat.cast_sub (by omega), Nat.cast_one]
        have : ((M : ℤ) - 1) % (M : ℤ) = (-1 : ℤ) % (M : ℤ) := by
          rw [show (M : ℤ) - 1 = (-1 : ℤ) + (M : ℤ) by ring, Int.add_emod_right]
        simp [this]
      | k + 2 =>
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
    have hlin_deg : ∀ k ≥ ([1, M - 1] : List ℕ).length,
        (1 - Polynomial.X : Polynomial ℤ).coeff k = 0 := fun k hk => by
      simp only [List.length_cons, List.length_nil] at hk
      simp [Polynomial.coeff_one, Polynomial.coeff_X,
        show k ≠ 0 by omega, show k ≠ 1 by omega]
    refine ⟨by simp [hlen]; omega, fun k => ?_, fun k hk => ?_⟩
    · rw [pow_succ]
      exact polyMulMod_coeff_modEq _ _ _ _ hmod hlin
        (fun i hi => by rw [hdeg i hi]) (fun i hi => by rw [hlin_deg i hi]) k
    · rw [length_polyMulMod, hlen] at hk
      simp only [List.length_cons, List.length_nil] at hk
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have h1 : ((1 - Polynomial.X : Polynomial ℤ) ^ (j + 1)).natDegree ≤
          (j + 1) * (1 - Polynomial.X : Polynomial ℤ).natDegree := Polynomial.natDegree_pow_le
      have h2 : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
      have h3 : (j + 1) * (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ j + 1 :=
        (Nat.mul_le_mul_left (j + 1) h2).trans_eq (Nat.mul_one _)
      omega

/-- Degree bound `(1 - Polynomial.parityAmplifier ℓ).natDegree < 2 * ℓ` for `1 ≤ ℓ`. -/
theorem natDegree_one_sub_parityAmplifier_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (1 - Polynomial.parityAmplifier ℓ).natDegree < 2 * ℓ := by
  refine (Polynomial.natDegree_sub_le 1 (Polynomial.parityAmplifier ℓ)).trans_lt ?_
  refine max_lt (by simp; omega) ?_
  rw [Polynomial.parityAmplifier]
  refine Polynomial.natDegree_mul_le.trans_lt ?_
  have h1 : ((1 - Polynomial.X : Polynomial ℤ) ^ ℓ).natDegree ≤ ℓ := by
    have hsub : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left ℓ hsub).trans_eq (Nat.mul_one _))
  have h2 : (Polynomial.parityKernel ℓ).natDegree < ℓ := by
    rw [Polynomial.parityKernel, Polynomial.paritySeriesAux]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j hj => ?_⟩
    have hjl : j < ℓ := Finset.mem_range.mp hj
    exact (Polynomial.natDegree_mul_le).trans_lt (by
      simp only [Polynomial.natDegree_natCast, Polynomial.natDegree_pow, Polynomial.natDegree_X,
        mul_one, zero_add]
      exact hjl)
  omega

/-- Entrywise congruence of `parityAmpModTwoPow ℓ` with `(1 - Polynomial.parityAmplifier ℓ)`
modulo `2 ^ ℓ`, together with vanishing of its constant term. -/
theorem parityAmpModTwoPow_coeff_modEq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (parityAmpModTwoPow ℓ).getD 0 0 = 0 ∧
    (1 - Polynomial.parityAmplifier ℓ).natDegree < 2 * ℓ ∧
    ∀ k < 2 * ℓ,
      ((parityAmpModTwoPow ℓ).getD k 0 : ℤ) ≡
        (1 - Polynomial.parityAmplifier ℓ).coeff k [ZMOD (2 ^ ℓ : ℕ)] := by
  set M := 2 ^ ℓ
  have hM : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  have hM_pos : 0 < M := by omega
  let oneSubPow := (List.range ℓ).foldl (fun a _ => polyMulMod M a [1, M - 1]) [1]
  let kern := (List.range ℓ).map fun j => Nat.choose (ℓ - 1 + j) j % M
  let pAmp := polyMulMod M oneSubPow kern
  obtain ⟨_, hosp_mod, hosp_deg⟩ := oneSubPow_modEq hM ℓ
  have hkern_mod : ∀ k, (kern.getD k 0 : ℤ) ≡ (Polynomial.parityKernel ℓ).coeff k [ZMOD M] := by
    intro k
    rw [Polynomial.parityKernel, Polynomial.paritySeriesAux,
      show ∀ (f : ℕ → Polynomial ℤ), (∑ j ∈ Finset.range ℓ, f j).coeff k =
          ∑ j ∈ Finset.range ℓ, (f j).coeff k from fun f => map_sum (Polynomial.lcoeff ℤ k) f _]
    have hcoeff : ∑ j ∈ Finset.range ℓ,
        ((Nat.choose (ℓ - 1 + j) j : Polynomial ℤ) * Polynomial.X ^ j).coeff k =
        if k < ℓ then (Nat.choose (ℓ - 1 + k) k : ℤ) else 0 := by
      simp_rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < ℓ
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
      · rw [ite_eq_right hk]
        exact Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]
    rw [hcoeff]
    by_cases hk : k < ℓ
    · rw [ite_eq_left hk]
      have hget : kern.getD k 0 = Nat.choose (ℓ - 1 + k) k % M := by
        simp [kern, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      rw [hget, Int.ModEq, Int.natCast_emod, Int.emod_emod]
    · rw [ite_eq_right hk]
      have hget : kern.getD k 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [kern]; omega)]
        rfl
      rw [hget]; rfl
  have hkern_deg : ∀ k ≥ kern.length, (Polynomial.parityKernel ℓ).coeff k = 0 := by
    intro k hk
    simp only [kern, List.length_map, List.length_range] at hk
    rw [Polynomial.parityKernel, Polynomial.paritySeriesAux,
      show ∀ (f : ℕ → Polynomial ℤ), (∑ j ∈ Finset.range ℓ, f j).coeff k =
          ∑ j ∈ Finset.range ℓ, (f j).coeff k from fun f => map_sum (Polynomial.lcoeff ℤ k) f _]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, show k ≠ j by omega]
  have hpAmp_mod : ∀ k, (pAmp.getD k 0 : ℤ) ≡ (Polynomial.parityAmplifier ℓ).coeff k [ZMOD M] :=
    fun k => by
      rw [Polynomial.parityAmplifier]
      exact polyMulMod_coeff_modEq _ _ _ _ hosp_mod hkern_mod
        (fun i hi => by rw [hosp_deg i hi]) (fun i hi => by rw [hkern_deg i hi]) k
  have hc0 : (Polynomial.parityAmplifier ℓ).coeff 0 = 1 := by
    have hdvd := Polynomial.X_pow_dvd_one_sub_parityAmplifier hℓ
    have hev := _root_.map_dvd (Polynomial.evalRingHom (0 : ℤ)) hdvd
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : ℓ ≠ 0), zero_dvd_iff, Polynomial.eval_sub, Polynomial.eval_one] at hev
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
    omega
  have hpAmp0 : pAmp.getD 0 0 % M = 1 := by
    have h1 := hpAmp_mod 0
    rw [hc0, Int.ModEq] at h1
    have h2 : ((pAmp.getD 0 0 % M : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by
      rw [Int.natCast_emod, h1, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hM)]; rfl
    exact Nat.cast_inj.mp h2
  refine ⟨?_, ?_, ?_⟩
  · have h0lt : 0 < 2 * ℓ := by omega
    have hget : (parityAmpModTwoPow ℓ).getD 0 0 = (M + 1 - pAmp.getD 0 0 % M) % M := by
      simp [parityAmpModTwoPow, M, oneSubPow, kern, pAmp, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range h0lt]
    rw [hget, hpAmp0, Nat.add_sub_cancel, Nat.mod_self]
  · exact natDegree_one_sub_parityAmplifier_lt hℓ
  · intro k hk
    have hget : (parityAmpModTwoPow ℓ).getD k 0 =
        if k = 0 then (M + 1 - pAmp.getD 0 0 % M) % M else (M - pAmp.getD k 0 % M) % M := by
      simp [parityAmpModTwoPow, M, oneSubPow, kern, pAmp, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hk]
    rw [hget]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, hpAmp0, Nat.add_sub_cancel, Nat.mod_self, Nat.cast_zero,
        Polynomial.coeff_sub, Polynomial.coeff_one, hc0, sub_self, Int.ModEq.refl]
    · simp only [hk0, ↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_one, zero_sub]
      have hlt : pAmp.getD k 0 % M < M := Nat.mod_lt _ hM_pos
      have h1 : (((M - pAmp.getD k 0 % M) % M : ℕ) : ℤ) ≡
          -((pAmp.getD k 0 : ℕ) : ℤ) [ZMOD M] := by
        have hstep : (((M - pAmp.getD k 0 % M) % M : ℕ) : ℤ) ≡
            -((pAmp.getD k 0 : ℤ) % (M : ℤ)) [ZMOD M] := by
          rw [Int.ModEq, Int.natCast_emod, Int.emod_emod, Nat.cast_sub hlt.le,
            show (M : ℤ) - ((pAmp.getD k 0 % M : ℕ) : ℤ) =
              -((pAmp.getD k 0 % M : ℕ) : ℤ) + (M : ℤ) by ring,
            Int.add_emod_right, Int.natCast_emod]
        exact hstep.trans (Int.mod_modEq (pAmp.getD k 0 : ℤ) (M : ℤ)).neg
      exact h1.trans (hpAmp_mod k).neg

/-- **Lemma 3.12 exactness**: for `1 ≤ ℓ`, `parityAmpModTwoPow ℓ` has zero constant term and
evaluates modulo `2 ^ ℓ` to `y % 2` for every `y : ℕ`. -/
theorem eval_parityAmpModTwoPow_mod {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : ℕ) :
    (parityAmpModTwoPow ℓ).getD 0 0 = 0 ∧
    (∑ k ∈ Finset.range (2 * ℓ), (parityAmpModTwoPow ℓ).getD k 0 * y ^ k) % 2 ^ ℓ = y % 2 := by
  obtain ⟨hzero0, hdeg_amp, hterm⟩ := parityAmpModTwoPow_coeff_modEq hℓ
  refine ⟨hzero0, ?_⟩
  set M := 2 ^ ℓ
  have hM : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  have hsum_mod :
      ((∑ k ∈ Finset.range (2 * ℓ), (parityAmpModTwoPow ℓ).getD k 0 * y ^ k : ℕ) : ℤ) ≡
        ((y % 2 : ℕ) : ℤ) [ZMOD M] := by
    have h1 : ((∑ k ∈ Finset.range (2 * ℓ), (parityAmpModTwoPow ℓ).getD k 0 * y ^ k : ℕ) : ℤ) ≡
        ∑ k ∈ Finset.range (2 * ℓ), (1 - Polynomial.parityAmplifier ℓ).coeff k * (y : ℤ) ^ k
        [ZMOD M] := by
      push_cast
      exact Int.ModEq.sum fun k hk => (hterm k (Finset.mem_range.mp hk)).mul_right _
    have h2 : ∑ k ∈ Finset.range (2 * ℓ),
        (1 - Polynomial.parityAmplifier ℓ).coeff k * (y : ℤ) ^ k =
        1 - (Polynomial.parityAmplifier ℓ).eval (y : ℤ) := by
      rw [← Polynomial.eval_eq_sum_range' hdeg_amp, Polynomial.eval_sub, Polynomial.eval_one]
    have h3 := Polynomial.parityAmplifier_eval_modEq_two_pow hℓ (y : ℤ)
    have h4 : (1 : ℤ) - (if Even (y : ℤ) then (1 : ℤ) else 0) = ((y % 2 : ℕ) : ℤ) := by
      by_cases hev : Even y
      · have h2y : y % 2 = 0 := Nat.even_iff.mp hev
        have h2z : Even (y : ℤ) := by exact_mod_cast hev
        simp [h2y, h2z]
      · have h2y : y % 2 = 1 := by have := Nat.even_iff.not.mp hev; omega
        have h2z : ¬ Even (y : ℤ) := fun h => hev (by exact_mod_cast h)
        simp [h2y, h2z]
    refine h1.trans ?_
    rw [h2, ← h4]
    exact (Int.ModEq.refl (1 : ℤ)).sub (by simpa [M] using h3)
  have hnat :
      (((∑ k ∈ Finset.range (2 * ℓ), (parityAmpModTwoPow ℓ).getD k 0 * y ^ k) % M : ℕ) : ℤ) =
      ((y % 2 : ℕ) : ℤ) := by
    rw [Int.ModEq] at hsum_mod
    have hlt2 : y % 2 < M := (Nat.mod_lt y (by decide)).trans_le hM
    rw [Int.natCast_emod, hsum_mod, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt2)]
  exact Nat.cast_inj.mp hnat

/-- Polynomial-time computability of `polyMulMod`. -/
@[fun_prop]
theorem computableInPolyTime_polyMulMod :
    ComputableInPolyTime (fun x : ℕ × (List ℕ × List ℕ) => polyMulMod x.1 x.2.1 x.2.2)
      (encProd encNat (encProd (encList encNat) (encList encNat))) (encList encNat) := by
  let P := ℕ × (List ℕ × List ℕ)
  let encP := encProd encNat (encProd (encList encNat) (encList encNat))
  let encPK := encProd encP encUnary
  let encPKA := encProd encPK encUnary
  have hlen : ComputableInPolyTime (fun x : P => x.2.1.length + x.2.2.length) encP encUnary :=
    unary_add.comp (((ComputableInPolyTime.length_list encNat).comp (by polytime)).prod
      ((ComputableInPolyTime.length_list encNat).comp (by polytime)))
  have hP : ComputableInPolyTime (fun r : (P × ℕ) × ℕ => r.1.1) encPKA encP :=
    (ComputableInPolyTime.fst encP encUnary).comp (ComputableInPolyTime.fst encPK encUnary)
  have hpl : ComputableInPolyTime (fun r : (P × ℕ) × ℕ => r.1.1.2.1) encPKA (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.snd encNat _).comp hP)
  have hql : ComputableInPolyTime (fun r : (P × ℕ) × ℕ => r.1.1.2.2) encPKA (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.snd encNat _).comp hP)
  have hk : ComputableInPolyTime (fun r : (P × ℕ) × ℕ => r.1.2) encPKA encUnary :=
    (ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encPK encUnary)
  have ha : ComputableInPolyTime (fun r : (P × ℕ) × ℕ => r.2) encPKA encUnary :=
    ComputableInPolyTime.snd encPK encUnary
  have hterm : ComputableInPolyTime
      (fun r : (P × ℕ) × ℕ => r.1.1.2.1.getD r.2 0 * r.1.1.2.2.getD (r.1.2 - r.2) 0)
      encPKA encNat := by
    have hp := ComputableInPolyTime.listGetDWithInput hpl ha 0
    have hq := ComputableInPolyTime.listGetDWithInput hql (unary_sub.comp (hk.prod ha)) 0
    exact (binary_mul.comp (hp.prod hq)).of_enc_eq fun _ => rfl
  have hcoeff : ComputableInPolyTime
      (fun q : P × ℕ =>
        (((List.range (q.2 + 1)).map fun a => q.1.2.1.getD a 0 * q.1.2.2.getD (q.2 - a) 0).sum) %
          q.1.1) encPK encNat := by
    have hr := ComputableInPolyTime.range.comp
      (unary_add.comp ((ComputableInPolyTime.snd encP encUnary).prod
        (const (encOut := encUnary) 1)))
    have hmap := ComputableInPolyTime.mapWithInput (encIn := encPK)
      (f := fun q a => q.1.2.1.getD a 0 * q.1.2.2.getD (q.2 - a) 0) hr hterm
    exact (binary_mod.comp ((binary_sum.comp hmap).prod
      ((ComputableInPolyTime.fst encNat _).comp
        (ComputableInPolyTime.fst encP encUnary)))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWithInput (encIn := encP)
    (ComputableInPolyTime.range.comp hlen) hcoeff).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `parityAmpModTwoPow` in unary `ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_parityAmpModTwoPow :
    ComputableInPolyTime parityAmpModTwoPow encUnary (encList encNat) := by
  have hM : ComputableInPolyTime (fun ℓ : ℕ => 2 ^ ℓ) encUnary encNat := binary_two_pow
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => polyMulMod (2 ^ q.1.1) q.1.2 [1, 2 ^ q.1.1 - 1])
      (encProd (encProd encUnary (encList encNat)) encUnary) (encList encNat) := by
    let encQ := encProd (encProd encUnary (encList encNat)) encUnary
    have hM' : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => 2 ^ q.1.1) encQ encNat :=
      hM.comp (by polytime)
    have hlin : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => [1, 2 ^ q.1.1 - 1])
        encQ (encList encNat) := by
      have _ := binary_sub.comp (hM'.prod (const (encOut := encNat) 1))
      polytime
    exact (computableInPolyTime_polyMulMod.comp
      (hM'.prod ((by polytime : ComputableInPolyTime _ encQ (encList encNat)).prod hlin))).of_enc_eq
      fun _ => rfl
  have hosp : ComputableInPolyTime
      (fun ℓ : ℕ => (List.range ℓ).foldl (fun a _ => polyMulMod (2 ^ ℓ) a [1, 2 ^ ℓ - 1]) [1])
      encUnary (encList encNat) := by
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (par := id) (list := List.range) (init := fun _ => [1])
      (step := fun ℓ a _ => polyMulMod (2 ^ ℓ) a [1, 2 ^ ℓ - 1])
      id' ComputableInPolyTime.range (const (encOut := encList encNat) [1]) hstep
      (B := fun ℓ => (2 * ℓ + 1) * (2 * (ℓ + 1) + 1))
      (PolyBounded.of_forall_le 16 2 fun ℓ => by
        simp only [encUnary_apply, List.length_replicate]; nlinarith)
      fun ℓ i hi => ?_
    have hinv : ∀ k,
        let a := ((List.range ℓ).take k).foldl (fun a _ => polyMulMod (2 ^ ℓ) a [1, 2 ^ ℓ - 1]) [1]
        a.length ≤ 2 * k + 1 ∧ ∀ c ∈ a, c ≤ 2 ^ ℓ := by
      intro k
      induction k with
      | zero => simp [Nat.one_le_two_pow]
      | succ k ih =>
        by_cases hk : k < (List.range ℓ).length
        · rw [List.take_succ_eq_append_getElem hk, List.foldl_concat]
          refine ⟨by rw [length_polyMulMod]; simp only [List.length_cons, List.length_nil]; omega,
            fun c hc => ?_⟩
          simp only [polyMulMod, List.mem_map, List.mem_range] at hc
          obtain ⟨_, _, rfl⟩ := hc
          exact (Nat.mod_lt _ (Nat.two_pow_pos ℓ)).le
        · rw [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.le_of_not_lt hk)]
          exact ⟨ih.1.trans (by omega), ih.2⟩
    have h1 := hinv i
    have hle : i ≤ ℓ := by simp at hi; omega
    dsimp only [id]
    refine length_encList_le_mul encNat (by omega) fun c hc => ?_
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr ((h1.2 c hc).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self ℓ)))
  have hkern : ComputableInPolyTime
      (fun ℓ : ℕ => (List.range ℓ).map fun j => Nat.choose (ℓ - 1 + j) j % 2 ^ ℓ)
      encUnary (encList encNat) := by
    have hch : ComputableInPolyTime
        (fun q : ℕ × ℕ => Nat.choose (q.1 - 1 + q.2) q.2 % 2 ^ q.1)
        (encProd encUnary encUnary) encNat :=
      (binary_mod.comp
        ((binary_choose' (by polytime) (ComputableInPolyTime.snd encUnary encUnary)).prod
          (hM.comp (ComputableInPolyTime.fst encUnary encUnary)))).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWithInput (encIn := encUnary) ComputableInPolyTime.range hch
  have hpAmp : ComputableInPolyTime
      (fun ℓ : ℕ => polyMulMod (2 ^ ℓ)
        ((List.range ℓ).foldl (fun a _ => polyMulMod (2 ^ ℓ) a [1, 2 ^ ℓ - 1]) [1])
        ((List.range ℓ).map fun j => Nat.choose (ℓ - 1 + j) j % 2 ^ ℓ))
      encUnary (encList encNat) :=
    (computableInPolyTime_polyMulMod.comp (hM.prod (hosp.prod hkern))).of_enc_eq fun _ => rfl
  have hfin : ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        let pAmp := polyMulMod (2 ^ q.1)
          ((List.range q.1).foldl (fun a _ => polyMulMod (2 ^ q.1) a [1, 2 ^ q.1 - 1]) [1])
          ((List.range q.1).map fun j => Nat.choose (q.1 - 1 + j) j % 2 ^ q.1)
        if q.2 = 0 then (2 ^ q.1 + 1 - pAmp.getD 0 0 % 2 ^ q.1) % 2 ^ q.1
        else (2 ^ q.1 - pAmp.getD q.2 0 % 2 ^ q.1) % 2 ^ q.1)
      (encProd encUnary encUnary) encNat := by
    let encQ := encProd encUnary encUnary
    have hM' : ComputableInPolyTime (fun q : ℕ × ℕ => 2 ^ q.1) encQ encNat :=
      hM.comp (ComputableInPolyTime.fst _ _)
    have hget : ComputableInPolyTime
        (fun q : ℕ × ℕ => (polyMulMod (2 ^ q.1)
          ((List.range q.1).foldl (fun a _ => polyMulMod (2 ^ q.1) a [1, 2 ^ q.1 - 1]) [1])
          ((List.range q.1).map fun j => Nat.choose (q.1 - 1 + j) j % 2 ^ q.1)).getD q.2 0)
        encQ encNat :=
      ComputableInPolyTime.listGetDWithInput (hpAmp.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0
    have hmod := binary_mod.comp (hget.prod hM')
    have h0 := binary_mod.comp ((binary_sub.comp ((binary_add.comp
      (hM'.prod (const (encOut := encNat) 1))).prod hmod)).prod hM')
    have h1 := binary_mod.comp ((binary_sub.comp (hM'.prod hmod)).prod hM')
    have hcond : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 = 0)) encQ encBool := by
      polytime
    exact (ComputableInPolyTime.ite hcond h0 h1).of_enc_eq fun q => congrArg encNat (by
      by_cases h : q.2 = 0 <;> simp [h])
  exact (ComputableInPolyTime.mapWithInput (encIn := encUnary)
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime (fun ℓ => 2 * ℓ)
      encUnary encUnary)) hfin).of_enc_eq fun _ => rfl

end Cslib.Circuits.Boolean.ChenTalWang
