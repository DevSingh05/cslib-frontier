/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerRecursion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Linarith

/-!
# Explicit `𝔽₂`-polynomials, computable interpolation, and iterative `k`-sublists

This module provides a computable monomial-list representation `F2Poly` of multivariate polynomials
over `𝔽₂`, together with explicit, deterministic multi-tape Turing machine algorithms for:

* `chooseMod2`: `Nat.choose n k % 2 == 1` in binary polynomial time via Lucas's theorem;
* `chooseInterpolantF2`: constructive binomial-basis interpolation over `𝔽₂` on a consecutive
  weight window `[a, a + t)` in deterministic polynomial time;
* `sublistsOfLen`: iterative `k`-subset enumeration (`iterFlatMap`) matching `List.sublistsLen`
  with a `linearPolyBox` multi-tape Turing machine complexity certificate.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.F2Poly`, `.encF2Poly`: explicit monomial-list `𝔽₂`-polynomial
  and its binary encoding (`encList (encList encNat)`).
* `Cslib.Circuits.Boolean.ChenTalWang.F2Poly.eval`, `.degree`, `.toMvPoly`: Boolean evaluation,
  maximum monomial length, and denotation in `MvPolynomial (Fin m) (ZMod 2)`.
* `Cslib.Circuits.Boolean.ChenTalWang.chooseMod2`, `.chooseInterpolantF2`: computable binary
  binomial parity and `𝔽₂` consecutive-layer interpolation coefficients.
* `Cslib.Circuits.Boolean.ChenTalWang.sublistsOfLen`: iterative `k`-sublist generator.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.chooseMod2_eq`:
  `chooseMod2 n k = decide (n.choose k % 2 = 1)`.
* `Cslib.Circuits.Boolean.ChenTalWang.evalChooseBasisF2_chooseInterpolantF2`: exactness of
  `chooseInterpolantF2` on `[a, a + t)`.
* `Cslib.Circuits.Boolean.ChenTalWang.xor_evalMonomial_sublistsOfLen`,
  `Cslib.Circuits.Boolean.ChenTalWang.nodup_sublistsOfLen_toFinset`: exact XOR evaluation and
  bijection with `k`-subsets for `sublistsOfLen`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_chooseMod2`,
  `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_chooseInterpolantF2`,
  `Cslib.Circuits.Boolean.ChenTalWang.computableInO_sublistsOfLen_box`: native `MultiTapeTM`
  complexity certificates.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Explicit `𝔽₂`-polynomials as monomial lists -/

/-- A multivariate polynomial over `𝔽₂` represented explicitly as the XOR (`List.foldl xor false`)
of monomials, each being a list of variable indices (the empty list is `1`). -/
structure F2Poly where
  /-- List of monomials; each monomial lists the indices of its variable factors. -/
  terms : List (List ℕ)
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `F2Poly` as a framed list of framed lists of binary variable indices. -/
enc_structure encF2Poly : F2Poly where
  terms : (encList (encList encNat))

namespace F2Poly

/-- Evaluate one monomial (a list of variable indices) on `x : BitString m`; out-of-range indices
evaluate to `false`. -/
@[expose] def evalMonomial {m : ℕ} (x : BitString m) (mon : List ℕ) : Bool :=
  mon.all fun i => if h : i < m then x ⟨i, h⟩ else false

/-- Evaluate an `F2Poly` on `x : BitString m` over `𝔽₂`. -/
@[expose] def eval {m : ℕ} (p : F2Poly) (x : BitString m) : Bool :=
  p.terms.foldl (fun acc mon => acc ^^ evalMonomial x mon) false

/-- Maximum monomial length (an upper bound on `MvPolynomial.totalDegree`). -/
@[expose] def degree (p : F2Poly) : ℕ :=
  listMax List.length p.terms

/-- The zero polynomial. -/
@[expose] def zero : F2Poly := ⟨[]⟩

/-- The constant polynomial `1`. -/
@[expose] def one : F2Poly := ⟨[[]]⟩

/-- Addition (XOR) of two `F2Poly`s by term concatenation. -/
@[expose] def add (p q : F2Poly) : F2Poly := ⟨p.terms ++ q.terms⟩

/-- Multiplication of two `F2Poly`s by distributing monomial concatenation. -/
@[expose] def mul (p q : F2Poly) : F2Poly :=
  ⟨p.terms.flatMap fun a => q.terms.map fun b => a ++ b⟩

/-- Sum of a list of `F2Poly`s. -/
@[expose] def sumList (ps : List F2Poly) : F2Poly := ⟨ps.flatMap F2Poly.terms⟩

/-- Folding `xor` from an initial Boolean `b` splits off `b` on the left. -/
theorem foldl_xor_init (b : Bool) (l : List Bool) :
    l.foldl xor b = (b ^^ l.foldl xor false) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ a), ih a, Bool.xor_assoc]

private theorem foldl_xor_append (l₁ l₂ : List Bool) :
    (l₁ ++ l₂).foldl xor false = (l₁.foldl xor false ^^ l₂.foldl xor false) := by
  rw [List.foldl_append, foldl_xor_init]

/-- Rewriting `eval`'s fold via `List.map (evalMonomial x)`. -/
theorem foldl_evalMonomial_eq_map {m : ℕ} (x : BitString m) (ts : List (List ℕ)) :
    ts.foldl (fun acc mon => acc ^^ evalMonomial x mon) false =
      (ts.map (evalMonomial x)).foldl xor false := by
  have h (b : Bool) : ts.foldl (fun acc mon => acc ^^ evalMonomial x mon) b =
      (ts.map (evalMonomial x)).foldl xor b := by
    induction ts generalizing b with
    | nil => rfl
    | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih]
  exact h false

@[simp, scoped grind =]
theorem evalMonomial_nil {m : ℕ} (x : BitString m) : evalMonomial x [] = true := rfl

@[simp, scoped grind =]
theorem evalMonomial_append {m : ℕ} (x : BitString m) (a b : List ℕ) :
    evalMonomial x (a ++ b) = (evalMonomial x a && evalMonomial x b) := by
  simp [evalMonomial, List.all_append]

@[simp, scoped grind =]
theorem eval_zero {m : ℕ} (x : BitString m) : zero.eval x = false := rfl

@[simp, scoped grind =]
theorem eval_one {m : ℕ} (x : BitString m) : one.eval x = true := rfl

@[simp, scoped grind =]
theorem eval_add {m : ℕ} (p q : F2Poly) (x : BitString m) :
    (p.add q).eval x = (p.eval x ^^ q.eval x) := by
  simp only [eval, add, foldl_evalMonomial_eq_map, List.map_append, foldl_xor_append]

/-- Distributing a constant Boolean `&&` across an XOR fold. -/
theorem foldl_xor_map_and (c : Bool) (l : List Bool) :
    (l.map (c && ·)).foldl xor false = (c && l.foldl xor false) := by
  cases c
  · induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, Bool.false_and, List.foldl_cons, Bool.false_xor] at ih ⊢
      exact ih
  · simp

@[simp, scoped grind =]
theorem eval_mul {m : ℕ} (p q : F2Poly) (x : BitString m) :
    (p.mul q).eval x = (p.eval x && q.eval x) := by
  rcases p with ⟨ts⟩
  induction ts with
  | nil => simp [mul, eval]
  | cons a ts ih =>
    have hcons : (⟨a :: ts⟩ : F2Poly).eval x = (evalMonomial x a ^^ (⟨ts⟩ : F2Poly).eval x) := by
      rw [eval, foldl_evalMonomial_eq_map, List.map_cons, List.foldl_cons, Bool.false_xor,
        foldl_xor_init, eval, foldl_evalMonomial_eq_map]
    have hmul : (⟨a :: ts⟩ : F2Poly).mul q =
        (⟨q.terms.map (a ++ ·)⟩ : F2Poly).add ((⟨ts⟩ : F2Poly).mul q) := rfl
    rw [hmul, eval_add, ih, hcons]
    have hpart : (⟨q.terms.map (a ++ ·)⟩ : F2Poly).eval x = (evalMonomial x a && q.eval x) := by
      simp only [eval, foldl_evalMonomial_eq_map, List.map_map, Function.comp_def,
        evalMonomial_append]
      simpa [List.map_map, Function.comp_def] using
        foldl_xor_map_and (evalMonomial x a) (q.terms.map (evalMonomial x))
    rw [hpart]
    cases evalMonomial x a <;> cases (⟨ts⟩ : F2Poly).eval x <;> cases q.eval x <;> rfl

@[simp, scoped grind =]
theorem eval_sumList {m : ℕ} (ps : List F2Poly) (x : BitString m) :
    (sumList ps).eval x = (ps.map (eval · x)).foldl xor false := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : sumList (p :: ps) = p.add (sumList ps) := rfl
    rw [h, eval_add, ih, List.map_cons, List.foldl_cons, Bool.false_xor]
    exact (foldl_xor_init (p.eval x) (ps.map (eval · x))).symm

@[simp, scoped grind =]
theorem length_terms_add (p q : F2Poly) :
    (p.add q).terms.length = p.terms.length + q.terms.length := by
  simp [add]

@[simp, scoped grind =]
theorem length_terms_mul (p q : F2Poly) :
    (p.mul q).terms.length = p.terms.length * q.terms.length := by
  simp [mul, List.length_flatMap]

theorem degree_le_iff (p : F2Poly) (d : ℕ) :
    p.degree ≤ d ↔ ∀ mon ∈ p.terms, mon.length ≤ d :=
  List.foldr_map_max_le_iff List.length

theorem degree_add_le (p q : F2Poly) : (p.add q).degree ≤ max p.degree q.degree := by
  rw [degree_le_iff]
  intro mon hm
  simp only [add, List.mem_append] at hm
  rcases hm with h | h
  · exact (le_listMax h).trans (le_max_left _ _)
  · exact (le_listMax h).trans (le_max_right _ _)

theorem degree_mul_le (p q : F2Poly) : (p.mul q).degree ≤ p.degree + q.degree := by
  rw [degree_le_iff]
  intro mon hm
  simp only [mul, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨a, ha, b, hb, rfl⟩
  rw [List.length_append]
  exact Nat.add_le_add (le_listMax ha) (le_listMax hb)

theorem degree_sumList_le {ps : List F2Poly} {d : ℕ} (h : ∀ p ∈ ps, p.degree ≤ d) :
    (sumList ps).degree ≤ d := by
  rw [degree_le_iff]
  intro mon hm
  simp only [sumList, List.mem_flatMap] at hm
  rcases hm with ⟨p, hp, hmon⟩
  exact (le_listMax hmon).trans (h p hp)

/-- Denotation of `p : F2Poly` in `MvPolynomial (Fin m) (ZMod 2)`. Out-of-range indices are mapped
to zero. -/
noncomputable def toMvPoly (m : ℕ) (p : F2Poly) : MvPolynomial (Fin m) (ZMod 2) :=
  (p.terms.map fun mon =>
    (mon.map fun i => if h : i < m then MvPolynomial.X ⟨i, h⟩ else 0).prod).sum

private theorem eval_toMvPoly_monomial {m : ℕ} (x : BitString m) (mon : List ℕ) :
    MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i))
        (mon.map fun i =>
          if h : i < m then MvPolynomial.X ⟨i, h⟩ else (0 : MvPolynomial (Fin m) (ZMod 2))).prod =
      bitVal (ZMod 2) (evalMonomial x mon) := by
  induction mon with
  | nil => simp [evalMonomial, bitVal]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, evalMonomial, List.all_cons]
    split_ifs with h
    · simp only [eval_X]
      cases x ⟨i, h⟩ <;> cases l.all _ <;> simp [bitVal]
    · simp [bitVal]

private theorem bitVal_foldl_xor (l : List Bool) :
    bitVal (ZMod 2) (l.foldl xor false) = (l.map (bitVal (ZMod 2))).sum := by
  induction l with
  | nil => simp [bitVal]
  | cons a l ih =>
    rw [List.foldl_cons, Bool.false_xor, foldl_xor_init, List.map_cons, List.sum_cons, ← ih]
    cases a <;> cases l.foldl xor false <;> decide

/-- `p.toMvPoly m` agrees with `p.eval` on every `BitString m`. -/
theorem eval_toMvPoly {m : ℕ} (p : F2Poly) (x : BitString m) :
    MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) (p.toMvPoly m) =
      bitVal (ZMod 2) (p.eval x) := by
  rw [toMvPoly, eval, foldl_evalMonomial_eq_map, bitVal_foldl_xor, map_list_sum, List.map_map,
    List.map_map]
  congr 1
  exact List.map_congr_left fun mon _ => eval_toMvPoly_monomial x mon

private theorem totalDegree_list_sum_le {σ R : Type*} [CommSemiring R]
    (l : List (MvPolynomial σ R)) {d : ℕ} (h : ∀ p ∈ l, p.totalDegree ≤ d) :
    l.sum.totalDegree ≤ d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact (totalDegree_add a l.sum).trans
      (max_le (h a List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem a hp)))

private theorem totalDegree_list_prod_le {σ R : Type*} [CommSemiring R]
    (l : List (MvPolynomial σ R)) :
    l.prod.totalDegree ≤ (l.map MvPolynomial.totalDegree).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (totalDegree_mul a l.prod).trans (Nat.add_le_add_left ih _)

/-- The `MvPolynomial.totalDegree` of `p.toMvPoly m` is at most `p.degree`. -/
theorem totalDegree_toMvPoly_le (m : ℕ) (p : F2Poly) :
    (p.toMvPoly m).totalDegree ≤ p.degree := by
  refine totalDegree_list_sum_le _ fun q hq => ?_
  rw [List.mem_map] at hq
  rcases hq with ⟨mon, hmon, rfl⟩
  refine (totalDegree_list_prod_le _).trans ?_
  have h1 : ((mon.map fun i => if h : i < m then MvPolynomial.X ⟨i, h⟩
      else (0 : MvPolynomial (Fin m) (ZMod 2))).map MvPolynomial.totalDegree).sum ≤ mon.length := by
    rw [List.map_map]
    calc ((mon.map _).sum) ≤ (mon.map fun _ => 1).sum :=
          List.sum_le_sum fun i _ => by
            dsimp only [Function.comp_apply]
            split_ifs
            · rw [totalDegree_X]
            · simp
      _ = mon.length := by simp
  exact h1.trans (le_listMax hmon)

/-- Polynomial-time addition of `F2Poly`s. -/
@[fun_prop]
theorem computableInPolyTime_add :
    ComputableInPolyTime (fun p : F2Poly × F2Poly => p.1.add p.2)
      (encProd encF2Poly encF2Poly) encF2Poly := by
  polytime [add]

/-- Polynomial-time multiplication of `F2Poly`s. -/
@[fun_prop]
theorem computableInPolyTime_mul :
    ComputableInPolyTime (fun p : F2Poly × F2Poly => p.1.mul p.2)
      (encProd encF2Poly encF2Poly) encF2Poly := by
  polytime [mul]

end F2Poly

/-! ### 2. Computable binomial parity and `𝔽₂` window interpolation -/

/-- Parity of `Nat.choose n k`, computed in binary via Lucas's theorem. -/
@[expose] def chooseMod2 (n k : ℕ) : Bool :=
  (List.range k.size).all fun i => !(k.bits.getD i false) || n.bits.getD i false

private theorem bits_getD_eq_testBit (n i : ℕ) : n.bits.getD i false = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp [Nat.zero_bits]
  | bit b n ih =>
    by_cases hbn : Nat.bit b n = 0
    · rw [hbn]
      simp [Nat.zero_bits]
    · rw [Nat.bits_append_bit _ _ (by
        intro hn; subst hn; cases b <;> simp_all [Nat.bit])]
      cases i with
      | zero => simp
      | succ i =>
        rw [List.getD_cons_succ, ih, Nat.testBit_bit_succ]

/-- **Lucas's theorem mod 2:** `chooseMod2 n k = decide (n.choose k % 2 = 1)`. -/
theorem chooseMod2_eq (n k : ℕ) : chooseMod2 n k = decide (n.choose k % 2 = 1) := by
  have h1 : chooseMod2 n k = true ↔ ∀ i, k.testBit i = true → n.testBit i = true := by
    simp only [chooseMod2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      bits_getD_eq_testBit]
    constructor
    · intro h i hi
      have hlt : i < k.size := by
        by_contra hge
        have hlt2 : k < 2 ^ i := (Nat.lt_size_self k).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))
        simp [Nat.testBit_lt_two_pow hlt2] at hi
      exact (h i hlt).resolve_left (by simp [hi])
    · intro h i _
      cases hk : k.testBit i
      · exact Or.inl rfl
      · exact Or.inr (h i hk)
  rw [Bool.eq_iff_iff, h1, decide_eq_true_iff]
  clear h1
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hluc : n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 := by
        have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := k)
        simpa [Nat.ModEq] using this
      rw [hluc]
      have ih' := ih (k / 2) (Nat.div_lt_self hk (by decide)) (n / 2)
      have htb (m i : ℕ) : m.testBit (i + 1) = (m / 2).testBit i := by
        simp [Nat.testBit_succ]
      have htb0 (m : ℕ) : m.testBit 0 = decide (m % 2 = 1) := by
        simp [Nat.testBit_zero]
      constructor
      · intro hall
        have h0 := hall 0
        have hrec : (n / 2).choose (k / 2) % 2 = 1 :=
          ih'.mp fun i hi => by simpa [htb] using hall (i + 1) (by simpa [htb] using hi)
        rw [htb0, htb0] at h0
        have hnm : (n % 2).choose (k % 2) = 1 := by
          have : n % 2 < 2 := Nat.mod_lt n (by decide)
          have : k % 2 < 2 := Nat.mod_lt k (by decide)
          interval_cases hn' : n % 2 <;> interval_cases hk' : k % 2 <;> simp_all
        rw [hnm, one_mul, hrec]
      · intro hmod
        have hboth : (n % 2).choose (k % 2) % 2 = 1 ∧ (n / 2).choose (k / 2) % 2 = 1 := by
          rw [Nat.mul_mod] at hmod
          have hA : (n % 2).choose (k % 2) % 2 < 2 := Nat.mod_lt _ (by decide)
          have hB : (n / 2).choose (k / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
          interval_cases h1 : (n % 2).choose (k % 2) % 2 <;>
            interval_cases h2 : (n / 2).choose (k / 2) % 2 <;> simp_all
        intro i
        cases i with
        | zero =>
          rw [htb0, htb0]
          have : n % 2 < 2 := Nat.mod_lt n (by decide)
          have : k % 2 < 2 := Nat.mod_lt k (by decide)
          interval_cases hn' : n % 2 <;> interval_cases hk' : k % 2 <;> simp_all
        | succ i =>
          rw [htb, htb]
          exact ih'.mpr hboth.2 i

/-- Binary polynomial-time computability of `chooseMod2`. -/
@[fun_prop]
theorem computableInPolyTime_chooseMod2 :
    ComputableInPolyTime (fun p : ℕ × ℕ => chooseMod2 p.1 p.2)
      (encProd encNat encNat) encBool := by
  have _ : ComputableInPolyTime Nat.size encNat encUnary := binary_size
  have _ : ComputableInPolyTime Nat.bits encNat encBits := of_eq fun _ => rfl
  polytime [chooseMod2]

/-- One step of constructive `𝔽₂` binomial-basis interpolation on a window starting at `a`.
Given the current table of values `vals` (length `r`) of a discrete derivative, its leading
entry is `vals.headD false`, and its forward difference table over `𝔽₂` is
`vals.zipWith xor vals.tail`. -/
@[expose] def diffStepF2 (vals : List Bool) : List Bool :=
  vals.zipWith xor vals.tail

/-- Constructive `𝔽₂` interpolation coefficients `α_0, …, α_{t-1}` on `[a, a + t)` for a Boolean
table `vals` of length `t`, satisfying
`∑ j < t, α_j · (w.choose j mod 2) = vals[w - a]` for `a ≤ w < a + t`. -/
@[expose] def chooseInterpolantF2 (a : ℕ) : List Bool → List Bool
  | [] => []
  | v :: rest =>
    let tailCoeffs := chooseInterpolantF2 a (diffStepF2 (v :: rest))
    let primA := (tailCoeffs.zipIdx.map fun p =>
      p.1 && chooseMod2 a (p.2 + 1)).foldl xor false
    (v ^^ primA) :: tailCoeffs
termination_by l => l.length
decreasing_by
  simp [diffStepF2]

/-- Length of `chooseInterpolantF2 a vals` equals `vals.length`. -/
@[simp, scoped grind =]
theorem length_chooseInterpolantF2 (a : ℕ) (vals : List Bool) :
    (chooseInterpolantF2 a vals).length = vals.length := by
  fun_induction chooseInterpolantF2 a vals with
  | case1 => rfl
  | case2 v rest tailCoeffs primA ih =>
    rw [List.length_cons, ih, diffStepF2, List.length_zipWith, List.length_cons, List.tail_cons]
    omega

/-- Evaluate a binomial-basis `𝔽₂` coefficient list at weight `w`. -/
@[expose] def evalChooseBasisF2 (coeffs : List Bool) (w : ℕ) : Bool :=
  (coeffs.zipIdx.map fun p => p.1 && chooseMod2 w p.2).foldl xor false

private theorem evalChooseBasisF2_shift_step (cs : List Bool) (w : ℕ) :
    ((cs.zipIdx.map fun p => p.1 && chooseMod2 (w + 1) (p.2 + 1)).foldl xor false) =
      (((cs.zipIdx.map fun p => p.1 && chooseMod2 w (p.2 + 1)).foldl xor false) ^^
        evalChooseBasisF2 cs w) := by
  have h1 : ∀ (k : ℕ) (l : List Bool),
      ((l.zipIdx k).map fun p => p.1 && chooseMod2 (w + 1) (p.2 + 1)).foldl xor false =
        (((l.zipIdx k).map fun p => p.1 && chooseMod2 w (p.2 + 1)).foldl xor false ^^
          ((l.zipIdx k).map fun p => p.1 && chooseMod2 w p.2).foldl xor false) := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons b l ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.foldl_cons, Bool.false_xor]
      rw [F2Poly.foldl_xor_init (b && chooseMod2 (w + 1) (k + 1)),
        F2Poly.foldl_xor_init (b && chooseMod2 w (k + 1)),
        F2Poly.foldl_xor_init (b && chooseMod2 w k), ih (k + 1)]
      have hpas : chooseMod2 (w + 1) (k + 1) = (chooseMod2 w (k + 1) ^^ chooseMod2 w k) := by
        rw [chooseMod2_eq, chooseMod2_eq, chooseMod2_eq, Nat.choose_succ_succ, Nat.add_mod]
        have hA := Nat.mod_lt (w.choose k) (by decide : 0 < 2)
        have hB := Nat.mod_lt (w.choose (k + 1)) (by decide : 0 < 2)
        interval_cases h1 : w.choose k % 2 <;> interval_cases h2 : w.choose (k + 1) % 2 <;> decide
      rw [hpas]
      generalize chooseMod2 w (k + 1) = x1
      generalize chooseMod2 w k = x2
      generalize ((l.zipIdx (k + 1)).map fun p =>
        p.1 && chooseMod2 w (p.2 + 1)).foldl xor false = y1
      generalize ((l.zipIdx (k + 1)).map fun p => p.1 && chooseMod2 w p.2).foldl xor false = y2
      cases b <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  exact h1 0 cs

/-- **Exactness of `chooseInterpolantF2`**: for every `k < vals.length`, evaluating the interpolated
binomial basis at `a + k` recovers `vals[k]`. -/
theorem evalChooseBasisF2_chooseInterpolantF2 (a : ℕ) (vals : List Bool) :
    ∀ k (hk : k < vals.length),
      evalChooseBasisF2 (chooseInterpolantF2 a vals) (a + k) = vals[k] := by
  fun_induction chooseInterpolantF2 a vals with
  | case1 => intro k hk; cases hk
  | case2 v rest tailCoeffs primA ih =>
    have hstep (w : ℕ) : evalChooseBasisF2 ((v ^^ primA) :: tailCoeffs) w =
        ((v ^^ primA) ^^
          (tailCoeffs.zipIdx.map fun p => p.1 && chooseMod2 w (p.2 + 1)).foldl xor false) := by
      unfold evalChooseBasisF2
      rw [List.zipIdx_cons, List.map_cons, List.foldl_cons, Bool.false_xor, F2Poly.foldl_xor_init]
      have h0 : chooseMod2 w 0 = true := by simp [chooseMod2_eq]
      rw [h0, Bool.and_true]
      congr 2
      rw [List.zipIdx_succ, List.map_map]
      rfl
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, hstep, List.getElem_cons_zero]
      change ((v ^^ primA) ^^ primA) = v
      cases v <;> cases primA <;> rfl
    | succ k ihk =>
      have hk_prev : k < (v :: rest).length := by omega
      have hprev := ihk hk_prev
      have hdiff_k : k < (diffStepF2 (v :: rest)).length := by
        simp only [diffStepF2, List.length_zipWith, List.length_cons, List.tail_cons]
        simp only [List.length_cons] at hk
        omega
      have hih_diff := ih k hdiff_k
      have hdiff_val :
          (diffStepF2 (v :: rest))[k]'hdiff_k = ((v :: rest)[k] ^^ (v :: rest)[k + 1]) := by
        simp [diffStepF2]
      rw [Nat.add_succ, hstep, evalChooseBasisF2_shift_step, hih_diff, hdiff_val]
      rw [hstep] at hprev
      set t1 := (tailCoeffs.zipIdx.map fun p => p.1 && chooseMod2 (a + k) (p.2 + 1)).foldl xor false
      set c1 := (v :: rest)[k]
      set c2 := (v :: rest)[k + 1]
      have hprev' : ((v ^^ primA) ^^ t1) = c1 := hprev
      rw [← Bool.xor_assoc, hprev']
      cases c1 <;> cases c2 <;> rfl

/-- Iterative forward-difference table built bottom-up from `vals` for polynomial-time execution of
`chooseInterpolantF2` on `MultiTapeTM`. -/
@[expose] def diffTables (vals : List Bool) : List (List Bool) :=
  ((List.range vals.length).foldl
    (fun acc _ => match acc with
      | [] => []
      | cur :: _ => diffStepF2 cur :: acc)
    [vals])

private theorem diffTables_eq (vals : List Bool) :
    ∀ k ≤ vals.length,
      ((List.range k).foldl
        (fun acc _ => match acc with
          | [] => []
          | cur :: _ => diffStepF2 cur :: acc)
        [vals]) =
        (List.range (k + 1)).reverse.map (fun j => diffStepF2^[j] vals) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    have hhead : ((List.range (k + 1)).reverse.map fun j => diffStepF2^[j] vals) =
        diffStepF2^[k] vals :: ((List.range k).reverse.map fun j => diffStepF2^[j] vals) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
    conv_lhs => rw [hhead]
    dsimp only
    rw [List.range_succ (n := k + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, Function.iterate_succ_apply', hhead]

private def chooseInterpolantF2Iter (a : ℕ) (vals : List Bool) : List Bool :=
  (diffTables vals).tail.foldl
    (fun tailCoeffs cur =>
      let v := cur.headD false
      let primA := (tailCoeffs.zipIdx.map fun p =>
        p.1 && chooseMod2 a (p.2 + 1)).foldl xor false
      (v ^^ primA) :: tailCoeffs)
    []

private theorem chooseInterpolantF2Iter_eq (a : ℕ) (vals : List Bool) :
    chooseInterpolantF2Iter a vals = chooseInterpolantF2 a vals := by
  have hgen : ∀ (n : ℕ) (l : List Bool), l.length = n →
      (((List.range n).reverse.map fun j => diffStepF2^[j] l).foldl
        (fun tailCoeffs cur =>
          let v := cur.headD false
          let primA := (tailCoeffs.zipIdx.map fun p =>
            p.1 && chooseMod2 a (p.2 + 1)).foldl xor false
          (v ^^ primA) :: tailCoeffs)
        []) = chooseInterpolantF2 a l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => simp [chooseInterpolantF2]
      | cons _ _ => simp at hl
    | succ n ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons v rest =>
        rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen : (diffStepF2 (v :: rest)).length = n := by simpa [diffStepF2] using hl
        have hmap : ((List.range n).map (· + 1)).reverse.map (fun j => diffStepF2^[j] (v :: rest)) =
            (List.range n).reverse.map (fun j => diffStepF2^[j] (diffStepF2 (v :: rest))) := by
          rw [List.map_reverse, List.map_map, List.map_reverse]
          rfl
        rw [hmap, ih (diffStepF2 (v :: rest)) hlen]
        simp [chooseInterpolantF2]
  unfold chooseInterpolantF2Iter diffTables
  rw [diffTables_eq vals vals.length le_rfl, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.tail_cons]
  exact hgen vals.length vals rfl

private theorem length_iterate_diffStepF2_le (vals : List Bool) (j : ℕ) :
    (diffStepF2^[j] vals).length ≤ vals.length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (by simp [diffStepF2] : (diffStepF2 (diffStepF2^[j] vals)).length ≤ _).trans ih

private theorem foldl_const_eq_range {α β : Type*} (f : β → β) (init : β) (l : List α) :
    l.foldl (fun acc _ => f acc) init = (List.range l.length).foldl (fun acc _ => f acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons _ rest ih =>
    rw [List.foldl_cons, List.length_cons, List.range_succ_eq_map, List.foldl_cons]
    have hmap : ∀ (xs : List ℕ) (g : ℕ → ℕ) (b : β),
        (xs.map g).foldl (fun acc _ => f acc) b = xs.foldl (fun acc _ => f acc) b := by
      intro xs g b
      induction xs generalizing b with
      | nil => rfl
      | cons _ xs ihx => exact ihx (f b)
    rw [hmap (List.range rest.length) (· + 1) (f init), ← ih]

private theorem primA_eq_range (a : ℕ) (cs : List Bool) :
    (cs.zipIdx.map fun p => p.1 && chooseMod2 a (p.2 + 1)).foldl xor false =
      ((List.range cs.length).map fun j =>
        cs.getD j false && chooseMod2 a (j + 1)).foldl xor false := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range,
      List.getD_eq_getElem?_getD]
    have hi : i < cs.length := by simpa using h2
    simp [hi]

private theorem foldl_cons_length {α β : Type*} (f : List α → β → α) (init : List α)
    (l : List β) :
    (l.foldl (fun acc b => f acc b :: acc) init).length = init.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.length_cons, List.length_cons]
    omega

/-- Polynomial-time computability of the iterated `𝔽₂` forward-difference table `diffTables`. -/
theorem computableInPolyTime_diffTables :
    ComputableInPolyTime diffTables encBits (encList encBits) := by
  let dtStep : List (List Bool) → List (List Bool) := fun acc =>
    match acc with
    | [] => []
    | cur :: _ => diffStepF2 cur :: acc
  have hdtStep : ComputableInPolyTime (fun q : List (List Bool) × Bool => dtStep q.1)
      (encProd (encList encBits) encBool) (encList encBits) := by
    have hdiff : ComputableInPolyTime diffStepF2 encBits encBits := by polytime [diffStepF2]
    have hraw : ComputableInPolyTime
        (fun q : List (List Bool) × Bool =>
          if decide (q.1.length = 0) then [] else diffStepF2 (q.1.headD []) :: q.1)
        (encProd (encList encBits) encBool) (encList encBits) := by polytime
    exact hraw.of_enc_eq fun q => by cases q.1 <;> simp [dtStep]
  have heq : diffTables = fun vals => vals.foldl (fun acc _ => dtStep acc) [vals] := by
    funext vals
    exact (foldl_const_eq_range dtStep [vals] vals).symm
  rw [heq]
  refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits)
    (id' (encIn := encBits)) (by polytime) hdtStep
    (B := fun vals => (vals.length + 1) * (2 * vals.length + 1))
    (PolyBounded.of_forall_le 3 2 fun vals => by
      simp only [encBits_apply]; nlinarith)
    fun vals i hi => ?_
  rw [foldl_const_eq_range, List.length_take, Nat.min_eq_left hi]
  have htab := diffTables_eq vals i hi
  change (encList encBits ((List.range i).foldl (fun acc _ => dtStep acc) [vals])).length ≤ _
  rw [htab]
  refine length_encList_le_mul encBits (by simp; omega) fun w hw => ?_
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hw
  rcases hw with ⟨j, _, rfl⟩
  simpa [encBits_apply] using length_iterate_diffStepF2_le vals j

/-- Polynomial-time computability of `chooseInterpolantF2` (binary window start `a`, bit-list
table `vals` of length `t`). -/
@[fun_prop]
theorem computableInPolyTime_chooseInterpolantF2 :
    ComputableInPolyTime (fun p : ℕ × List Bool => chooseInterpolantF2 p.1 p.2)
      (encProd encNat encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        let primA := ((List.range q.1.2.length).map fun j =>
          q.1.2.getD j false && chooseMod2 q.1.1 (j + 1)).foldl xor false
        (q.2.headD false ^^ primA) :: q.1.2)
      (encProd (encProd encNat encBits) encBits) encBits := by polytime
  have hlist : ComputableInPolyTime (fun p : ℕ × List Bool => (diffTables p.2).tail)
      (encProd encNat encBits) (encList encBits) := by
    have : ComputableInPolyTime List.tail (encList encBits) (encList encBits) := by polytime
    exact this.comp (computableInPolyTime_diffTables.comp (ComputableInPolyTime.snd _ _))
  have hiter : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((diffTables p.2).tail).foldl
          (fun tailCoeffs cur =>
            let primA := ((List.range tailCoeffs.length).map fun j =>
              tailCoeffs.getD j false && chooseMod2 p.1 (j + 1)).foldl xor false
            (cur.headD false ^^ primA) :: tailCoeffs)
          [])
      (encProd encNat encBits) encBits := by
    refine ComputableInPolyTime.foldlWith (encA := encBits) (encL := encList encBits)
      (par := Prod.fst) (list := fun p : ℕ × List Bool => (diffTables p.2).tail)
      (init := fun _ => [])
      (step := fun a tailCoeffs cur =>
        let primA := ((List.range tailCoeffs.length).map fun j =>
          tailCoeffs.getD j false && chooseMod2 a (j + 1)).foldl xor false
        (cur.headD false ^^ primA) :: tailCoeffs)
      (ComputableInPolyTime.fst _ _) hlist (const []) hstep
      (B := fun p => (encProd encNat encBits p).length)
      (PolyBounded.of_forall_le 1 1 fun p => by simp)
      fun p i hi => ?_
    rw [encBits_apply, foldl_cons_length, List.length_nil, Nat.zero_add,
      List.length_take, Nat.min_eq_left hi]
    have hlen : (diffTables p.2).tail.length = p.2.length := by
      unfold diffTables
      rw [diffTables_eq p.2 p.2.length le_rfl]
      simp
    have hp : (encBits p.2).length ≤ (encProd encNat encBits p).length := by enc_len
    simp only [encBits_apply] at hp
    omega
  exact hiter.of_enc_eq fun p => congrArg encBits <| by
    rw [← chooseInterpolantF2Iter_eq p.1 p.2]
    unfold chooseInterpolantF2Iter
    congr 1
    funext tailCoeffs cur
    simp [primA_eq_range]

/-! ### 3. Iterative `k`-sublist enumeration (`sublistsOfLen`) -/

/-- One flatMap step of iterative `k`-sublist generation on `(remaining, tail, picked)`. -/
@[expose] def sublistsStep : ℕ × List ℕ × List ℕ → List (ℕ × List ℕ × List ℕ)
  | (0, _, picked) => [(0, [], picked)]
  | (r + 1, tail, picked) =>
    (List.range tail.length).map fun idx =>
      (r, tail.drop (idx + 1), tail.getD idx 0 :: picked)

/-- Iterative `k`-sublist enumeration matching `List.sublistsLen k xs` (up to element reversal),
designed for direct `linearPolyBox` `MultiTapeTM` certification via `iterFlatMap`. -/
@[expose] def sublistsOfLen (k : ℕ) (xs : List ℕ) : List (List ℕ) :=
  ((fun L : List (ℕ × List ℕ × List ℕ) => L.flatMap sublistsStep)^[k] [(k, xs, [])]).map
    fun (_, _, picked) => picked

/-- Iterating a `flatMap` distributes over list append. -/
theorem flatMap_iterate_append {α : Type*} (f : α → List α) (k : ℕ) (l₁ l₂ : List α) :
    (fun L : List α => L.flatMap f)^[k] (l₁ ++ l₂) =
      ((fun L : List α => L.flatMap f)^[k] l₁) ++ ((fun L : List α => L.flatMap f)^[k] l₂) := by
  induction k generalizing l₁ l₂ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, List.flatMap_append]
    exact ih _ _

/-- Iterating a `flatMap` on the empty list stays empty. -/
theorem flatMap_iterate_nil {α : Type*} (f : α → List α) (k : ℕ) :
    (fun L : List α => L.flatMap f)^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply, ih]

private theorem sublistsStep_iter_zero (k : ℕ) (xs mon : List ℕ) :
    ((fun L => L.flatMap sublistsStep)^[k] [(0, xs, mon)]).map (·.2.2) = [mon] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sublistsStep]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa [sublistsStep] using ih

private theorem sublistsStep_iter_succ_cons (k d a : ℕ) (rest mon : List ℕ) :
    (fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, a :: rest, mon)] =
      ((fun L => L.flatMap sublistsStep)^[k] [(d, rest, a :: mon)]) ++
        ((fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, rest, mon)]) := by
  rw [Function.iterate_succ_apply (n := k), Function.iterate_succ_apply (n := k)]
  have h1 : [(d + 1, a :: rest, mon)].flatMap sublistsStep =
      [(d, rest, a :: mon)] ++ [(d + 1, rest, mon)].flatMap sublistsStep := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sublistsStep,
      List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.singleton_append]
  rw [h1, flatMap_iterate_append]

private theorem sublistsStep_iter_succ_nil (k d : ℕ) (mon : List ℕ) :
    (fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, [], mon)] = [] := by
  rw [Function.iterate_succ_apply]
  simpa [sublistsStep] using flatMap_iterate_nil sublistsStep k

/-- Iterating `sublistsStep` from a non-empty suffix `mon` appends `mon` to every picked sublist. -/
theorem sublistsStep_iter_map_append (xs : List ℕ) :
    ∀ (k d : ℕ) (mon : List ℕ), d ≤ k →
      ((fun L => L.flatMap sublistsStep)^[k] [(d, xs, mon)]).map (fun (_, _, picked) => picked) =
        (((fun L => L.flatMap sublistsStep)^[k] [(d, xs, [])]).map
          (fun (_, _, picked) => picked)).map (· ++ mon) := by
  induction xs with
  | nil =>
    intro k d mon hdk
    cases d with
    | zero => simp [sublistsStep_iter_zero]
    | succ d =>
      cases k with
      | zero => omega
      | succ k => simp [sublistsStep_iter_succ_nil]
  | cons a rest ih =>
    intro k d mon hdk
    cases d with
    | zero => simp [sublistsStep_iter_zero]
    | succ d =>
      cases k with
      | zero => omega
      | succ k =>
        rw [sublistsStep_iter_succ_cons, sublistsStep_iter_succ_cons, List.map_append,
          List.map_append, List.map_append]
        congr 1
        · rw [ih k d (a :: mon) (by omega), ih k d [a] (by omega),
            List.map_map (g := (· ++ mon))]
          exact List.map_congr_left fun s _ => by simp [List.append_assoc]
        · exact ih (k + 1) (d + 1) mon hdk

/-- Running `sublistsStep` for `m ≥ d` steps produces the same picked lists as `sublistsOfLen d`. -/
theorem sublistsStep_iter_extra (xs : List ℕ) (m d : ℕ) (hdm : d ≤ m) :
    ((fun L => L.flatMap sublistsStep)^[m] [(d, xs, [])]).map (fun (_, _, picked) => picked) =
      sublistsOfLen d xs := by
  have htail : ∀ (r : ℕ) (L : List (ℕ × List ℕ × List ℕ)),
      (∀ x ∈ L, x.1 = 0) →
      ((fun M => M.flatMap sublistsStep)^[r] L).map (·.2.2) = L.map (·.2.2) := by
    intro r
    induction r with
    | zero => intro L _; rfl
    | succ r ihr =>
      intro L hL
      rw [Function.iterate_succ_apply]
      have hstep0 : L.flatMap sublistsStep = L.map fun x => (0, [], x.2.2) := by
        induction L with
        | nil => rfl
        | cons x L ihL =>
          rcases x with ⟨rx, xtl, xpicked⟩
          have hx0 : rx = 0 := hL (rx, xtl, xpicked) List.mem_cons_self
          subst hx0
          simp only [List.flatMap_cons, List.map_cons, sublistsStep, List.singleton_append]
          congr 1
          exact ihL fun y hy => hL y (List.mem_cons_of_mem _ hy)
      rw [hstep0, ihr _ (by simp), List.map_map]
      rfl
  have hzero : ∀ (t : ℕ) (L : List (ℕ × List ℕ × List ℕ)),
      (∀ x ∈ L, x.1 ≤ t) →
      ∀ x ∈ (fun M => M.flatMap sublistsStep)^[t] L, x.1 = 0 := by
    intro t
    induction t with
    | zero => intro L hL x hx; exact Nat.le_zero.mp (hL x hx)
    | succ t iht =>
      intro L hL x hx
      rw [Function.iterate_succ_apply] at hx
      refine iht _ (fun y hy => ?_) x hx
      obtain ⟨⟨rz, ztl, zpicked⟩, hz, hyz⟩ := List.mem_flatMap.mp hy
      have hzle : rz ≤ t + 1 := hL (rz, ztl, zpicked) hz
      cases rz with
      | zero =>
        simp only [sublistsStep, List.mem_singleton] at hyz
        subst hyz; omega
      | succ r =>
        simp only [sublistsStep, List.mem_map, List.mem_range] at hyz
        rcases hyz with ⟨_, _, rfl⟩
        omega
  obtain ⟨gap, hgap⟩ := Nat.exists_eq_add_of_le hdm
  rw [hgap, Nat.add_comm, Function.iterate_add_apply]
  exact htail gap _ (hzero d _ (by simp))

private theorem sublistsStep_iter_length (xs : List ℕ) :
    ∀ (r : ℕ) (mon : List ℕ) (t : ℕ), t ≤ r →
      ((fun L => L.flatMap sublistsStep)^[t] [(r, xs, mon)]).length = xs.length.choose t := by
  induction xs with
  | nil =>
    intro r mon t ht
    cases t with
    | zero => simp
    | succ t =>
      cases r with
      | zero => omega
      | succ r => simp [sublistsStep_iter_succ_nil]
  | cons a rest ih =>
    intro r mon t ht
    cases t with
    | zero => simp
    | succ t =>
      cases r with
      | zero => omega
      | succ r =>
        rw [sublistsStep_iter_succ_cons, List.length_append, ih r (a :: mon) t (by omega),
          ih (r + 1) mon (t + 1) ht, List.length_cons, Nat.choose_succ_succ]

/-- Exact number of `k`-sublists produced by `sublistsOfLen k xs`: `xs.length.choose k`. -/
@[simp, scoped grind =]
theorem length_sublistsOfLen (k : ℕ) (xs : List ℕ) :
    (sublistsOfLen k xs).length = xs.length.choose k := by
  simpa [sublistsOfLen] using sublistsStep_iter_length xs k [] k le_rfl

/-- Every sublist in `sublistsOfLen k xs` has length `k` and elements drawn from `xs`. -/
theorem mem_sublistsOfLen_spec {k : ℕ} {xs s : List ℕ} (hs : s ∈ sublistsOfLen k xs) :
    s.length = k ∧ ∀ i ∈ s, i ∈ xs := by
  have hgen : ∀ (xs : List ℕ) (m d : ℕ) (mon : List ℕ), d ≤ m →
      ∀ st ∈ (fun L => L.flatMap sublistsStep)^[m] [(d, xs, mon)],
        st.2.2.length = d + mon.length ∧ ∀ i ∈ st.2.2, i ∈ xs ∨ i ∈ mon := by
    intro xs
    induction xs with
    | nil =>
      intro m d mon hdm st hst
      cases d with
      | zero =>
        have hmem : st.2.2 ∈ [mon] :=
          sublistsStep_iter_zero m [] mon ▸ List.mem_map_of_mem hst
        simp only [List.mem_singleton] at hmem
        exact ⟨by simp [hmem], fun i hi => Or.inr (hmem ▸ hi)⟩
      | succ d =>
        cases m with
        | zero => omega
        | succ m => simp [sublistsStep_iter_succ_nil] at hst
    | cons a rest ih =>
      intro m d mon hdm st hst
      cases d with
      | zero =>
        have hmem : st.2.2 ∈ [mon] :=
          sublistsStep_iter_zero m (a :: rest) mon ▸ List.mem_map_of_mem hst
        simp only [List.mem_singleton] at hmem
        exact ⟨by simp [hmem], fun i hi => Or.inr (hmem ▸ hi)⟩
      | succ d =>
        cases m with
        | zero => omega
        | succ m =>
          rw [sublistsStep_iter_succ_cons, List.mem_append] at hst
          rcases hst with h1 | h2
          · obtain ⟨hl, hsub⟩ := ih m d (a :: mon) (by omega) st h1
            refine ⟨by simp [hl]; omega, fun i hi => ?_⟩
            rcases hsub i hi with hr | hm
            · exact Or.inl (List.mem_cons_of_mem a hr)
            · simp only [List.mem_cons] at hm
              rcases hm with rfl | hm'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr hm'
          · obtain ⟨hl, hsub⟩ := ih (m + 1) (d + 1) mon hdm st h2
            exact ⟨hl, fun i hi => (hsub i hi).imp (List.mem_cons_of_mem a) id⟩
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl, hsub⟩ := hgen xs k k [] le_rfl st hst
  exact ⟨by simpa using hl, fun i hi => (hsub i hi).resolve_right (by simp)⟩

private theorem nodup_sublistsStep_zero (m : ℕ) (xs mon : List ℕ) (hmn : mon.Nodup) :
    (∀ st ∈ (fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)], st.2.2.Nodup) ∧
      (((fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)]).map fun st =>
        st.2.2.toFinset).Nodup := by
  have hmap : ((fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)]).map (·.2.2) = [mon] :=
    sublistsStep_iter_zero m xs mon
  refine ⟨fun st hst => ?_, ?_⟩
  · have : st.2.2 ∈ [mon] := hmap ▸ List.mem_map_of_mem hst
    simp only [List.mem_singleton] at this
    exact this ▸ hmn
  · have : (((fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)]).map fun st =>
        st.2.2.toFinset) = [mon.toFinset] := by
      rw [show (fun st : ℕ × List ℕ × List ℕ => st.2.2.toFinset) = List.toFinset ∘ (·.2.2) from rfl,
        ← List.map_map, hmap]
      rfl
    rw [this]
    exact List.nodup_singleton _

/-- If `xs` has no duplicates, then every sublist in `sublistsOfLen k xs` is duplicate-free, and
distinct entries have distinct `Finset` images. -/
theorem nodup_sublistsOfLen_toFinset {k : ℕ} {xs : List ℕ} (hnd : xs.Nodup) :
    (∀ s ∈ sublistsOfLen k xs, s.Nodup) ∧ ((sublistsOfLen k xs).map List.toFinset).Nodup := by
  have hgen : ∀ (xs : List ℕ), xs.Nodup → ∀ (m d : ℕ) (mon : List ℕ), d ≤ m →
      mon.Nodup → (∀ i ∈ mon, i ∉ xs) →
      (∀ st ∈ (fun L => L.flatMap sublistsStep)^[m] [(d, xs, mon)], st.2.2.Nodup) ∧
        (((fun L => L.flatMap sublistsStep)^[m] [(d, xs, mon)]).map fun st =>
          st.2.2.toFinset).Nodup := by
    intro xs hxs
    induction xs with
    | nil =>
      intro m d mon hdm hmn _
      cases d with
      | zero => exact nodup_sublistsStep_zero m [] mon hmn
      | succ d =>
        cases m with
        | zero => omega
        | succ m => simp [sublistsStep_iter_succ_nil]
    | cons a rest ih =>
      intro m d mon hdm hmn hdisj
      rw [List.nodup_cons] at hxs
      cases d with
      | zero => exact nodup_sublistsStep_zero m (a :: rest) mon hmn
      | succ d =>
        cases m with
        | zero => omega
        | succ m =>
          have ha_not_mon : a ∉ mon := fun ha => hdisj a ha List.mem_cons_self
          have hdisj_l : ∀ i ∈ a :: mon, i ∉ rest := by
            intro i hi
            rcases List.mem_cons.mp hi with rfl | hi'
            · exact hxs.1
            · exact fun hr => hdisj i hi' (List.mem_cons_of_mem a hr)
          have hdisj_r : ∀ i ∈ mon, i ∉ rest := fun i hi hr =>
            hdisj i hi (List.mem_cons_of_mem a hr)
          obtain ⟨h1_nd, h1_fs⟩ := ih hxs.2 m d (a :: mon) (by omega)
            (List.nodup_cons.mpr ⟨ha_not_mon, hmn⟩) hdisj_l
          obtain ⟨h2_nd, h2_fs⟩ := ih hxs.2 (m + 1) (d + 1) mon hdm hmn hdisj_r
          rw [sublistsStep_iter_succ_cons]
          refine ⟨fun st hst => (List.mem_append.mp hst).elim (h1_nd st) (h2_nd st), ?_⟩
          rw [List.map_append, List.nodup_append]
          refine ⟨h1_fs, h2_fs, fun S hS1 S' hS2 heq => ?_⟩
          subst heq
          obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp hS1
          obtain ⟨st2, hst2, hS2eq⟩ := List.mem_map.mp hS2
          have h1_mem : a ∈ st1.2.2 := by
            have hmem := List.mem_map_of_mem (f := (·.2.2)) hst1
            rw [sublistsStep_iter_map_append rest m d (a :: mon) (by omega), List.mem_map] at hmem
            rcases hmem with ⟨pre, _, hpre⟩
            rw [← hpre]; simp
          have h2_not : a ∉ st2.2.2 := by
            have hmem := List.mem_map_of_mem (f := (·.2.2)) hst2
            rw [sublistsStep_iter_map_append rest (m + 1) (d + 1) mon hdm,
              sublistsStep_iter_extra rest (m + 1) (d + 1) hdm, List.mem_map] at hmem
            rcases hmem with ⟨pre, hpre, hpre_eq⟩
            rw [← hpre_eq, List.mem_append]
            rintro (hpre_a | hmon_a)
            · exact hxs.1 ((mem_sublistsOfLen_spec hpre).2 a hpre_a)
            · exact ha_not_mon hmon_a
          exact h2_not (List.mem_toFinset.mp (hS2eq ▸ List.mem_toFinset.mpr h1_mem))
  obtain ⟨h1, h2⟩ := hgen xs hnd k k [] le_rfl List.nodup_nil (by simp)
  exact ⟨fun s hs => by obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs; exact h1 st hst,
    by simpa [sublistsOfLen, List.map_map, Function.comp_def] using h2⟩

/-- Count of `k`-sublists of `xs` on which `F2Poly.evalMonomial x` is `true` equals
`(xs.countP bit).choose k`. -/
theorem countP_evalMonomial_sublistsOfLen {m : ℕ} (x : BitString m) (k : ℕ) (xs : List ℕ) :
    ((sublistsOfLen k xs).countP (F2Poly.evalMonomial x)) =
      (xs.countP fun i => if h : i < m then x ⟨i, h⟩ else false).choose k := by
  have hgen : ∀ (xs : List ℕ) (t d : ℕ), d ≤ t →
      (((fun L => L.flatMap sublistsStep)^[t] [(d, xs, [])]).map (·.2.2)).countP
          (F2Poly.evalMonomial x) =
        (xs.countP fun i => if h : i < m then x ⟨i, h⟩ else false).choose d := by
    intro xs
    induction xs with
    | nil =>
      intro t d hdt
      cases d with
      | zero => rw [sublistsStep_iter_zero]; simp
      | succ d =>
        cases t with
        | zero => omega
        | succ t => simp [sublistsStep_iter_succ_nil]
    | cons a rest ih =>
      intro t d hdt
      cases d with
      | zero => rw [sublistsStep_iter_zero]; simp
      | succ d =>
        cases t with
        | zero => omega
        | succ t =>
          rw [sublistsStep_iter_succ_cons, List.map_append, List.countP_append,
            sublistsStep_iter_map_append rest t d [a] (by omega), List.countP_map,
            ih (t + 1) (d + 1) hdt]
          have hbit : ∀ s : List ℕ,
              F2Poly.evalMonomial x (s ++ [a]) =
                (F2Poly.evalMonomial x s && (if h : a < m then x ⟨a, h⟩ else false)) := by
            intro s
            rw [F2Poly.evalMonomial_append]
            simp [F2Poly.evalMonomial]
          simp only [Function.comp_def, hbit, List.countP_cons]
          by_cases ha : (if h : a < m then x ⟨a, h⟩ else false) = true
          · simp only [ha, Bool.and_true, ↓reduceIte]
            rw [ih t d (by omega), Nat.choose_succ_succ]
          · have haf : (if h : a < m then x ⟨a, h⟩ else false) = false := by
              cases h : (if h : a < m then x ⟨a, h⟩ else false) <;> simp_all
            simp [haf]
  exact hgen xs k k le_rfl

private theorem foldl_xor_eq_countP_mod2 (l : List Bool) :
    l.foldl xor false = decide (l.countP id % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, Bool.false_xor, F2Poly.foldl_xor_init, ih, List.countP_cons]
    cases a
    · simp only [Bool.false_xor, id_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · simp only [Bool.true_xor, id_eq, ↓reduceIte]
      have hlt := Nat.mod_lt (l.countP id) (by decide : 0 < 2)
      rw [Nat.add_mod]
      interval_cases h : l.countP id % 2 <;> decide

/-- XOR of `F2Poly.evalMonomial x` over `sublistsOfLen k xs` equals `chooseMod2` of `xs.countP`. -/
theorem xor_evalMonomial_sublistsOfLen {m : ℕ} (x : BitString m) (k : ℕ) (xs : List ℕ) :
    ((sublistsOfLen k xs).map (F2Poly.evalMonomial x)).foldl xor false =
      chooseMod2 (xs.countP fun i => if h : i < m then x ⟨i, h⟩ else false) k := by
  rw [foldl_xor_eq_countP_mod2, List.countP_map, chooseMod2_eq]
  simpa [Function.comp_def] using congrArg (fun n => decide (n % 2 = 1))
    (countP_evalMonomial_sublistsOfLen x k xs)

/-- If `L` is duplicate-free with elements `< m`, then `L.countP` of `x` equals `weightOn`. -/
theorem countP_eq_weightOn {m : ℕ} (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ i ∈ L, i < m)
    (x : BitString m) :
    (L.countP fun i => if h : i < m then x ⟨i, h⟩ else false) =
      weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ L) x := by
  rw [weightOn]
  have hcard : ((Finset.univ.filter fun i : Fin m => i.val ∈ L).filter fun i => x i = true).card =
      ((L.filter fun i => if h : i < m then x ⟨i, h⟩ else false).toFinset).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter] at hi ⊢
      exact ⟨hi.1, by simp [i.isLt, hi.2]⟩
    · intro i _ j _ h; exact Fin.ext h
    · intro a ha
      simp only [List.mem_toFinset, List.mem_filter] at ha
      refine ⟨⟨a, hlt a ha.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha.1, by simpa [hlt a ha.1] using ha.2⟩
  rw [hcard, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]

private theorem length_encList_reverse {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.reverse).length = (encList enc l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.reverse_cons, encList_append, encList_cons, encList_nil, List.append_nil,
      List.length_append, ih]
    omega

private theorem sublistsStep_iter_sublist (xs : List ℕ) (k : ℕ) :
    ∀ j ≤ k, ∀ st ∈ (fun M => M.flatMap sublistsStep)^[j] [(k, xs, [])],
      st.1 = k - j ∧ (st.2.2.reverse ++ st.2.1).Sublist xs := by
  intro j
  induction j with
  | zero =>
    intro _ st hst
    simp only [Function.iterate_zero_apply, List.mem_singleton] at hst
    subst hst
    exact ⟨by omega, by simp⟩
  | succ j ih =>
    intro hj st hst
    rw [Function.iterate_succ_apply'] at hst
    obtain ⟨⟨rp, ptl, ppicked⟩, hprev, hst'⟩ := List.mem_flatMap.mp hst
    obtain ⟨hp1, hsub⟩ := ih (by omega) (rp, ptl, ppicked) hprev
    have hpos : rp = (k - j - 1) + 1 := by omega
    subst hpos
    simp only [sublistsStep, List.mem_map, List.mem_range] at hst'
    rcases hst' with ⟨idx, hidx, rfl⟩
    refine ⟨by omega, ?_⟩
    have hget : ptl.getD idx 0 = ptl[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    have hdrop : (ptl[idx] :: ptl.drop (idx + 1)).Sublist ptl := by
      rw [← List.drop_eq_getElem_cons hidx]
      exact List.drop_sublist idx ptl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget]
    exact (List.Sublist.append_left hdrop ppicked.reverse).trans hsub

/-- `linearPolyBox` `MultiTapeTM` certificate for `sublistsOfLen`. -/
theorem computableInO_sublistsOfLen_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dK dX : ℕ} {kFn : ι → ℕ} {xsFn : ι → List ℕ}
    (hk : ComputableInOWithOutput kFn encIn encNat
      (fun q => linearPolyBox (E q) (N q) (W q) dK)
      (fun q => linearPolyBox (E q) (N q) (W q) dK))
    (hxs : ComputableInOWithOutput xsFn encIn (encList encNat)
      (fun q => linearPolyBox (E q) (N q) (W q) dX)
      (fun q => linearPolyBox (E q) (N q) (W q) dX))
    (hk_le : kFn ≼ W)
    (hxs_sz : (fun q => (encList encNat (xsFn q)).length) ≼ W)
    (hN_bound : ∃ c, ∀ q j, j ≤ kFn q → (xsFn q).length.choose j ≤ c * (N q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => sublistsOfLen (kFn q) (xsFn q))
      encIn (encList (encList encNat))
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  let encSt : (ℕ × List ℕ × List ℕ) ↪ List Bool :=
    encProd encNat (encProd (encList encNat) (encList encNat))
  have hstep : ComputableInPolyTime sublistsStep encSt (encList encSt) := by
    have hraw : ComputableInPolyTime
        (fun st : ℕ × List ℕ × List ℕ =>
          if decide (st.1 = 0) then [(0, ([] : List ℕ), st.2.2)]
          else (List.range st.2.1.length).map fun idx =>
            (st.1 - 1, st.2.1.drop (idx + 1), st.2.1.getD idx 0 :: st.2.2))
        encSt (encList encSt) := by polytime
    exact hraw.of_enc_eq fun ⟨r, tl, picked⟩ => by cases r <;> simp [sublistsStep]
  have hinit_poly : ComputableInPolyTime
      (fun p : ℕ × List ℕ => [(p.1, p.2, ([] : List ℕ))])
      (encProd encNat (encList encNat)) (encList encSt) := by polytime
  have hpair_sz : (fun q => (encProd encNat (encList encNat) (kFn q, xsFn q)).length) ≼ W := by
    have hksz : (fun q => (encNat (kFn q)).length) ≼ W :=
      (BigOLe.of_le fun q => length_encNat_le_self (kFn q)).trans hk_le
    exact (BigOLe.of_le fun q => by enc_len).trans
      ((hksz.const_mul 2).add (hxs_sz.add (BigOLe.const 1 W)))
  obtain ⟨dI, hinit⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box hk hxs) hinit_poly hpair_sz
  obtain ⟨cN, hcN⟩ := hN_bound
  have ⟨cK, hcK⟩ := hk_le
  obtain ⟨cX, hcX⟩ := hxs_sz
  have hbound_st : ∀ (q : ι) (j : ℕ), j ≤ kFn q →
      ∀ st ∈ (fun M => M.flatMap sublistsStep)^[j] [(kFn q, xsFn q, [])],
        (encSt st).length ≤ (2 * cK + 3 * cX + 4) * (W q + 1) := by
    intro q j hj st hst
    obtain ⟨hs1, hsub⟩ := sublistsStep_iter_sublist (xsFn q) (kFn q) j hj st hst
    have h1 : (encNat st.1).length ≤ kFn q := (length_encNat_le_self _).trans (by omega)
    have h2 : (encList encNat st.2.1).length ≤ (encList encNat (xsFn q)).length :=
      length_encList_sublist encNat ((List.sublist_append_right _ _).trans hsub)
    have h3 : (encList encNat st.2.2).length ≤ (encList encNat (xsFn q)).length := by
      rw [← length_encList_reverse]
      exact length_encList_sublist encNat ((List.sublist_append_left _ _).trans hsub)
    have hlen : (encSt st).length = 2 * (encNat st.1).length + 1 +
        (2 * (encList encNat st.2.1).length + 1 + (encList encNat st.2.2).length) := by
      dsimp only [encSt]; simp only [length_encProd]
    have := hcK q; have := hcX q; nlinarith
  obtain ⟨dIt, hiter⟩ := computableInO_iterFlatMap_box hk hinit hstep hk_le
    ⟨max cN (2 * cK + 3 * cX + 4), fun q j hj =>
      ⟨(sublistsStep_iter_length (xsFn q) (kFn q) [] j hj).le.trans
        ((hcN q j hj).trans (Nat.mul_le_mul_right _ (le_max_left _ _))),
      fun st hst => (hbound_st q j hj st hst).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _))⟩⟩
  have hproj : ComputableInPolyTime (fun st : ℕ × List ℕ × List ℕ => st.2.2)
      encSt (encList encNat) := by polytime
  exact computableInO_streamMap_box hiter hproj
    ⟨cN, fun q => (sublistsStep_iter_length (xsFn q) (kFn q) [] (kFn q) le_rfl).le.trans
      (hcN q (kFn q) le_rfl)⟩
    ⟨2 * cK + 3 * cX + 4, fun q st hst => hbound_st q (kFn q) le_rfl st hst⟩

end Cslib.Circuits.Boolean.ChenTalWang
