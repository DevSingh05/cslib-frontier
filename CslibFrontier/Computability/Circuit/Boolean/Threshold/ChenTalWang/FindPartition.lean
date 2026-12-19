/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.FindPartitionSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` complexity of `findGoodPartition` (Chen–Tal–Wang, Theorem 4.5)

This module proves the native `Turing.MultiTapeTM` `linearPolyBox` time and space certificate for
`findGoodPartition` ([Chen, Tal, Wang, Section 4, Theorem 4.5][ChenTalWang2026]), atop the
exactness and bad-column bounds in `ChenTalWang.FindPartitionSpec`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.findPartBoxN`, `.FindPartIn`, `.encFindPartIn`
* `Cslib.Circuits.Boolean.ChenTalWang.FindPartMeta`, `.encFindPartMeta`, `.findPartMeta`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_findGoodPartition_box`: native `MultiTapeTM`
  time and space `O((min ((n + 1) ^ k) (2 ^ n) + 1) · (|gs| + 1) · (2 ^ ((n - k + 1) / 2) + 1) ·
  poly(encLen))`.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 4, Theorem 4.5][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 3. Native `MultiTapeTM` `linearPolyBox` complexity of `findGoodPartition` -/

/-- Stream-length envelope for `findGoodPartition`:
`(min ((n + 1) ^ k) (2 ^ n) + 1) · (|gs| + 1) · (2 ^ ((n - k + 1) / 2) + 1)`. -/
@[expose] def findPartBoxN (n k : ℕ) (gs : List IntLTFCode) : ℕ :=
  (min ((n + 1) ^ k) (2 ^ n) + 1) * (gs.length + 1) * (2 ^ ((n - k + 1) / 2) + 1)

/-- Monotonicity helper bounding a 3-factor product by `findPartBoxN`. -/
theorem le_findPartBoxN {n k a b c : ℕ} {gs : List IntLTFCode}
    (ha : a ≤ min ((n + 1) ^ k) (2 ^ n) + 1) (hb : b ≤ gs.length + 1)
    (hc : c ≤ 2 ^ ((n - k + 1) / 2) + 1) :
    a * b * c ≤ findPartBoxN n k gs :=
  Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

/-- For every `j ≤ k`, `n.choose j ≤ min ((n + 1) ^ k) (2 ^ n)`. -/
theorem choose_le_min_pow_two_pow (n k j : ℕ) (hj : j ≤ k) :
    n.choose j ≤ min ((n + 1) ^ k) (2 ^ n) := by
  refine le_min ?_ ?_
  · have h1 : n.choose j ≤ n ^ j := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (n := n) (k := j)
      by_cases hjn : j ≤ n
      · have hdesc : n.descFactorial j = j.factorial * n.choose j :=
          Nat.descFactorial_eq_factorial_mul_choose n j
        have hle := Nat.descFactorial_le_pow n j
        have hpos : 0 < j.factorial := Nat.factorial_pos j
        nlinarith
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    exact h1.trans ((Nat.pow_le_pow_left (Nat.le_succ n) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hj))
  · by_cases hjn : j ≤ n
    · rw [← Nat.sum_range_choose n]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Binary size of `findPartBoxN` is linear in `n + gs.length + 1`. -/
theorem size_findPartBoxN_le (n k : ℕ) (gs : List IntLTFCode) :
    (findPartBoxN n k gs).size ≤ 2 * n + gs.length + 10 := by
  have h1 : (min ((n + 1) ^ k) (2 ^ n) + 1).size ≤ n + 2 := Nat.size_le.mpr (by
    have := min_le_right ((n + 1) ^ k) (2 ^ n)
    have := Nat.one_le_two_pow (n := n); rw [pow_succ, pow_succ]; omega)
  have h2 : (gs.length + 1).size ≤ gs.length + 1 := Nat.size_le_self _
  have h3 : (2 ^ ((n - k + 1) / 2) + 1).size ≤ n + 2 := Nat.size_le.mpr (by
    have : 2 ^ ((n - k + 1) / 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.one_le_two_pow (n := n); rw [pow_succ, pow_succ]; omega)
  unfold findPartBoxN
  have hm1 := Nat.size_mul_le ((min ((n + 1) ^ k) (2 ^ n) + 1) * (gs.length + 1))
    (2 ^ ((n - k + 1) / 2) + 1)
  have hm2 := Nat.size_mul_le (min ((n + 1) ^ k) (2 ^ n) + 1) (gs.length + 1)
  omega

/-- Polynomial-time computability of `findPartKey`. -/
@[fun_prop]
theorem computableInPolyTime_findPartKey :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × (ℕ × ℕ)) =>
        findPartKey q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encNat))
        (encProd encBool (encProd encNat encNat)))
      encBits := by
  let Q := ((ℕ × ℕ) × (ℕ × ℕ)) × (Bool × (ℕ × ℕ))
  let encQ := encProd (encProd (encProd encUnary encUnary) (encProd encUnary encNat))
    (encProd encBool (encProd encNat encNat))
  have hbV : ComputableInPolyTime (fun q : Q => q.1.1.1) encQ encUnary := by polytime
  have hbG : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ encUnary := by polytime
  have hbI : ComputableInPolyTime (fun q : Q => q.1.2.1) encQ encUnary := by polytime
  have hv : ComputableInPolyTime (fun q : Q => q.1.2.2) encQ encNat := by polytime
  have hmin : ComputableInPolyTime (fun q : Q => q.2.1) encQ encBool := by polytime
  have hg : ComputableInPolyTime (fun q : Q => q.2.2.1) encQ encNat := by polytime
  have hi : ComputableInPolyTime (fun q : Q => q.2.2.2) encQ encNat := by polytime
  have h1 := bitsLow hbV hv
  have h2 : ComputableInPolyTime (fun q : Q => [q.2.1]) encQ encBits :=
    (of_finite (encIn := encBool) (encOut := encBits) fun b : Bool => [b]).comp hmin
  have h3 := bitsLow hbG hg
  have h4 := bitsLow hbI hi
  exact bitsAppend (bitsAppend (bitsAppend h1 h2) h3) h4

/-- Polynomial-time computability of `findPartFoldStep`. -/
@[fun_prop]
theorem computableInPolyTime_findPartFoldStep :
    ComputableInPolyTime (fun q : FindPartState × (List Bool × (ℕ × ℕ)) =>
      findPartFoldStep q.1 q.2)
      (encProd encFindPartState (encProd encBits (encProd encNat encNat))) encFindPartState := by
  let Q := FindPartState × (List Bool × (ℕ × ℕ))
  let encQ := encProd encFindPartState (encProd encBits (encProd encNat encNat))
  have hst : ComputableInPolyTime (fun q : Q => q.1) encQ encFindPartState := by polytime
  have hsB : ComputableInPolyTime (fun q : Q => q.1.seenB) encQ encNat := by polytime
  have hcC : ComputableInPolyTime (fun q : Q => q.1.curCnt) encQ encNat := by polytime
  have hcI : ComputableInPolyTime (fun q : Q => q.1.curIScore) encQ encNat := by polytime
  have hbI : ComputableInPolyTime (fun q : Q => q.1.bestI) encQ encNat := by polytime
  have hbS : ComputableInPolyTime (fun q : Q => q.1.bestScore) encQ encNat := by polytime
  have hHB : ComputableInPolyTime (fun q : Q => q.1.hasBest) encQ encBool := by polytime
  have htag : ComputableInPolyTime (fun q : Q => q.2.2.1) encQ encNat := by polytime
  have hiIdx : ComputableInPolyTime (fun q : Q => q.2.2.2) encQ encNat := by polytime
  have mkSt (a b c d e : Q → ℕ) (f : Q → Bool)
      (ha : ComputableInPolyTime a encQ encNat) (hb : ComputableInPolyTime b encQ encNat)
      (hc : ComputableInPolyTime c encQ encNat) (hd : ComputableInPolyTime d encQ encNat)
      (he : ComputableInPolyTime e encQ encNat) (hf : ComputableInPolyTime f encQ encBool) :
      ComputableInPolyTime (fun q : Q => FindPartState.mk (a q) (b q) (c q) (d q) (e q) (f q))
        encQ encFindPartState :=
    (ha.prod (hb.prod (hc.prod (hd.prod (he.prod hf))))).of_enc_eq fun _ => rfl
  have h0 := mkSt _ _ _ _ _ _ (binary_add.comp (hsB.prod (const 1))) hcC hcI hbI hbS hHB
  have h1 := mkSt _ _ _ _ _ _ hsB (binary_add.comp (hcC.prod hsB)) hcI hbI hbS hHB
  have h2 := mkSt _ _ _ _ _ _ (const 0) (const 0) (binary_add.comp (hcI.prod hcC)) hbI hbS hHB
  have h3 := mkSt _ _ _ _ _ _ (const 0) (const 0) (binary_sub.comp (hcI.prod hcC)) hbI hbS hHB
  have h4a := mkSt _ _ _ _ _ _ hsB hcC (const 0) hiIdx hcI (const true)
  have h4b := mkSt _ _ _ _ _ _ hsB hcC (const 0) hbI hbS hHB
  have h4 := ComputableInPolyTime.ite (bool_or.comp ((bool_not.comp hHB).prod
    (binary_lt.comp (hcI.prod hbS)))) h4a h4b
  exact (ComputableInPolyTime.ite (htag.beq (const 0)) h0 <|
    ComputableInPolyTime.ite (htag.beq (const 1)) h1 <|
    ComputableInPolyTime.ite (htag.beq (const 2)) h2 <|
    ComputableInPolyTime.ite (htag.beq (const 3)) h3 <|
    ComputableInPolyTime.ite (htag.beq (const 4)) h4 hst).of_enc_eq fun q =>
    congrArg encFindPartState (by
      rcases q with ⟨s, key', tag', idx'⟩
      unfold findPartFoldStep; dsimp only
      simp only [beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      split_ifs <;> simp_all; omega)

/-- Uniform prefix state-field bound for folding `findPartFoldStep`. -/
theorem findPartFoldStep_prefix_bound (l : List (List Bool × (ℕ × ℕ))) (B : ℕ)
    (hB : ∀ key' tag' idx', (key', (tag', idx')) ∈ l → idx' ≤ B) :
    let st := l.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
    st.seenB ≤ l.length ∧ st.curCnt ≤ l.length ^ 2 ∧ st.curIScore ≤ l.length ^ 3 ∧
    st.bestI ≤ B ∧ st.bestScore ≤ l.length ^ 3 := by
  have hgen : ∀ (xs : List (List Bool × (ℕ × ℕ))) (s : FindPartState),
      (∀ key' tag' idx', (key', (tag', idx')) ∈ xs → idx' ≤ B) → s.bestI ≤ B →
      let st := xs.foldl findPartFoldStep s
      st.seenB ≤ s.seenB + xs.length ∧
      st.curCnt ≤ s.curCnt + xs.length * (s.seenB + xs.length) ∧
      st.curIScore ≤ s.curIScore + xs.length * (s.curCnt + xs.length * (s.seenB + xs.length)) ∧
      st.bestI ≤ B ∧
      st.bestScore ≤ max s.bestScore
        (s.curIScore + xs.length * (s.curCnt + xs.length * (s.seenB + xs.length))) := by
    intro xs; induction xs with
    | nil => intro s _ hbi; simp [hbi]
    | cons r rs ih =>
      intro s hB' hbi
      rcases r with ⟨key', tag', idx'⟩
      have hrB : idx' ≤ B := hB' key' tag' idx' (List.mem_cons_self ..)
      have hrsB : ∀ k' t' i', (k', (t', i')) ∈ rs → i' ≤ B :=
        fun k' t' i' hx => hB' k' t' i' (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (findPartFoldStep s (key', (tag', idx'))).seenB ≤ s.seenB + 1 ∧
          (findPartFoldStep s (key', (tag', idx'))).curCnt ≤ s.curCnt + s.seenB ∧
          (findPartFoldStep s (key', (tag', idx'))).curIScore ≤ s.curIScore + s.curCnt ∧
          (findPartFoldStep s (key', (tag', idx'))).bestI ≤ B ∧
          (findPartFoldStep s (key', (tag', idx'))).bestScore ≤ max s.bestScore s.curIScore := by
        unfold findPartFoldStep; dsimp only
        by_cases h0 : tag' = 0
        · rw [ite_eq_left h0]; dsimp only
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        · rw [ite_eq_right h0]; by_cases h1 : tag' = 1
          · rw [ite_eq_left h1]; dsimp only
            exact ⟨by omega, by omega, by omega, by omega, by omega⟩
          · rw [ite_eq_right h1]; by_cases h2 : tag' = 2
            · rw [ite_eq_left h2]; dsimp only
              exact ⟨by omega, by omega, by omega, by omega, by omega⟩
            · rw [ite_eq_right h2]; by_cases h3 : tag' = 3
              · rw [ite_eq_left h3]; dsimp only
                exact ⟨by omega, by omega, by omega, by omega, by omega⟩
              · rw [ite_eq_right h3]; by_cases h4 : tag' = 4
                · rw [ite_eq_left h4]; split_ifs <;> dsimp only <;>
                    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
                · rw [ite_eq_right h4]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hstep
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (findPartFoldStep s (key', (tag', idx'))) hrsB hs4
      have hinner : (findPartFoldStep s (key', (tag', idx'))).curCnt + rs.length *
          ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length) ≤
          s.curCnt + (rs.length + 1) * (s.seenB + (rs.length + 1)) := by nlinarith
      have hmul : rs.length * ((findPartFoldStep s (key', (tag', idx'))).curCnt +
          rs.length * ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length)) ≤
          rs.length * (s.curCnt + (rs.length + 1) * (s.seenB + (rs.length + 1))) :=
        Nat.mul_le_mul_left rs.length hinner
      have hcur1 : s.curIScore ≤ s.curIScore + (rs.length + 1) * (s.curCnt +
          (rs.length + 1) * (s.seenB + (rs.length + 1))) := Nat.le_add_right _ _
      have hcur2 : (findPartFoldStep s (key', (tag', idx'))).curIScore + rs.length *
          ((findPartFoldStep s (key', (tag', idx'))).curCnt +
          rs.length * ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length)) ≤
          s.curIScore + (rs.length + 1) * (s.curCnt +
            (rs.length + 1) * (s.seenB + (rs.length + 1))) := by nlinarith
      exact ⟨by omega, h2.trans hinner, h3.trans hcur2, h4,
        h5.trans (max_le (hs5.trans (max_le (le_max_left _ _)
          (hcur1.trans (le_max_right _ _)))) (hcur2.trans (le_max_right _ _)))⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgen l ⟨0, 0, 0, 0, 0, false⟩ hB (Nat.zero_le B)
  dsimp only at h1 h2 h3 h4 h5
  have hpow3 : l.length * (l.length * l.length) = l.length ^ 3 := by ring
  refine ⟨by omega, by nlinarith, by nlinarith, h4, by
    simp only [Nat.zero_add, zero_le, max_eq_right] at h5; nlinarith⟩

/-- Input tuple `((n, k), gs)` for `findGoodPartition`. -/
abbrev FindPartIn := (ℕ × ℕ) × List IntLTFCode

/-- Canonical unary/list encoding for `FindPartIn`. -/
abbrev encFindPartIn : FindPartIn ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encList encIntLTFCode)

/-- Quadratic width envelope `((encFindPartIn p).length + 2) ^ 2` for `findGoodPartition`. -/
abbrev findPartW2 (p : FindPartIn) : ℕ := ((encFindPartIn p).length + 2) ^ 2

/-- Shared metadata tuple `(((n, k), M), (bVal, bG, bI))` for batched partition-finder builders. -/
abbrev FindPartMeta := ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))

/-- Binary/unary product encoding for `FindPartMeta`. -/
abbrev encFindPartMeta : FindPartMeta ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) encNat)
    (encProd encUnary (encProd encUnary encUnary))

/-- Canonical metadata tuple `(((n, k), M), (bVal, bG, bI))` for `findGoodPartition n k gs`. -/
@[expose] def findPartMeta (n k : ℕ) (gs : List IntLTFCode) : FindPartMeta :=
  let M := andEthrBase n gs
  let subs := sublistsOfLen k (List.range n)
  (((n, k), M), ((4 * M + 3).size, (gs.length + 1).size, (subs.length + 1).size))

/-- Input parameter bounds relative to encoding length for `findGoodPartition`. -/
theorem findPartNk_le (n k : ℕ) (gs : List IntLTFCode) :
    n ≤ (encFindPartIn ((n, k), gs)).length + 1 ∧
      k ≤ (encFindPartIn ((n, k), gs)).length + 1 ∧
      gs.length ≤ (encFindPartIn ((n, k), gs)).length + 1 := by
  have hgl := SizedListEncoding.length_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) gs
  dsimp only [encFindPartIn]; simp only [length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- Binary size of `findPartBoxN` bounded by `12 * (findPartW2 p + 1)`. -/
theorem findPartBoxN_size_le_W2 :
    (fun ((n, k), gs) => (findPartBoxN n k gs).size) ≼ findPartW2 :=
  ⟨12, fun ((n, k), gs) => by
    have h1 := size_findPartBoxN_le n k gs
    obtain ⟨hn1, _, hgl⟩ := findPartNk_le n k gs; dsimp only [findPartW2]; nlinarith⟩

/-- Length of indexed `k`-subsets bounded by `findPartBoxN`. -/
theorem findPartSubsIdx_length_le_boxN (n k : ℕ) (gs : List IntLTFCode) :
    (List.zipWith Prod.mk (sublistsOfLen k (List.range n))
      (List.range (sublistsOfLen k (List.range n)).length)).length ≤ findPartBoxN n k gs := by
  simp only [List.length_zipWith, List.length_range, min_self, length_sublistsOfLen]
  have h1 := choose_le_min_pow_two_pow n k k le_rfl
  have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose k) (b := 1) (c := 1)
    (h1.trans (Nat.le_succ _)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  omega

/-- Length of `findPartSubGate` bounded by `findPartBoxN`. -/
theorem findPartSubGate_length_le_boxN (n k : ℕ) (gs : List IntLTFCode) :
    (findPartSubGate (sublistsOfLen k (List.range n)) gs).length ≤ findPartBoxN n k gs := by
  simp only [findPartSubGate, List.length_flatMap, List.length_map, List.length_zipWith,
    List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul,
    length_sublistsOfLen]
  have h1 := choose_le_min_pow_two_pow n k k le_rfl
  have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose k) (b := gs.length)
    (c := 1) (h1.trans (Nat.le_succ _)) (Nat.le_succ _) (Nat.le_add_left 1 _)
  omega

/-- Bit-width bound for `4 * andEthrBase n gs + 3` relative to the input encoding length. -/
theorem andEthrBase_bitwidth_le (n k : ℕ) (gs : List IntLTFCode) :
    (4 * andEthrBase n gs + 3).size ≤
      4 * ((encFindPartIn ((n, k), gs)).length + 1) + 6 := by
  let Lenc := (encProd encUnary (encList encIntLTFCode) (n, gs)).length
  have hmax : ∀ l : List IntLTFCode,
      (∀ x ∈ l, ltfAbsSum n x < 2 ^ Lenc) → listMax (ltfAbsSum n) l < 2 ^ Lenc := by
    intro l hl; induction l with
    | nil => simp [listMax]
    | cons a t ih =>
      simp only [listMax]; exact max_lt (hl a (List.mem_cons_self ..))
        (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have hM : andEthrBase n gs ≤ 2 * 2 ^ Lenc := by
    unfold andEthrBase; have := hmax gs fun x hx => ltfAbsSum_lt_two_pow_enc n gs hx; omega
  have hlen : Lenc ≤ (encFindPartIn ((n, k), gs)).length + 1 := by
    dsimp only [Lenc, encFindPartIn]
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  have h1 : 2 ^ Lenc ≤ 2 ^ (4 * ((encFindPartIn ((n, k), gs)).length + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (4 * ((encFindPartIn ((n, k), gs)).length + 1) + 6) =
      64 * 2 ^ (4 * ((encFindPartIn ((n, k), gs)).length + 1)) := by
    rw [pow_add]; ring
  have hpos := Nat.one_le_two_pow (n := 4 * ((encFindPartIn ((n, k), gs)).length + 1))
  exact Nat.size_le.mpr (by omega)

/-- Bit-width bound on the total sort-key length `bVal + 1 + bG + bI`. -/
theorem findPartKey_bitwidth_le (n k : ℕ) (gs : List IntLTFCode) :
    (4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
      ((sublistsOfLen k (List.range n)).length + 1).size ≤
      16 * (findPartW2 ((n, k), gs) + 1) := by
  obtain ⟨hn1, _, hgl⟩ := findPartNk_le n k gs
  have hMs := andEthrBase_bitwidth_le n k gs
  have hbG : (gs.length + 1).size ≤ gs.length + 1 := Nat.size_le_self _
  have hbI : ((sublistsOfLen k (List.range n)).length + 1).size ≤ n + 2 :=
    Nat.size_le.mpr (by
      rw [length_sublistsOfLen, List.length_range]
      have := (choose_le_min_pow_two_pow n k k le_rfl).trans (min_le_right _ _)
      have := Nat.one_le_two_pow (n := n); rw [pow_succ, pow_succ]; omega)
  dsimp only [findPartW2]; nlinarith

/-- Encoding-length bound for `findPartMeta`. -/
theorem encFindPartMeta_length_le (n k : ℕ) (gs : List IntLTFCode) :
    (encFindPartMeta (findPartMeta n k gs)).length ≤ 120 * (findPartW2 ((n, k), gs) + 1) := by
  obtain ⟨hn1, hn2, hgl⟩ := findPartNk_le n k gs
  have hMs := andEthrBase_bitwidth_le n k gs
  have hbt := findPartKey_bitwidth_le n k gs
  have hM_enc : (encNat (andEthrBase n gs)).length ≤
      4 * ((encFindPartIn ((n, k), gs)).length + 1) + 6 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size
      (by omega : andEthrBase n gs ≤ 4 * andEthrBase n gs + 3)).trans hMs
  dsimp only [findPartMeta, encFindPartMeta, findPartW2] at hbt ⊢
  set E := (encFindPartIn ((n, k), gs)).length
  simp only [length_encProd, encUnary_apply, List.length_replicate]; nlinarith

/-- Uniform element encoding-length bound for indexed `k`-subsets. -/
theorem findPartSubsIdx_enc_le (n k : ℕ) (gs : List IntLTFCode) {si : List ℕ × ℕ}
    (hsi : si ∈ List.zipWith Prod.mk (sublistsOfLen k (List.range n))
      (List.range (sublistsOfLen k (List.range n)).length)) :
    (encProd (encList encNat) encNat si).length ≤ 20 * (findPartW2 ((n, k), gs) + 1) := by
  set E := (encFindPartIn ((n, k), gs)).length
  obtain ⟨hn1, hn2, _⟩ := findPartNk_le n k gs
  obtain ⟨hI, hi⟩ := zipWith_range_mem_lt hsi
  obtain ⟨hl, _, hlt⟩ := sublistsOfLen_range_props hI
  have h1 : (encList encNat si.1).length ≤ si.1.length * (2 * n + 1) :=
    length_encList_le encNat si.1 fun i hi' =>
      (length_encNat_le_self i).trans (hlt i hi').le
  have h2 : (encNat si.2).length ≤ n + 1 := by
    rw [length_encNat_eq_size]
    have hch := choose_le_min_pow_two_pow n k k le_rfl
    rw [length_sublistsOfLen, List.length_range] at hi
    exact Nat.size_le.mpr (lt_of_lt_of_le hi ((hch.trans (min_le_right _ _)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  rw [hl] at h1; dsimp only [findPartW2]; rw [length_encProd]; nlinarith

/-- Uniform element encoding-length bound for `findPartSubGate`. -/
theorem findPartSubGate_enc_le (n k : ℕ) (gs : List IntLTFCode)
    {sg : (List ℕ × ℕ) × (IntLTFCode × ℕ)}
    (hsg : sg ∈ findPartSubGate (sublistsOfLen k (List.range n)) gs) :
    (encProd (encProd (encList encNat) encNat) (encProd encIntLTFCode encNat) sg).length ≤
      50 * (findPartW2 ((n, k), gs) + 1) := by
  obtain ⟨_, _, hgl⟩ := findPartNk_le n k gs
  obtain ⟨si, hsi, hsg'⟩ := List.mem_flatMap.mp hsg
  obtain ⟨gi, hgi, rfl⟩ := List.mem_map.mp hsg'
  have h1 := findPartSubsIdx_enc_le n k gs hsi
  obtain ⟨hL, hgi_lt⟩ := zipWith_range_mem_lt hgi
  have h2 := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) gs gi.1 hL
  have h3 : (encNat gi.2).length ≤ gs.length := (length_encNat_le_self _).trans hgi_lt.le
  have h4 : (encList encIntLTFCode gs).length ≤ (encFindPartIn ((n, k), gs)).length := by
    dsimp only [encFindPartIn]; rw [length_encProd]; dsimp only; omega
  dsimp only [findPartW2] at h1 ⊢
  set E := (encFindPartIn ((n, k), gs)).length
  simp only [length_encProd] at h1 ⊢; nlinarith

/-- Total record count bound for `findPartAllRecs`. -/
theorem findPartAllRecs_length_le (n k : ℕ) (gs : List IntLTFCode) :
    (findPartAllRecs n k gs).length ≤ 7 * findPartBoxN n k gs := by
  have hch := choose_le_min_pow_two_pow n k k le_rfl
  have h1 : 2 ^ ((n - k) - (n - k) / 2) ≤ 2 ^ ((n - k + 1) / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ ((n - k) / 2) ≤ 2 ^ ((n - k + 1) / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlen_all : (findPartAllRecs n k gs).length =
      2 * ((n.choose k * gs.length) * 2 ^ ((n - k) - (n - k) / 2)) +
      2 * ((n.choose k * gs.length) * 2 ^ ((n - k) / 2)) +
      2 * (n.choose k * gs.length) + n.choose k := by
    simp only [findPartAllRecs, findPartRecsB, findPartRecsA, findPartGateSent, findPartSubSent,
      findPartSubGate, List.length_append, List.length_flatMap, List.length_map,
      List.length_zipWith, List.length_range, min_self, length_sublistsOfLen, length_allMasks,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
    ring
  rw [hlen_all]; unfold findPartBoxN
  have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_right gs.length hch) h1
  have hm2 := Nat.mul_le_mul (Nat.mul_le_mul_right gs.length hch) h2
  have hm3 := Nat.mul_le_mul_right gs.length hch
  have h2p := Nat.one_le_two_pow (n := (n - k + 1) / 2)
  nlinarith

/-- Key length and payload bounds for every record emitted by `findPartAllRecs`. -/
theorem findPartAllRecs_mem_spec (n k : ℕ) (gs : List IntLTFCode)
    {key' : List Bool} {tag' idx' : ℕ} (hr : (key', (tag', idx')) ∈ findPartAllRecs n k gs) :
    key'.length = (4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
      ((sublistsOfLen k (List.range n)).length + 1).size ∧
    tag' ≤ 4 ∧ idx' ≤ (sublistsOfLen k (List.range n)).length := by
  simp only [findPartAllRecs, findPartRecsB, findPartRecsA, findPartGateSent, findPartSubSent,
    findPartSubGate, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((⟨_, ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, _, _, rfl⟩, h | h⟩ |
    ⟨_, ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, _, _, rfl⟩, h | h⟩) |
    ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, h | h⟩) | ⟨⟨I', i'⟩, hsi, h⟩) <;>
  · cases h
    have hi := (zipWith_range_mem_lt hsi).2
    dsimp only at hi ⊢; refine ⟨by simp [findPartKey, length_lowBits]; omega, by omega, hi.le⟩

/-- Uniform prefix state encoding-length bound for folding `findPartFoldStep` over the sorted
records of `findPartAllRecs`. -/
theorem findPartFoldStep_prefix_enc_le (n k : ℕ) (gs : List IntLTFCode) (j : ℕ) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bTot := (4 * M + 3).size + 1 + (gs.length + 1).size + (subs.length + 1).size
    (encFindPartState (((radixSortLSB bTot (findPartAllRecs n k gs)).take j).foldl
      findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩)).length ≤ 2000 * (findPartW2 ((n, k), gs) + 1) := by
  intro subs M bTot
  set E := (encFindPartIn ((n, k), gs)).length
  obtain ⟨hn1, _, hgl⟩ := findPartNk_le n k gs
  set L := (radixSortLSB bTot (findPartAllRecs n k gs)).take j
  set st := L.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
  have hL_len : L.length ≤ 7 * findPartBoxN n k gs :=
    (by simp only [L, List.length_take]; exact Nat.min_le_right _ _ : L.length ≤ _).trans
      ((perm_radixSortLSB _ _).length_eq.le.trans (findPartAllRecs_length_le n k gs))
  have hL_sub : ∀ key' tag' idx', (key', (tag', idx')) ∈ L → idx' ≤ subs.length :=
    fun key' tag' idx' hr =>
      (findPartAllRecs_mem_spec n k gs
        ((perm_radixSortLSB _ _).mem_iff.mp (List.mem_of_mem_take hr))).2.2
  obtain ⟨h1, h2, h3, h4, h5⟩ := findPartFoldStep_prefix_bound L subs.length hL_sub
  have hszL : L.length.size ≤ 2 * n + gs.length + 16 := by
    have hN := size_findPartBoxN_le n k gs
    have h7 : (7 : ℕ).size = 3 := by decide
    have := (Nat.size_le_size hL_len).trans (Nat.size_mul_le 7 (findPartBoxN n k gs))
    omega
  have hsz_pow (a e : ℕ) (ha : a ≤ L.length ^ e) : (encNat a).length ≤ e * L.length.size + 1 := by
    rw [length_encNat_eq_size]; exact (Nat.size_le_size ha).trans (Nat.size_pow_le _ e)
  have hs1 : (encNat st.seenB).length ≤ L.length.size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size h1
  have hs2 := hsz_pow st.curCnt 2 h2
  have hs3 := hsz_pow st.curIScore 3 h3
  have hs5 := hsz_pow st.bestScore 3 h5
  have hs4 : (encNat st.bestI).length ≤ n + 1 := by
    rw [length_encNat_eq_size]
    have := (choose_le_min_pow_two_pow n k k le_rfl).trans (min_le_right _ _)
    rw [length_sublistsOfLen, List.length_range] at h4
    exact Nat.size_le.mpr (lt_of_le_of_lt (h4.trans this)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega))
  have hlen_st : (encFindPartState st).length ≤
      32 * ((encNat st.seenB).length + (encNat st.curCnt).length + (encNat st.curIScore).length +
        (encNat st.bestI).length + (encNat st.bestScore).length + 4) := by
    rw [encFindPartState_apply, encFindPartStateFields]
    have := encBool_length_le_two st.hasBest; simp only [length_encProd]; omega
  dsimp only [findPartW2]; nlinarith

/-- Polynomial-time computability of the batched `B`-record and `A`-record pair emitters. -/
theorem computableInPolyTime_findPartEmitBA (isA : Bool) :
    ComputableInPolyTime
      (fun q : FindPartMeta × (((List ℕ × ℕ) × (IntLTFCode × ℕ)) × List Bool) =>
        let n := q.1.1.1.1; let k := q.1.1.1.2; let M := q.1.1.2
        let bVal := q.1.2.1; let bG := q.1.2.2.1; let bI := q.1.2.2.2
        let I := q.2.1.1.1; let iIdx := q.2.1.1.2; let L := q.2.1.2.1; let gIdx := q.2.1.2.2
        let bs := q.2.2
        if isA then
          [ (findPartKey bVal bG bI
              (2 * thrValA (n - k) M (maxLTFOnComp n I L) bs + 1) false gIdx iIdx, (1, iIdx)),
            (findPartKey bVal bG bI
              (2 * thrValA (n - k) M (minLTFOnComp n I L) bs + 1) true gIdx iIdx, (1, iIdx)) ]
        else
          [ (findPartKey bVal bG bI
              (2 * thrValB (n - k) M (maxLTFOnComp n I L) bs) false gIdx iIdx, (0, iIdx)),
            (findPartKey bVal bG bI
              (2 * thrValB (n - k) M (minLTFOnComp n I L) bs) true gIdx iIdx, (0, iIdx)) ])
      (encProd encFindPartMeta
        (encProd (encProd (encProd (encList encNat) encNat) (encProd encIntLTFCode encNat))
          encBits))
      (encList (encProd encBits (encProd encNat encNat))) := by
  let Q := FindPartMeta × (((List ℕ × ℕ) × (IntLTFCode × ℕ)) × List Bool)
  let encQ := encProd encFindPartMeta
    (encProd (encProd (encProd (encList encNat) encNat) (encProd encIntLTFCode encNat)) encBits)
  let encRec := encProd encBits (encProd encNat encNat)
  have hn : ComputableInPolyTime (fun q : Q => q.1.1.1.1) encQ encUnary := by polytime
  have hk : ComputableInPolyTime (fun q : Q => q.1.1.1.2) encQ encUnary := by polytime
  have hm_u : ComputableInPolyTime (fun q : Q => q.1.1.1.1 - q.1.1.1.2) encQ encUnary :=
    unary_sub.comp (hn.prod hk)
  have hM_n : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ encNat := by polytime
  have hbV : ComputableInPolyTime (fun q : Q => q.1.2.1) encQ encUnary := by polytime
  have hbG : ComputableInPolyTime (fun q : Q => q.1.2.2.1) encQ encUnary := by polytime
  have hbI : ComputableInPolyTime (fun q : Q => q.1.2.2.2) encQ encUnary := by polytime
  have hI : ComputableInPolyTime (fun q : Q => q.2.1.1.1) encQ (encList encNat) := by polytime
  have hiIdx : ComputableInPolyTime (fun q : Q => q.2.1.1.2) encQ encNat := by polytime
  have hL : ComputableInPolyTime (fun q : Q => q.2.1.2.1) encQ encIntLTFCode := by polytime
  have hgIdx : ComputableInPolyTime (fun q : Q => q.2.1.2.2) encQ encNat := by polytime
  have hbs : ComputableInPolyTime (fun q : Q => q.2.2) encQ encBits := by polytime
  have hmaxL := computableInPolyTime_maxLTFOnComp.comp ((hn.prod hI).prod hL)
  have hminL := computableInPolyTime_minLTFOnComp.comp ((hn.prod hI).prod hL)
  have mkOne (isMin : Bool) (g : Q → IntLTFCode) (hg : ComputableInPolyTime g encQ encIntLTFCode)
      (tag : ℕ) (vFn : Q → ℕ) (hv : ComputableInPolyTime vFn encQ encNat) :
      ComputableInPolyTime (fun q : Q =>
        (findPartKey q.1.2.1 q.1.2.2.1 q.1.2.2.2 (vFn q) isMin q.2.1.2.2 q.2.1.1.2,
          (tag, q.2.1.1.2))) encQ encRec :=
    (computableInPolyTime_findPartKey.comp
      (((hbV.prod hbG).prod (hbI.prod hv)).prod ((const isMin).prod (hgIdx.prod hiIdx)))).prod
      ((const tag).prod hiIdx)
  have mkPair (r1 r2 : Q → List Bool × (ℕ × ℕ)) (h1 : ComputableInPolyTime r1 encQ encRec)
      (h2 : ComputableInPolyTime r2 encQ encRec) :
      ComputableInPolyTime (fun q : Q => [r1 q, r2 q]) encQ (encList encRec) :=
    (ComputableInPolyTime.cons encRec).comp (h1.prod
      ((ComputableInPolyTime.cons encRec).comp (h2.prod (const []))))
  cases isA
  · have mkValB (g : Q → IntLTFCode) (hg : ComputableInPolyTime g encQ encIntLTFCode) :
        ComputableInPolyTime (fun q : Q => 2 * thrValB (q.1.1.1.1 - q.1.1.1.2) q.1.1.2 (g q) q.2.2)
          encQ encNat := by
      have hsumB := computableInPolyTime_ltfSliceSum.comp
        (((unary_to_binary.comp ((unary_div_const 2).comp hm_u)).prod
          (unary_sub.comp (hm_u.prod ((unary_div_const 2).comp hm_u)))).prod (hg.prod hbs))
      have hthr := (by polytime : ComputableInPolyTime (fun L : IntLTFCode => L.threshold)
        encIntLTFCode encIntBin).comp hg
      exact binary_mul.comp ((const 2).prod (intBin_toNat.comp (intBin_add.comp
        ((intBin_sub.comp (hthr.prod hsumB)).prod (intBin_natCast.comp hM_n)))))
    exact (mkPair _ _ (mkOne false _ hmaxL 0 _ (mkValB _ hmaxL))
      (mkOne true _ hminL 0 _ (mkValB _ hminL))).of_enc_eq fun _ => rfl
  · have mkValA (g : Q → IntLTFCode) (hg : ComputableInPolyTime g encQ encIntLTFCode) :
        ComputableInPolyTime
          (fun q : Q => 2 * thrValA (q.1.1.1.1 - q.1.1.1.2) q.1.1.2 (g q) q.2.2 + 1)
          encQ encNat := by
      have hsumA := computableInPolyTime_ltfSliceSum.comp
        (((const (0 : ℕ)).prod ((unary_div_const 2).comp hm_u)).prod (hg.prod hbs))
      exact binary_add.comp ((binary_mul.comp ((const 2).prod (intBin_toNat.comp (intBin_add.comp
        (hsumA.prod (intBin_natCast.comp hM_n)))))).prod (const 1))
    exact (mkPair _ _ (mkOne false _ hmaxL 1 _ (mkValA _ hmaxL))
      (mkOne true _ hminL 1 _ (mkValA _ hminL))).of_enc_eq fun _ => rfl

/-- Native `MultiTapeTM` `linearPolyBox` certificate for the indexed `k`-subset list. -/
theorem computableInO_findPartSubsIdx_box :
    let P := (ℕ × ℕ) × List IntLTFCode
    let encIn := encProd (encProd encUnary encUnary) (encList encIntLTFCode)
    let N : P → ℕ := fun ((n, k), gs) => findPartBoxN n k gs
    let W2 : P → ℕ := fun p => ((encIn p).length + 2) ^ 2
    ∃ d,
      ComputableInOWithOutput (fun ((n, k), _) =>
        let subs := sublistsOfLen k (List.range n)
        List.zipWith Prod.mk subs (List.range subs.length))
        encIn (encList (encProd (encList encNat) encNat))
        (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d)
        (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d) := by
  intro P encIn N W2
  have hEncW2 : (fun p : P => (encIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2]; nlinarith
  have hNsz : (fun p : P => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hk_b⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    ((unary_to_binary.comp (by polytime : ComputableInPolyTime (fun p : P => p.1.2) encIn encUnary)
      ).of_enc_eq (g := fun p : P => p.1.2) fun _ => rfl) hEncW2
  obtain ⟨_, hrange_n⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    (((ComputableInPolyTime.map unary_to_binary).comp (ComputableInPolyTime.range.comp
      (by polytime : ComputableInPolyTime (fun p : P => p.1.1) encIn encUnary))).of_enc_eq
      (g := fun p : P => List.range p.1.1) fun _ => congrArg (encList encNat) (by simp)) hEncW2
  have hsubs_len : (fun p : P => (sublistsOfLen p.1.2 (List.range p.1.1)).length) ≼ N :=
    ⟨1, fun ((n, k), gs) => by
      have h := findPartSubsIdx_length_le_boxN n k gs
      simp only [List.length_zipWith, List.length_range, min_self] at h
      dsimp only [N]; omega⟩
  obtain ⟨_, hsubs⟩ := computableInO_sublistsOfLen_box hk_b hrange_n
    (BigOLe.of_le fun ((n, k), gs) => by
      obtain ⟨_, hn2, _⟩ := findPartNk_le n k gs; dsimp only [W2, encIn]; nlinarith)
    ⟨3, fun ((n, k), gs) => by
      have h1 : (encList encNat (List.range n)).length ≤ n * (2 * n + 1) := by
        simpa only [List.length_range] using
          length_encList_le encNat (List.range n) fun i hi =>
            (length_encNat_le_self i).trans (List.mem_range.mp hi).le
      obtain ⟨hn1, _, _⟩ := findPartNk_le n k gs; dsimp only [W2, encIn]; nlinarith⟩
    ⟨1, fun ((n, k), gs) j hj => by
      rw [List.length_range]
      have h1 := choose_le_min_pow_two_pow n k j hj
      have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose j)
        (b := 1) (c := 1) (h1.trans (Nat.le_succ _)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      dsimp only [N]; omega⟩
  have hsubs_mem : ∃ c, ∀ p : P, ∀ I ∈ sublistsOfLen p.1.2 (List.range p.1.1),
      (encList encNat I).length ≤ c * (W2 p + 1) :=
    ⟨3, fun ((n, k), gs) I hI => by
      obtain ⟨hl, _, hlt⟩ := sublistsOfLen_range_props hI
      have h1 : (encList encNat I).length ≤ I.length * (2 * n + 1) :=
        length_encList_le encNat I fun i hi => (length_encNat_le_self i).trans (hlt i hi).le
      obtain ⟨hn1, hn2, _⟩ := findPartNk_le n k gs
      dsimp only [W2, encIn]; rw [hl] at h1; nlinarith⟩
  obtain ⟨_, hsubs_len_c⟩ := computableInO_streamLength_box hsubs hNsz hsubs_len hsubs_mem
  have hsubs_lsz : (fun p : P => (encNat (sublistsOfLen p.1.2 (List.range p.1.1)).length).length) ≼
      W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hsubs_len hNsz)
  obtain ⟨_, hsubs_rng⟩ := computableInO_listRange_box hsubs_len_c hsubs_len hsubs_lsz
  have hsubs_rmem : ∃ c, ∀ p : P, ∀ i ∈ List.range (sublistsOfLen p.1.2 (List.range p.1.1)).length,
      (encNat i).length ≤ c * (W2 p + 1) :=
    ⟨hsubs_lsz.choose, fun p i hi => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (List.mem_range.mp hi).le).trans
        ((length_encNat_eq_size _).symm.le.trans (hsubs_lsz.choose_spec p))⟩
  obtain ⟨d, hsubsIdx⟩ := computableInO_listZipWith_box hsubs hsubs_rng
    (ComputableInPolyTime.id' (encIn := encProd (encList encNat) encNat)) hNsz
    hsubs_len hsubs_mem (by simpa using hsubs_len) hsubs_rmem
  exact ⟨d, hsubsIdx.of_enc_eq fun ((_, _), _) => rfl⟩

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `findPartSubGate` and indexed subsets. -/
theorem computableInO_findPartSubGate_box :
    let P := (ℕ × ℕ) × List IntLTFCode
    let encIn := encProd (encProd encUnary encUnary) (encList encIntLTFCode)
    let N : P → ℕ := fun ((n, k), gs) => findPartBoxN n k gs
    let W2 : P → ℕ := fun p => ((encIn p).length + 2) ^ 2
    ∃ d,
      ComputableInOWithOutput (fun ((n, k), gs) =>
        let subs := sublistsOfLen k (List.range n)
        (List.zipWith Prod.mk subs (List.range subs.length), findPartSubGate subs gs))
        encIn
        (encProd (encList (encProd (encList encNat) encNat))
          (encList (encProd (encProd (encList encNat) encNat) (encProd encIntLTFCode encNat))))
        (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d)
        (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d) := by
  intro P encIn N W2
  have hEncW2 : (fun p : P => (encIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2]; nlinarith
  have hNsz : (fun p : P => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hsubsIdx_raw⟩ := computableInO_findPartSubsIdx_box
  have hsubsIdx := hsubsIdx_raw.of_enc_eq
    (g := fun p : P =>
      let subs := sublistsOfLen p.1.2 (List.range p.1.1)
      List.zipWith Prod.mk subs (List.range subs.length)) fun ((_, _), _) => rfl
  have hsubs_len : (fun p : P => (List.zipWith Prod.mk (sublistsOfLen p.1.2 (List.range p.1.1))
      (List.range (sublistsOfLen p.1.2 (List.range p.1.1)).length)).length) ≼ N :=
    ⟨1, fun ((n, k), gs) => by
      have h := findPartSubsIdx_length_le_boxN n k gs; dsimp only [N]; omega⟩
  have hgsIdx_pt : ComputableInPolyTime
      (fun p : P => List.zipWith Prod.mk p.2 (List.range p.2.length)) encIn
      (encList (encProd encIntLTFCode encNat)) := by
    have hlen : ComputableInPolyTime (fun p : P => p.2.length) encIn encUnary :=
      (ComputableInPolyTime.length_list encIntLTFCode).comp (ComputableInPolyTime.snd _ _)
    have hrng : ComputableInPolyTime (fun p : P => List.range p.2.length) encIn (encList encNat) :=
      ((ComputableInPolyTime.map unary_to_binary).comp (ComputableInPolyTime.range.comp hlen)
        ).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
    exact ((ComputableInPolyTime.zip encIntLTFCode encNat).comp
      ((ComputableInPolyTime.snd _ _).prod hrng)).of_enc_eq fun p =>
      congrArg (encList (encProd encIntLTFCode encNat)) (by simp [List.zip_eq_zipWith])
  obtain ⟨_, hgsIdx⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    hgsIdx_pt hEncW2
  have hgs_len : (fun p : P => (List.zipWith Prod.mk p.2 (List.range p.2.length)).length) ≼ N :=
    ⟨1, fun ((n, k), gs) => by
      simp only [List.length_zipWith, List.length_range, min_self]
      have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := 1)
        (b := gs.length) (c := 1) (Nat.le_add_left 1 _) (Nat.le_succ _) (Nat.le_add_left 1 _)
      dsimp only [N]; omega⟩
  have hprod_len : (fun p : P =>
      (List.zipWith Prod.mk (sublistsOfLen p.1.2 (List.range p.1.1))
        (List.range (sublistsOfLen p.1.2 (List.range p.1.1)).length)).length *
      (List.zipWith Prod.mk p.2 (List.range p.2.length)).length) ≼ N :=
    ⟨1, fun ((n, k), gs) => by
      have h := findPartSubGate_length_le_boxN n k gs
      simp only [findPartSubGate, List.length_flatMap, List.length_map, List.length_zipWith,
        List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul] at h ⊢
      dsimp only [N]; omega⟩
  have hgs_mem : ∃ c, ∀ p : P, ∀ gi ∈ List.zipWith Prod.mk p.2 (List.range p.2.length),
      (encProd encIntLTFCode encNat gi).length ≤ c * (W2 p + 1) :=
    ⟨4, fun ((n, k), gs) gi hgi => by
      obtain ⟨hL, hi⟩ := zipWith_range_mem_lt hgi
      have h1 := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
        (encL := encList encIntLTFCode) gs gi.1 hL
      have h2 : (encNat gi.2).length ≤ gs.length := (length_encNat_le_self _).trans hi.le
      have h3 : (encList encIntLTFCode gs).length ≤ (encIn ((n, k), gs)).length := by
        dsimp only [encIn]; rw [length_encProd]; dsimp only; omega
      obtain ⟨_, _, hgl⟩ := findPartNk_le n k gs
      rw [length_encProd]; dsimp only [W2, encIn] at h3 ⊢; nlinarith⟩
  obtain ⟨_, hsubGate⟩ := computableInO_cartProd_box ([], 0) (⟨[], 0⟩, 0) hsubsIdx hgsIdx
    (ComputableInPolyTime.id' (encIn := encProd (encProd (encList encNat) encNat)
      (encProd encIntLTFCode encNat))) hNsz hsubs_len hgs_len hprod_len
    ⟨20, fun ((n, k), gs) _ h => findPartSubsIdx_enc_le n k gs h⟩ hgs_mem
  exact ⟨_, (computableInO_prod_box hsubsIdx hsubGate).of_enc_eq fun ((_, _), _) => rfl⟩

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `findPartMeta`. -/
theorem computableInO_findPartMeta_box :
    let P := (ℕ × ℕ) × List IntLTFCode
    let encIn := encProd (encProd encUnary encUnary) (encList encIntLTFCode)
    let N : P → ℕ := fun ((n, k), gs) => findPartBoxN n k gs
    let W2 : P → ℕ := fun p => ((encIn p).length + 2) ^ 2
    ∃ d, ComputableInOWithOutput (fun ((n, k), gs) => findPartMeta n k gs)
      encIn encFindPartMeta
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d)
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d) := by
  intro P encIn N W2
  have hEncW2 : (fun p : P => (encIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2]; nlinarith
  have hNsz : (fun p : P => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  have hsubsIdx := (ComputableInOWithOutput.fst' hpairSG).of_enc_eq
    (g := fun p : P =>
      let subs := sublistsOfLen p.1.2 (List.range p.1.1)
      List.zipWith Prod.mk subs (List.range subs.length)) fun ((_, _), _) => rfl
  have hsubs_len : (fun p : P => (List.zipWith Prod.mk (sublistsOfLen p.1.2 (List.range p.1.1))
      (List.range (sublistsOfLen p.1.2 (List.range p.1.1)).length)).length) ≼ N :=
    ⟨1, fun ((n, k), gs) =>
      (findPartSubsIdx_length_le_boxN n k gs).trans (by dsimp only [N]; omega)⟩
  obtain ⟨_, hsubs_cnt⟩ := computableInO_streamLength_box hsubsIdx hNsz hsubs_len
    ⟨20, fun ((n, k), gs) _ h => findPartSubsIdx_enc_le n k gs h⟩
  have hsubs_cnt' : ComputableInOWithOutput
      (fun p : P => (sublistsOfLen p.1.2 (List.range p.1.1)).length) encIn encNat
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) _)
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) _) :=
    hsubs_cnt.of_enc_eq fun p => congrArg encNat (by simp [List.length_zipWith, List.length_range])
  have hmeta_pt : ComputableInPolyTime (fun q : P × ℕ =>
      let M := andEthrBase q.1.1.1 q.1.2
      (((q.1.1.1, q.1.1.2), M), ((4 * M + 3).size, (q.1.2.length + 1).size, (q.2 + 1).size)))
      (encProd encIn encNat) encFindPartMeta := by
    let encQ := encProd encIn encNat
    have hn : ComputableInPolyTime (fun q : P × ℕ => q.1.1.1) encQ encUnary := by polytime
    have hk : ComputableInPolyTime (fun q : P × ℕ => q.1.1.2) encQ encUnary := by polytime
    have hgs : ComputableInPolyTime (fun q : P × ℕ => q.1.2) encQ (encList encIntLTFCode) := by
      polytime
    have hM : ComputableInPolyTime (fun q : P × ℕ => andEthrBase q.1.1.1 q.1.2) encQ encNat :=
      computableInPolyTime_andEthrBase.comp (hn.prod hgs)
    have hbV : ComputableInPolyTime (fun q : P × ℕ => (4 * andEthrBase q.1.1.1 q.1.2 + 3).size)
        encQ encUnary :=
      binary_size.comp (binary_add.comp ((binary_mul.comp ((const 4).prod hM)).prod (const 3)))
    have hbG : ComputableInPolyTime (fun q : P × ℕ => (q.1.2.length + 1).size) encQ encUnary :=
      binary_size.comp (unary_to_binary.comp (unary_add.comp
        (((ComputableInPolyTime.length_list encIntLTFCode).comp hgs).prod (const 1))))
    have hbI : ComputableInPolyTime (fun q : P × ℕ => (q.2 + 1).size) encQ encUnary :=
      binary_size.comp (binary_add.comp ((ComputableInPolyTime.snd encIn encNat).prod (const 1)))
    exact ((hn.prod hk).prod hM).prod (hbV.prod (hbG.prod hbI))
  have hid_box : ComputableInOWithOutput (fun p : P => p) encIn encIn
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) 1)
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have hsc_sz : (fun p : P => (encNat (sublistsOfLen p.1.2 (List.range p.1.1)).length).length) ≼
      W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound (by simpa [List.length_zipWith, List.length_range] using hsubs_len)
        hNsz)
  obtain ⟨d, hres⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hid_box hsubs_cnt')
    hmeta_pt ((BigOLe.of_le fun _ => by rw [length_encProd]; dsimp only; omega).trans
      ((hEncW2.const_mul 2).add (hsc_sz.add (BigOLe.const 1 W2))))
  exact ⟨d, hres.of_enc_eq fun ((_, _), _) => rfl⟩

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `findPartRecsB` (`isA = false`) and
`findPartRecsA` (`isA = true`). -/
theorem computableInO_findPartRecsBA_box (isA : Bool) :
    let P := (ℕ × ℕ) × List IntLTFCode
    let encIn := encProd (encProd encUnary encUnary) (encList encIntLTFCode)
    let N : P → ℕ := fun ((n, k), gs) => findPartBoxN n k gs
    let W2 : P → ℕ := fun p => ((encIn p).length + 2) ^ 2
    ∃ d, ComputableInOWithOutput
      (fun ((n, k), gs) => if isA then findPartRecsA n k gs else findPartRecsB n k gs)
      encIn (encList (encProd encBits (encProd encNat encNat)))
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d)
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d) := by
  intro P encIn N W2
  let encSG := encProd (encProd (encList encNat) encNat) (encProd encIntLTFCode encNat)
  have hEncW2 : (fun p : P => (encIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2]; nlinarith
  have hNsz : (fun p : P => (N p).size) ≼ W2 := findPartBoxN_size_le_W2
  obtain ⟨_, hmeta_raw⟩ := computableInO_findPartMeta_box
  have hmeta := hmeta_raw.of_enc_eq (g := fun p : P => findPartMeta p.1.1 p.1.2 p.2)
    fun ((_, _), _) => rfl
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  have hsubGate := (ComputableInOWithOutput.snd' hpairSG).of_enc_eq
    (g := fun p : P => findPartSubGate (sublistsOfLen p.1.2 (List.range p.1.1)) p.2)
    fun ((_, _), _) => rfl
  let fLen : ℕ → ℕ := fun m => if isA then m / 2 else m - m / 2
  have hf_pt : ComputableInPolyTime (fun p : P => fLen (p.1.1 - p.1.2)) encIn encNat := by
    have hm : ComputableInPolyTime (fun p : P => p.1.1 - p.1.2) encIn encUnary :=
      unary_sub.comp ((by polytime : ComputableInPolyTime (fun p : P => p.1.1) encIn encUnary).prod
        (by polytime : ComputableInPolyTime (fun p : P => p.1.2) encIn encUnary))
    cases isA
    · exact (unary_to_binary.comp (unary_sub.comp (hm.prod ((unary_div_const 2).comp hm)))
        ).of_enc_eq fun _ => rfl
    · exact (unary_to_binary.comp ((unary_div_const 2).comp hm)).of_enc_eq fun _ => rfl
  obtain ⟨_, hm_n⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    hf_pt hEncW2
  have h2m_le : (fun p : P => 2 ^ fLen (p.1.1 - p.1.2)) ≼ N := ⟨1, fun ((n, k), gs) => by
    have h1 : 2 ^ fLen (n - k) ≤ 2 ^ ((n - k + 1) / 2) :=
      Nat.pow_le_pow_right (by decide)
        (by cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega)
    have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := 1) (b := 1)
      (c := 2 ^ fLen (n - k)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      (h1.trans (Nat.le_succ _))
    dsimp only [N]; omega⟩
  obtain ⟨_, hmasks⟩ := computableInO_allMasks_box hm_n h2m_le
    (BigOLe.of_le fun ((n, k), gs) => by
      obtain ⟨hn1, _, _⟩ := findPartNk_le n k gs
      have hf : fLen (n - k) ≤ n := by
        cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega
      dsimp only [W2, encIn]; nlinarith)
  have hsg_len : (fun p : P =>
      (findPartSubGate (sublistsOfLen p.1.2 (List.range p.1.1)) p.2).length) ≼ N :=
    ⟨1, fun ((n, k), gs) =>
      (findPartSubGate_length_le_boxN n k gs).trans (by dsimp only [N]; omega)⟩
  have hsgm_len : (fun p : P =>
      (findPartSubGate (sublistsOfLen p.1.2 (List.range p.1.1)) p.2).length *
      (allMasks (fLen (p.1.1 - p.1.2))).length) ≼ N := ⟨1, fun ((n, k), gs) => by
    simp only [findPartSubGate, List.length_flatMap, List.length_map, List.length_zipWith,
      List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul,
      length_sublistsOfLen, length_allMasks]
    have h1 := choose_le_min_pow_two_pow n k k le_rfl
    have h2 : 2 ^ fLen (n - k) ≤ 2 ^ ((n - k + 1) / 2) :=
      Nat.pow_le_pow_right (by decide)
        (by cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega)
    have h3 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose k)
      (b := gs.length) (c := 2 ^ fLen (n - k)) (h1.trans (Nat.le_succ _)) (Nat.le_succ _)
      (h2.trans (Nat.le_succ _))
    dsimp only [N]; omega⟩
  have hmask_mem : ∀ p : P, ∀ bs ∈ allMasks (fLen (p.1.1 - p.1.2)),
      (encBits bs).length ≤ 1 * (W2 p + 1) := fun ((n, k), gs) bs hbs => by
    rw [allMasks_eq, List.mem_map] at hbs; obtain ⟨_, _, rfl⟩ := hbs
    rw [encBits_apply, length_lowBits]; obtain ⟨hn1, _, _⟩ := findPartNk_le n k gs
    have hf : fLen (n - k) ≤ n := by
      cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega
    dsimp only [W2, encIn]; nlinarith
  obtain ⟨_, hsgM⟩ := computableInO_cartProd_box (([], 0), (⟨[], 0⟩, 0)) [] hsubGate hmasks
    (ComputableInPolyTime.id' (encIn := encProd encSG encBits)) hNsz hsg_len
    (by simpa [length_allMasks] using h2m_le) hsgm_len
    ⟨50, fun ((n, k), gs) _ h => findPartSubGate_enc_le n k gs h⟩ ⟨1, hmask_mem⟩
  obtain ⟨d, hrecs⟩ := computableInO_streamFlatMapWith_box hmeta hsgM
    (computableInPolyTime_findPartEmitBA isA)
    ⟨120, fun ((n, k), gs) => encFindPartMeta_length_le n k gs⟩
    (by simpa [List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul] using hsgm_len)
    ⟨105, fun ((n, k), gs) q hq => by
      obtain ⟨sg, hsg, hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hq'
      have h1 := findPartSubGate_enc_le n k gs hsg; have h2 := hmask_mem ((n, k), gs) bs hbs
      rw [length_encProd]; dsimp only [W2, encSG, encIn] at h2 ⊢; nlinarith⟩
  exact ⟨d, hrecs.of_enc_eq fun ((n, k), gs) => congrArg _ (by
    cases isA
    · exact List.flatMap_congr fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ _ => rfl
    · exact List.flatMap_congr fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ _ => rfl)⟩

/-- Native `MultiTapeTM` `linearPolyBox` certificate for the gate and subset sentinel streams
`(findPartGateSent, findPartSubSent)`. -/
theorem computableInO_findPartSentinels_box :
    let P := (ℕ × ℕ) × List IntLTFCode
    let encIn := encProd (encProd encUnary encUnary) (encList encIntLTFCode)
    let N : P → ℕ := fun ((n, k), gs) => findPartBoxN n k gs
    let W2 : P → ℕ := fun p => ((encIn p).length + 2) ^ 2
    ∃ d, ComputableInOWithOutput
      (fun ((n, k), gs) => (findPartGateSent n k gs, findPartSubSent n k gs))
      encIn (encProd (encList (encProd encBits (encProd encNat encNat)))
        (encList (encProd encBits (encProd encNat encNat))))
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d)
      (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d) := by
  intro P encIn N W2
  let encSG := encProd (encProd (encList encNat) encNat) (encProd encIntLTFCode encNat)
  let encRec := encProd encBits (encProd encNat encNat)
  have hEncW2 : (fun p : P => (encIn p).length) ≼ W2 :=
    BigOLe.of_le fun p => by dsimp only [W2]; nlinarith
  obtain ⟨_, hmeta_raw⟩ := computableInO_findPartMeta_box
  have hmeta := hmeta_raw.of_enc_eq (g := fun p : P => findPartMeta p.1.1 p.1.2 p.2)
    fun ((_, _), _) => rfl
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  have hsubsIdx := (ComputableInOWithOutput.fst' hpairSG).of_enc_eq
    (g := fun p : P =>
      let subs := sublistsOfLen p.1.2 (List.range p.1.1)
      List.zipWith Prod.mk subs (List.range subs.length)) fun ((_, _), _) => rfl
  have hsubGate := (ComputableInOWithOutput.snd' hpairSG).of_enc_eq
    (g := fun p : P => findPartSubGate (sublistsOfLen p.1.2 (List.range p.1.1)) p.2)
    fun ((_, _), _) => rfl
  have hmeta_sz : (fun p : P => (encFindPartMeta (findPartMeta p.1.1 p.1.2 p.2)).length) ≼ W2 :=
    ⟨120, fun ((n, k), gs) => encFindPartMeta_length_le n k gs⟩
  have hgateSent_pt : ComputableInPolyTime
      (fun q : FindPartMeta × ((List ℕ × ℕ) × (IntLTFCode × ℕ)) =>
        let bVal := q.1.2.1; let bG := q.1.2.2.1; let bI := q.1.2.2.2; let M := q.1.1.2
        [ (findPartKey bVal bG bI (4 * M + 2) false q.2.2.2 q.2.1.2, (2, q.2.1.2)),
          (findPartKey bVal bG bI (4 * M + 2) true q.2.2.2 q.2.1.2, (3, q.2.1.2)) ])
      (encProd encFindPartMeta encSG) (encList encRec) := by
    let encQ := encProd encFindPartMeta encSG
    have hbV : ComputableInPolyTime (fun q : FindPartMeta × _ => q.1.2.1) encQ encUnary := by
      polytime
    have hbG : ComputableInPolyTime (fun q : FindPartMeta × _ => q.1.2.2.1) encQ encUnary := by
      polytime
    have hbI : ComputableInPolyTime (fun q : FindPartMeta × _ => q.1.2.2.2) encQ encUnary := by
      polytime
    have hv : ComputableInPolyTime (fun q : FindPartMeta × _ => 4 * q.1.1.2 + 2) encQ encNat :=
      binary_add.comp ((binary_mul.comp ((const 4).prod (by polytime))).prod (const 2))
    have hg : ComputableInPolyTime (fun q : FindPartMeta × _ => q.2.2.2) encQ encNat := by polytime
    have hi : ComputableInPolyTime (fun q : FindPartMeta × _ => q.2.1.2) encQ encNat := by polytime
    have r1 := (computableInPolyTime_findPartKey.comp
      (((hbV.prod hbG).prod (hbI.prod hv)).prod ((const false).prod (hg.prod hi)))).prod
      (((const (2 : ℕ) : ComputableInPolyTime _ encQ encNat)).prod hi)
    have r2 := (computableInPolyTime_findPartKey.comp
      (((hbV.prod hbG).prod (hbI.prod hv)).prod ((const true).prod (hg.prod hi)))).prod
      (((const (3 : ℕ) : ComputableInPolyTime _ encQ encNat)).prod hi)
    exact (ComputableInPolyTime.cons encRec).comp (r1.prod
      ((ComputableInPolyTime.cons encRec).comp (r2.prod (const []))))
  have hsg_len : (fun p : P =>
      (findPartSubGate (sublistsOfLen p.1.2 (List.range p.1.1)) p.2).length) ≼ N :=
    ⟨1, fun ((n, k), gs) =>
      (findPartSubGate_length_le_boxN n k gs).trans (by dsimp only [N]; omega)⟩
  obtain ⟨_, hgateSent⟩ := computableInO_streamFlatMapWith_box hmeta hsubGate hgateSent_pt
    hmeta_sz hsg_len ⟨50, fun ((n, k), gs) _ h => findPartSubGate_enc_le n k gs h⟩
  have hsubSent_pt : ComputableInPolyTime
      (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) =>
        (findPartKey q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 0 false q.1.2 q.2.2, (4, q.2.2)))
      (encProd (encProd encFindPartMeta encNat) (encProd (encList encNat) encNat)) encRec := by
    let encQ := encProd (encProd encFindPartMeta encNat) (encProd (encList encNat) encNat)
    have hbV : ComputableInPolyTime (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) => q.1.1.2.1)
        encQ encUnary := by polytime
    have hbG : ComputableInPolyTime (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) => q.1.1.2.2.1)
        encQ encUnary := by polytime
    have hbI : ComputableInPolyTime (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) => q.1.1.2.2.2)
        encQ encUnary := by polytime
    have hg : ComputableInPolyTime (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) => q.1.2)
        encQ encNat := by polytime
    have hi : ComputableInPolyTime (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) => q.2.2)
        encQ encNat := by polytime
    exact (computableInPolyTime_findPartKey.comp
      (((hbV.prod hbG).prod (hbI.prod (const (0 : ℕ) : ComputableInPolyTime _ encQ encNat))).prod
        ((const false).prod (hg.prod hi)))).prod
      (((const (4 : ℕ) : ComputableInPolyTime _ encQ encNat)).prod hi)
  obtain ⟨_, hgsLen⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    ((unary_to_binary.comp ((ComputableInPolyTime.length_list encIntLTFCode).comp
      (ComputableInPolyTime.snd _ _))).of_enc_eq (g := fun p : P => p.2.length) fun _ => rfl) hEncW2
  have hsubs_len : (fun p : P => (List.zipWith Prod.mk (sublistsOfLen p.1.2 (List.range p.1.1))
      (List.range (sublistsOfLen p.1.2 (List.range p.1.1)).length)).length) ≼ N :=
    ⟨1, fun ((n, k), gs) =>
      (findPartSubsIdx_length_le_boxN n k gs).trans (by dsimp only [N]; omega)⟩
  have hgl_sz : (fun p : P => (encNat p.2.length).length) ≼ W2 :=
    BigOLe.of_le fun ((n, k), gs) => by
      obtain ⟨_, _, hgl⟩ := findPartNk_le n k gs; have := length_encNat_le_self gs.length
      dsimp only [W2, encIn]; nlinarith
  obtain ⟨_, hsubSent⟩ := computableInO_streamMapWith_box (computableInO_prod_box hmeta hgsLen)
    hsubsIdx hsubSent_pt
    ((BigOLe.of_le fun _ => by rw [length_encProd]; dsimp only; omega).trans
      ((hmeta_sz.const_mul 2).add (hgl_sz.add (BigOLe.const 1 W2))))
    hsubs_len ⟨20, fun ((n, k), gs) _ h => findPartSubsIdx_enc_le n k gs h⟩
  exact ⟨_, (computableInO_prod_box hgateSent hsubSent).of_enc_eq fun ((n, k), gs) =>
    congrArg _ (Prod.ext (List.flatMap_congr fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => rfl) rfl)⟩

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `(bTot, findPartAllRecs)` and indexed
subsets. -/
theorem computableInO_findPartAllRecs_box :
    let P := (ℕ × ℕ) × List IntLTFCode
    let encIn := encProd (encProd encUnary encUnary) (encList encIntLTFCode)
    let N : P → ℕ := fun ((n, k), gs) => findPartBoxN n k gs
    let W2 : P → ℕ := fun p => ((encIn p).length + 2) ^ 2
    ∃ d,
      ComputableInOWithOutput (fun ((n, k), gs) =>
        let subs := sublistsOfLen k (List.range n)
        let M := andEthrBase n gs
        (((4 * M + 3).size + 1 + (gs.length + 1).size + (subs.length + 1).size,
          findPartAllRecs n k gs),
          List.zipWith Prod.mk subs (List.range subs.length)))
        encIn (encProd (encProd encNat (encList (encProd encBits (encProd encNat encNat))))
          (encList (encProd (encList encNat) encNat)))
        (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d)
        (fun p => linearPolyBox (encIn p).length (N p) (W2 p) d) := by
  intro P encIn N W2
  obtain ⟨_, hmeta⟩ := computableInO_findPartMeta_box
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  obtain ⟨_, hrecsB⟩ := computableInO_findPartRecsBA_box false
  obtain ⟨_, hrecsA⟩ := computableInO_findPartRecsBA_box true
  obtain ⟨_, hsents⟩ := computableInO_findPartSentinels_box
  have hallRecs := (computableInO_append_box (computableInO_append_box
    (computableInO_append_box hrecsB hrecsA) (ComputableInOWithOutput.fst' hsents))
    (ComputableInOWithOutput.snd' hsents)).of_enc_eq
    (g := fun ((n, k), gs) => findPartAllRecs n k gs) fun ((_, _), _) => rfl
  have hbTot_pt : ComputableInPolyTime
      (fun m : FindPartMeta => m.2.1 + 1 + m.2.2.1 + m.2.2.2) encFindPartMeta encNat := by
    have h1 : ComputableInPolyTime (fun m : FindPartMeta => m.2.1) encFindPartMeta encUnary := by
      polytime
    have h2 : ComputableInPolyTime (fun m : FindPartMeta => m.2.2.1) encFindPartMeta encUnary := by
      polytime
    have h3 : ComputableInPolyTime (fun m : FindPartMeta => m.2.2.2) encFindPartMeta encUnary := by
      polytime
    exact unary_to_binary.comp (unary_add.comp ((unary_add.comp
      ((unary_add.comp (h1.prod (const 1))).prod h2)).prod h3))
  obtain ⟨_, hbTot⟩ := computableInO_comp_polyTime_box hmeta hbTot_pt
    ⟨120, fun ((n, k), gs) => encFindPartMeta_length_le n k gs⟩
  exact ⟨_, (computableInO_prod_box (computableInO_prod_box hbTot hallRecs)
    (ComputableInOWithOutput.fst' hpairSG)).of_enc_eq fun ((_, _), _) => rfl⟩

/-- **Theorem 4.5 complexity**: native `MultiTapeTM` `linearPolyBox` certificate for
`findGoodPartition` in time and space `O(findPartBoxN n k gs · poly(encLen))`. -/
theorem computableInO_findGoodPartition_box :
    ∃ d, ComputableInOWithOutput
      (fun p : (ℕ × ℕ) × List IntLTFCode => findGoodPartition p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encIntLTFCode)) (encList encNat)
      (fun p => linearPolyBox
        (encProd (encProd encUnary encUnary) (encList encIntLTFCode) p).length
        (findPartBoxN p.1.1 p.1.2 p.2)
        ((encProd (encProd encUnary encUnary) (encList encIntLTFCode) p).length + 1) d)
      (fun p => linearPolyBox
        (encProd (encProd encUnary encUnary) (encList encIntLTFCode) p).length
        (findPartBoxN p.1.1 p.1.2 p.2)
        ((encProd (encProd encUnary encUnary) (encList encIntLTFCode) p).length + 1) d) := by
  let P := (ℕ × ℕ) × List IntLTFCode
  let encIn := encProd (encProd encUnary encUnary) (encList encIntLTFCode)
  let N : P → ℕ := fun ((n, k), gs) => findPartBoxN n k gs
  let W : P → ℕ := fun p => (encIn p).length + 1
  let W2 : P → ℕ := fun p => ((encIn p).length + 2) ^ 2
  let encRec := encProd encBits (encProd encNat encNat)
  obtain ⟨_, hpre⟩ := computableInO_findPartAllRecs_box
  have hbTot := (ComputableInOWithOutput.fst' (ComputableInOWithOutput.fst' hpre)).of_enc_eq
    (g := fun p : P =>
      let subs := sublistsOfLen p.1.2 (List.range p.1.1)
      let M := andEthrBase p.1.1 p.2
      (4 * M + 3).size + 1 + (p.2.length + 1).size + (subs.length + 1).size)
    fun ((_, _), _) => rfl
  have hallRecs := (ComputableInOWithOutput.snd' (ComputableInOWithOutput.fst' hpre)).of_enc_eq
    (g := fun p : P => findPartAllRecs p.1.1 p.1.2 p.2) fun ((_, _), _) => rfl
  have hsubsIdx := (ComputableInOWithOutput.snd' hpre).of_enc_eq
    (g := fun p : P =>
      let subs := sublistsOfLen p.1.2 (List.range p.1.1)
      List.zipWith Prod.mk subs (List.range subs.length)) fun ((_, _), _) => rfl
  have hbTot_le : (fun p : P => (4 * andEthrBase p.1.1 p.2 + 3).size + 1 +
      (p.2.length + 1).size + ((sublistsOfLen p.1.2 (List.range p.1.1)).length + 1).size) ≼ W2 :=
    ⟨16, fun ((n, k), gs) => findPartKey_bitwidth_le n k gs⟩
  have hrecs_len : (fun p : P => (findPartAllRecs p.1.1 p.1.2 p.2).length) ≼ N :=
    ⟨7, fun ((n, k), gs) => (findPartAllRecs_length_le n k gs).trans (by dsimp only [N]; omega)⟩
  have hrecs_mem : ∀ p : P, ∀ r ∈ findPartAllRecs p.1.1 p.1.2 p.2,
      (encRec r).length ≤ 40 * (W2 p + 1) := fun ((n, k), gs) ⟨key', tag', idx'⟩ hr => by
    obtain ⟨hkl, ht, hi⟩ := findPartAllRecs_mem_spec n k gs hr
    have hbt := findPartKey_bitwidth_le n k gs
    have hsz_i : (encNat idx').length ≤ n + 1 := by
      rw [length_encNat_eq_size]
      have := (choose_le_min_pow_two_pow n k k le_rfl).trans (min_le_right _ _)
      rw [length_sublistsOfLen, List.length_range] at hi
      exact Nat.size_le.mpr (lt_of_le_of_lt (hi.trans this)
        (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega))
    have hsz_t : (encNat tag').length ≤ 3 := by
      rw [length_encNat_eq_size]; exact Nat.size_le.mpr (by omega)
    obtain ⟨hn1, _, _⟩ := findPartNk_le n k gs
    dsimp only [encRec, encIn, W2, findPartW2] at hbt ⊢
    set E := (encFindPartIn ((n, k), gs)).length
    simp only [length_encProd, encBits_apply, hkl]; nlinarith
  obtain ⟨_, _, hsort⟩ := computableInO_radixSortLSB_box hbTot hallRecs (BigOLe.refl _)
    hbTot_le hrecs_len ⟨40, hrecs_mem⟩
  obtain ⟨_, hst⟩ := computableInO_listFoldl_box
    (computableInO_const_box (encIn := encIn) (encA := encFindPartState) (N := N) (W := W2) 0
      ⟨0, 0, 0, 0, 0, false⟩)
    hsort computableInPolyTime_findPartFoldStep
    (BigOLe.const ((encFindPartState ⟨0, 0, 0, 0, 0, false⟩).length) W2)
    (by simpa only [(perm_radixSortLSB _ _).length_eq] using hrecs_len)
    ⟨40, fun p r hr => hrecs_mem p r ((perm_radixSortLSB _ _).mem_iff.mp hr)⟩
    ⟨2000, fun ((n, k), gs) j _ => findPartFoldStep_prefix_enc_le n k gs j⟩
  obtain ⟨_, hbestI⟩ := computableInO_comp_polyTime_box hst
    (by polytime : ComputableInPolyTime (fun s : FindPartState => s.bestI) encFindPartState encNat)
    ⟨2000, fun ((n, k), gs) => by
      have h := findPartFoldStep_prefix_enc_le n k gs
        (radixSortLSB ((4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
          ((sublistsOfLen k (List.range n)).length + 1).size)
          (findPartAllRecs n k gs)).length
      dsimp only at h; rw [List.take_length] at h; exact h⟩
  have hsi_len : (fun p : P => (List.zipWith Prod.mk (sublistsOfLen p.1.2 (List.range p.1.1))
      (List.range (sublistsOfLen p.1.2 (List.range p.1.1)).length)).length) ≼ N :=
    ⟨1, fun ((n, k), gs) =>
      (findPartSubsIdx_length_le_boxN n k gs).trans (by dsimp only [N]; omega)⟩
  obtain ⟨d2, hfin⟩ := computableInO_pickIndexed_box ([] : List ℕ) hbestI hsubsIdx
    ⟨2000, fun ((n, k), gs) => by
      have h := findPartFoldStep_prefix_enc_le n k gs
        (radixSortLSB ((4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
          ((sublistsOfLen k (List.range n)).length + 1).size)
          (findPartAllRecs n k gs)).length
      dsimp only at h; rw [List.take_length] at h
      have hle : ∀ s : FindPartState, (encNat s.bestI).length ≤ (encFindPartState s).length :=
        fun s => by rw [encFindPartState_apply, encFindPartStateFields]; simp only [length_encProd]
                    omega
      exact (hle _).trans h⟩
    hsi_len ⟨20, fun ((n, k), gs) _ h => findPartSubsIdx_enc_le n k gs h⟩
  have hcollapse : (fun p : P => linearPolyBox (encIn p).length (N p) (W2 p) d2) ≼
      fun p => linearPolyBox (encIn p).length (findPartBoxN p.1.1 p.1.2 p.2) (W p) (2 * d2) :=
    BigOLe.linearPolyBox_of_pow_width (k := 2) BigOLe.linearPolyBox_base
      (BigOLe.of_le fun ((_, _), _) => le_rfl)
      ⟨1, fun p => by dsimp only [W, W2]; nlinarith⟩ le_rfl
  exact ⟨2 * d2, hfin.weaken hcollapse hcollapse⟩

private example :
    findGoodPartition 2 1 [⟨[1, 0], 1⟩] = [1] := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
