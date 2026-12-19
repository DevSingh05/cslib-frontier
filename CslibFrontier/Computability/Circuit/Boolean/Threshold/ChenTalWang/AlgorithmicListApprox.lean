/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolyHashAlg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithmic low-degree list approximation of `1hotSUM` (Chen–Tal–Wang, Lemma 5.1)

This module completes the algorithmic clauses of
[Chen, Tal, Wang, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026] on native deterministic
multi-tape Turing machines (`Turing.MultiTapeTM`), closing the running-time gap left open in
`ListApproximation.lean`:

1. **Polynomial-time parameter schedule and subcube advice** (`ctwK`, `ctwL`, `ctwR`, `ctwW`,
   `ctwSubcubeAdvice`): using a fixed rational exponent `p / q ∈ (0.99 ε, ε)`, computes the hash
   field multiplication table `fieldTable (ctwL n)` and the subcube advice vector `a(X, r)` in
   deterministic polynomial time on `MultiTapeTM` (`computableInPolyTime_ctwSubcubeAdvice`).
2. **Deterministic `O(2^(n^(1 - ε/6)))` collection builder** (`listApproxCollection`): runs a
   single `(K + 1) * (2 * w + 1)`-step `iterFlatMap` over `(seed, advCode, inner)` states to emit
   the entire polynomial collection `{P_{r, a}}` (`computableInO_listApproxCollection_box`).
3. **Full algorithmic Lemma 5.1** (`exists_algorithmic_oneHotSum_listApprox`): combines the
   `MultiTapeTM` runtime envelope, polynomial-time advice, seed/advice cardinality bounds, degree
   bound `≤ n^(1 - ε/6)`, and error bound `≤ 2^(-n^(ε/500))` on the emitted collection slices for
   every subcube of dimension `≤ n^(2 - ε/2)`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.ctwK`, `.ctwL`, `.ctwR`, `.ctwW`: computable parameter
  schedule for rational exponent `p / q`.
* `Cslib.Circuits.Boolean.ChenTalWang.ctwSubcubeAdvice`: polynomial-time subcube advice `a(X, r)`.
* `Cslib.Circuits.Boolean.ChenTalWang.CollectionBuildState`, `.listApproxCollection`: tagged
  state and full collection builder.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_ctwSubcubeAdvice`: deterministic
  polynomial-time advice computation on `MultiTapeTM`.
* `Cslib.Circuits.Boolean.ChenTalWang.filter_listApproxCollection_eq`: exact agreement of each
  tagged slice of `listApproxCollection` with `listApproxPolyFor`.
* `Cslib.Circuits.Boolean.ChenTalWang.exists_algorithmic_oneHotSum_listApprox`: faithful
  algorithmic Lemma 5.1 of [ChenTalWang2026].

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Filter Cslib Cslib.BitString Cslib.BitString.PartialAssignment
open Cslib.BinaryField Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Computable parameter schedule and polynomial-time subcube advice -/

/-- Layer count `K(n) = 2 (⌊log₂ n⌋ + 1)` of Chen–Tal–Wang Lemma 5.1. -/
@[expose] def ctwK (n : ℕ) : ℕ := 2 * (Nat.log 2 n + 1)

/-- Binary-field degree `L(n) = 3 (⌊log₂ n⌋ + 1)` (`|F| = 2^L ≤ 8 n^3`). -/
@[expose] def ctwL (n : ℕ) : ℕ := 3 * (Nat.log 2 n + 1)

/-- Independence parameter `r(n) = max 1 ⌈n^(p / (200 q))⌉₊` for fixed rational `p / q`. -/
@[expose] noncomputable def ctwR (p q n : ℕ) : ℕ := max 1 ⌈(n : ℝ) ^ ((p : ℝ) / (200 * q))⌉₊

/-- Half-window width `w(n) = max 3 (n / max 1 ⌈n^(p / (5 q))⌉₊)` (`≈ n^(1 - p/(5q))`). -/
@[expose] noncomputable def ctwW (p q n : ℕ) : ℕ :=
  max 3 (n / max 1 ⌈(n : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊)

/-- Polynomial-time computability of `ctwK`, `ctwL`, `ctwR`, `ctwW` in unary `n`. -/
theorem computableInPolyTime_ctwParams (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime ctwK encUnary encUnary ∧
    ComputableInPolyTime ctwL encUnary encUnary ∧
    ComputableInPolyTime (ctwR p q) encUnary encUnary ∧
    ComputableInPolyTime (ctwW p q) encUnary encUnary := by
  have hceil : ∀ k : ℕ, k ≠ 0 →
      ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / ((k : ℝ) * q))⌉₊)
        encUnary encUnary := fun k hk =>
    (unary_ceil_rpow p (k * q) (Nat.mul_ne_zero hk hq)).of_enc_eq fun _ => by
      congr 1; push_cast; rfl
  refine ⟨by unfold ctwK; polytime, by unfold ctwL; polytime, ?_, ?_⟩
  · have _ : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / (200 * q))⌉₊)
        encUnary encUnary := by simpa using hceil 200 (by decide)
    unfold ctwR
    polytime
  · have _ : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊)
        encUnary encUnary := by simpa using hceil 5 (by decide)
    unfold ctwW
    polytime

/-- Polynomial-time computability of `fieldTable (ctwL n)` in unary `n`. -/
theorem computableInPolyTime_ctwFieldTable :
    ComputableInPolyTime (fun n : ℕ => fieldTable (ctwL n)) encUnary encTable := by
  refine computableInPolyTime_fieldTable
    (computableInPolyTime_ctwParams 1 1 one_ne_zero).2.1
    (PolyBounded.of_forall_le 8 3 fun n => ?_)
  simp only [encUnary_apply, List.length_replicate, ctwL]
  rw [Nat.mul_comm, pow_mul]
  have hlt : 2 ^ (Nat.log 2 n + 1) ≤ 2 * (n + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · have := Nat.pow_log_le_self 2 hn.ne'
      rw [pow_succ]
      omega
  calc (2 ^ (Nat.log 2 n + 1)) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left hlt 3
    _ = 8 * (n + 1) ^ 3 := by ring

/-- **Polynomial-time subcube advice `a(X, r)`** (Lemma 5.1, Item 2): given unary `n`, concise
subcube description `ρ ∈ {0, 1, ⋆}^m`, and seed `seed`, computes the advice code vector. -/
@[expose] noncomputable def ctwSubcubeAdvice (p q n : ℕ) (ρ : List (Option Bool))
    (seed : List Bool) : List ℕ :=
  subcubeAdviceCode (ctwL n) (ctwR p q n) (ctwK n) (fieldTable (ctwL n)) ρ seed

/-- `ctwSubcubeAdvice p q` is deterministic polynomial-time computable on `MultiTapeTM`. -/
theorem computableInPolyTime_ctwSubcubeAdvice (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime (fun x : ℕ × (List (Option Bool) × List Bool) =>
        ctwSubcubeAdvice p q x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits))
      (encList encNat) := by
  obtain ⟨hK, hL, hR, _⟩ := computableInPolyTime_ctwParams p q hq
  have _ := hK
  have _ := hL
  have _ := hR
  have _ := computableInPolyTime_ctwFieldTable
  exact computableInPolyTime_subcubeAdviceCode.comp (by
    polytime : ComputableInPolyTime
      (fun x : ℕ × (List (Option Bool) × List Bool) =>
        (((ctwL x.1, ctwR p q x.1), ctwK x.1), (fieldTable (ctwL x.1), (x.2.1, x.2.2))))
      (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits))
      (encProd (encProd (encProd encUnary encUnary) encUnary)
        (encProd encTable (encProd (encList (encSilentOption encBool)) encBits))))

/-! ### 2. Full tagged collection builder and exact slice recovery -/

/-- Tagged state for building `{P_{r, a}}` across all `(r, a)` pairs in one `iterFlatMap`. -/
structure CollectionBuildState where
  /-- Seed bit-list `r ∈ {0, 1}^{2rL}`. -/
  seed : List Bool
  /-- Advice code vector `a ∈ {0, …, 4m}^{K + 1}`. -/
  advCode : List ℕ
  /-- Inner backward layer-recursion state. -/
  inner : LayerBuildState
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `CollectionBuildState`. -/
enc_structure encCollectionBuildState : CollectionBuildState where
  seed : encBits,
  advCode : (encList encNat),
  inner : encLayerBuildState

/-- One `flatMap` step lifting `layerBuildStep` across all `(seed, advCode)` tags. -/
@[expose] def collectionBuildStep (st : CollectionBuildState) : List CollectionBuildState :=
  (layerBuildStep st.inner).map fun nxt => ⟨st.seed, st.advCode, nxt⟩

/-- Initial tagged state list for all `(seed, advCode)` pairs of `listApproxCollection`. -/
@[expose] noncomputable def collectionInit (p q n m : ℕ) : List CollectionBuildState :=
  let L := ctwL n
  let K := ctwK n
  let r := ctwR p q n
  let w := ctwW p q n
  let tab := fieldTable L
  (allMasks (2 * r * L)).flatMap fun seed =>
    let layers := polyHashLayerList L r K m tab seed
    (allBaseTuples (K + 1) (4 * m + 1)).map fun adv =>
      let ctx : LayerBuildCtx := ⟨m, w, layers.reverse, (decodeAdviceList m adv).reverse⟩
      ⟨seed, adv, ⟨ctx, 0, 0, 0, 0, [], []⟩⟩

/-- Full explicit list-approximation collection `{P_{r, a}}` for parameters `(p, q, n, m)`:
returns all tagged entries `((seed, advCode), (s, mon))`. -/
@[expose] noncomputable def listApproxCollection (p q n m : ℕ) :
    List ((List Bool × List ℕ) × (ℕ × List ℕ)) :=
  let final := (fun M => M.flatMap collectionBuildStep)^[(ctwK n + 1) * (2 * ctwW p q n + 1)]
    (collectionInit p q n m)
  final.map fun st => ((st.seed, st.advCode), (st.inner.s, st.inner.mon))

private noncomputable def collectionBoxN (p q : ℕ) (x : ℕ × ℕ) : ℕ :=
  2 ^ (2 * ctwR p q x.1 * ctwL x.1) * (4 * x.2 + 1) ^ (ctwK x.1 + 1) *
    ((x.2 + 1) * (2 * ctwW p q x.1 + 1) * (x.2 + 1) ^ (2 * ctwW p q x.1)) ^ (ctwK x.1 + 1)

private theorem collectionBuildStep_iter_eq (k : ℕ) (M : List CollectionBuildState) :
    (fun N => N.flatMap collectionBuildStep)^[k] M =
      M.flatMap fun st => ((fun N => N.flatMap layerBuildStep)^[k] [st.inner]).map
        fun nxt => ⟨st.seed, st.advCode, nxt⟩ := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, List.flatMap_assoc]
    refine List.flatMap_congr fun st _ => ?_
    rw [Function.iterate_succ_apply, collectionBuildStep, List.flatMap_map]
    have h1 : ∀ (L : List LayerBuildState),
        (L.flatMap fun a => ((fun N => N.flatMap layerBuildStep)^[k] [a]).map
          fun nxt => (⟨st.seed, st.advCode, nxt⟩ : CollectionBuildState)) =
        ((fun N => N.flatMap layerBuildStep)^[k] L).map
          fun nxt => ⟨st.seed, st.advCode, nxt⟩ := by
      intro L
      induction L with
      | nil => simp [flatMap_iterate_nil]
      | cons a L ihL =>
        rw [List.flatMap_cons, ihL, ← List.map_append, ← flatMap_iterate_append,
          List.singleton_append]
    simpa [Function.comp_def] using h1 (layerBuildStep st.inner)

/-- Filtering `listApproxCollection p q n m` to a valid `(seed, advCode)` recovers
`listApproxPolyFor` exactly. -/
theorem filter_listApproxCollection_eq (p q n m : ℕ) {seed : List Bool} {adv : List ℕ}
    (hseed : seed ∈ allMasks (2 * ctwR p q n * ctwL n))
    (hadv : adv ∈ allBaseTuples (ctwK n + 1) (4 * m + 1)) :
    (((listApproxCollection p q n m).filter fun e => decide (e.1 = (seed, adv))).map Prod.snd) =
      listApproxPolyFor (ctwL n) (ctwR p q n) (ctwK n) m (ctwW p q n) seed adv := by
  unfold listApproxCollection collectionInit listApproxPolyFor layerPolyTagged
  rw [collectionBuildStep_iter_eq, List.map_flatMap, List.flatMap_assoc]
  have hprod_nd : ((allMasks (2 * ctwR p q n * ctwL n)).flatMap fun s =>
      (allBaseTuples (ctwK n + 1) (4 * m + 1)).map fun a => (s, a)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun s _ => (nodup_allBaseTuples _ _).map fun _ _ h => by injection h,
      (nodup_allMasks _).imp_of_mem fun _ _ hne x hx1 hx2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨_, _, h2⟩ := List.mem_map.mp hx2
        exact hne (Prod.mk.inj h2).1.symm⟩
  have hprod_mem : (seed, adv) ∈ (allMasks (2 * ctwR p q n * ctwL n)).flatMap fun s =>
      (allBaseTuples (ctwK n + 1) (4 * m + 1)).map fun a => (s, a) :=
    List.mem_flatMap.mpr ⟨seed, hseed, List.mem_map.mpr ⟨adv, hadv, rfl⟩⟩
  have hres := filter_flatMap_tagged (seed, adv) _
    (fun sa : List Bool × List ℕ =>
      let layers := polyHashLayerList (ctwL n) (ctwR p q n) (ctwK n) m (fieldTable (ctwL n)) sa.1
      let ctx : LayerBuildCtx := ⟨m, ctwW p q n, layers.reverse, (decodeAdviceList m sa.2).reverse⟩
      ((fun M => M.flatMap layerBuildStep)^[(ctwK n + 1) * (2 * ctwW p q n + 1)]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]).map fun st => (st.s, st.mon))
    hprod_nd hprod_mem
  simpa only [List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, length_polyHashLayerList] using hres

/-! ### 3. Native `MultiTapeTM` `linearPolyBox` certificate for `listApproxCollection` -/

/-- Uniform encoded-length bound on `LayerBuildCtx` produced for any `(seed, adv)` pair. -/
theorem encLayerBuildCtx_collection_le (L r K m w : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) (adv : List ℕ) (hadv_len : adv.length = K + 1)
    (hadv_lt : ∀ d ∈ adv, d < 4 * m + 1) :
    (encLayerBuildCtx ⟨m, w, (polyHashLayerList L r K m tab seed).reverse,
      (decodeAdviceList m adv).reverse⟩).length ≤
      256 * ((K + 1) + 1) * (m + 1) ^ 2 + 16 * w + 16 := by
  have hprops := polyHashLayerList_props L r K m tab seed
  have hL_enc : (encList (encList encNat) (polyHashLayerList L r K m tab seed).reverse).length ≤
      (K + 1) * (2 * (m * (2 * m + 1)) + 1) := by
    refine length_encList_le_mul (encList encNat) (by simp) fun lay hlay => ?_
    have hm' := List.mem_reverse.mp hlay
    exact length_encList_le_mul encNat (hprops.2.1 lay hm') fun i hi =>
      (length_encNat_le_self i).trans (hprops.2.2 lay hm' i hi).le
  have hA_enc : (encList encIntBin (decodeAdviceList m adv).reverse).length ≤
      (K + 1) * (2 * (4 * m + 2) + 1) := by
    refine length_encList_le_mul encIntBin (by simp [decodeAdviceList, hadv_len]) fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    have hlt := hadv_lt u hu
    rw [length_encIntBin]
    exact Nat.succ_le_succ ((Nat.size_le_self _).trans (by omega))
  have hctx : (encLayerBuildCtx ⟨m, w, (polyHashLayerList L r K m tab seed).reverse,
      (decodeAdviceList m adv).reverse⟩).length ≤
      16 * m + 16 * w + 16 * (encList (encList encNat)
        (polyHashLayerList L r K m tab seed).reverse).length +
      16 * (encList encIntBin (decodeAdviceList m adv).reverse).length + 16 := by
    enc_len [encLayerBuildCtx_apply]
  nlinarith

/-- Seed-and-layer specification `(m, w, seed, layers)` used to build initial `CollectionBuildState`
entries for a fixed polynomial-hash seed. -/
structure SeedLayerSpec where
  /-- Number of bottom gates `m`. -/
  m : ℕ
  /-- Layer width parameter `w`. -/
  w : ℕ
  /-- Hash seed bitstring. -/
  seed : List Bool
  /-- Sampled layer coordinate lists. -/
  layers : List (List ℕ)
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding for `SeedLayerSpec`. -/
enc_structure encSeedLayerSpec : SeedLayerSpec where
  m : encUnary, w : encUnary, seed : encBits, layers : (encList (encList encNat))

/-- Polynomial-time construction of initial `CollectionBuildState` from `SeedLayerSpec`
and an advice code vector. -/
theorem computableInPolyTime_mkCollectionInitState :
    ComputableInPolyTime
      (fun q : SeedLayerSpec × List ℕ =>
        (⟨q.1.seed, q.2,
          ⟨⟨q.1.m, q.1.w, q.1.layers.reverse, (decodeAdviceList q.1.m q.2).reverse⟩,
            0, 0, 0, 0, [], []⟩⟩ : CollectionBuildState))
      (encProd encSeedLayerSpec (encList encNat)) encCollectionBuildState := by
  let Q := SeedLayerSpec × List ℕ
  let encQ := encProd encSeedLayerSpec (encList encNat)
  have hsub : ComputableInPolyTime
      (fun r : Q × ℕ => (r.2 : ℤ) - (2 : ℤ) * (r.1.1.m : ℤ))
      (encProd encQ encNat) encIntBin := by
    have _ : ComputableInPolyTime (fun r : Q × ℕ => (r.1.1.m : ℤ))
        (encProd encQ encNat) encIntBin :=
      intBin_natCast_unary.comp (by polytime : ComputableInPolyTime
        (fun r : Q × ℕ => r.1.1.m) (encProd encQ encNat) encUnary)
    polytime
  have hdec : ComputableInPolyTime (fun q : Q => decodeAdviceList q.1.m q.2)
      encQ (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (encIn := encQ)
      (f := fun q (u : ℕ) => (u : ℤ) - (2 : ℤ) * (q.1.m : ℤ))
      (ComputableInPolyTime.snd encSeedLayerSpec (encList encNat)) hsub
  have _ := ComputableInPolyTime.listReverseWithInput hdec
  polytime

private structure CollectionParams where
  L : ℕ
  r : ℕ
  K : ℕ
  m : ℕ
  w : ℕ
  tab : List (List (List Bool))

private instance : Inhabited CollectionParams := ⟨⟨0, 0, 0, 0, 0, []⟩⟩

private enc_structure encCollectionParams : CollectionParams where
  L : encUnary, r : encUnary, K : encUnary, m : encUnary, w : encUnary, tab : encTable

attribute [local fun_prop] encCollectionParams_L_polyTime encCollectionParams_r_polyTime
  encCollectionParams_K_polyTime encCollectionParams_m_polyTime encCollectionParams_w_polyTime
  encCollectionParams_tab_polyTime encCollectionParams_mk_polyTime

private theorem computableInPolyTime_collectionParams (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime (fun x : ℕ × ℕ => CollectionParams.mk (ctwL x.1) (ctwR p q x.1)
      (ctwK x.1) x.2 (ctwW p q x.1) (fieldTable (ctwL x.1)))
      (encProd encUnary encUnary) encCollectionParams := by
  obtain ⟨hK, hL, hR, hW_pt⟩ := computableInPolyTime_ctwParams p q hq
  have _ := hK.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := hL.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := hR.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := hW_pt.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := computableInPolyTime_ctwFieldTable.comp (ComputableInPolyTime.fst encUnary encUnary)
  polytime

private theorem collectionBuildStep_iter_inv (p q : ℕ) (Wbig : ℕ × ℕ → ℕ)
    (hRL_b : ∃ c, ∀ x, 2 * ctwR p q x.1 * ctwL x.1 ≤ c * (Wbig x + 1))
    (hCtx_b : ∃ c, ∀ x, 256 * ((ctwK x.1 + 1) + 1) * (x.2 + 1) ^ 2 + 16 * ctwW p q x.1 + 16 ≤
      c * (Wbig x + 1))
    (hCnt_b : ∃ c, ∀ x, (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1) ≤ c * (Wbig x + 1)) :
    ∃ c, ∀ x k, k ≤ (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1) →
      ((fun M => M.flatMap collectionBuildStep)^[k] (collectionInit p q x.1 x.2)).length ≤
        c * (collectionBoxN p q x + 1) ∧
      ∀ st ∈ (fun M => M.flatMap collectionBuildStep)^[k] (collectionInit p q x.1 x.2),
        (encCollectionBuildState st).length ≤ c * ((Wbig x + 1) ^ 2 + 1) := by
  obtain ⟨cRL, hcRL⟩ := hRL_b
  obtain ⟨cCtx, hcCtx⟩ := hCtx_b
  obtain ⟨cCnt, hcCnt⟩ := hCnt_b
  refine ⟨max 1 (4 * cRL + 4 * cCtx + 2048 * (cCtx + cCnt + 1) ^ 2 + 8), fun x k hk => ?_⟩
  set L := ctwL x.1; set K := ctwK x.1; set r := ctwR p q x.1; set w := ctwW p q x.1
  rw [collectionBuildStep_iter_eq]
  have hj_le : (k + 2 * w) / (2 * w + 1) ≤ K + 1 :=
    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
  have hbase_pos : 0 < (x.2 + 1) * (2 * w + 1) * (x.2 + 1) ^ (2 * w) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hst0_props : ∀ st0 ∈ collectionInit p q x.1 x.2,
      st0.seed.length = 2 * r * L ∧ st0.advCode.length = K + 1 ∧
      (∀ d ∈ st0.advCode, d < 4 * x.2 + 1) ∧ st0.inner.ctx.m = x.2 ∧ st0.inner.ctx.w = w ∧
      st0.inner.ctx.layersRev.length = K + 1 ∧
      (∀ lay ∈ st0.inner.ctx.layersRev, lay.length ≤ x.2 ∧ ∀ i ∈ lay, i < x.2) ∧
      st0.inner = ⟨st0.inner.ctx, 0, 0, 0, 0, [], []⟩ ∧
      (encLayerBuildCtx st0.inner.ctx).length ≤ cCtx * (Wbig x + 1) := fun st0 hst0 => by
    obtain ⟨seed, hseed, hst0'⟩ := List.mem_flatMap.mp hst0
    obtain ⟨adv, hadv, rfl⟩ := List.mem_map.mp hst0'
    rw [allMasks_eq, List.mem_map] at hseed
    rcases hseed with ⟨u, _, rfl⟩
    obtain ⟨hal, halt⟩ := mem_allBaseTuples_iff.mp hadv
    have hpr := polyHashLayerList_props L r K x.2 (fieldTable L) (lowBits (2 * r * L) u)
    exact ⟨length_lowBits _ _, hal, halt, rfl, rfl, by simp [K], fun lay hl =>
      ⟨hpr.2.1 lay (List.mem_reverse.mp hl), hpr.2.2 lay (List.mem_reverse.mp hl)⟩, rfl,
      (encLayerBuildCtx_collection_le L r K x.2 w _ _ adv hal halt).trans (hcCtx x)⟩
  constructor
  · rw [List.length_flatMap]
    have hinit_len : (collectionInit p q x.1 x.2).length =
        2 ^ (2 * r * L) * (4 * x.2 + 1) ^ (K + 1) := by
      simp [collectionInit, List.length_flatMap, allMasks_eq, List.map_map, Function.comp_def,
        length_allBaseTuples, List.map_const', List.sum_replicate, r, L, K]
    have hsum : ((collectionInit p q x.1 x.2).map fun st0 =>
        (((fun N => N.flatMap layerBuildStep)^[k] [st0.inner]).map
          fun nxt => (⟨st0.seed, st0.advCode, nxt⟩ : CollectionBuildState)).length).sum ≤
        (collectionInit p q x.1 x.2).length *
          ((x.2 + 1) * (2 * w + 1) * (x.2 + 1) ^ (2 * w)) ^ (K + 1) := by
      calc _ ≤ ((collectionInit p q x.1 x.2).map fun _ =>
            ((x.2 + 1) * (2 * w + 1) * (x.2 + 1) ^ (2 * w)) ^ (K + 1)).sum := by
            refine List.sum_le_sum fun st0 hst0 => ?_
            have hp := hst0_props st0 hst0
            rw [List.length_map, hp.2.2.2.2.2.2.2.1]
            have hb := (layerBuildStep_iter_bounds st0.inner.ctx
              (fun lay hl => hp.2.2.2.1.symm ▸ (hp.2.2.2.2.2.2.1 lay hl).1)
              (fun lay hl => hp.2.2.2.1.symm ▸ (hp.2.2.2.2.2.2.1 lay hl).2) k).1
            rw [hp.2.2.2.1, hp.2.2.2.2.1] at hb
            exact hb.trans (Nat.pow_le_pow_right hbase_pos hj_le)
        _ = _ := by rw [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hinit_len] at hsum
    exact hsum.trans ((show collectionBoxN p q x ≤ 1 * (collectionBoxN p q x + 1) by omega).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _)))
  · intro st hst
    obtain ⟨st0, hst0, hst'⟩ := List.mem_flatMap.mp hst
    obtain ⟨nxt, hnxt, rfl⟩ := List.mem_map.mp hst'
    have hp := hst0_props st0 hst0
    rw [hp.2.2.2.2.2.2.2.1] at hnxt
    have hinner := encLayerBuildState_iter_length_le st0.inner.ctx (Wbig x) cCtx cCnt
      (fun lay hl => hp.2.2.2.1.symm ▸ (hp.2.2.2.2.2.2.1 lay hl).1)
      (fun lay hl => hp.2.2.2.1.symm ▸ (hp.2.2.2.2.2.2.1 lay hl).2)
      hp.2.2.2.2.2.2.2.2 (by rw [hp.2.2.2.2.2.1, hp.2.2.2.2.1]; exact hcCnt x) k
      (by rw [hp.2.2.2.2.2.1, hp.2.2.2.2.1]; exact hk) nxt hnxt
    have hadv_enc : (encList encNat st0.advCode).length ≤ (K + 1) * (2 * (4 * x.2 + 1) + 1) :=
      length_encList_le_mul encNat hp.2.1.le fun d hd =>
        (length_encNat_le_self d).trans (hp.2.2.1 d hd).le
    have hst_len : (encCollectionBuildState ⟨st0.seed, st0.advCode, nxt⟩).length ≤
        4 * st0.seed.length + 4 * (encList encNat st0.advCode).length +
        4 * (encLayerBuildState nxt).length + 4 := by enc_len [encCollectionBuildState_apply]
    have h1 := hcRL x
    have h2 := hcCtx x
    have hWsq : Wbig x + 1 ≤ (Wbig x + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have hadv_le : (encList encNat st0.advCode).length ≤ cCtx * (Wbig x + 1) := by nlinarith
    have hC_ge := le_max_right 1 (4 * cRL + 4 * cCtx + 2048 * (cCtx + cCnt + 1) ^ 2 + 8)
    nlinarith [hp.1]

private theorem collectionBoxN_size_le_poly {p q cRL dRL cK dK cW dW : ℕ}
    (hcRL : ∀ x : ℕ × ℕ, 2 * ctwR p q x.1 * ctwL x.1 ≤
      cRL * ((encProd encUnary encUnary x).length + 1) ^ dRL)
    (hcK : ∀ x : ℕ × ℕ, ctwK x.1 + 1 ≤
      cK * ((encProd encUnary encUnary x).length + 1) ^ dK)
    (hcW : ∀ x : ℕ × ℕ, ctwW p q x.1 ≤
      cW * ((encProd encUnary encUnary x).length + 1) ^ dW)
    (x : ℕ × ℕ) :
    (collectionBoxN p q x).size ≤
      (cRL + 16 * (cK + 1) * (cW + 1) + 32) *
        ((encProd encUnary encUnary x).length + 1) ^ max dRL (dK + dW + 1) := by
  have hsize : (collectionBoxN p q x).size ≤ (2 * ctwR p q x.1 * ctwL x.1 + 1) +
      (ctwK x.1 + 1) * (4 * x.2 + 2) +
      (ctwK x.1 + 1) * ((x.2 + 1) + (2 * ctwW p q x.1 + 1) +
        (2 * ctwW p q x.1 * (x.2 + 1) + 1) + 4) + 8 := by
    dsimp only [collectionBoxN]
    have h1 := Nat.size_mul_le (2 ^ (2 * ctwR p q x.1 * ctwL x.1) *
      (4 * x.2 + 1) ^ (ctwK x.1 + 1))
      (((x.2 + 1) * (2 * ctwW p q x.1 + 1) * (x.2 + 1) ^ (2 * ctwW p q x.1)) ^ (ctwK x.1 + 1))
    have h2 := Nat.size_mul_le (2 ^ (2 * ctwR p q x.1 * ctwL x.1)) ((4 * x.2 + 1) ^ (ctwK x.1 + 1))
    have h3 : (2 ^ (2 * ctwR p q x.1 * ctwL x.1)).size ≤ 2 * ctwR p q x.1 * ctwL x.1 + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have h4 : ((4 * x.2 + 1) ^ (ctwK x.1 + 1)).size ≤ (ctwK x.1 + 1) * (4 * x.2 + 2) + 1 :=
      (Nat.size_pow_le _ _).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ ((Nat.size_le_self _).trans (by omega))) 1)
    have h5 := Nat.size_pow_le
      ((x.2 + 1) * (2 * ctwW p q x.1 + 1) * (x.2 + 1) ^ (2 * ctwW p q x.1)) (ctwK x.1 + 1)
    have h6 := Nat.size_mul_le ((x.2 + 1) * (2 * ctwW p q x.1 + 1))
      ((x.2 + 1) ^ (2 * ctwW p q x.1))
    have h7 := Nat.size_mul_le (x.2 + 1) (2 * ctwW p q x.1 + 1)
    have h8 : ((x.2 + 1) ^ (2 * ctwW p q x.1)).size ≤ 2 * ctwW p q x.1 * (x.2 + 1) + 1 :=
      (Nat.size_pow_le _ _).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.size_le_self _)) 1)
    have h9 := Nat.mul_le_mul_left (ctwK x.1 + 1) (show
      ((x.2 + 1) * (2 * ctwW p q x.1 + 1) * (x.2 + 1) ^ (2 * ctwW p q x.1)).size ≤
        (x.2 + 1) + (2 * ctwW p q x.1 + 1) + (2 * ctwW p q x.1 * (x.2 + 1) + 1) + 4 by
      have := Nat.size_le_self (x.2 + 1); have := Nat.size_le_self (2 * ctwW p q x.1 + 1); omega)
    omega
  let M := (encProd encUnary encUnary x).length + 1
  have hM : 1 ≤ M := Nat.succ_pos _
  have hx2_le : x.2 + 1 ≤ M := by dsimp only [M]; simp [encUnary_apply]
  have hRL' := (hcRL x).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_left dRL (dK + dW + 1))))
  have hW2 : ctwW p q x.1 + 1 ≤ (cW + 1) * M ^ dW := by
    have := hcW x; dsimp only [M]; have := Nat.one_le_pow dW M hM; dsimp only [M] at this; nlinarith
  have hKW_mul : (ctwK x.1 + 1) * (ctwW p q x.1 + 1) * (x.2 + 1) ≤
      cK * (cW + 1) * M ^ max dRL (dK + dW + 1) := by
    refine (?_ : _ ≤ cK * (cW + 1) * M ^ (dK + dW + 1)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_right dRL (dK + dW + 1))))
    rw [pow_succ, pow_add]
    calc _ ≤ (cK * M ^ dK) * ((cW + 1) * M ^ dW) * M :=
          Nat.mul_le_mul (Nat.mul_le_mul (hcK x) hW2) hx2_le
      _ = _ := by ring
  have hge : 1 ≤ M ^ max dRL (dK + dW + 1) := Nat.one_le_pow _ _ hM
  have hsum_le : (ctwK x.1 + 1) * (4 * x.2 + 2) +
      (ctwK x.1 + 1) * (x.2 + 1 + (2 * ctwW p q x.1 + 1) +
        (2 * ctwW p q x.1 * (x.2 + 1) + 1) + 4) ≤
      16 * ((ctwK x.1 + 1) * (ctwW p q x.1 + 1) * (x.2 + 1)) := by
    have := Nat.mul_le_mul_left (ctwK x.1 + 1)
      (by nlinarith : (4 * x.2 + 2) + (x.2 + 1 + (2 * ctwW p q x.1 + 1) +
        (2 * ctwW p q x.1 * (x.2 + 1) + 1) + 4) ≤ 16 * ((ctwW p q x.1 + 1) * (x.2 + 1)))
    linarith
  exact hsize.trans (by dsimp only [M] at *; nlinarith)

private theorem exists_collection_width_bounds (p q : ℕ) (hq : q ≠ 0) :
    ∃ Dpow : ℕ, 1 ≤ Dpow ∧
      let Wbig : ℕ × ℕ → ℕ := fun x => (x.1 + x.2 + 2) ^ Dpow
      (fun x : ℕ × ℕ => (encProd encUnary encUnary x).length) ≼ Wbig ∧
      (fun x : ℕ × ℕ => 2 * ctwR p q x.1 * ctwL x.1) ≼ Wbig ∧
      (fun x : ℕ × ℕ => ctwK x.1 + 1) ≼ Wbig ∧
      (fun x : ℕ × ℕ => 4 * x.2 + 1) ≼ Wbig ∧
      (fun x : ℕ × ℕ => (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1)) ≼ Wbig ∧
      (fun x : ℕ × ℕ => 256 * ((ctwK x.1 + 1) + 1) * (x.2 + 1) ^ 2 + 16 * ctwW p q x.1 + 16)
        ≼ Wbig ∧
      (fun x : ℕ × ℕ => (collectionBoxN p q x).size) ≼ Wbig ∧
      (fun x : ℕ × ℕ => (encCollectionParams
        ⟨ctwL x.1, ctwR p q x.1, ctwK x.1, x.2, ctwW p q x.1, fieldTable (ctwL x.1)⟩).length)
        ≼ Wbig := by
  let encIn := encProd encUnary encUnary
  obtain ⟨hK, hL, hR, hW_pt⟩ := computableInPolyTime_ctwParams p q hq
  have _ := hK.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := hL.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := hR.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := hW_pt.comp (ComputableInPolyTime.fst encUnary encUnary)
  have _ := computableInPolyTime_ctwFieldTable.comp (ComputableInPolyTime.fst encUnary encUnary)
  have h2rL_u : ComputableInPolyTime (fun x : ℕ × ℕ => 2 * ctwR p q x.1 * ctwL x.1)
      encIn encUnary := by polytime
  have hK1_u : ComputableInPolyTime (fun x : ℕ × ℕ => ctwK x.1 + 1) encIn encUnary := by polytime
  have hW_u : ComputableInPolyTime (fun x : ℕ × ℕ => ctwW p q x.1) encIn encUnary := by polytime
  have hpar_pt := computableInPolyTime_collectionParams p q hq
  obtain ⟨cRL, dRL, hcRL⟩ := h2rL_u.polyBounded.exists_le
  obtain ⟨cK, dK, hcK⟩ := hK1_u.polyBounded.exists_le
  obtain ⟨cW, dW, hcW⟩ := hW_u.polyBounded.exists_le
  obtain ⟨cP, dP, hcP⟩ := hpar_pt.polyBounded_length.exists_le
  let Dpow := max (max dRL dP) (dK + dW + 3) + 2
  let Wbig : ℕ × ℕ → ℕ := fun x => (x.1 + x.2 + 2) ^ Dpow
  have hlen_in : ∀ x, (encIn x).length + 1 ≤ 4 * (x.1 + x.2 + 2) := fun x => by
    enc_len [encIn]
  have hx2_le : ∀ x, x.2 + 1 ≤ (encIn x).length + 1 := fun x => by
    enc_len [encIn]
  have hlift : ∀ {f : ℕ × ℕ → ℕ} {c d : ℕ}, (∀ x, f x ≤ c * ((encIn x).length + 1) ^ d) →
      d ≤ Dpow → f ≼ Wbig := fun {f c d} hf hd =>
    ⟨c * 4 ^ d + 1, fun x => by
      calc f x ≤ c * (4 * (x.1 + x.2 + 2)) ^ d :=
            (hf x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hlen_in x) d))
        _ = c * 4 ^ d * (x.1 + x.2 + 2) ^ d := by
            rw [Nat.mul_pow, ← mul_assoc]
        _ ≤ (c * 4 ^ d + 1) * (Wbig x + 1) := Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_right (by omega) hd).trans (Nat.le_succ _))⟩
  refine ⟨Dpow, by omega,
    hlift (c := 1) (d := 1) (fun x => by
      simp only [pow_one, one_mul]
      exact Nat.le_succ _) (by omega),
    hlift hcRL (by omega), hlift hcK (by omega),
    hlift (c := 4) (d := 1) (fun x => by
      have := hx2_le x
      rw [pow_one]
      omega) (by omega),
    hlift (c := cK * (2 * cW + 1)) (d := dK + dW) (fun x => by
      have hp : 1 ≤ ((encIn x).length + 1) ^ dW := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc _ ≤ (cK * ((encIn x).length + 1) ^ dK) *
            ((2 * cW + 1) * ((encIn x).length + 1) ^ dW) :=
          Nat.mul_le_mul (hcK x) (by nlinarith [hcW x])
        _ = cK * (2 * cW + 1) * ((encIn x).length + 1) ^ (dK + dW) := by
          rw [pow_add]
          ring)
      (by omega),
    hlift (c := 512 * (cK + 1) + 16 * cW + 16) (d := max dK dW + 2) (fun x => by
      have hM : 1 ≤ (encIn x).length + 1 := Nat.succ_pos _
      have hK' := (hcK x).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_left dK dW)))
      have hW' := (hcW x).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_right dK dW)))
      have hge1 : 1 ≤ ((encIn x).length + 1) ^ max dK dW := Nat.one_le_pow _ _ hM
      have hge2 : 1 ≤ ((encIn x).length + 1) ^ 2 := Nat.one_le_pow _ _ hM
      have hKsq : (ctwK x.1 + 1 + 1) * (x.2 + 1) ^ 2 ≤
          (cK + 1) * ((encIn x).length + 1) ^ (max dK dW + 2) := by
        rw [pow_add]
        exact (Nat.mul_le_mul (show ctwK x.1 + 1 + 1 ≤ (cK + 1) * ((encIn x).length + 1) ^ max dK dW
          by nlinarith) (Nat.pow_le_pow_left (hx2_le x) 2)).trans_eq (by ring)
      have hWsq : ctwW p q x.1 ≤ cW * ((encIn x).length + 1) ^ (max dK dW + 2) := by
        rw [pow_add]
        nlinarith
      have h1sq : 1 ≤ ((encIn x).length + 1) ^ (max dK dW + 2) := Nat.one_le_pow _ _ hM
      nlinarith) (by omega),
    hlift (collectionBoxN_size_le_poly hcRL hcK hcW) (by omega), hlift hcP (by omega)⟩

private theorem computableInO_collectionInit_box (p q : ℕ) (hq : q ≠ 0) (Wbig : ℕ × ℕ → ℕ)
    (hIn_big : (fun x : ℕ × ℕ => (encProd encUnary encUnary x).length) ≼ Wbig)
    (hRL_big : (fun x : ℕ × ℕ => 2 * ctwR p q x.1 * ctwL x.1) ≼ Wbig)
    (hK1_big : (fun x : ℕ × ℕ => ctwK x.1 + 1) ≼ Wbig)
    (h4m_big : (fun x : ℕ × ℕ => 4 * x.2 + 1) ≼ Wbig)
    (hCtx_big : (fun x : ℕ × ℕ => 256 * ((ctwK x.1 + 1) + 1) * (x.2 + 1) ^ 2 +
      16 * ctwW p q x.1 + 16) ≼ Wbig)
    (hNsz_big : (fun x : ℕ × ℕ => (collectionBoxN p q x).size) ≼ Wbig)
    (hpar_sz : (fun x : ℕ × ℕ => (encCollectionParams
      ⟨ctwL x.1, ctwR p q x.1, ctwK x.1, x.2, ctwW p q x.1, fieldTable (ctwL x.1)⟩).length)
      ≼ Wbig) :
    ∃ d, ComputableInOWithOutput (fun x : ℕ × ℕ => collectionInit p q x.1 x.2)
      (encProd encUnary encUnary) (encList encCollectionBuildState)
      (fun x => linearPolyBox (encProd encUnary encUnary x).length (collectionBoxN p q x)
        (Wbig x) d)
      (fun x => linearPolyBox (encProd encUnary encUnary x).length (collectionBoxN p q x)
        (Wbig x) d) := by
  let encIn := encProd encUnary encUnary
  let N := collectionBoxN p q
  obtain ⟨_, _, _, _⟩ := computableInPolyTime_ctwParams p q hq
  have _ := computableInPolyTime_ctwFieldTable
  have hN_ge_sa : ∀ x,
      2 ^ (2 * ctwR p q x.1 * ctwL x.1) * (4 * x.2 + 1) ^ (ctwK x.1 + 1) ≤ N x := fun x =>
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))))
  obtain ⟨_, h2rL_o⟩ := computableInO_of_polyTime_box
    (E := fun x => (encIn x).length) (N := N)
    (unary_to_binary.comp (by polytime :
      ComputableInPolyTime (fun x : ℕ × ℕ => 2 * ctwR p q x.1 * ctwL x.1) encIn encUnary)) hIn_big
  have h2_le : (fun x => 2 ^ (2 * ctwR p q x.1 * ctwL x.1)) ≼ N :=
    ⟨1, fun x => by
      simpa using ((Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))).trans
        (hN_ge_sa x)).trans (Nat.le_succ _)⟩
  obtain ⟨_, hseeds⟩ := computableInO_allMasks_box h2rL_o h2_le hRL_big
  have hseeds_len : (fun x => (allMasks (2 * ctwR p q x.1 * ctwL x.1)).length) ≼ N := by
    simpa [allMasks_eq] using h2_le
  obtain ⟨_, hK1_o⟩ := computableInO_of_polyTime_box (E := fun x => (encIn x).length) (N := N)
    (unary_to_binary.comp (by polytime :
      ComputableInPolyTime (fun x : ℕ × ℕ => ctwK x.1 + 1) encIn encUnary)) hIn_big
  obtain ⟨_, h4m_o⟩ := computableInO_of_polyTime_box (E := fun x => (encIn x).length) (N := N)
    (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => 4 * x.2 + 1) encIn encUnary) hIn_big
  have hadv_pow : (fun x : ℕ × ℕ => (4 * x.2 + 1) ^ (ctwK x.1 + 1)) ≼ N :=
    ⟨1, fun x => by
      simpa using ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
        (hN_ge_sa x)).trans (Nat.le_succ _)⟩
  obtain ⟨_, hadv_o⟩ := computableInO_allBaseTuples_box hK1_o h4m_o hK1_big h4m_big hadv_pow
  obtain ⟨_, hpar_o⟩ := computableInO_of_polyTime_box (E := fun x => (encIn x).length) (N := N)
    (computableInPolyTime_collectionParams p q hq) hIn_big
  obtain ⟨cRL', hcRL'⟩ := hRL_big
  obtain ⟨cCtx', hcCtx'⟩ := hCtx_big
  have hseeds_mem : ∃ c, ∀ x, ∀ s ∈ allMasks (2 * ctwR p q x.1 * ctwL x.1),
      (encBits s).length ≤ c * (Wbig x + 1) :=
    ⟨cRL', fun x s hs => by
      rw [allMasks_eq, List.mem_map] at hs
      rcases hs with ⟨_, _, rfl⟩
      simpa [encBits_apply, length_lowBits] using hcRL' x⟩
  let Qp := CollectionParams × List Bool
  have hmkSL : ComputableInPolyTime
      (fun q : Qp =>
        SeedLayerSpec.mk q.1.m q.1.w q.2
          (polyHashLayerList q.1.L q.1.r q.1.K q.1.m q.1.tab q.2))
      (encProd encCollectionParams encBits) encSeedLayerSpec := by
    have _ : ComputableInPolyTime
        (fun q : Qp => polyHashLayerList q.1.L q.1.r q.1.K q.1.m q.1.tab q.2)
        (encProd encCollectionParams encBits) (encList (encList encNat)) :=
      computableInPolyTime_polyHashLayerList.comp (by polytime : ComputableInPolyTime
        (fun q : Qp => (((q.1.L, q.1.r), (q.1.K, q.1.m)), (q.1.tab, q.2)))
        (encProd encCollectionParams encBits)
        (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
          (encProd encTable encBits)))
    polytime
  obtain ⟨_, hSL_o⟩ := computableInO_streamMapWith_box hpar_o hseeds hmkSL
    hpar_sz hseeds_len hseeds_mem
  have hSL_mem : ∃ c, ∀ x : ℕ × ℕ, ∀ sl ∈ (allMasks (2 * ctwR p q x.1 * ctwL x.1)).map
      (fun seed => SeedLayerSpec.mk x.2 (ctwW p q x.1) seed
        (polyHashLayerList (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2 (fieldTable (ctwL x.1)) seed)),
      (encSeedLayerSpec sl).length ≤ c * (Wbig x + 1) :=
    ⟨16 * cRL' + 16 * cCtx' + 16, fun x sl hsl => by
      obtain ⟨seed, hseed, rfl⟩ := List.mem_map.mp hsl
      have hs_len : seed.length ≤ cRL' * (Wbig x + 1) := by
        rw [allMasks_eq, List.mem_map] at hseed
        rcases hseed with ⟨_, _, rfl⟩
        simpa [length_lowBits] using hcRL' x
      let layers := polyHashLayerList (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2
        (fieldTable (ctwL x.1)) seed
      have hpr := polyHashLayerList_props (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2
        (fieldTable (ctwL x.1)) seed
      have hL_enc : (encList (encList encNat) layers).length ≤
          (ctwK x.1 + 1) * (2 * (x.2 * (2 * x.2 + 1)) + 1) :=
        length_encList_le_mul (encList encNat) (by simp [layers]) fun lay hl =>
          length_encList_le_mul encNat (hpr.2.1 lay hl) fun i hi =>
            (length_encNat_le_self i).trans (hpr.2.2 lay hl i hi).le
      have hsl_len : (encSeedLayerSpec ⟨x.2, ctwW p q x.1, seed, layers⟩).length ≤
          8 * x.2 + 8 * ctwW p q x.1 + 8 * seed.length +
            8 * (encList (encList encNat) layers).length + 8 := by
        enc_len [encSeedLayerSpec_apply, encSeedLayerSpecFields]
      nlinarith [hcCtx' x]⟩
  have hadv_mem : ∃ c, ∀ x, ∀ a ∈ allBaseTuples (ctwK x.1 + 1) (4 * x.2 + 1),
      (encList encNat a).length ≤ c * (Wbig x + 1) :=
    ⟨cCtx', fun x a ha => by
      obtain ⟨hal, halt⟩ := mem_allBaseTuples_iff.mp ha
      have h1 := length_encList_le_mul encNat hal.le fun d hd =>
        (length_encNat_le_self d).trans (halt d hd).le
      nlinarith [hcCtx' x]⟩
  obtain ⟨dInit, hinit_o⟩ := computableInO_cartProd_box (default : SeedLayerSpec) [] hSL_o hadv_o
    computableInPolyTime_mkCollectionInitState hNsz_big (by simpa using hseeds_len)
    (by simpa [length_allBaseTuples] using hadv_pow)
    ⟨1, fun x => by
      simpa [length_allMasks, length_allBaseTuples] using (hN_ge_sa x).trans (Nat.le_succ _)⟩
    hSL_mem hadv_mem
  exact ⟨dInit, hinit_o.of_enc_eq fun x => congrArg (encList encCollectionBuildState)
    (by
      dsimp only [collectionInit, Function.comp_def]
      rw [List.flatMap_map])⟩

private theorem computableInO_listApproxCollection_box (p q : ℕ) (hq : q ≠ 0) :
    ∃ d, ComputableInOWithOutput (fun x : ℕ × ℕ => listApproxCollection p q x.1 x.2)
      (encProd encUnary encUnary)
      (encList (encProd (encProd encBits (encList encNat)) (encProd encNat (encList encNat))))
      (fun x => linearPolyBox (encProd encUnary encUnary x).length (collectionBoxN p q x)
        (x.1 + x.2 + 1) d)
      (fun x => linearPolyBox (encProd encUnary encUnary x).length (collectionBoxN p q x)
        (x.1 + x.2 + 1) d) := by
  let encIn := encProd encUnary encUnary
  let N := collectionBoxN p q
  let W : ℕ × ℕ → ℕ := fun x => x.1 + x.2 + 1
  obtain ⟨Dpow, _, hIn_big, hRL_big, hK1_big, h4m_big, hCnt_big, hCtx_big, hNsz_big, hpar_sz⟩ :=
    exists_collection_width_bounds p q hq
  let Wbig : ℕ × ℕ → ℕ := fun x => (x.1 + x.2 + 2) ^ Dpow
  obtain ⟨_, hinit_o⟩ := computableInO_collectionInit_box p q hq Wbig
    hIn_big hRL_big hK1_big h4m_big hCtx_big hNsz_big hpar_sz
  obtain ⟨hK, _, _, hW_pt⟩ := computableInPolyTime_ctwParams p q hq
  obtain ⟨_, hcnt_box⟩ := computableInO_of_polyTime_box
    (E := fun x => (encIn x).length) (N := N)
    ((unary_to_binary.comp (by
      have _ := hK.comp (ComputableInPolyTime.fst encUnary encUnary)
      have _ := hW_pt.comp (ComputableInPolyTime.fst encUnary encUnary)
      polytime :
      ComputableInPolyTime (fun x : ℕ × ℕ => (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1))
        encIn encUnary)).of_enc_eq
      (g := fun x : ℕ × ℕ => (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1)) fun _ => rfl) hIn_big
  let Wbig2 : ℕ × ℕ → ℕ := fun x => (Wbig x + 1) ^ 2
  have hWbig_le : ∀ x, Wbig x ≤ Wbig2 x := fun x => by dsimp only [Wbig2]; nlinarith
  have hstep_pt : ComputableInPolyTime collectionBuildStep encCollectionBuildState
      (encList encCollectionBuildState) := by unfold collectionBuildStep; polytime
  obtain ⟨cInv, hcInv⟩ := collectionBuildStep_iter_inv p q Wbig hRL_big hCtx_big hCnt_big
  obtain ⟨_, hiter_o⟩ := computableInO_iterFlatMap_box
    (hcnt_box.weaken_linearPolyBox_width hWbig_le)
    (hinit_o.weaken_linearPolyBox_width hWbig_le) hstep_pt
    (hCnt_big.trans (BigOLe.of_le hWbig_le)) ⟨cInv, hcInv⟩
  obtain ⟨dFin, hfin_o⟩ := computableInO_streamMap_box hiter_o
    (by polytime : ComputableInPolyTime
      (fun st : CollectionBuildState => ((st.seed, st.advCode), (st.inner.s, st.inner.mon)))
      encCollectionBuildState
      (encProd (encProd encBits (encList encNat)) (encProd encNat (encList encNat))))
    ⟨cInv, fun x => (hcInv x _ le_rfl).1⟩ ⟨cInv, fun x => (hcInv x _ le_rfl).2⟩
  have hWbig2_le : Wbig2 ≼ fun x => (W x + 1) ^ (2 * Dpow) :=
    ⟨4, fun x => by
      dsimp only [Wbig2, Wbig, W]
      have h1 : 1 ≤ (x.1 + x.2 + 2) ^ Dpow := Nat.one_le_pow _ _ (by omega)
      have hsq : ((x.1 + x.2 + 2) ^ Dpow) ^ 2 = (x.1 + x.2 + 2) ^ (2 * Dpow) := by
        rw [← pow_mul, Nat.mul_comm]
      rw [show x.1 + x.2 + 1 + 1 = x.1 + x.2 + 2 by omega]
      nlinarith⟩
  have hcoll : (fun x => linearPolyBox (encIn x).length (N x) (Wbig2 x) dFin) ≼
      fun x => linearPolyBox (encIn x).length (N x) (W x) (2 * Dpow * dFin) :=
    BigOLe.linearPolyBox_of_pow_width BigOLe.linearPolyBox_base (BigOLe.refl N) hWbig2_le le_rfl
  exact ⟨2 * Dpow * dFin, hfin_o.weaken hcoll hcoll⟩

/-! ### 4. Asymptotic parameter inequalities and algorithmic Lemma 5.1 -/

/-- Any open interval `(a, b) ⊆ ℝ` with `0 ≤ a < b` contains a positive-denominator rational
`p / q` with `p, q : ℕ` and `q ≠ 0`. -/
theorem exists_nat_ratio_btwn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ p q : ℕ, q ≠ 0 ∧ a < (p : ℝ) / q ∧ (p : ℝ) / q < b := by
  obtain ⟨rQ, hlo, hhi⟩ := exists_rat_btwn hab
  have hpos : (0 : ℚ) < rQ := by exact_mod_cast (lt_of_le_of_lt ha hlo)
  refine ⟨rQ.num.toNat, rQ.den, rQ.den_nz, ?_, ?_⟩
  · have hnum : (rQ.num.toNat : ℝ) = (rQ.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hpos).le
    rwa [hnum, ← Rat.cast_def]
  · have hnum : (rQ.num.toNat : ℝ) = (rQ.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hpos).le
    rwa [hnum, ← Rat.cast_def]

private theorem three_le_logb_two {n : ℕ} (h8n : 8 ≤ n) :
    (3 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
  (by exact_mod_cast Nat.le_log_of_pow_le one_lt_two h8n : (3 : ℝ) ≤ Nat.log 2 n).trans
    (Real.natLog_le_logb n 2)

private theorem collectionBox_le_two_pow {L K r w n m d : ℕ} (h4m : 4 * m + 1 ≤ 2 ^ L)
    (h2w : 2 * w + 1 ≤ 2 ^ L) (hn : n ≤ 2 ^ L) :
    linearPolyBox (encProd encUnary encUnary (n, m)).length
      (2 ^ (2 * r * L) * (4 * m + 1) ^ (K + 1) *
        ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1)) (n + m + 1) d ≤
      2 ^ (2 * r * L + L * (K + 1) + L * (2 * w + 2) * (K + 1) + (L + 2) * d + 4) := by
  have hm1 : m + 1 ≤ 2 ^ L := by omega
  have hN1 : (4 * m + 1) ^ (K + 1) ≤ 2 ^ (L * (K + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h4m (K + 1)
  have hN2 : ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1) ≤
      2 ^ (L * (2 * w + 2) * (K + 1)) := by
    have hbase : (m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w) ≤ 2 ^ (L * (2 * w + 2)) := calc
      _ ≤ 2 ^ L * 2 ^ L * (2 ^ L) ^ (2 * w) :=
          Nat.mul_le_mul (Nat.mul_le_mul hm1 h2w) (Nat.pow_le_pow_left hm1 (2 * w))
      _ = 2 ^ (L + L + L * (2 * w)) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ = 2 ^ (L * (2 * w + 2)) := by congr 1; ring
    rw [pow_mul 2]; exact Nat.pow_le_pow_left hbase (K + 1)
  have hN : 2 ^ (2 * r * L) * (4 * m + 1) ^ (K + 1) *
      ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1) ≤
      2 ^ (2 * r * L + L * (K + 1) + L * (2 * w + 2) * (K + 1)) := by
    rw [pow_add 2, pow_add 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hN1) hN2
  have h2L4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_succ, pow_succ]; ring
  have hWd : (n + m + 1 + 1) ^ d ≤ 2 ^ ((L + 2) * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) d
  have hE : (encProd encUnary encUnary (n, m)).length ≤ 2 ^ (L + 2) := by enc_len
  unfold linearPolyBox
  set E1 := 2 * r * L + L * (K + 1) + L * (2 * w + 2) * (K + 1)
  have hN_add : 2 ^ (2 * r * L) * (4 * m + 1) ^ (K + 1) *
      ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1) + 1 ≤ 2 * 2 ^ E1 := by
    have := Nat.one_le_two_pow (n := E1); omega
  have hE_le : 2 ^ (L + 2) ≤ 2 ^ (E1 + (L + 2) * d + 3) := by
    have : L ≤ L * (K + 1) := Nat.le_mul_of_pos_right L (Nat.succ_pos K)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc _ ≤ 2 ^ (L + 2) + (2 * 2 ^ E1) * 2 ^ ((L + 2) * d) :=
        Nat.add_le_add hE (Nat.mul_le_mul hN_add hWd)
    _ ≤ 2 ^ (E1 + (L + 2) * d + 3) + 2 ^ (E1 + (L + 2) * d + 1) := by
        refine Nat.add_le_add hE_le ?_
        rw [Nat.mul_assoc, ← pow_add, show E1 + (L + 2) * d + 1 = (E1 + (L + 2) * d) + 1 by ring,
          pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ (E1 + (L + 2) * d + 4) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (show E1 + (L + 2) * d + 1 ≤ E1 + (L + 2) * d + 3 by omega)
        have hsucc : 2 ^ (E1 + (L + 2) * d + 4) = 2 * 2 ^ (E1 + (L + 2) * d + 3) := by
          rw [show E1 + (L + 2) * d + 4 = (E1 + (L + 2) * d + 3) + 1 by omega, pow_succ,
            Nat.mul_comm]
        omega

private theorem eventually_logb_sq_mul_rpow_le {a b : ℝ} (hab : a < b) (hb : 0 < b) (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, 64 * (Real.logb 2 X + 2) ^ 2 * X ^ a +
      (4 * (d : ℝ) + 20) * (Real.logb 2 X + 2) + 8 ≤ X ^ b := by
  let gap : ℝ := b - a
  have hgap : (0 : ℝ) < gap := by dsimp only [gap]; linarith
  have hl2 := Real.eventually_mul_log_rpow_le_rpow (128 * (Real.log 2)⁻¹ ^ 2) 2
    (show 0 < gap / 2 by positivity)
  have hp1 := Real.eventually_mul_rpow_add_le_rpow (a := a + gap / 2) (b := b)
    (by dsimp only [gap]; linarith) hb 4 0
  have hlin := Real.eventually_mul_log_add_le_rpow
    (2 * (4 * (d : ℝ) + 20) * (Real.log 2)⁻¹) (4 * (4 * (d : ℝ) + 20) + 16) hb
  have h512_ev : ∀ᶠ X : ℝ in atTop, (512 : ℝ) ≤ X ^ (gap / 2) := by
    simpa using Real.eventually_mul_rpow_add_le_rpow (a := 0) (b := gap / 2)
      (by positivity) (by positivity) 0 512
  filter_upwards [hl2, hp1, hlin, h512_ev, eventually_ge_atTop (4 : ℝ)] with X h2 hpow hli h512 hX4
  have hX0 : 0 < X := by linarith
  have hlb : Real.logb 2 X = (Real.log 2)⁻¹ * Real.log X := by rw [Real.logb, div_eq_inv_mul]
  have hsq : 64 * (Real.logb 2 X + 2) ^ 2 ≤ 2 * X ^ (gap / 2) := by
    have h1 : 64 * (Real.logb 2 X + 2) ^ 2 ≤ 128 * (Real.logb 2 X) ^ 2 + 512 := by
      nlinarith [sq_nonneg (Real.logb 2 X - 2)]
    have h2' : 128 * (Real.logb 2 X) ^ 2 ≤ X ^ (gap / 2) := by
      rw [hlb, mul_pow, ← mul_assoc, ← Real.rpow_two (Real.log X)]; exact h2
    linarith
  have ht1 : 64 * (Real.logb 2 X + 2) ^ 2 * X ^ a ≤ (1 / 2) * X ^ b := by
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hX0.le a)
    have hcomb : 2 * X ^ (gap / 2) * X ^ a = 2 * X ^ (a + gap / 2) := by
      rw [mul_assoc, ← Real.rpow_add hX0]; congr 2; ring
    linarith
  rw [hlb] at *
  linarith

private theorem max_one_ceil_bounds {y : ℝ} (hy : 1 ≤ y) :
    y ≤ ((max 1 ⌈y⌉₊ : ℕ) : ℝ) ∧ ((max 1 ⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have hc := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)).le
  refine ⟨(Nat.le_ceil y).trans (by exact_mod_cast le_max_right 1 ⌈y⌉₊), ?_⟩
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Eventual real inequalities governing the rational parameter schedule `ctwR`, `ctwW`, `ctwK`,
and `ctwL` for `p / q ∈ (0.99 ε, ε)`. -/
theorem ctwParams_eventually_bounds {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 4) (C : ℝ) (d p q : ℕ)
    (_hq : q ≠ 0) (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε) :
    let α : ℝ := (p : ℝ) / q
    ∀ᶠ n : ℕ in atTop,
      8 ≤ n ∧
      4 * max C 1 * (n : ℝ) ^ (5 / 2 - ε) + 1 ≤ (n : ℝ) ^ (3 : ℕ) ∧
      Real.logb 2 (n : ℝ) ≤ 24⁻¹ * (n : ℝ) ^ (α / 200) ∧
      (n : ℝ) ^ (α / 200) ≤ (ctwR p q n : ℝ) ∧
      (ctwR p q n : ℝ) ≤ 2 * (n : ℝ) ^ (α / 200) ∧
      (ctwR p q n : ℝ) ≤ (n : ℝ) ^ (ε / 200) ∧
      (n : ℝ) ^ (ε / 500) + 1 ≤ (ctwR p q n : ℝ) ∧
      (n : ℝ) ^ (1 - α / 5) / 3 ≤ (ctwW p q n : ℝ) ∧
      (ctwW p q n : ℝ) ≤ (n : ℝ) ^ (1 - α / 5) ∧
      64 * (Real.logb 2 (n : ℝ) + 2) ^ 2 * (n : ℝ) ^ (1 - α / 5) +
        (4 * (d : ℝ) + 20) * (Real.logb 2 (n : ℝ) + 2) + 8 ≤ (n : ℝ) ^ (1 - ε / 6) ∧
      324 * (n : ℝ) ^ (41 / 100 * α - ε / 2) ≤ 1 / 8 := by
  set α : ℝ := (p : ℝ) / q
  have hα_pos : 0 < α := by linarith
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  have hC1 : ∀ᶠ X : ℝ in atTop, 4 * max C 1 * X ^ (5 / 2 - ε) + 1 ≤ X ^ ((3 : ℕ) : ℝ) :=
    Real.eventually_mul_rpow_add_le_rpow (by cast_linarith) (by norm_num) _ _
  have hE1 : ∀ᶠ X : ℝ in atTop, Real.logb 2 X ≤ 24⁻¹ * X ^ (α / 200) :=
    Real.eventually_logb_le_mul_rpow (by norm_num) (by positivity) (by norm_num)
  have hE2 : ∀ᶠ X : ℝ in atTop, 2 * X ^ (α / 200) + 1 ≤ X ^ (ε / 200) :=
    Real.eventually_mul_rpow_add_le_rpow (by linarith) (by positivity) _ _
  have hE3 : ∀ᶠ X : ℝ in atTop, X ^ (ε / 500) + 1 ≤ X ^ (α / 200) := by
    simpa using Real.eventually_mul_rpow_add_le_rpow (a := ε / 500) (b := α / 200)
      (by linarith) (by positivity) 1 1
  have hE5 : ∀ᶠ X : ℝ in atTop, 18 ≤ X ^ (1 - α / 5) := by
    simpa using Real.eventually_mul_rpow_add_le_rpow (a := 0) (b := 1 - α / 5)
      (by linarith) (by linarith) 0 18
  have hE6 : ∀ᶠ X : ℝ in atTop, 2 ≤ X ^ (α / 5) := by
    simpa using Real.eventually_mul_rpow_add_le_rpow (a := 0) (b := α / 5)
      (by positivity) (by positivity) 0 2
  have hE7 := eventually_logb_sq_mul_rpow_le (a := 1 - α / 5) (b := 1 - ε / 6)
    (by linarith) (by linarith) d
  have hE8 : ∀ᶠ X : ℝ in atTop, 324 * X ^ (41 / 100 * α - ε / 2) ≤ 1 / 8 := by
    have hneg : 0 < ε / 2 - 41 / 100 * α := by linarith
    have hge : ∀ᶠ X : ℝ in atTop, (324 * 8 : ℝ) ≤ X ^ (ε / 2 - 41 / 100 * α) := by
      simpa using Real.eventually_mul_rpow_add_le_rpow (a := 0) (b := ε / 2 - 41 / 100 * α)
        hneg hneg 0 (324 * 8)
    filter_upwards [hge, eventually_gt_atTop (0 : ℝ)] with X hX hX0
    have h1 : X ^ (41 / 100 * α - ε / 2) = (X ^ (ε / 2 - 41 / 100 * α))⁻¹ := by
      rw [← Real.rpow_neg hX0.le]
      congr 1
      ring
    rw [h1, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hX0 _)]
    linarith
  filter_upwards [hT.eventually hC1, hT.eventually hE1, hT.eventually hE2, hT.eventually hE3,
    hT.eventually hE5, hT.eventually hE6, hT.eventually hE7, hT.eventually hE8,
    eventually_ge_atTop 8] with n hC1' hE1' hE2' hE3' hE5' hE6' hE7' hE8' h8n
  let X : ℝ := (n : ℝ)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact_mod_cast (by omega : 1 ≤ n)
  have hX0 : 0 < X := by linarith
  have hEqR : (p : ℝ) / (200 * (q : ℝ)) = α / 200 := by
    dsimp only [α]
    ring
  have hEqW : (p : ℝ) / (5 * (q : ℝ)) = α / 5 := by
    dsimp only [α]
    ring
  obtain ⟨hr_ge, hr_le2⟩ : X ^ (α / 200) ≤ (ctwR p q n : ℝ) ∧
      (ctwR p q n : ℝ) ≤ 2 * X ^ (α / 200) := by
    unfold ctwR
    rw [hEqR]
    exact max_one_ceil_bounds (Real.one_le_rpow hX1 (by positivity))
  set den := max 1 ⌈X ^ (α / 5)⌉₊
  obtain ⟨hden_ge, hden_le⟩ := max_one_ceil_bounds (y := X ^ (α / 5)) (by linarith)
  have hden_pos : (0 : ℝ) < (den : ℝ) := lt_of_lt_of_le (by positivity) hden_ge
  have hq_le : ((n / den : ℕ) : ℝ) ≤ X ^ (1 - α / 5) := by
    have h1 : ((n / den : ℕ) : ℝ) ≤ X / (den : ℝ) :=
      (le_div_iff₀ hden_pos).mpr (by
        dsimp only [X]
        exact_mod_cast Nat.div_mul_le_self n den)
    have h2 : X / (den : ℝ) ≤ X / X ^ (α / 5) :=
      div_le_div_of_nonneg_left hX0.le (Real.rpow_pos_of_pos hX0 _) hden_ge
    rw [Real.rpow_sub hX0, Real.rpow_one]
    linarith
  have hq_ge : X ^ (1 - α / 5) / 3 ≤ ((n / den : ℕ) : ℝ) := by
    have hlt : n < (n / den + 1) * den := by
      have := Nat.lt_div_mul_add (a := n) (show 0 < den by exact_mod_cast hden_pos)
      rw [Nat.add_mul, Nat.one_mul]
      exact this
    have h1 : X / (den : ℝ) - 1 ≤ ((n / den : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]
      exact (by
        dsimp only [X]
        exact_mod_cast hlt : X < (((n / den : ℕ) : ℝ) + 1) * (den : ℝ)).le
    have h2 : X ^ (1 - α / 5) / 2 ≤ X / (den : ℝ) := by
      rw [show X ^ (1 - α / 5) / 2 = X / (2 * X ^ (α / 5)) by
        rw [Real.rpow_sub hX0, Real.rpow_one, div_div, mul_comm]]
      exact div_le_div_of_nonneg_left hX0.le hden_pos hden_le
    linarith
  have hw_eq : (ctwW p q n : ℝ) = max 3 ((n / den : ℕ) : ℝ) := by
    unfold ctwW
    rw [hEqW]
    push_cast [den]
    rfl
  rw [Real.rpow_natCast] at hC1'
  exact ⟨h8n, hC1', hE1', hr_ge, hr_le2, by linarith, by linarith,
    hw_eq ▸ le_max_of_le_right hq_ge, hw_eq ▸ max_le (by linarith) hq_le, hE7', hE8'⟩

/-- Pointwise subcube approximation error bound for `ctwSubcubeAdvice` and `listApproxPolyFor`
under the quantitative inequalities of `ctwParams_eventually_bounds`. -/
theorem ctw_subcube_error_bound {ε : ℝ} (hε4 : ε < 4) {p q n m : ℕ}
    (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε)
    (h8n : 8 ≤ n) (hmL : m ≤ 2 ^ ctwL n)
    (hE1 : Real.logb 2 (n : ℝ) ≤ 24⁻¹ * (n : ℝ) ^ (((p : ℝ) / q) / 200))
    (hr_ge : (n : ℝ) ^ (((p : ℝ) / q) / 200) ≤ (ctwR p q n : ℝ))
    (hr_le2 : (ctwR p q n : ℝ) ≤ 2 * (n : ℝ) ^ (((p : ℝ) / q) / 200))
    (hr_500 : (n : ℝ) ^ (ε / 500) + 1 ≤ (ctwR p q n : ℝ))
    (hw_lo : (n : ℝ) ^ (1 - ((p : ℝ) / q) / 5) / 3 ≤ (ctwW p q n : ℝ))
    (hE8 : 324 * (n : ℝ) ^ (41 / 100 * ((p : ℝ) / q) - ε / 2) ≤ 1 / 8)
    (ρ : List (Option Bool)) (hρ : ρ.length = m)
    (hfree : (#(partialAssignmentOfList (m := m) ρ).free : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2))
    (x : BitString m) (hx : (partialAssignmentOfList (m := m) ρ).Agrees x) :
    (((allMasks (2 * ctwR p q n * ctwL n)).countP fun seed => decide (∃ s ≤ m,
        (layerPolyCoord (listApproxPolyFor (ctwL n) (ctwR p q n) (ctwK n) m
          (ctwW p q n) seed (ctwSubcubeAdvice p q n ρ seed)) s).eval x ≠
            decide (weight x = s))) : ℝ) /
        ((allMasks (2 * ctwR p q n * ctwL n)).length : ℝ) ≤
      2 ^ (-(n : ℝ) ^ (ε / 500)) := by
  set α : ℝ := (p : ℝ) / q
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := hX ▸ by exact_mod_cast (by omega : 1 ≤ n)
  have hX0 : 0 < X := by linarith
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 X := hX ▸ Real.natLog_le_logb n 2
  have hlg3 : (3 : ℝ) ≤ Real.logb 2 X := hX ▸ three_le_logb_two h8n
  have hX2 : X ^ (2 - ε / 2) ≤ (2 : ℝ) ^ ctwK n := by
    unfold ctwK
    rw [Nat.mul_comm 2, pow_mul, ← Real.rpow_natCast (_ ^ _)]
    exact (Real.rpow_le_rpow_of_exponent_le hX1 (show 2 - ε / 2 ≤ ((2 : ℕ) : ℝ) by
      cast_linarith)).trans (Real.rpow_le_rpow hX0.le
        (hX ▸ by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le) (by norm_num))
  have hw3 : (3 : ℝ) ≤ (ctwW p q n : ℝ) := by exact_mod_cast le_max_left 3 _
  have hμ : (#(partialAssignmentOfList (m := m) ρ).free : ℝ) / 2 ^ ctwK n ≤
      2 * (ctwW p q n : ℝ) / 3 :=
    (div_le_iff₀ (by positivity)).mpr
      ((hfree.trans hX2).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hlenS : ((allMasks (2 * ctwR p q n * ctwL n)).length : ℝ) =
      (2 ^ (2 * ctwR p q n * ctwL n) : ℝ) := by simp [allMasks_eq]
  rw [hlenS]
  have hL_ne : ctwL n ≠ 0 := by
    unfold ctwL
    omega
  have hKL : ctwK n ≤ ctwL n := by
    unfold ctwK ctwL
    omega
  refine (dens_listApproxPolyFor_ne_le hL_ne hKL
    (le_max_left _ _) hmL ρ hρ x hx (ctwW p q n) (lt_of_lt_of_le (by decide) (le_max_left _ _))
    hμ).trans ?_
  have hM : max (#(partialAssignmentOfList ρ).free : ℝ) 1 ≤ X ^ (2 - ε / 2) :=
    max_le hfree (Real.one_le_rpow hX1 (by linarith))
  have hw_sq : (X ^ (1 - α / 5) / 9) ^ 2 ≤ ((ctwW p q n : ℝ) / 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hnum : (ctwR p q n : ℝ) ^ 2 * max (#(partialAssignmentOfList ρ).free : ℝ) 1 ≤
      4 * X ^ (α / 100 + (2 - ε / 2)) := calc
    _ ≤ (2 * X ^ (α / 200)) ^ 2 * X ^ (2 - ε / 2) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le2 2) hM
          (le_max_of_le_right zero_le_one) (by positivity)
    _ = 4 * (X ^ (α / 200) * X ^ (α / 200)) * X ^ (2 - ε / 2) := by ring
    _ = 4 * X ^ (α / 100 + (2 - ε / 2)) := by
        rw [← Real.rpow_add hX0, mul_assoc, ← Real.rpow_add hX0]
        congr 2
        ring
  have hden : (X ^ (1 - α / 5) / 9) ^ 2 = X ^ (2 - 2 * α / 5) / 81 := by
    rw [div_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX0.le]
    congr 1
    · congr 1
      push_cast
      ring
    · norm_num
  have hrat : (ctwR p q n : ℝ) ^ 2 * max (#(partialAssignmentOfList ρ).free : ℝ) 1 /
      ((ctwW p q n : ℝ) / 3) ^ 2 ≤ 1 / 8 :=
    (div_le_div₀ (by positivity) hnum (by positivity) hw_sq).trans (by
      rw [hden, show 4 * X ^ (α / 100 + (2 - ε / 2)) / (X ^ (2 - 2 * α / 5) / 81) =
          324 * (X ^ (α / 100 + (2 - ε / 2)) / X ^ (2 - 2 * α / 5)) by ring,
        ← Real.rpow_sub hX0,
        show α / 100 + (2 - ε / 2) - (2 - 2 * α / 5) = 41 / 100 * α - ε / 2 by ring]
      linarith)
  have h2r : (ctwR p q n : ℝ) + 1 ≤ 2 ^ ctwR p q n := by exact_mod_cast (ctwR p q n).lt_two_pow_self
  have hK_le : (ctwK n : ℝ) + 1 ≤ 2 ^ ctwR p q n :=
    (show (ctwK n : ℝ) + 1 ≤ (ctwR p q n : ℝ) + 1 by
      unfold ctwK
      cast_linarith).trans h2r
  calc ((ctwK n : ℝ) + 1) * ((ctwR p q n : ℝ) *
        ((ctwR p q n : ℝ) ^ 2 * max (#(partialAssignmentOfList ρ).free : ℝ) 1 /
          ((ctwW p q n : ℝ) / 3) ^ 2) ^ ctwR p q n)
      ≤ 2 ^ ctwR p q n * (2 ^ ctwR p q n * (1 / 8) ^ ctwR p q n) := by
          gcongr
          linarith
    _ = 2 ^ (-(ctwR p q n : ℝ)) := by
        rw [← mul_pow, ← mul_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
        norm_num
    _ ≤ 2 ^ (-X ^ (ε / 500)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem ctw_collectionBox_le_two_pow_rpow {ε : ℝ} (_hε : 0 < ε) (hε4 : ε < 4)
    {p q n m d : ℕ} (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε)
    (h8n : 8 ≤ n) (h4m_2L : 4 * m + 1 ≤ 2 ^ ctwL n) (h2w_2L : 2 * ctwW p q n + 1 ≤ 2 ^ ctwL n)
    (hn_2L : n ≤ 2 ^ ctwL n)
    (hrL_le : 2 * (ctwR p q n : ℝ) * (ctwL n : ℝ) ≤ (n : ℝ) ^ (ε / 100))
    (hw_hi : (ctwW p q n : ℝ) ≤ (n : ℝ) ^ (1 - ((p : ℝ) / q) / 5))
    (hE7 : 64 * (Real.logb 2 (n : ℝ) + 2) ^ 2 * (n : ℝ) ^ (1 - ((p : ℝ) / q) / 5) +
      (4 * (d : ℝ) + 20) * (Real.logb 2 (n : ℝ) + 2) + 8 ≤ (n : ℝ) ^ (1 - ε / 6)) :
    (linearPolyBox (encProd encUnary encUnary (n, m)).length
      (collectionBoxN p q (n, m)) (n + m + 1) d : ℝ) ≤ 2 ^ ((n : ℝ) ^ (1 - ε / 6)) := by
  set α : ℝ := (p : ℝ) / q
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := hX ▸ by exact_mod_cast (by omega : 1 ≤ n)
  have hX0 : 0 < X := by linarith
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 X := hX ▸ Real.natLog_le_logb n 2
  have hlg3 : (3 : ℝ) ≤ Real.logb 2 X := hX ▸ three_le_logb_two h8n
  have hL_le : (ctwL n : ℝ) ≤ 3 * (Real.logb 2 X + 2) := by unfold ctwL; cast_linarith
  have hK_le : (ctwK n : ℝ) + 1 ≤ 3 * (Real.logb 2 X + 2) := by unfold ctwK; cast_linarith
  refine (Nat.cast_le.mpr (collectionBox_le_two_pow (d := d) h4m_2L h2w_2L hn_2L)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h_e100 : X ^ (ε / 100) ≤ X ^ (1 - α / 5) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h1w : (1 : ℝ) ≤ X ^ (1 - α / 5) := Real.one_le_rpow hX1 (by linarith)
  have hLK : (ctwL n : ℝ) * ((ctwK n : ℝ) + 1) ≤ 9 * (Real.logb 2 X + 2) ^ 2 := by
    have := mul_le_mul hL_le hK_le (by positivity) (by positivity); nlinarith
  have hLKw : (ctwL n : ℝ) * (2 * (ctwW p q n : ℝ) + 2) * ((ctwK n : ℝ) + 1) ≤
      36 * (Real.logb 2 X + 2) ^ 2 * X ^ (1 - α / 5) := by
    have := mul_le_mul hLK (show 2 * (ctwW p q n : ℝ) + 2 ≤ 4 * X ^ (1 - α / 5) by
      dsimp only [α]; linarith) (by positivity) (by positivity)
    linarith
  have hLK1 : (ctwL n : ℝ) * ((ctwK n : ℝ) + 1) ≤
      9 * (Real.logb 2 X + 2) ^ 2 * X ^ (1 - α / 5) :=
    hLK.trans (le_mul_of_one_le_right (by positivity) h1w)
  have hLd : ((ctwL n : ℝ) + 2) * (d : ℝ) ≤ (4 * (d : ℝ) + 20) * (Real.logb 2 X + 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have h1w2 : X ^ (1 - α / 5) ≤ (Real.logb 2 X + 2) ^ 2 * X ^ (1 - α / 5) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hX0.le _) (one_le_pow₀ (by linarith only [hlg3]))
  cast_linarith

private theorem ctw_listApprox_degree_le {p q d n m : ℕ} {ε : ℝ}
    (h8n : 8 ≤ n) (hw_hi : (ctwW p q n : ℝ) ≤ (n : ℝ) ^ (1 - ((p : ℝ) / q) / 5))
    (hE7 : 64 * (Real.logb 2 (n : ℝ) + 2) ^ 2 * (n : ℝ) ^ (1 - ((p : ℝ) / q) / 5) +
      (4 * (d : ℝ) + 20) * (Real.logb 2 (n : ℝ) + 2) + 8 ≤ (n : ℝ) ^ (1 - ε / 6))
    {seed : List Bool} {adv : List ℕ}
    (hseed : seed ∈ allMasks (2 * ctwR p q n * ctwL n))
    (hadv : adv ∈ allBaseTuples (ctwK n + 1) (4 * m + 1)) (s : ℕ) :
    ((layerPolyCoord (((listApproxCollection p q n m).filter
        fun e => decide (e.1 = (seed, adv))).map Prod.snd) s).degree : ℝ) ≤
      (n : ℝ) ^ (1 - ε / 6) := by
  set X : ℝ := (n : ℝ)
  set α : ℝ := (p : ℝ) / q
  have hX0 : 0 < X := by positivity
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 X := Real.natLog_le_logb n 2
  have hlg3 : (3 : ℝ) ≤ Real.logb 2 X := three_le_logb_two h8n
  have hK_le : (ctwK n : ℝ) + 1 ≤ 3 * (Real.logb 2 X + 2) := by unfold ctwK; cast_linarith
  rw [filter_listApproxCollection_eq p q n m hseed hadv]
  have hdeg := degree_layerPolyCoord_le m (ctwW p q n)
    (polyHashLayerList (ctwL n) (ctwR p q n) (ctwK n) m (fieldTable (ctwL n)) seed)
    (decodeAdviceList m adv) s
  simp only [length_polyHashLayerList] at hdeg
  refine (Nat.cast_le.mpr hdeg).trans ?_
  have h1 : ((ctwK n : ℝ) + 1) * (2 * (ctwW p q n : ℝ)) ≤
      3 * (Real.logb 2 X + 2) * (2 * X ^ (1 - α / 5)) :=
    mul_le_mul hK_le (by dsimp only [α]; linarith) (by positivity) (by positivity)
  have h6 : 6 * (Real.logb 2 X + 2) * X ^ (1 - α / 5) ≤
      64 * (Real.logb 2 X + 2) ^ 2 * X ^ (1 - α / 5) := by
    have := mul_le_mul_of_nonneg_right (show Real.logb 2 X + 2 ≤ (Real.logb 2 X + 2) ^ 2 by
      nlinarith only [hlg3]) (Real.rpow_nonneg hX0.le (1 - α / 5))
    have hpos0 : 0 ≤ (Real.logb 2 X + 2) ^ 2 * X ^ (1 - α / 5) := by positivity
    linarith only [this, hpos0]
  have hpos2 : 0 ≤ (4 * (d : ℝ) + 20) * (Real.logb 2 X + 2) := by positivity
  cast_linarith

/-- **Algorithmic low-degree list approximation of `1hotSUM`**
([Chen, Tal, Wang, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]):
for every `0 < ε < 4` and `C : ℝ`, there exist explicit rational schedule parameters `p, q`
(`q ≠ 0`) and a deterministic `MultiTapeTM` runtime envelope `T : ℕ × ℕ → ℕ` such that:
1. `listApproxCollection p q` is computable in deterministic `MultiTapeTM` time and space `O(T)`,
   with `T (n, m) ≤ 2 ^ (n ^ (1 - ε / 6))` for all sufficiently large `n` and `m ≤ C n^(2.5 - ε)`;
2. `ctwSubcubeAdvice p q` computes the subcube advice `a(X, r)` in deterministic polynomial time
   on `MultiTapeTM` from unary `n`, concise subcube `ρ ∈ {0, 1, ⋆}^m`, and seed `r`;
3. for all sufficiently large `n` and all `m ≤ C n^(2.5 - ε)`, the seed list `S` has
   `0 < |S| ≤ 2^(n^(ε/100))`, the advice list `A` has `|A| ≤ n^(10 log₂ n)`, every emitted slice
   of `listApproxCollection p q n m` has degree `≤ n^(1 - ε/6)`, and on every subcube `ρ` with
   `≤ n^(2 - ε/2)` free coordinates, every `x` agreeing with `ρ` is miscomputed by the emitted
   slice at `(seed, ctwSubcubeAdvice p q n ρ seed)` on at most a `2^(-n^(ε/500))` fraction of
   seeds `seed ∈ S`. -/
theorem exists_algorithmic_oneHotSum_listApprox {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 4) (C : ℝ) :
    ∃ (p q : ℕ) (_ : q ≠ 0) (T : ℕ × ℕ → ℕ),
      ComputableInOWithOutput (fun x : ℕ × ℕ => listApproxCollection p q x.1 x.2)
        (encProd encUnary encUnary)
        (encList (encProd (encProd encBits (encList encNat)) (encProd encNat (encList encNat))))
        T T ∧
      ComputableInPolyTime (fun x : ℕ × (List (Option Bool) × List Bool) =>
          ctwSubcubeAdvice p q x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits)) (encList encNat) ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - ε) →
        let S := allMasks (2 * ctwR p q n * ctwL n)
        let A := allBaseTuples (ctwK n + 1) (4 * m + 1)
        let slice (seed : List Bool) (adv : List ℕ) :=
          ((listApproxCollection p q n m).filter fun e => decide (e.1 = (seed, adv))).map Prod.snd
        (T (n, m) : ℝ) ≤ 2 ^ ((n : ℝ) ^ (1 - ε / 6)) ∧
        0 < S.length ∧ (S.length : ℝ) ≤ 2 ^ ((n : ℝ) ^ (ε / 100)) ∧
        (A.length : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        (∀ seed ∈ S, ∀ adv ∈ A, ∀ s ≤ m,
          ((layerPolyCoord (slice seed adv) s).degree : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6)) ∧
        ∀ ρ : List (Option Bool), ρ.length = m →
          (#(partialAssignmentOfList (m := m) ρ).free : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) →
          (∀ seed ∈ S, ctwSubcubeAdvice p q n ρ seed ∈ A) ∧
          ∀ x : BitString m, (partialAssignmentOfList (m := m) ρ).Agrees x →
            ((S.countP fun seed => decide (∃ s ≤ m,
                (layerPolyCoord (slice seed (ctwSubcubeAdvice p q n ρ seed)) s).eval x ≠
                    decide (weight x = s))) : ℝ) / (S.length : ℝ) ≤
              2 ^ (-(n : ℝ) ^ (ε / 500)) := by
  obtain ⟨p, q, hq, hα_lo, hα_hi⟩ := exists_nat_ratio_btwn (by positivity : (0 : ℝ) ≤ 99 / 100 * ε)
    (by linarith : (99 / 100 : ℝ) * ε < ε)
  obtain ⟨d, hcoll_o⟩ := computableInO_listApproxCollection_box p q hq
  refine ⟨p, q, hq, fun x => linearPolyBox (encProd encUnary encUnary x).length
      (collectionBoxN p q x) (x.1 + x.2 + 1) d,
    hcoll_o, computableInPolyTime_ctwSubcubeAdvice p q hq, ?_⟩
  set α : ℝ := (p : ℝ) / (q : ℝ)
  filter_upwards [ctwParams_eventually_bounds hε hε4 C d p q hq hα_lo hα_hi] with n hn m hmC
  obtain ⟨h8n, hC1, hE1, hr_ge, hr_le2, hr_le, hr_500, hw_lo, hw_hi, hE7, hE8⟩ := hn
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := hX ▸ by exact_mod_cast (by omega : 1 ≤ n)
  have hX0 : 0 < X := by linarith
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 X := hX ▸ Real.natLog_le_logb n 2
  have hlg3 : (3 : ℝ) ≤ Real.logb 2 X := hX ▸ three_le_logb_two h8n
  have hn2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h4m_X3 : 4 * (m : ℝ) + 1 ≤ X ^ 3 := by
    have : (m : ℝ) ≤ max C 1 * X ^ (5 / 2 - ε) := hmC.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _))
    linarith
  have h4m_2L : 4 * m + 1 ≤ 2 ^ ctwL n := by
    unfold ctwL
    rw [Nat.mul_comm 3, pow_mul]
    exact (by exact_mod_cast (hX ▸ h4m_X3) : 4 * m + 1 ≤ n ^ 3).trans
      (Nat.pow_le_pow_left hn2.le 3)
  have h2w_2L : 2 * ctwW p q n + 1 ≤ 2 ^ ctwL n := by
    have h1 : X ^ (1 - α / 5) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 - α / 5 ≤ 1)).trans_eq
        (Real.rpow_one X)
    have hw_le_n : ctwW p q n ≤ n := by exact_mod_cast (hX ▸ (hw_hi.trans h1))
    have hw3 : 2 * ctwW p q n + 1 ≤ n ^ 3 := by
      have hn2' : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
      nlinarith only [h8n, hw_le_n, hn2']
    unfold ctwL
    rw [Nat.mul_comm 3, pow_mul]
    exact hw3.trans (Nat.pow_le_pow_left hn2.le 3)
  have hn_2L : n ≤ 2 ^ ctwL n := by
    unfold ctwL
    rw [Nat.mul_comm 3, pow_mul]
    exact hn2.le.trans (Nat.le_self_pow (by decide) _)
  have hrL_le : 2 * (ctwR p q n : ℝ) * (ctwL n : ℝ) ≤ X ^ (ε / 100) := by
    have hAA : X ^ (ε / 100) = X ^ (ε / 200) * X ^ (ε / 200) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring
    have hpow : X ^ (α / 200) ≤ X ^ (ε / 200) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hnn := Real.rpow_nonneg hX0.le (ε / 200)
    rw [hAA]
    unfold ctwL
    cast_nlinarith
  refine ⟨ctw_collectionBox_le_two_pow_rpow hε hε4 hα_lo hα_hi h8n h4m_2L h2w_2L hn_2L hrL_le
      hw_hi hE7,
    by simp [allMasks_eq], ?_, ?_, fun _ hseed _ hadv s _ =>
      ctw_listApprox_degree_le h8n hw_hi hE7 hseed hadv s, ?_⟩
  · simp only [allMasks_eq, List.length_map, List.length_range, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hrL_le)
  · rw [length_allBaseTuples]
    push_cast
    calc (4 * (m : ℝ) + 1) ^ (ctwK n + 1) ≤ (X ^ 3) ^ (ctwK n + 1) :=
          pow_le_pow_left₀ (by positivity) h4m_X3 _
      _ = X ^ ((3 * (ctwK n + 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
      _ ≤ X ^ (10 * Real.logb 2 X) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by
            unfold ctwK
            cast_linarith)
  · intro ρ hρ hfree
    have hadv_mem : ∀ seed ∈ allMasks (2 * ctwR p q n * ctwL n),
        ctwSubcubeAdvice p q n ρ seed ∈ allBaseTuples (ctwK n + 1) (4 * m + 1) := fun _ _ =>
      mem_allBaseTuples_iff.mpr ⟨length_subcubeAdviceCode _ _ _ _ _ _,
        fun u hu => hρ ▸ mem_subcubeAdviceCode_lt _ _ _ _ _ _ hu⟩
    refine ⟨hadv_mem, fun x hx => ?_⟩
    have hcount : ((allMasks (2 * ctwR p q n * ctwL n)).countP fun seed => decide (∃ s ≤ m,
        (layerPolyCoord (((listApproxCollection p q n m).filter
          fun e => decide (e.1 = (seed, ctwSubcubeAdvice p q n ρ seed))).map Prod.snd) s).eval x ≠
            decide (weight x = s))) =
        ((allMasks (2 * ctwR p q n * ctwL n)).countP fun seed => decide (∃ s ≤ m,
        (layerPolyCoord (listApproxPolyFor (ctwL n) (ctwR p q n) (ctwK n) m (ctwW p q n) seed
          (ctwSubcubeAdvice p q n ρ seed)) s).eval x ≠ decide (weight x = s))) := by
      simp only [List.countP_eq_length_filter]
      congr 1
      refine List.filter_congr fun seed hseed => ?_
      rw [filter_listApproxCollection_eq p q n m hseed (hadv_mem seed hseed)]
    rw [hcount]
    exact ctw_subcube_error_bound hε4 hα_lo hα_hi h8n (by omega) hE1 hr_ge hr_le2 hr_500 hw_lo hE8
      ρ hρ hfree x hx

/-! ### 5. Non-vacuity witness -/

/-- Concrete non-vacuity check instantiating `exists_algorithmic_oneHotSum_listApprox` at
`ε = 1` and `C = 1`, exercising both the `MultiTapeTM` collection builder and the subcube advice
hypotheses on the all-free subcube `ρ = List.replicate m none`. -/
private example :
    ∃ (p q : ℕ) (_ : q ≠ 0) (T : ℕ × ℕ → ℕ),
      ComputableInOWithOutput (fun x : ℕ × ℕ => listApproxCollection p q x.1 x.2)
        (encProd encUnary encUnary)
        (encList (encProd (encProd encBits (encList encNat)) (encProd encNat (encList encNat))))
        T T ∧
      ComputableInPolyTime (fun x : ℕ × (List (Option Bool) × List Bool) =>
          ctwSubcubeAdvice p q x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits)) (encList encNat) ∧
      ∃ n : ℕ, 0 < n ∧ (T (n, 1) : ℝ) ≤ 2 ^ ((n : ℝ) ^ (1 - (1 : ℝ) / 6)) := by
  obtain ⟨p, q, hq, T, hcoll, hadv, hev⟩ :=
    exists_algorithmic_oneHotSum_listApprox (ε := 1) (by norm_num) (by norm_num) 1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n := max N 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
  have hm : ((1 : ℕ) : ℝ) ≤ 1 * (n : ℝ) ^ (5 / 2 - (1 : ℝ)) := by
    simpa using Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 5 / 2 - 1)
  exact ⟨p, q, hq, T, hcoll, hadv, n, Nat.pos_of_ne_zero (by omega),
    (hN n (le_max_left N 1) 1 hm).1⟩

end Cslib.Circuits.Boolean.ChenTalWang
