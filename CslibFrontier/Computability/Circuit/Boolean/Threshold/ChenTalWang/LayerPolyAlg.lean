/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.F2Poly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit backward layer recursion for list-approximating `1hotSUM`

This module implements the explicit computable window indicators (`windowCoeffs`) and iterative
backward layer recursion (`layerPolyTagged`) realizing the polynomials `A_{k, s}` of
[Chen, Tal, Wang, Section 5.1, Lemma 5.1][ChenTalWang2026] on a native deterministic multi-tape
Turing machine (`Turing.MultiTapeTM`).

Given nested duplicate-free layer lists `layers = [L_0, …, L_K]` (`L_k ⊆ [m]`), integer advice
`advice = [a_0, …, a_K]`, and half-window width `w`, `layerPolyTagged m w layers advice` runs a
single `(K + 1) * (2 * w + 1)`-step `iterFlatMap` over `LayerBuildState` to produce a tagged
monomial list `(s, mon) : List (ℕ × List ℕ)` representing all `m + 1` output coordinate
polynomials `A_{0, 0}, …, A_{0, m}` simultaneously:

* `eval_layerPolyCoord`: under `|weightOn L_k x - 2 weightOn L_{k+1} x - a_k| ≤ w` and
  `|weightOn L_K x - a_K| ≤ w`, coordinate `s` evaluates to `decide (weightOn L_0 x = s)`.
* `degree_layerPolyCoord_le`: every coordinate has degree at most `(K + 1) * (2 * w)`.
* `length_layerPolyTagged_le`: total monomial count is at most
  `((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1)`.
* `computableInO_layerPolyTagged_box`: native `MultiTapeTM` `linearPolyBox` complexity certificate.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.windowCoeffs`: binomial-basis `𝔽₂` coefficients for the
  window indicator `weightOn L x = s` on `|weightOn L x - c| ≤ w`.
* `Cslib.Circuits.Boolean.ChenTalWang.LayerBuildCtx`, `.encLayerBuildCtx`,
  `.LayerBuildState`, `.encLayerBuildState`, `.layerBuildStep`: iterative backward builder state.
* `Cslib.Circuits.Boolean.ChenTalWang.layerPolyTagged`, `.layerPolyCoord`: tagged monomial list
  for `(A_{0, 0}, …, A_{0, m})` and coordinate extraction.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.evalChooseBasisF2_windowCoeffs`
* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_windowCoeffs`
* `Cslib.Circuits.Boolean.ChenTalWang.eval_layerPolyCoord`
* `Cslib.Circuits.Boolean.ChenTalWang.degree_layerPolyCoord_le`
* `Cslib.Circuits.Boolean.ChenTalWang.length_layerPolyTagged_le`
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_layerPolyTagged_box`

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Computable window indicator coefficients -/

/-- Constructive `𝔽₂` binomial-basis coefficients for the indicator `weightOn L x = s` on the
window `|weightOn L x - c| ≤ w`. -/
@[expose] def windowCoeffs (w : ℕ) (c : ℤ) (s : ℕ) : List Bool :=
  let a := (c - (w : ℤ)).toNat
  chooseInterpolantF2 a ((List.range (2 * w + 1)).map fun u => decide (a + u = s))

/-- Length of `windowCoeffs w c s` is `2 * w + 1`. -/
@[simp, scoped grind =]
theorem length_windowCoeffs (w : ℕ) (c : ℤ) (s : ℕ) :
    (windowCoeffs w c s).length = 2 * w + 1 := by
  simp [windowCoeffs]

/-- **Exactness of `windowCoeffs`**: whenever `|v - c| ≤ w`, evaluating the binomial basis recovers
`decide (v = s)`. -/
theorem evalChooseBasisF2_windowCoeffs (w : ℕ) (c : ℤ) (s v : ℕ) (hv : |(v : ℤ) - c| ≤ w) :
    evalChooseBasisF2 (windowCoeffs w c s) v = decide (v = s) := by
  unfold windowCoeffs
  set a := (c - (w : ℤ)).toNat
  rw [abs_le] at hv
  have ha_le : a ≤ v := by
    have : (a : ℤ) ≤ (v : ℤ) := by
      dsimp only [a]
      have := Int.self_le_toNat (c - (w : ℤ))
      omega
    exact_mod_cast this
  have hlt : v - a < 2 * w + 1 := by
    have : (v : ℤ) ≤ (a : ℤ) + 2 * (w : ℤ) := by
      dsimp only [a]
      have := Int.self_le_toNat (c - (w : ℤ))
      omega
    omega
  have hv_eq : a + (v - a) = v := Nat.add_sub_of_le ha_le
  have h := evalChooseBasisF2_chooseInterpolantF2 a
    ((List.range (2 * w + 1)).map fun u => decide (a + u = s)) (v - a) (by simpa using hlt)
  rw [hv_eq] at h
  simpa [hv_eq] using h

/-- Polynomial-time computability of `windowCoeffs` with unary `w`, binary integer `c`, and
binary natural `s`. -/
@[fun_prop]
theorem computableInPolyTime_windowCoeffs :
    ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => windowCoeffs p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntBin) encNat) encBits := by
  have h2w1 : ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => 2 * p.1.1 + 1)
      (encProd (encProd encUnary encIntBin) encNat) encUnary := by polytime
  have hcast : ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => (p.1.1 : ℤ))
      (encProd (encProd encUnary encIntBin) encNat) encIntBin :=
    intBin_natCast_unary.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have ha : ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => (p.1.2 - (p.1.1 : ℤ)).toNat)
      (encProd (encProd encUnary encIntBin) encNat) encNat := by
    have _ := hcast
    polytime
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => List.range (2 * p.1.1 + 1))
      (encProd (encProd encUnary encIntBin) encNat) (encList encNat) := by
    have hraw := (ComputableInPolyTime.map unary_to_binary).comp
      (ComputableInPolyTime.range.comp h2w1)
    exact hraw.of_enc_eq fun p => congrArg (encList encNat) (by simp)
  have hvals : ComputableInPolyTime
      (fun p : (ℕ × ℤ) × ℕ =>
        let a := (p.1.2 - (p.1.1 : ℤ)).toNat
        (List.range (2 * p.1.1 + 1)).map fun u => decide (a + u = p.2))
      (encProd (encProd encUnary encIntBin) encNat) encBits := by
    let encA := encProd (encProd encUnary encIntBin) encNat
    have heq_nat : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
        (encProd encNat encNat) encBool := by polytime
    have hbody : ComputableInPolyTime
        (fun q : ((ℕ × ℤ) × ℕ) × ℕ => decide ((q.1.1.2 - (q.1.1.1 : ℤ)).toNat + q.2 = q.1.2))
        (encProd encA encNat) encBool :=
      heq_nat.comp (ComputableInPolyTime.pair
        (binary_add.comp (ComputableInPolyTime.pair (ha.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    exact ComputableInPolyTime.mapToBitsWithInput hrange hbody
  exact computableInPolyTime_chooseInterpolantF2.comp (ComputableInPolyTime.pair ha hvals)

/-! ### 2. Iterative backward layer recursion (`layerPolyTagged`) -/

/-- Immutable context carried during iterative backward layer polynomial construction. -/
structure LayerBuildCtx where
  /-- Number of input variables (`m`, encoded in unary). -/
  m : ℕ
  /-- Half-window width (`w`, encoded in unary; each window polynomial has degree `≤ 2 * w`). -/
  w : ℕ
  /-- Reversed layer list `[Layer_K, …, Layer_0]`. -/
  layersRev : List (List ℕ)
  /-- Reversed advice list `[a_K, …, a_0]`. -/
  adviceRev : List ℤ
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `LayerBuildCtx` (unary `m` and `w`, binary lists). -/
enc_structure encLayerBuildCtx : LayerBuildCtx where
  m : encUnary,
  w : encUnary,
  layersRev : (encList (encList encNat)),
  adviceRev : (encList encIntBin)

/-- State of the unified `iterFlatMap` backward layer polynomial builder. -/
structure LayerBuildState where
  /-- Shared problem context. -/
  ctx : LayerBuildCtx
  /-- Number of layers already branched (`0, …, K + 1`). -/
  layerIdx : ℕ
  /-- Remaining pick substeps inside the current layer (`0` means ready to branch next layer). -/
  substep : ℕ
  /-- Remaining variables to pick from `tail` in the current window monomial. -/
  rem : ℕ
  /-- Current output coordinate `s ≤ m`. -/
  s : ℕ
  /-- Remaining suffix of the current layer to pick variables from. -/
  tail : List ℕ
  /-- Accumulated monomial (list of variable indices). -/
  mon : List ℕ
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `LayerBuildState`. -/
enc_structure encLayerBuildState : LayerBuildState where
  ctx : encLayerBuildCtx,
  layerIdx : encNat,
  substep : encNat,
  rem : encNat,
  s : encNat,
  tail : (encList encNat),
  mon : (encList encNat)

/-- One `flatMap` step of iterative backward layer recursion. -/
@[expose] def layerBuildStep (st : LayerBuildState) : List LayerBuildState :=
  match st.substep with
  | 0 =>
    let L := st.ctx.layersRev.getD st.layerIdx []
    let a := st.ctx.adviceRev.getD st.layerIdx 0
    (List.range (st.ctx.m + 1)).flatMap fun s' =>
      let coeffs := windowCoeffs st.ctx.w (2 * (st.s : ℤ) + a) s'
      ((List.range coeffs.length).filter fun d => coeffs.getD d false).map fun d =>
        ⟨st.ctx, st.layerIdx + 1, 2 * st.ctx.w, d, s', L, st.mon⟩
  | u + 1 =>
    match st.rem with
    | 0 => [⟨st.ctx, st.layerIdx, u, 0, st.s, [], st.mon⟩]
    | r + 1 =>
      (List.range st.tail.length).map fun idx =>
        ⟨st.ctx, st.layerIdx, u, r, st.s, st.tail.drop (idx + 1), st.tail.getD idx 0 :: st.mon⟩

/-- Construct all tagged monomials `(s, mon)` of the backward layer polynomials
`A_{0, 0}, …, A_{0, m}` for `layers = [L_0, …, L_K]` and `advice = [a_0, …, a_K]`. -/
@[expose] def layerPolyTagged (m w : ℕ) (layers : List (List ℕ)) (advice : List ℤ) :
    List (ℕ × List ℕ) :=
  let ctx : LayerBuildCtx := ⟨m, w, layers.reverse, advice.reverse⟩
  let init : List LayerBuildState := [⟨ctx, 0, 0, 0, 0, [], []⟩]
  let final := (fun L => L.flatMap layerBuildStep)^[layers.length * (2 * w + 1)] init
  final.map fun st => (st.s, st.mon)

/-- Extract the `s`-th coordinate `F2Poly` from a tagged monomial list. -/
@[expose] def layerPolyCoord (pairs : List (ℕ × List ℕ)) (s : ℕ) : F2Poly :=
  ⟨(pairs.filter fun p => decide (p.1 = s)).map Prod.snd⟩

/-! ### 3. Semantic exactness and degree bound -/

private theorem flatMap_iterate_eq_flatMap {α : Type*} (f : α → List α) (k : ℕ) (M : List α) :
    (fun N => N.flatMap f)^[k] M = M.flatMap fun q => (fun N => N.flatMap f)^[k] [q] := by
  induction M with
  | nil => simp [flatMap_iterate_nil]
  | cons q M ihM =>
    rw [List.flatMap_cons, ← ihM, ← flatMap_iterate_append, List.singleton_append]

private theorem layerBuildStep_pick_iter (ctx : LayerBuildCtx) (idx s : ℕ) :
    ∀ (u r : ℕ) (tail mon : List ℕ),
      ((fun L => L.flatMap layerBuildStep)^[u] [⟨ctx, idx, u, r, s, tail, mon⟩]) =
        ((fun L => L.flatMap sublistsStep)^[u] [(r, tail, mon)]).map fun p =>
          ⟨ctx, idx, 0, p.1, s, p.2.1, p.2.2⟩ := by
  intro u
  induction u with
  | zero => intro r tail mon; rfl
  | succ u ih =>
    intro r tail mon
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layerBuildStep, sublistsStep]
    cases r with
    | zero =>
      exact ih 0 [] mon
    | succ r =>
      have hfm : ∀ (xs : List ℕ),
          (xs.map fun i => (⟨ctx, idx, u, r, s, tail.drop (i + 1),
              tail.getD i 0 :: mon⟩ : LayerBuildState)).flatMap
            (fun st => (fun L => L.flatMap layerBuildStep)^[u] [st]) =
          (xs.map fun i => (r, tail.drop (i + 1), tail.getD i 0 :: mon)).flatMap
            (fun p => ((fun L => L.flatMap sublistsStep)^[u] [p]).map fun q =>
              ⟨ctx, idx, 0, q.1, s, q.2.1, q.2.2⟩) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons i xs ihx =>
          simp only [List.map_cons, List.flatMap_cons]
          rw [ih, ihx]
      rw [flatMap_iterate_eq_flatMap layerBuildStep u, flatMap_iterate_eq_flatMap sublistsStep u,
        List.map_flatMap]
      exact hfm (List.range tail.length)

private theorem eval_filter_append {m : ℕ} (x : BitString m) (s : ℕ)
    (l₁ l₂ : List (ℕ × List ℕ)) :
    (layerPolyCoord (l₁ ++ l₂) s).eval x =
      ((layerPolyCoord l₁ s).eval x ^^ (layerPolyCoord l₂ s).eval x) := by
  have h : layerPolyCoord (l₁ ++ l₂) s = (layerPolyCoord l₁ s).add (layerPolyCoord l₂ s) := by
    simp [layerPolyCoord, F2Poly.add, List.filter_append]
  rw [h, F2Poly.eval_add]

/-- Filtering a duplicate-free tagged `flatMap` to a member tag `s'` recovers `f s'`. -/
theorem filter_flatMap_tagged_snd (l : List ℕ) (f : ℕ → List (List ℕ)) (s' : ℕ)
    (hnd : l.Nodup) (hmem : s' ∈ l) :
    ((l.flatMap fun s₀ => (f s₀).map fun z => (s₀, z)).filter fun p => decide (p.1 = s')).map
      Prod.snd = f s' := by
  induction l with
  | nil => simp at hmem
  | cons b l ihl =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.filter_append, List.map_append]
    by_cases hbs : b = s'
    · subst hbs
      have hright : ((l.flatMap fun s₀ => (f s₀).map fun z => (s₀, z)).filter
          fun p => decide (p.1 = b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨s₀, hs₀, hp'⟩ := List.mem_flatMap.mp hp
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp'
        simp [show s₀ ≠ b from fun h => hnd.1 (h ▸ hs₀)]
      rw [hright, List.map_nil, List.append_nil, List.filter_map, List.map_map]
      simp [Function.comp_def]
    · have hleft : (((f b).map fun z => (b, z)).filter fun p => decide (p.1 = s')) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
        simp [hbs]
      rw [hleft, List.map_nil, List.nil_append]
      exact ihl hnd.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hbs))

/-- Evaluating a `flatMap` of `sublistsOfLen d L` appended with `mon` factors into `evalMonomial`
times the XOR of `chooseMod2 wL d`. -/
theorem eval_flatMap_sublists {m : ℕ} (x : BitString m) (L mon : List ℕ) (ds : List ℕ) :
    let wL := L.countP fun i => if h : i < m then x ⟨i, h⟩ else false
    (⟨ds.flatMap fun d => (sublistsOfLen d L).map (· ++ mon)⟩ : F2Poly).eval x =
      (F2Poly.evalMonomial x mon && (ds.map fun d => chooseMod2 wL d).foldl xor false) := by
  intro wL
  induction ds with
  | nil => simp [F2Poly.eval]
  | cons d ds ihd =>
    have hadd : (⟨(d :: ds).flatMap fun d => (sublistsOfLen d L).map (· ++ mon)⟩ : F2Poly) =
        (⟨(sublistsOfLen d L).map (· ++ mon)⟩ : F2Poly).add
          ⟨ds.flatMap fun d => (sublistsOfLen d L).map (· ++ mon)⟩ := rfl
    rw [hadd, F2Poly.eval_add, ihd, List.map_cons, List.foldl_cons, Bool.false_xor,
      F2Poly.foldl_xor_init (chooseMod2 wL d)]
    have hd1 : (⟨(sublistsOfLen d L).map (· ++ mon)⟩ : F2Poly).eval x =
        (F2Poly.evalMonomial x mon && chooseMod2 wL d) := by
      rw [F2Poly.eval, F2Poly.foldl_evalMonomial_eq_map, List.map_map]
      have hmap : ((sublistsOfLen d L).map (F2Poly.evalMonomial x ∘ (· ++ mon))) =
          ((sublistsOfLen d L).map (F2Poly.evalMonomial x)).map
            (F2Poly.evalMonomial x mon && ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun sub _ => by
          simp [F2Poly.evalMonomial_append, Bool.and_comm]
      rw [hmap, F2Poly.foldl_xor_map_and, xor_evalMonomial_sublistsOfLen]
    rw [hd1]
    generalize F2Poly.evalMonomial x mon = b1
    generalize chooseMod2 wL d = b2
    generalize (ds.map fun d => chooseMod2 wL d).foldl xor false = b3
    cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Evaluating a binomial-basis polynomial over `𝔽₂` equals the XOR over its active indices. -/
theorem evalChooseBasisF2_eq_filter_xor (cs : List Bool) (wL : ℕ) :
    (((List.range cs.length).filter fun d => cs.getD d false).map
      fun d => chooseMod2 wL d).foldl xor false = evalChooseBasisF2 cs wL := by
  unfold evalChooseBasisF2
  have hzi : (cs.zipIdx.map fun p => p.1 && chooseMod2 wL p.2) =
      (List.range cs.length).map fun d => cs.getD d false && chooseMod2 wL d := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < cs.length := by simpa using h2
      simp [List.getD_eq_getElem?_getD, hi]
  rw [hzi]
  have hfilt_xor : ∀ (ds : List ℕ),
      ((ds.filter fun d => cs.getD d false).map fun d => chooseMod2 wL d).foldl xor false =
        (ds.map fun d => cs.getD d false && chooseMod2 wL d).foldl xor false := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ihd =>
      cases hcd : cs.getD d false
      · simp only [List.filter_cons, hcd, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          Bool.false_and, List.foldl_cons, Bool.false_xor]
        exact ihd
      · simp only [List.filter_cons, hcd, ↓reduceIte, List.map_cons, Bool.true_and,
          List.foldl_cons, Bool.false_xor]
        rw [F2Poly.foldl_xor_init (chooseMod2 wL d), F2Poly.foldl_xor_init (chooseMod2 wL d), ihd]
  exact hfilt_xor (List.range cs.length)

/-- Evaluating one macro-step (`2 * ctx.w + 1` iterations of `layerBuildStep`) on a single
layer state multiplies its monomial by the corresponding `windowCoeffs` binomial-basis value. -/
theorem eval_layerBuildStep_macro_one {m : ℕ} (x : BitString m)
    (ctx : LayerBuildCtx) (idx rem t : ℕ) (tail mon : List ℕ) (s' : ℕ) (hs' : s' ≤ ctx.m) :
    let L := ctx.layersRev.getD idx []
    let a := ctx.adviceRev.getD idx 0
    let out := ((fun M => M.flatMap layerBuildStep)^[2 * ctx.w + 1]
      [⟨ctx, idx, 0, rem, t, tail, mon⟩]).map fun st => (st.s, st.mon)
    (layerPolyCoord out s').eval x =
      (F2Poly.evalMonomial x mon &&
        evalChooseBasisF2 (windowCoeffs ctx.w (2 * (t : ℤ) + a) s')
          (L.countP fun i => if h : i < m then x ⟨i, h⟩ else false)) := by
  intro L a out
  have hout : out = (List.range (ctx.m + 1)).flatMap fun s₀ =>
      let cs := windowCoeffs ctx.w (2 * (t : ℤ) + a) s₀
      (((List.range cs.length).filter fun d => cs.getD d false).flatMap fun d =>
        (sublistsOfLen d L).map (· ++ mon)).map fun z => (s₀, z) := by
    dsimp only [out]
    rw [Function.iterate_succ_apply, flatMap_iterate_eq_flatMap layerBuildStep (2 * ctx.w)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layerBuildStep,
      List.flatMap_assoc, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun s₀ _ => ?_
    refine List.flatMap_congr fun d hd => ?_
    have hd_le : d ≤ 2 * ctx.w := by
      simp only [List.mem_filter, List.mem_range, length_windowCoeffs] at hd
      omega
    rw [layerBuildStep_pick_iter, List.map_map]
    have hmap2 : ((fun M => M.flatMap sublistsStep)^[2 * ctx.w] [(d, L, mon)]).map
        (fun p => (s₀, p.2.2)) =
        (((fun M => M.flatMap sublistsStep)^[2 * ctx.w] [(d, L, mon)]).map (·.2.2)).map
          (fun sub => (s₀, sub)) := by
      rw [List.map_map]; rfl
    change ((fun M => M.flatMap sublistsStep)^[2 * ctx.w] [(d, L, mon)]).map
        (fun p => (s₀, p.2.2)) = _
    rw [hmap2, sublistsStep_iter_map_append L (2 * ctx.w) d mon hd_le,
      sublistsStep_iter_extra L (2 * ctx.w) d hd_le, List.map_map]
  rw [hout]
  have hcoord : layerPolyCoord
      ((List.range (ctx.m + 1)).flatMap fun s₀ =>
        let cs := windowCoeffs ctx.w (2 * (t : ℤ) + a) s₀
        (((List.range cs.length).filter fun d => cs.getD d false).flatMap fun d =>
          (sublistsOfLen d L).map (· ++ mon)).map fun z => (s₀, z)) s' =
      F2Poly.mk
        (((List.range (windowCoeffs ctx.w (2 * (t : ℤ) + a) s').length).filter fun d =>
          (windowCoeffs ctx.w (2 * (t : ℤ) + a) s').getD d false).flatMap fun d =>
          (sublistsOfLen d L).map (· ++ mon)) := by
    unfold layerPolyCoord
    congr 1
    exact filter_flatMap_tagged_snd (List.range (ctx.m + 1)) _ s' List.nodup_range
      (List.mem_range.mpr (by omega))
  rw [hcoord, eval_flatMap_sublists, evalChooseBasisF2_eq_filter_xor]

/-- Grouping a tagged monomial XOR sum by its coordinate tags via `layerPolyCoord`. -/
theorem xor_group_by_coord {m : ℕ} (x : BitString m) (g : ℕ → Bool)
    (ts : List ℕ) (ps : List (ℕ × List ℕ)) (hnd : ts.Nodup) (hmem : ∀ p ∈ ps, p.1 ∈ ts) :
    (ps.map fun p => F2Poly.evalMonomial x p.2 && g p.1).foldl xor false =
      (ts.map fun t => (layerPolyCoord ps t).eval x && g t).foldl xor false := by
  induction ps with
  | nil =>
    have hz : ∀ (l : List ℕ),
        (l.map fun t => (layerPolyCoord [] t).eval x && g t).foldl xor false = false := by
      intro l
      induction l with
      | nil => rfl
      | cons t l ihl =>
        simp only [List.map_cons, layerPolyCoord, List.filter_nil, List.map_nil, F2Poly.eval,
          List.foldl_nil, Bool.false_and, List.foldl_cons, Bool.false_xor]
        exact ihl
    exact (hz ts).symm
  | cons p ps ihp =>
    have hps_mem : ∀ q ∈ ps, q.1 ∈ ts := fun q hq => hmem q (List.mem_cons_of_mem p hq)
    rw [List.map_cons, List.foldl_cons, Bool.false_xor, F2Poly.foldl_xor_init, ihp hps_mem]
    have hsplit : ∀ (l : List ℕ), l.Nodup → p.1 ∈ l →
        (l.map fun t => (layerPolyCoord (p :: ps) t).eval x && g t).foldl xor false =
          ((F2Poly.evalMonomial x p.2 && g p.1) ^^
            (l.map fun t => (layerPolyCoord ps t).eval x && g t).foldl xor false) := by
      intro l hndl hpl
      induction l with
      | nil => simp at hpl
      | cons t l ihl =>
        rw [List.nodup_cons] at hndl
        rw [List.map_cons, List.foldl_cons, Bool.false_xor,
          F2Poly.foldl_xor_init ((layerPolyCoord (p :: ps) t).eval x && g t),
          List.map_cons, List.foldl_cons, Bool.false_xor,
          F2Poly.foldl_xor_init ((layerPolyCoord ps t).eval x && g t)]
        by_cases htp : t = p.1
        · subst htp
          have hrest_eq : (l.map fun u => (layerPolyCoord (p :: ps) u).eval x && g u) =
              (l.map fun u => (layerPolyCoord ps u).eval x && g u) := by
            refine List.map_congr_left fun u hu => ?_
            have hne : p.1 ≠ u := fun h => hndl.1 (h ▸ hu)
            simp [layerPolyCoord, hne]
          rw [hrest_eq]
          have hhead_eq : (layerPolyCoord (p :: ps) p.1).eval x =
              (F2Poly.evalMonomial x p.2 ^^ (layerPolyCoord ps p.1).eval x) := by
            have h : layerPolyCoord (p :: ps) p.1 =
                (⟨[p.2]⟩ : F2Poly).add (layerPolyCoord ps p.1) := by
              simp [layerPolyCoord, F2Poly.add]
            rw [h, F2Poly.eval_add]
            simp [F2Poly.eval]
          rw [hhead_eq]
          generalize F2Poly.evalMonomial x p.2 = a1
          generalize (layerPolyCoord ps p.1).eval x = a2
          generalize g p.1 = a3
          generalize (l.map fun u => (layerPolyCoord ps u).eval x && g u).foldl xor false = a4
          cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl
        · have hhead_eq : layerPolyCoord (p :: ps) t = layerPolyCoord ps t := by
            simp [layerPolyCoord, Ne.symm htp]
          rw [hhead_eq, ihl hndl.2 ((List.mem_cons.mp hpl).resolve_left (Ne.symm htp))]
          generalize ((layerPolyCoord ps t).eval x && g t) = a1
          generalize (F2Poly.evalMonomial x p.2 && g p.1) = a2
          generalize ((l.map fun u => (layerPolyCoord ps u).eval x && g u).foldl xor false) = a3
          cases a1 <;> cases a2 <;> cases a3 <;> rfl
    exact (hsplit ts hnd (hmem p List.mem_cons_self)).symm

/-- Evaluating one macro-step of `layerBuildStep` on a list of layer states equals the XOR
convolution of the previous coordinate polynomials with `windowCoeffs`. -/
theorem eval_layerBuildStep_macro_list {m : ℕ} (x : BitString m)
    (ctx : LayerBuildCtx) (idx : ℕ) (sts : List LayerBuildState) (s' : ℕ) (hs' : s' ≤ ctx.m)
    (hsts : ∀ st ∈ sts, st.ctx = ctx ∧ st.layerIdx = idx ∧ st.substep = 0 ∧ st.s ≤ ctx.m) :
    let L := ctx.layersRev.getD idx []
    let a := ctx.adviceRev.getD idx 0
    let prev := sts.map fun st => (st.s, st.mon)
    let out := ((fun M => M.flatMap layerBuildStep)^[2 * ctx.w + 1] sts).map
      fun st => (st.s, st.mon)
    (layerPolyCoord out s').eval x =
      ((List.range (ctx.m + 1)).map fun t =>
        (layerPolyCoord prev t).eval x &&
          evalChooseBasisF2 (windowCoeffs ctx.w (2 * (t : ℤ) + a) s')
            (L.countP fun i => if h : i < m then x ⟨i, h⟩ else false)).foldl xor false := by
  intro L a prev out
  set g : ℕ → Bool := fun t =>
    evalChooseBasisF2 (windowCoeffs ctx.w (2 * (t : ℤ) + a) s')
      (L.countP fun i => if h : i < m then x ⟨i, h⟩ else false)
  have hmain : (layerPolyCoord out s').eval x =
      (prev.map fun p => F2Poly.evalMonomial x p.2 && g p.1).foldl xor false := by
    induction sts with
    | nil =>
      dsimp only [out, prev]
      rw [flatMap_iterate_nil]
      rfl
    | cons st rest ih =>
      have hst := hsts st List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.ctx = ctx ∧ q.layerIdx = idx ∧ q.substep = 0 ∧ q.s ≤ ctx.m :=
        fun q hq => hsts q (List.mem_cons_of_mem st hq)
      dsimp only [out, prev]
      rw [← List.singleton_append, flatMap_iterate_append, List.map_append, eval_filter_append,
        ih hrest, List.singleton_append, List.map_cons, List.map_cons, List.foldl_cons,
        Bool.false_xor, F2Poly.foldl_xor_init (F2Poly.evalMonomial x st.mon && g st.s)]
      congr 1
      rcases st with ⟨c0, i0, u0, r0, s0, t0, m0⟩
      obtain ⟨rfl, rfl, rfl, _⟩ := hst
      simpa only [g, L, a] using eval_layerBuildStep_macro_one x c0 i0 r0 s0 t0 m0 s' hs'
  rw [hmain]
  exact xor_group_by_coord x g (List.range (ctx.m + 1)) prev List.nodup_range fun p hp => by
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mpr (Nat.lt_succ_of_le (hsts st hst).2.2.2)

private theorem layerBuildStep_macro_shape (ctx : LayerBuildCtx) (j : ℕ) :
    ∀ st ∈ (fun M => M.flatMap layerBuildStep)^[j * (2 * ctx.w + 1)]
      [⟨ctx, 0, 0, 0, 0, [], []⟩],
      st.ctx = ctx ∧ st.layerIdx = j ∧ st.substep = 0 ∧ st.s ≤ ctx.m ∧
        st.mon.length ≤ j * (2 * ctx.w) := by
  induction j with
  | zero =>
    intro st hst
    simp only [Nat.zero_mul, Function.iterate_zero_apply, List.mem_singleton] at hst
    subst hst
    simp
  | succ j ih =>
    intro st hst
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply,
      flatMap_iterate_eq_flatMap layerBuildStep (2 * ctx.w + 1)] at hst
    obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
    obtain ⟨hc, hi, hu, hs, hml⟩ := ih prev hprev
    rcases prev with ⟨c0, i0, u0, r0, s0, t0, m0⟩
    dsimp only at hc hi hu
    subst hc; subst hi; subst hu
    rw [Function.iterate_succ_apply, flatMap_iterate_eq_flatMap layerBuildStep (2 * c0.w)] at hst'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layerBuildStep] at hst'
    obtain ⟨mid, hmid, hst''⟩ := List.mem_flatMap.mp hst'
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hmid
    rcases hmid with ⟨s', hs', d, ⟨hd, _⟩, rfl⟩
    rw [length_windowCoeffs] at hd
    rw [layerBuildStep_pick_iter, List.mem_map] at hst''
    rcases hst'' with ⟨p, hp, rfl⟩
    have hlen : p.2.2 ∈ ((fun M => M.flatMap sublistsStep)^[2 * c0.w]
        [(d, c0.layersRev.getD i0 [], m0)]).map (·.2.2) := List.mem_map_of_mem hp
    rw [sublistsStep_iter_map_append _ (2 * c0.w) d m0 (by omega),
      sublistsStep_iter_extra _ (2 * c0.w) d (by omega), List.mem_map] at hlen
    rcases hlen with ⟨sub, hsub, hsub_eq⟩
    refine ⟨rfl, rfl, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [← hsub_eq, List.length_append, (mem_sublistsOfLen_spec hsub).1]
    nlinarith

private theorem xor_indicator_pick (ts : List ℕ) (v : ℕ) (g : ℕ → Bool)
    (hnd : ts.Nodup) (hv : v ∈ ts) :
    (ts.map fun t => decide (v = t) && g t).foldl xor false = g v := by
  induction ts with
  | nil => simp at hv
  | cons t ts ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.foldl_cons, Bool.false_xor, F2Poly.foldl_xor_init]
    by_cases hvt : v = t
    · subst hvt
      have hz : (ts.map fun u => decide (v = u) && g u).foldl xor false = false := by
        have hall : ∀ u ∈ ts, (decide (v = u) && g u) = false := fun u hu => by
          simp [show v ≠ u from fun h => hnd.1 (h ▸ hu)]
        have hgo : ∀ (l : List ℕ), (∀ u ∈ l, (decide (v = u) && g u) = false) →
            (l.map fun u => decide (v = u) && g u).foldl xor false = false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons u l ihl =>
            rw [List.map_cons, List.foldl_cons, Bool.false_xor,
              hl u List.mem_cons_self, ihl fun y hy => hl y (List.mem_cons_of_mem u hy)]
        exact hgo ts hall
      rw [hz]; simp
    · simp only [decide_eq_false hvt, Bool.false_and, Bool.false_xor]
      exact ih hnd.2 ((List.mem_cons.mp hv).resolve_left hvt)

private theorem getD_reverse_eq {α : Type*} (l : List α) (dflt : α) {j : ℕ} (hj : j < l.length) :
    l.reverse.getD j dflt = l.getD (l.length - 1 - j) dflt := by
  have hj' : j < l.reverse.length := by simpa using hj
  have hk : l.length - 1 - j < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hk, List.getElem_reverse]

/-- **Exactness of `layerPolyTagged`**: given `layers = [L_0, …, L_K]` (`K + 1` duplicate-free
lists of indices `< m`) and `advice = [a_0, …, a_K]`, under `LayerCondition` at every `k < K` and
`|weightOn (L_K) x - a_K| ≤ w`, the `s`-th coordinate of `layerPolyTagged` evaluates to
`decide (weightOn (L_0) x = s)` for every `s ≤ m`. -/
theorem eval_layerPolyCoord {m : ℕ} (w : ℕ) (layers : List (List ℕ)) (advice : List ℤ)
    (hlen : 0 < layers.length) (hadv : advice.length = layers.length)
    (hnd : ∀ L ∈ layers, L.Nodup) (hlt : ∀ L ∈ layers, ∀ i ∈ L, i < m)
    (x : BitString m)
    (hK : |(weightOn (Finset.univ.filter fun i : Fin m =>
        i.val ∈ layers.getD (layers.length - 1) []) x : ℤ) -
      advice.getD (layers.length - 1) 0| ≤ w)
    (hB : ∀ k, k + 1 < layers.length →
      |(weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD k []) x : ℤ) -
        2 * weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD (k + 1) []) x -
        advice.getD k 0| ≤ w)
    (s : ℕ) (hs : s ≤ m) :
    (layerPolyCoord (layerPolyTagged m w layers advice) s).eval x =
      decide (weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD 0 []) x = s) := by
  let ctx : LayerBuildCtx := ⟨m, w, layers.reverse, advice.reverse⟩
  let wIdx : ℕ → ℕ := fun k =>
    weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD k []) x
  have hcount : ∀ j < layers.length,
      ((layers.reverse.getD j []).countP fun i => if h : i < m then x ⟨i, h⟩ else false) =
        wIdx (layers.length - 1 - j) := by
    intro j hj
    rw [getD_reverse_eq layers [] hj]
    have hk : layers.length - 1 - j < layers.length := by omega
    have hmem : layers.getD (layers.length - 1 - j) [] ∈ layers := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      exact List.getElem_mem hk
    exact countP_eq_weightOn _ (hnd _ hmem) (hlt _ hmem) x
  have hstep_ind : ∀ j, 0 < j → j ≤ layers.length → ∀ s' ≤ m,
      (layerPolyCoord (((fun M => M.flatMap layerBuildStep)^[j * (2 * w + 1)]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]).map fun st => (st.s, st.mon)) s').eval x =
        decide (wIdx (layers.length - j) = s') := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj s' hs'
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
      have hshape := layerBuildStep_macro_shape ctx j
      rw [eval_layerBuildStep_macro_list x ctx j _ s' hs'
        fun st hst => let h := hshape st hst; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩]
      dsimp only [ctx]
      rw [hcount j (by omega), getD_reverse_eq advice 0 (by omega), hadv]
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Function.iterate_zero_apply, List.map_singleton, Nat.sub_zero]
        have hmap : ((List.range (m + 1)).map fun t =>
            (layerPolyCoord [(0, [])] t).eval x &&
              evalChooseBasisF2 (windowCoeffs w (2 * (t : ℤ) + advice.getD (layers.length - 1) 0)
                s') (wIdx (layers.length - 1))) =
            (List.range (m + 1)).map fun (t : ℕ) =>
              decide (0 = t) &&
                evalChooseBasisF2 (windowCoeffs w (2 * (t : ℤ) + advice.getD (layers.length - 1) 0)
                  s') (wIdx (layers.length - 1)) := by
          refine List.map_congr_left fun t _ => ?_
          congr 1
          by_cases ht : t = 0
          · subst ht; simp [layerPolyCoord, F2Poly.eval]
          · simp [layerPolyCoord, F2Poly.eval, Ne.symm ht]
        rw [hmap, xor_indicator_pick _ 0 _ List.nodup_range (List.mem_range.mpr (by omega))]
        simpa using evalChooseBasisF2_windowCoeffs w (advice.getD (layers.length - 1) 0) s'
          (wIdx (layers.length - 1)) hK
      | succ j =>
        have hprev := ih (Nat.succ_pos j) (by omega)
        have hmap : ((List.range (m + 1)).map fun t =>
            (layerPolyCoord (((fun M => M.flatMap layerBuildStep)^[(j + 1) * (2 * w + 1)]
              [⟨ctx, 0, 0, 0, 0, [], []⟩]).map fun st => (st.s, st.mon)) t).eval x &&
              evalChooseBasisF2 (windowCoeffs w
                (2 * (t : ℤ) + advice.getD (layers.length - 1 - (j + 1)) 0) s')
                (wIdx (layers.length - 1 - (j + 1)))) =
            (List.range (m + 1)).map fun t =>
              decide (wIdx (layers.length - (j + 1)) = t) &&
                evalChooseBasisF2 (windowCoeffs w
                  (2 * (t : ℤ) + advice.getD (layers.length - 1 - (j + 1)) 0) s')
                  (wIdx (layers.length - 1 - (j + 1))) :=
          List.map_congr_left fun t ht => by
            rw [hprev t (Nat.lt_succ_iff.mp (List.mem_range.mp ht))]
        have hw_le : wIdx (layers.length - (j + 1)) ≤ m := by
          dsimp only [wIdx, weightOn]
          exact (Finset.card_le_univ _).trans (by simp)
        rw [hmap, xor_indicator_pick _ (wIdx (layers.length - (j + 1))) _ List.nodup_range
          (List.mem_range.mpr (Nat.lt_succ_of_le hw_le))]
        have hcond := hB (layers.length - 1 - (j + 1)) (by omega)
        have hidx1 : layers.length - 1 - (j + 1) + 1 = layers.length - (j + 1) := by omega
        have hidx2 : layers.length - (j + 1 + 1) = layers.length - 1 - (j + 1) := by omega
        rw [hidx1] at hcond
        rw [hidx2]
        refine evalChooseBasisF2_windowCoeffs w _ s' _ ?_
        have hring : (wIdx (layers.length - 1 - (j + 1)) : ℤ) -
            (2 * (wIdx (layers.length - (j + 1)) : ℤ) +
              advice.getD (layers.length - 1 - (j + 1)) 0) =
            (wIdx (layers.length - 1 - (j + 1)) : ℤ) -
              2 * (wIdx (layers.length - (j + 1)) : ℤ) -
              advice.getD (layers.length - 1 - (j + 1)) 0 := by ring
        rw [hring]
        exact hcond
  simpa [layerPolyTagged, wIdx] using hstep_ind layers.length hlen le_rfl s hs

/-- Degree bound for every coordinate polynomial of `layerPolyTagged`: at most
`layers.length * (2 * w)`. -/
theorem degree_layerPolyCoord_le (m w : ℕ) (layers : List (List ℕ)) (advice : List ℤ) (s : ℕ) :
    (layerPolyCoord (layerPolyTagged m w layers advice) s).degree ≤ layers.length * (2 * w) := by
  rw [F2Poly.degree_le_iff]
  intro mon hmon
  simp only [layerPolyCoord, layerPolyTagged, List.mem_map, List.mem_filter] at hmon
  rcases hmon with ⟨⟨s', mon'⟩, ⟨⟨st, hst, hp⟩, _⟩, rfl⟩
  have hshape := layerBuildStep_macro_shape ⟨m, w, layers.reverse, advice.reverse⟩ layers.length
    st hst
  injection hp with _ hm
  subst hm
  exact hshape.2.2.2.2

/-! ### 4. Size bounds and `MultiTapeTM` `linearPolyBox` certificate -/

private theorem layerBuildStep_card_le (ctx : LayerBuildCtx) (st : LayerBuildState)
    (hctx : st.ctx = ctx) (htail : st.tail.length ≤ ctx.m) :
    (layerBuildStep st).length ≤
      if st.substep = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1 := by
  cases hu : st.substep with
  | zero =>
    simp only [layerBuildStep, hu, ↓reduceIte, List.length_flatMap]
    calc ((List.range (st.ctx.m + 1)).map fun s' =>
            (((List.range (windowCoeffs st.ctx.w (2 * (st.s : ℤ) +
              st.ctx.adviceRev.getD st.layerIdx 0) s').length).filter fun d =>
                (windowCoeffs st.ctx.w (2 * (st.s : ℤ) +
                  st.ctx.adviceRev.getD st.layerIdx 0) s').getD d false).map _).length).sum
        ≤ ((List.range (st.ctx.m + 1)).map fun _ => 2 * st.ctx.w + 1).sum := by
          refine List.sum_le_sum fun s' _ => ?_
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp [length_windowCoeffs])
      _ = (ctx.m + 1) * (2 * ctx.w + 1) := by simp [hctx]
  | succ u =>
    simp only [layerBuildStep, hu, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    cases hr : st.rem with
    | zero => simp
    | succ r => simp; omega

private def layerStepInv (ctx : LayerBuildCtx) (j u : ℕ) (st : LayerBuildState) : Prop :=
  st.ctx = ctx ∧ st.layerIdx = j ∧ st.substep = u ∧ st.rem ≤ 2 * ctx.w ∧
    st.s ≤ ctx.m ∧ st.tail.length ≤ ctx.m ∧ (∀ i ∈ st.tail, i < ctx.m) ∧
    st.mon.length + u ≤ j * (2 * ctx.w) + 2 * ctx.w ∧ (∀ i ∈ st.mon, i < ctx.m)

private theorem layerBuildStep_step_inv (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m)
    (M : List LayerBuildState) (j u : ℕ) (hu_le : u ≤ 2 * ctx.w)
    (hM : ∀ st ∈ M, layerStepInv ctx j u st) :
    (M.flatMap layerBuildStep).length ≤
        M.length * (if u = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1) ∧
      ∀ st ∈ M.flatMap layerBuildStep,
        layerStepInv ctx (if u = 0 then j + 1 else j) (if u = 0 then 2 * ctx.w else u - 1) st := by
  have hlen : (M.flatMap layerBuildStep).length ≤
      M.length * (if u = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1) := by
    rw [List.length_flatMap]
    calc (M.map fun st => (layerBuildStep st).length).sum
        ≤ (M.map fun _ => if u = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1).sum := by
          refine List.sum_le_sum fun st hst => ?_
          have h := hM st hst
          simpa [h.2.2.1] using layerBuildStep_card_le ctx st h.1 h.2.2.2.2.2.1
      _ = M.length * _ := by simp
  refine ⟨hlen, fun st hst => ?_⟩
  obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
  obtain ⟨hc, hi, hu, hr, hs, htl, hte, hml, hme⟩ := hM prev hprev
  cases u with
  | zero =>
    simp only [layerBuildStep, hu, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter] at hst'
    rcases hst' with ⟨s', hs', d, ⟨hd, _⟩, rfl⟩
    rw [length_windowCoeffs] at hd
    have hL_in : prev.ctx.layersRev.getD prev.layerIdx [] = [] ∨
        prev.ctx.layersRev.getD prev.layerIdx [] ∈ ctx.layersRev := by
      rcases List.getD_mem_or prev.ctx.layersRev prev.layerIdx [] with hm | h0
      · exact Or.inr (hc ▸ hm)
      · exact Or.inl h0
    have hL_len : (prev.ctx.layersRev.getD prev.layerIdx []).length ≤ ctx.m := by
      rcases hL_in with h0 | hm
      · rw [h0]; exact Nat.zero_le _
      · exact hlenL _ hm
    have hL_el : ∀ i ∈ prev.ctx.layersRev.getD prev.layerIdx [], i < ctx.m := by
      rcases hL_in with h0 | hm
      · intro i hi'; rw [h0] at hi'; cases hi'
      · exact helemL _ hm
    have hd_le : d ≤ 2 * ctx.w := by rw [hc] at hd; omega
    have hs'_le : s' ≤ ctx.m := by rw [hc] at hs'; omega
    exact ⟨hc, by simp [hi], by simp [hc], hd_le, hs'_le, hL_len, hL_el,
      by simp only [↓reduceIte]; nlinarith, hme⟩
  | succ u =>
    simp only [layerBuildStep, hu] at hst'
    cases hpr : prev.rem with
    | zero =>
      simp only [hpr, List.mem_singleton] at hst'
      subst hst'
      refine ⟨hc, by simp [hi], by simp, Nat.zero_le _, hs, Nat.zero_le _, by simp, ?_, hme⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      omega
    | succ r =>
      simp only [hpr, List.mem_map, List.mem_range] at hst'
      rcases hst' with ⟨idx, hidx, rfl⟩
      have hget : prev.tail.getD idx 0 < ctx.m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        exact hte _ (List.getElem_mem hidx)
      refine ⟨hc, by simp [hi], by simp, by dsimp only; omega, hs, by simp; omega,
        fun i hi' => hte i (List.mem_of_mem_drop hi'), ?_,
        fun i hi' => (List.mem_cons.mp hi').elim (fun h => h ▸ hget) (hme i)⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        List.length_cons]
      omega

private theorem layerBuildStep_iter_qr_step (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m) (q : ℕ)
    (hbase :
      let L := (fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1)]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]
      L.length ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q ∧
        ∀ st ∈ L, layerStepInv ctx q 0 st ∧ st.mon.length ≤ q * (2 * ctx.w)) :
    ∀ r ≤ 2 * ctx.w,
      let L := (fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1) + r]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]
      let B := (ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)
      L.length ≤ (if r = 0 then B ^ q else B ^ q * ((ctx.m + 1) * (2 * ctx.w + 1)) *
        (ctx.m + 1) ^ (r - 1)) ∧
      ∀ st ∈ L,
        layerStepInv ctx (if r = 0 then q else q + 1)
          (if r = 0 then 0 else 2 * ctx.w + 1 - r) st ∧
        st.mon.length + (if r = 0 then 0 else 2 * ctx.w + 1 - r) ≤
          (if r = 0 then q else q + 1) * (2 * ctx.w) := by
  intro r hr
  induction r with
  | zero =>
    simpa only [Nat.add_zero, ↓reduceIte] using hbase
  | succ r ihr =>
    obtain ⟨hl, hm⟩ := ihr (by omega)
    have hstep := layerBuildStep_step_inv ctx hlenL helemL
      ((fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1) + r]
        [⟨ctx, 0, 0, 0, 0, [], []⟩])
      (if r = 0 then q else q + 1) (if r = 0 then 0 else 2 * ctx.w + 1 - r)
      (by split_ifs <;> omega) (fun st hst => (hm st hst).1)
    rw [Nat.add_succ, Function.iterate_succ_apply']
    refine ⟨hstep.1.trans ?_, fun st hst => ?_⟩
    · cases r with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self,
          pow_zero, Nat.mul_one] at hl ⊢
        exact Nat.mul_le_mul_right _ hl
      | succ r =>
        have hnz : 2 * ctx.w + 1 - (r + 1) ≠ 0 := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnz,
          Nat.add_sub_cancel] at hl ⊢
        calc _ ≤ (((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q *
                ((ctx.m + 1) * (2 * ctx.w + 1)) * (ctx.m + 1) ^ r) * (ctx.m + 1) :=
              Nat.mul_le_mul_right _ hl
          _ = _ := by rw [pow_succ]; ring
    · have hst' := hstep.2 st hst
      obtain ⟨prev, hprev, hst_mem⟩ := List.mem_flatMap.mp hst
      have hpm := (hm prev hprev).2
      have hpi := (hm prev hprev).1
      cases r with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at hst' hpm hpi ⊢
        refine ⟨hst', ?_⟩
        simp only [layerBuildStep, hpi.2.2.1, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter] at hst_mem
        rcases hst_mem with ⟨_, _, _, _, rfl⟩
        nlinarith
      | succ r =>
        have hnz : 2 * ctx.w + 1 - (r + 1) ≠ 0 := by omega
        have hsub : 2 * ctx.w + 1 - (r + 1) - 1 = 2 * ctx.w + 1 - (r + 1 + 1) := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnz, hsub]
          at hst' hpm hpi ⊢
        refine ⟨hst', ?_⟩
        have hpm' : prev.mon.length + (2 * ctx.w + 1 - (r + 1)) ≤ (q + 1) * (2 * ctx.w) := hpm
        have hpu : prev.substep = (2 * ctx.w - (r + 1)) + 1 := by
          have := hpi.2.2.1; omega
        simp only [layerBuildStep, hpu] at hst_mem
        cases hpr : prev.rem with
        | zero =>
          simp only [hpr, List.mem_singleton] at hst_mem
          subst hst_mem
          dsimp only
          omega
        | succ r' =>
          simp only [hpr, List.mem_map, List.mem_range] at hst_mem
          rcases hst_mem with ⟨_, _, rfl⟩
          dsimp only [List.length_cons]
          omega

private theorem layerBuildStep_iter_base (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m) (q : ℕ) :
    let L := (fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1)]
      [⟨ctx, 0, 0, 0, 0, [], []⟩]
    L.length ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q ∧
      ∀ st ∈ L, layerStepInv ctx q 0 st ∧ st.mon.length ≤ q * (2 * ctx.w) := by
  induction q with
  | zero =>
    refine ⟨by simp, fun st hst => ?_⟩
    simp only [Nat.zero_mul, Function.iterate_zero_apply, List.mem_singleton] at hst
    subst hst
    exact ⟨⟨rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp,
      by simp, by simp⟩, by simp⟩
  | succ q ih =>
    obtain ⟨hl, hm⟩ := layerBuildStep_iter_qr_step ctx hlenL helemL q ih (2 * ctx.w) le_rfl
    have hstep := layerBuildStep_step_inv ctx hlenL helemL
      ((fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1) + 2 * ctx.w]
        [⟨ctx, 0, 0, 0, 0, [], []⟩])
      (if 2 * ctx.w = 0 then q else q + 1)
      (if 2 * ctx.w = 0 then 0 else 2 * ctx.w + 1 - 2 * ctx.w)
      (by split_ifs <;> omega) (fun st hst => (hm st hst).1)
    have hidx : (q + 1) * (2 * ctx.w + 1) = (q * (2 * ctx.w + 1) + 2 * ctx.w) + 1 := by ring
    rw [hidx, Function.iterate_succ_apply']
    refine ⟨hstep.1.trans ?_, fun st hst => ?_⟩
    · by_cases hw : ctx.w = 0
      · simp only [hw, Nat.mul_zero, ↓reduceIte, pow_zero, Nat.mul_one, Nat.zero_add] at hl ⊢
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ hl
      · have h2w : 2 * ctx.w ≠ 0 := by omega
        have hsub : 2 * ctx.w + 1 - 2 * ctx.w = 1 := by omega
        simp only [h2w, hsub, ↓reduceIte, one_ne_zero] at hl ⊢
        calc _ ≤ (((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q *
                ((ctx.m + 1) * (2 * ctx.w + 1)) * (ctx.m + 1) ^ (2 * ctx.w - 1)) *
                (ctx.m + 1) := Nat.mul_le_mul_right _ hl
          _ = _ := by
              rw [pow_succ, Nat.mul_assoc, Nat.mul_assoc, ← pow_succ,
                Nat.sub_add_cancel (by omega)]
    · have hst' := hstep.2 st hst
      obtain ⟨prev, hprev, hst_mem⟩ := List.mem_flatMap.mp hst
      have hpm := (hm prev hprev).2
      have hpi := (hm prev hprev).1
      by_cases hw : ctx.w = 0
      · simp only [hw, Nat.mul_zero, ↓reduceIte] at hst' hpm hpi ⊢
        refine ⟨hst', ?_⟩
        simp only [layerBuildStep, hpi.2.2.1, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter] at hst_mem
        rcases hst_mem with ⟨_, _, _, _, rfl⟩
        simpa using hpm
      · have h2w : 2 * ctx.w ≠ 0 := by omega
        have hsub : 2 * ctx.w + 1 - 2 * ctx.w = 1 := by omega
        simp only [h2w, hsub, ↓reduceIte, one_ne_zero, Nat.sub_self] at hst' hpm hpi ⊢
        refine ⟨hst', ?_⟩
        have hpm' : prev.mon.length + 1 ≤ (q + 1) * (2 * ctx.w) := hpm
        simp only [layerBuildStep, hpi.2.2.1] at hst_mem
        cases hpr : prev.rem with
        | zero => simp only [hpr, List.mem_singleton] at hst_mem; subst hst_mem; dsimp only; omega
        | succ r' =>
          simp only [hpr, List.mem_map, List.mem_range] at hst_mem
          rcases hst_mem with ⟨_, _, rfl⟩
          dsimp only [List.length_cons]
          omega

/-- Exact length and field-size invariants for `k` iterations of `layerBuildStep`. -/
theorem layerBuildStep_iter_bounds (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m) (k : ℕ) :
    let L := (fun M => M.flatMap layerBuildStep)^[k] [⟨ctx, 0, 0, 0, 0, [], []⟩]
    let j := (k + 2 * ctx.w) / (2 * ctx.w + 1)
    L.length ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ j ∧
      ∀ st ∈ L, st.ctx = ctx ∧ st.layerIdx = j ∧ st.substep ≤ 2 * ctx.w ∧
        st.rem ≤ 2 * ctx.w ∧ st.s ≤ ctx.m ∧ st.tail.length ≤ ctx.m ∧
        (∀ i ∈ st.tail, i < ctx.m) ∧ st.mon.length ≤ j * (2 * ctx.w) ∧
        (∀ i ∈ st.mon, i < ctx.m) := by
  intro L j
  have hdiv : k = (k / (2 * ctx.w + 1)) * (2 * ctx.w + 1) + k % (2 * ctx.w + 1) :=
    (Nat.div_add_mod' k (2 * ctx.w + 1)).symm
  have hmod_lt : k % (2 * ctx.w + 1) < 2 * ctx.w + 1 := Nat.mod_lt k (by omega)
  obtain ⟨hl, hm⟩ := layerBuildStep_iter_qr_step ctx hlenL helemL (k / (2 * ctx.w + 1))
    (layerBuildStep_iter_base ctx hlenL helemL _) (k % (2 * ctx.w + 1)) (by omega)
  rw [← hdiv] at hl hm
  have hj_eq : j = if k % (2 * ctx.w + 1) = 0 then k / (2 * ctx.w + 1)
      else k / (2 * ctx.w + 1) + 1 := by
    dsimp only [j]
    split_ifs with h0
    · have hk : k = (k / (2 * ctx.w + 1)) * (2 * ctx.w + 1) := by omega
      conv_lhs => rw [hk]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
        Nat.zero_add]
    · have h1 : k + 2 * ctx.w = (k / (2 * ctx.w + 1) + 1) * (2 * ctx.w + 1) +
          (k % (2 * ctx.w + 1) - 1) := by
        have hsub : k % (2 * ctx.w + 1) = (k % (2 * ctx.w + 1) - 1) + 1 := by omega
        conv_lhs => rw [hdiv, hsub]
        ring
      rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
        Nat.zero_add]
  refine ⟨?_, fun st hst => ?_⟩
  · rw [hj_eq]
    split_ifs with h0
    · simpa only [h0, ↓reduceIte] using hl
    · simp only [h0, ↓reduceIte] at hl
      refine hl.trans ?_
      rw [pow_succ]
      have hpow : (ctx.m + 1) ^ (k % (2 * ctx.w + 1) - 1) ≤ (ctx.m + 1) ^ (2 * ctx.w) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      calc _ ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^
              (k / (2 * ctx.w + 1)) * ((ctx.m + 1) * (2 * ctx.w + 1)) *
              (ctx.m + 1) ^ (2 * ctx.w) := Nat.mul_le_mul_left _ hpow
        _ = _ := by ring
  · obtain ⟨⟨hc, hi, hu, hrm, hs, htl, hte, _, hme⟩, hml⟩ := hm st hst
    refine ⟨hc, by rw [hi, hj_eq], by rw [hu]; split_ifs <;> omega, hrm, hs, htl, hte, ?_, hme⟩
    rw [hj_eq]
    split_ifs at hml ⊢ <;> omega

/-- Term-count upper bound for `layerPolyTagged`: at most
`((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ layers.length`. -/
theorem length_layerPolyTagged_le (m w : ℕ) (layers : List (List ℕ)) (advice : List ℤ)
    (hlenL : ∀ L ∈ layers, L.length ≤ m) (helemL : ∀ L ∈ layers, ∀ i ∈ L, i < m) :
    (layerPolyTagged m w layers advice).length ≤
      ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ layers.length := by
  let ctx : LayerBuildCtx := ⟨m, w, layers.reverse, advice.reverse⟩
  have hlenR : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m := fun L hL =>
    hlenL L (List.mem_reverse.mp hL)
  have helemR : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m := fun L hL =>
    helemL L (List.mem_reverse.mp hL)
  have hb := (layerBuildStep_iter_bounds ctx hlenR helemR (layers.length * (2 * w + 1))).1
  have hdiv : (layers.length * (2 * w + 1) + 2 * w) / (2 * w + 1) = layers.length := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  simpa [layerPolyTagged, ctx, hdiv] using hb

/-- Polynomial-time computability of one `layerBuildStep`. -/
@[fun_prop]
theorem computableInPolyTime_layerBuildStep :
    ComputableInPolyTime layerBuildStep encLayerBuildState (encList encLayerBuildState) := by
  let encP := encProd encLayerBuildState encNat
  have hrangeM : ComputableInPolyTime (fun st : LayerBuildState => List.range (st.ctx.m + 1))
      encLayerBuildState (encList encNat) :=
    ((ComputableInPolyTime.map unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (by polytime : ComputableInPolyTime (fun st : LayerBuildState => st.ctx.m + 1)
          encLayerBuildState encUnary))).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp)
  have h2w : ComputableInPolyTime (fun p : LayerBuildState × ℕ => 2 * p.1.ctx.w) encP encNat :=
    unary_to_binary.comp (by polytime)
  have hadv : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ => p.1.ctx.adviceRev.getD p.1.layerIdx 0) encP encIntBin := by
    simpa only [List.getD_eq_getElem?_getD] using
      optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin) (by polytime) (by polytime))
        (const (encOut := encIntBin) (0 : ℤ))
  have hcenter : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ => 2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0)
      encP encIntBin :=
    intBin_add.comp (ComputableInPolyTime.pair
      (intBin_mul.comp (ComputableInPolyTime.pair (const (encOut := encIntBin) (2 : ℤ))
        (intBin_natCast.comp (by polytime)))) hadv)
  have hcoeffs : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        windowCoeffs p.1.ctx.w (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2)
      encP encBits :=
    computableInPolyTime_windowCoeffs.comp
      (((by polytime : ComputableInPolyTime (fun p : LayerBuildState × ℕ => p.1.ctx.w)
        encP encUnary).prod hcenter).prod (ComputableInPolyTime.snd _ _))
  have hrangeC : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        List.range (windowCoeffs p.1.ctx.w
          (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2).length)
      encP (encList encNat) :=
    ((ComputableInPolyTime.map unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (by polytime : ComputableInPolyTime (fun p : LayerBuildState × ℕ => 2 * p.1.ctx.w + 1)
          encP encUnary))).of_enc_eq fun _ =>
      congrArg (encList encNat) (by simp [length_windowCoeffs])
  have hfilt : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        let cs := windowCoeffs p.1.ctx.w
          (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2
        (List.range cs.length).filter fun d => cs.getD d false)
      encP (encList encNat) :=
    ComputableInPolyTime.filterWithInput hrangeC
      (by have _ := hcoeffs.comp (ComputableInPolyTime.fst encP encNat); polytime)
  have hinner : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        let cs := windowCoeffs p.1.ctx.w
          (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2
        ((List.range cs.length).filter fun d => cs.getD d false).map fun d =>
          (⟨p.1.ctx, p.1.layerIdx + 1, 2 * p.1.ctx.w, d, p.2,
            p.1.ctx.layersRev.getD p.1.layerIdx [], p.1.mon⟩ : LayerBuildState))
      encP (encList encLayerBuildState) :=
    ComputableInPolyTime.mapWithInput hfilt
      (by have _ := h2w.comp (ComputableInPolyTime.fst encP encNat); polytime)
  have hbranch := ComputableInPolyTime.flatMapWithInput
    (f := fun (st : LayerBuildState) (s : ℕ) =>
      let cs := windowCoeffs st.ctx.w (2 * (st.s : ℤ) + st.ctx.adviceRev.getD st.layerIdx 0) s
      ((List.range cs.length).filter fun d => cs.getD d false).map fun d =>
        (⟨st.ctx, st.layerIdx + 1, 2 * st.ctx.w, d, s,
          st.ctx.layersRev.getD st.layerIdx [], st.mon⟩ : LayerBuildState))
    hrangeM hinner
  have hpick : ComputableInPolyTime
      (fun st : LayerBuildState =>
        if decide (st.rem = 0) then
          [(⟨st.ctx, st.layerIdx, st.substep - 1, 0, st.s, [], st.mon⟩ : LayerBuildState)]
        else
          (List.range st.tail.length).map fun idx =>
            ⟨st.ctx, st.layerIdx, st.substep - 1, st.rem - 1, st.s,
              st.tail.drop (idx + 1), st.tail.getD idx 0 :: st.mon⟩)
      encLayerBuildState (encList encLayerBuildState) := by polytime
  have hcond0 : ComputableInPolyTime (fun st : LayerBuildState => decide (st.substep = 0))
      encLayerBuildState encBool := by polytime
  exact (ComputableInPolyTime.ite hcond0 hbranch hpick).of_enc_eq fun st =>
    congrArg (encList encLayerBuildState) <| by
      cases hu : st.substep with
      | zero => simp [layerBuildStep, hu]
      | succ u => cases hr : st.rem <;> simp [layerBuildStep, hu, hr]

/-- Uniform encoded-length bound for every `LayerBuildState` reachable within the schedule. -/
theorem encLayerBuildState_iter_length_le (ctx : LayerBuildCtx) (W cCtx cCnt : ℕ)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m)
    (hcCtx : (encLayerBuildCtx ctx).length ≤ cCtx * (W + 1))
    (hcCnt : ctx.layersRev.length * (2 * ctx.w + 1) ≤ cCnt * (W + 1))
    (k : ℕ) (hk : k ≤ ctx.layersRev.length * (2 * ctx.w + 1))
    (st : LayerBuildState)
    (hst : st ∈ (fun M => M.flatMap layerBuildStep)^[k] [⟨ctx, 0, 0, 0, 0, [], []⟩]) :
    (encLayerBuildState st).length ≤ 512 * (cCtx + cCnt + 1) ^ 2 * (W + 1) ^ 2 := by
  obtain ⟨hc, hi, hu, hr, hs, htl, hte, hml, hme⟩ :=
    (layerBuildStep_iter_bounds ctx hlenL helemL k).2 st hst
  have hm_le : ctx.m ≤ (encLayerBuildCtx ctx).length := by
    have := encLayerBuildCtx_m_length_le ctx
    simpa [encUnary_apply] using this
  have hw_le : ctx.w ≤ (encLayerBuildCtx ctx).length := by
    have := encLayerBuildCtx_w_length_le ctx
    simpa [encUnary_apply] using this
  have hL_le : ctx.layersRev.length ≤ (encLayerBuildCtx ctx).length :=
    (length_le_length_encList (encList encNat) ctx.layersRev).trans
      (encLayerBuildCtx_layersRev_length_le ctx)
  have hj_le : (k + 2 * ctx.w) / (2 * ctx.w + 1) ≤ ctx.layersRev.length := by
    have hlt : k + 2 * ctx.w < (2 * ctx.w + 1) * (ctx.layersRev.length + 1) := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  have hmon_le : st.mon.length ≤ ctx.layersRev.length * (2 * ctx.w + 1) :=
    hml.trans (Nat.mul_le_mul hj_le (by omega))
  have htail_enc : (encList encNat st.tail).length ≤ ctx.m * (2 * ctx.m + 1) :=
    length_encList_le_mul encNat htl fun i hi' =>
      (length_encNat_le_self i).trans (hte i hi').le
  have hmon_enc : (encList encNat st.mon).length ≤
      (ctx.layersRev.length * (2 * ctx.w + 1)) * (2 * ctx.m + 1) :=
    length_encList_le_mul encNat hmon_le fun i hi' =>
      (length_encNat_le_self i).trans (hme i hi').le
  have h1 : (encNat st.layerIdx).length ≤ ctx.layersRev.length :=
    (length_encNat_le_self _).trans (hi.le.trans hj_le)
  have h2 : (encNat st.substep).length ≤ 2 * ctx.w := (length_encNat_le_self _).trans hu
  have h3 : (encNat st.rem).length ≤ 2 * ctx.w := (length_encNat_le_self _).trans hr
  have h4 : (encNat st.s).length ≤ ctx.m := (length_encNat_le_self _).trans hs
  have hst_len : (encLayerBuildState st).length ≤
      64 * (encLayerBuildCtx st.ctx).length + 64 * (encNat st.layerIdx).length +
      64 * (encNat st.substep).length + 64 * (encNat st.rem).length +
      64 * (encNat st.s).length + 64 * (encList encNat st.tail).length +
      64 * (encList encNat st.mon).length + 64 := by
    simp only [encLayerBuildState_apply, length_encProd]
    omega
  rw [hc] at hst_len
  set C := (cCtx + cCnt + 1) * (W + 1)
  have hC1 : (encLayerBuildCtx ctx).length ≤ C := hcCtx.trans (Nat.mul_le_mul_right _ (by omega))
  have hC2 : ctx.layersRev.length * (2 * ctx.w + 1) ≤ C :=
    hcCnt.trans (Nat.mul_le_mul_right _ (by omega))
  have hC_pos : 1 ≤ C := Nat.mul_pos (by omega) (Nat.succ_pos W)
  have hsq : C * C = (cCtx + cCnt + 1) ^ 2 * (W + 1) ^ 2 := by dsimp only [C]; ring
  nlinarith

/-- `linearPolyBox` `MultiTapeTM` certificate for `layerPolyTagged`. -/
theorem computableInO_layerPolyTagged_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dC : ℕ} {ctxFn : ι → LayerBuildCtx}
    (hctx : ComputableInOWithOutput ctxFn encIn encLayerBuildCtx
      (fun q => linearPolyBox (E q) (N q) (W q) dC)
      (fun q => linearPolyBox (E q) (N q) (W q) dC))
    (hctx_sz : (fun q => (encLayerBuildCtx (ctxFn q)).length) ≼ W)
    (hcnt_le : (fun q => (ctxFn q).layersRev.length * (2 * (ctxFn q).w + 1)) ≼ W)
    (hlenL : ∀ q, ∀ L ∈ (ctxFn q).layersRev, L.length ≤ (ctxFn q).m)
    (helemL : ∀ q, ∀ L ∈ (ctxFn q).layersRev, ∀ i ∈ L, i < (ctxFn q).m)
    (hN_bound : ∃ c, ∀ q,
      (((ctxFn q).m + 1) * (2 * (ctxFn q).w + 1) * ((ctxFn q).m + 1) ^ (2 * (ctxFn q).w)) ^
        (ctxFn q).layersRev.length ≤ c * (N q + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun q => layerPolyTagged (ctxFn q).m (ctxFn q).w
        (ctxFn q).layersRev.reverse (ctxFn q).adviceRev.reverse)
      encIn (encList (encProd encNat (encList encNat)))
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  have hcnt_poly : ComputableInPolyTime
      (fun c : LayerBuildCtx => c.layersRev.length * (2 * c.w + 1)) encLayerBuildCtx encNat := by
    have hlen : ComputableInPolyTime (fun c : LayerBuildCtx => c.layersRev.length)
        encLayerBuildCtx encNat := by polytime
    have hw : ComputableInPolyTime (fun c : LayerBuildCtx => c.w) encLayerBuildCtx encNat :=
      unary_to_binary.comp (by polytime)
    have _ := hlen
    have _ := hw
    polytime
  obtain ⟨dCnt, hcnt⟩ := computableInO_comp_polyTime_box hctx hcnt_poly hctx_sz
  have hinit_poly : ComputableInPolyTime
      (fun c : LayerBuildCtx => [(⟨c, 0, 0, 0, 0, [], []⟩ : LayerBuildState)])
      encLayerBuildCtx (encList encLayerBuildState) := by polytime
  obtain ⟨dI, hinit⟩ := computableInO_comp_polyTime_box hctx hinit_poly hctx_sz
  obtain ⟨cN, hcN⟩ := hN_bound
  have ⟨cCtx, hcCtx⟩ := hctx_sz
  have ⟨cCnt, hcCnt⟩ := hcnt_le
  let W2 : ι → ℕ := fun q => (W q + 1) ^ 2
  have hW_le : ∀ q, W q ≤ W2 q := fun q => by dsimp only [W2]; nlinarith
  have hcnt2 := hcnt.weaken
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
  have hinit2 := hinit.weaken
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW_le q) le_rfl)
  obtain ⟨dIt, hiter⟩ := computableInO_iterFlatMap_box hcnt2 hinit2
    computableInPolyTime_layerBuildStep (hcnt_le.trans (BigOLe.of_le hW_le))
    ⟨max cN (512 * (cCtx + cCnt + 1) ^ 2), fun q k hk => by
      have hb := layerBuildStep_iter_bounds (ctxFn q) (hlenL q) (helemL q) k
      have hj_le : (k + 2 * (ctxFn q).w) / (2 * (ctxFn q).w + 1) ≤ (ctxFn q).layersRev.length := by
        have hlt : k + 2 * (ctxFn q).w <
            (2 * (ctxFn q).w + 1) * ((ctxFn q).layersRev.length + 1) := by
          nlinarith
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
      have hbase_pos : 0 < ((ctxFn q).m + 1) * (2 * (ctxFn q).w + 1) *
          ((ctxFn q).m + 1) ^ (2 * (ctxFn q).w) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          (Nat.pow_pos (Nat.succ_pos _))
      have hpow := Nat.pow_le_pow_right hbase_pos hj_le
      refine ⟨hb.1.trans (hpow.trans ((hcN q).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _)))), fun st hst => ?_⟩
      exact (encLayerBuildState_iter_length_le (ctxFn q) (W q) cCtx cCnt (hlenL q) (helemL q)
        (hcCtx q) (hcCnt q) k hk st hst).trans
        (Nat.mul_le_mul (le_max_right _ _) (Nat.le_succ _))⟩
  have hproj : ComputableInPolyTime (fun st : LayerBuildState => (st.s, st.mon))
      encLayerBuildState (encProd encNat (encList encNat)) := by polytime
  obtain ⟨dM, hmap⟩ := computableInO_streamMap_box hiter hproj
    ⟨cN, fun q => by
      have hb := (layerBuildStep_iter_bounds (ctxFn q) (hlenL q) (helemL q)
        ((ctxFn q).layersRev.length * (2 * (ctxFn q).w + 1))).1
      have hdiv : ((ctxFn q).layersRev.length * (2 * (ctxFn q).w + 1) + 2 * (ctxFn q).w) /
          (2 * (ctxFn q).w + 1) = (ctxFn q).layersRev.length := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
      rw [hdiv] at hb
      exact hb.trans (hcN q)⟩
    ⟨512 * (cCtx + cCnt + 1) ^ 2, fun q st hst =>
      (encLayerBuildState_iter_length_le (ctxFn q) (W q) cCtx cCnt (hlenL q) (helemL q)
        (hcCtx q) (hcCnt q) _ le_rfl st hst).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have hcoll : (fun q => linearPolyBox (E q) (N q) (W2 q) dM) ≼
      fun q => linearPolyBox (E q) (N q) (W q) (2 * dM) :=
    BigOLe.linearPolyBox_of_pow_width BigOLe.linearPolyBox_base (BigOLe.refl N)
      (BigOLe.refl W2) le_rfl
  refine ⟨2 * dM, (hmap.weaken hcoll hcoll).of_enc_eq fun q => ?_⟩
  simp only [layerPolyTagged, List.reverse_reverse, List.length_reverse]

end Cslib.Circuits.Boolean.ChenTalWang
