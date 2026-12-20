/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.Web.FrechetGadgets
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Orthogonal Vectors to Discrete Fréchet Distance (`OV → DiscreteFréchet2D`)

This module completes the conditional subquadratic lower bound from Orthogonal Vectors
(`Cslib.Complexity.OV`) to 2D Euclidean discrete Fréchet distance (`DiscreteFrechet2D`), using an
original 14-point integer-lattice curve layout inspired by [Bringmann2014] and building on the
definitions, DP equivalence, and completeness theorem in
`CslibFrontier.Computability.Complexity.FineGrained.Web.FrechetGadgets`.

## Soundness via `IsChain` Reachability Barrier

On any nonempty non-orthogonal instance `p ∉ OV`, we lift `ovToFrechet p` to structurally tagged
curves `tagCurveP p` and `tagCurveQ p` and establish an inductive `IsChain` barrier `SafePos`:

* Entry through `gateIn` forces an odd-indexed `Q`-block (`c % 2 = 1`), placing `wA_0` in parity
  `(r + c) % 2 = 1`.
* Non-matching steps across `(A_r, wB_{c+1})` preserve `(r + c) % 2 = 1` at every `wA_r`.
* Inside any `(A_r, B_c)`, coordinate separators (`ptSA`/`ptSB`) and bit points (`aPt`/`bPt`) force
  strict parity lockstep (`k % 2 = l % 2`), so only diagonal `(1, 1)` steps are valid;
  non-orthogonality provides a colliding index `t < d` where `(ptAT, ptBT)` blocks the main
  diagonal before reaching `(2*d, 2*d)`.
* Consequently `wA_N` (with `N = 2 * |A|` even) can only sit inside an odd block (`c % 2 = 1`, tag
  `tagB1`), making the exit gate `gateOut` (compatible only with `tagB0`) unreachable.

## Scope and Hypothesis Status

This is an original 14-point integer-lattice formalization motivated by [Bringmann2014] rather than
a verbatim reproduction of that paper's continuous coordinate construction. Fixed-width `SETH` is
refuted on native machines in this repository (`Cslib.Complexity.CountingNativeEndpoint.not_SETH`),
while moderate-dimension `Cslib.Complexity.OVH` remains open. We state unconditional algorithmic
transfers and conditional lower bounds under `OVH`.

## Main results

* `Cslib.Complexity.FrechetReduction.ovToFrechet_soundness`,
  `Cslib.Complexity.FrechetReduction.ovToFrechet_iff`,
  `Cslib.Complexity.FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff`,
  `Cslib.Complexity.FrechetReduction.ovToFrechet_dp_iff`: exact equivalence of `ovToFrechet`.
* `Cslib.Complexity.FrechetReduction.ovToFrechet_fst_length_le`,
  `Cslib.Complexity.FrechetReduction.ovToFrechet_snd_length_le`,
  `Cslib.Complexity.FrechetReduction.length_encFrechetInstance_ovToFrechet_le`: linear size bounds.
* `Cslib.Complexity.OV.exists_computableInO_ovToFrechet`: `O((N + 1) * (d + 1) ^ E)` time and
  charged workspace bound on `MultiTapeTM`.
* `Cslib.Complexity.DecidableInTimeO.decidableInTimeO_OV_of_discreteFrechet2D`,
  `Cslib.Complexity.not_decidableInTimeO_discreteFrechet2D_of_OVH`,
  `Cslib.Complexity.not_decidableInTimeO_discreteFrechet2D_size_of_OVH`: unconditional transfer and
  conditional `OVH` lower bounds.
* `Cslib.Complexity.OV.exists_computesListInTime_ovToFrechet`: unified `WordRAM` lift.

## References

* [T. Eiter and H. Mannila, *Computing discrete Fréchet distance*][EiterMannila1994]
* [K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic
  algorithms unless SETH fails*][Bringmann2014]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace FrechetReduction

/-! ### 1. Soundness (`p ∉ OV → ¬ WalksUnder`) via `IsChain` Barrier -/

private inductive PTag where
  | pStart | pGateIn | pWait (r : ℕ) | pVec (r k : ℕ) | pGateOut | pEnd

private inductive QTag where
  | qWait (c : ℕ) | qTagL (c : ℕ) | qBad (c : ℕ) | qVec (c l : ℕ) | qTagR (c : ℕ)

private def tagAltAux {T : Type} (mk : ℕ → T) (sep : Point2D) (f : Bool → Point2D)
    (base : ℕ) : List Bool → List (T × Point2D)
  | [] => [(mk base, sep)]
  | b :: bs => (mk base, sep) :: (mk (base + 1), f b) :: tagAltAux mk sep f (base + 2) bs

private abbrev tagVgAAux (r base : ℕ) (u : List Bool) : List (PTag × Point2D) :=
  tagAltAux (.pVec r) ptSA aPt base u

private abbrev tagVgBInnerAux (c base : ℕ) (v : List Bool) : List (QTag × Point2D) :=
  tagAltAux (.qVec c) ptSB bPt base v

private def tagQBlock (p : OVInstance) (c : ℕ) : List (QTag × Point2D) :=
  let N := 2 * p.left.length
  let tag := tagPt (decide (c % 2 = 1))
  if N ≤ c ∧ c < N + 2 * p.right.length then
    (.qTagL c, tag) :: tagVgBInnerAux c 0 (OV.padVec (OV.dim p) (p.right.getD ((c - N) / 2) [])) ++
      [(.qTagR c, tag)]
  else
    [(.qTagL c, tag), (.qBad c, ptBad), (.qTagR c, tag)]

private def tagCurveP (p : OVInstance) : List (PTag × Point2D) :=
  [(.pStart, sP), (.pGateIn, gateIn)] ++
    ((List.range (2 * p.left.length)).flatMap fun r =>
      (.pWait r, wA) :: tagVgAAux r 0 (OV.padVec (OV.dim p) (p.left.getD (r / 2) []))) ++
    [(.pWait (2 * p.left.length), wA), (.pGateOut, gateOut), (.pEnd, sP)]

private def tagCurveQ (p : OVInstance) : List (QTag × Point2D) :=
  (.qWait 0, wB) ::
    ((List.range (4 * p.left.length + 2 * p.right.length)).flatMap fun c =>
      tagQBlock p c ++ [(.qWait (c + 1), wB)])

private theorem map_snd_tagVgAAux (r base : ℕ) (u : List Bool) :
    (tagVgAAux r base u).map Prod.snd = vgA u := by
  induction u generalizing base with
  | nil => rfl
  | cons b bs ih => simp [tagVgAAux, tagAltAux, vgA, ih]

private theorem map_snd_tagVgBInnerAux (c base : ℕ) (v : List Bool) :
    (tagVgBInnerAux c base v).map Prod.snd = vgBInner v := by
  induction v generalizing base with
  | nil => rfl
  | cons b bs ih => simp [tagVgBInnerAux, tagAltAux, vgBInner, ih]

private theorem map_snd_tagCurveP (p : OVInstance)
    (hne : (p.left.isEmpty || p.right.isEmpty) = false) :
    (tagCurveP p).map Prod.snd = (ovToFrechet p).fst := by
  rw [pBlocks_eq_fst p hne]
  simp only [tagCurveP, List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    map_snd_tagVgAAux, pBlock]

private theorem map_snd_tagCurveQ (p : OVInstance)
    (hne : (p.left.isEmpty || p.right.isEmpty) = false) :
    (tagCurveQ p).map Prod.snd = (ovToFrechet p).snd := by
  rw [qBlocks_eq_snd p hne]
  simp only [tagCurveQ, List.map_cons, List.map_flatMap, List.map_append, List.map_nil]
  congr 1
  apply List.flatMap_congr
  intro c _
  simp only [tagQBlock, qBlock]
  split_ifs <;> simp [vgB, vgBBad, map_snd_tagVgBInnerAux]

private def PWF (p : OVInstance) : PTag × Point2D → Prop
  | (.pStart, pt) => pt = sP
  | (.pGateIn, pt) => pt = gateIn
  | (.pWait r, pt) => pt = wA ∧ r ≤ 2 * p.left.length
  | (.pVec r k, pt) =>
      r < 2 * p.left.length ∧ k ≤ 2 * OV.dim p ∧
        (k % 2 = 0 → pt = ptSA) ∧
        (∀ t, k = 2 * t + 1 →
          pt = aPt ((OV.padVec (OV.dim p) (p.left.getD (r / 2) [])).getD t false))
  | (.pGateOut, pt) => pt = gateOut
  | (.pEnd, pt) => pt = sP

private def QWF (p : OVInstance) : QTag × Point2D → Prop
  | (.qWait _, pt) => pt = wB
  | (.qTagL c, pt) => pt = tagPt (decide (c % 2 = 1))
  | (.qBad _, pt) => pt = ptBad
  | (.qVec c l, pt) =>
      2 * p.left.length ≤ c ∧ c < 2 * p.left.length + 2 * p.right.length ∧ l ≤ 2 * OV.dim p ∧
        (l % 2 = 0 → pt = ptSB) ∧
        (∀ t, l = 2 * t + 1 →
          pt = bPt ((OV.padVec (OV.dim p)
            (p.right.getD ((c - 2 * p.left.length) / 2) [])).getD t false))
  | (.qTagR c, pt) => pt = tagPt (decide (c % 2 = 1))

private inductive PStep (N d : ℕ) : PTag → PTag → Prop where
  | startIn : PStep N d .pStart .pGateIn
  | inWait : PStep N d .pGateIn (.pWait 0)
  | waitVec (r : ℕ) (hr : r < N) : PStep N d (.pWait r) (.pVec r 0)
  | vecStep (r k : ℕ) (hr : r < N) (hk : k < 2 * d) : PStep N d (.pVec r k) (.pVec r (k + 1))
  | vecWait (r : ℕ) (hr : r < N) : PStep N d (.pVec r (2 * d)) (.pWait (r + 1))
  | waitOut : PStep N d (.pWait N) .pGateOut
  | outEnd : PStep N d .pGateOut .pEnd

private inductive QStep (d : ℕ) : QTag → QTag → Prop where
  | waitTagL (c : ℕ) : QStep d (.qWait c) (.qTagL c)
  | tagLBad (c : ℕ) : QStep d (.qTagL c) (.qBad c)
  | badTagR (c : ℕ) : QStep d (.qBad c) (.qTagR c)
  | tagLVec (c : ℕ) : QStep d (.qTagL c) (.qVec c 0)
  | vecStep (c l : ℕ) (hl : l < 2 * d) : QStep d (.qVec c l) (.qVec c (l + 1))
  | vecTagR (c : ℕ) : QStep d (.qVec c (2 * d)) (.qTagR c)
  | tagRWait (c : ℕ) : QStep d (.qTagR c) (.qWait (c + 1))

private theorem isChain_append_of_link {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons y ys =>
        rw [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hlink x y rfl rfl, h₂⟩
    | cons x' xs' =>
      rw [List.isChain_cons_cons] at h₁
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      exact ⟨h₁.1, ih h₁.2 fun a b ha hb => hlink a b (by simpa using ha) hb⟩

private theorem isChain_and_mem {α : Type*} {R : α → α → Prop} {P : α → Prop} {l : List α}
    (hc : l.IsChain R) (hm : ∀ x ∈ l, P x) :
    l.IsChain fun a b => P a ∧ P b ∧ R a b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [List.isChain_cons_cons] at hc ⊢
      exact ⟨⟨hm x List.mem_cons_self, hm y (List.mem_cons_of_mem x List.mem_cons_self), hc.1⟩,
        ih hc.2 fun z hz => hm z (List.mem_cons_of_mem x hz)⟩

private theorem isChain_append_of_eq {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} {a b : α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R) (hl : l₁.getLast? = some a)
    (hh : l₂.head? = some b) (hab : R a b) : (l₁ ++ l₂).IsChain R :=
  isChain_append_of_link h₁ h₂ fun _ _ hx hy => by
    rw [hl, Option.some.injEq] at hx
    rw [hh, Option.some.injEq] at hy
    exact hx ▸ hy ▸ hab

private theorem isChain_flatMap_range {α : Type*} {R : α → α → Prop} (seg : ℕ → List α)
    (hd tl : ℕ → α) :
    ∀ {n : ℕ}, (∀ i < n, (seg i).IsChain R) → (∀ i < n, (seg i).head? = some (hd i)) →
      (∀ i < n, (seg i).getLast? = some (tl i)) → (∀ i, i + 1 < n → R (tl i) (hd (i + 1))) →
      ((List.range n).flatMap seg).IsChain R ∧
        (0 < n → ((List.range n).flatMap seg).head? = some (hd 0)) ∧
        (0 < n → ((List.range n).flatMap seg).getLast? = some (tl (n - 1)))
  | 0, _, _, _, _ => ⟨by simp, fun h => by omega, fun h => by omega⟩
  | n + 1, hseg, hhd, htl, hlink => by
    obtain ⟨hc, hh, hl⟩ := isChain_flatMap_range seg hd tl (n := n)
      (fun i hi => hseg i (by omega)) (fun i hi => hhd i (by omega))
      (fun i hi => htl i (by omega)) (fun i hi => hlink i (by omega))
    have hne (i : ℕ) (hi : i < n + 1) : seg i ≠ [] := fun h => by
      have := hhd i hi
      simp [h] at this
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨?_, fun _ => ?_, fun _ => by
        rw [List.getLast?_append_of_ne_nil _ (hne n (by omega)), htl n (by omega)]
        rfl⟩
    · cases n with
      | zero => simpa using hseg 0 (by omega)
      | succ m =>
        exact isChain_append_of_eq hc (hseg (m + 1) (by omega)) (hl (by omega))
          (hhd (m + 1) (by omega)) (hlink m (by omega))
    · cases n with
      | zero => simpa using hhd 0 (by omega)
      | succ m =>
        have hneL : (List.range (m + 1)).flatMap seg ≠ [] := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          exact List.append_ne_nil_of_right_ne_nil _ (hne m (by omega))
        rw [List.head?_append_of_ne_nil _ hneL, hh (by omega)]

private theorem tagAltAux_props {T : Type} (mk : ℕ → T) (sep : Point2D) (f : Bool → Point2D)
    (base : ℕ) (u : List Bool) :
    (tagAltAux mk sep f base u).head? = some (mk base, sep) ∧
    (tagAltAux mk sep f base u).getLast? = some (mk (base + 2 * u.length), sep) ∧
    (∀ x ∈ tagAltAux mk sep f base u, ∃ k, base ≤ k ∧ k ≤ base + 2 * u.length ∧ x.1 = mk k ∧
      ((k - base) % 2 = 0 → x.2 = sep) ∧
      (∀ t, k - base = 2 * t + 1 → x.2 = f (u.getD t false))) ∧
    ((tagAltAux mk sep f base u).IsChain fun a b =>
      ∃ k, base ≤ k ∧ k < base + 2 * u.length ∧ a.1 = mk k ∧ b.1 = mk (k + 1)) := by
  induction u generalizing base with
  | nil =>
    refine ⟨rfl, rfl, fun x hx => ?_, by simp [tagAltAux]⟩
    rw [List.mem_singleton.mp hx]
    exact ⟨base, le_refl _, by simp, rfl, fun _ => rfl, fun _ h => by omega⟩
  | cons b bs ih =>
    obtain ⟨hh, hl, hm, hc⟩ := ih (base + 2)
    refine ⟨rfl, ?_, fun x hx => ?_, ?_⟩
    · simp only [tagAltAux, List.getLast?_cons_cons]
      have hne : tagAltAux mk sep f (base + 2) bs ≠ [] := by cases bs <;> simp [tagAltAux]
      rw [List.getLast?_cons_of_ne_nil hne, hl, List.length_cons,
        show base + 2 + 2 * bs.length = base + 2 * (bs.length + 1) by omega]
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨base, le_refl _, by simp, rfl, fun _ => rfl, fun _ h => by omega⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨base + 1, by omega, by simp only [List.length_cons]; omega, rfl, fun h => by omega,
            fun t ht => by
              have ht0 : t = 0 := by omega
              subst ht0
              rfl⟩
        · obtain ⟨k, hk1, hk2, h1, h2, h3⟩ := hm x hx
          refine ⟨k, by omega, by simp only [List.length_cons]; omega, h1,
            fun he => h2 (by omega), fun t ht => ?_⟩
          cases t with
          | zero => omega
          | succ t' => exact h3 t' (by omega)
    · rw [tagAltAux, List.isChain_cons_cons]
      refine ⟨⟨base, le_refl _, by simp only [List.length_cons]; omega, rfl, rfl⟩, ?_⟩
      cases htail : tagAltAux mk sep f (base + 2) bs with
      | nil => simp [htail] at hh
      | cons y ys =>
        rw [htail, List.head?_cons, Option.some.injEq] at hh
        subst hh
        rw [List.isChain_cons_cons]
        refine ⟨⟨base + 1, by omega, by simp only [List.length_cons]; omega, rfl, rfl⟩, ?_⟩
        rw [htail] at hc
        exact hc.imp fun _ _ ⟨k, hk1, hk2, h1, h2⟩ =>
          ⟨k, by omega, by simp only [List.length_cons]; omega, h1, h2⟩

private theorem isChain_cons_tagAlt {T : Type} {R : T → T → Prop} (mk : ℕ → T) (sep : Point2D)
    (f : Bool → Point2D) (u : List Bool) (hd : T × Point2D) (h0 : R hd.1 (mk 0))
    (hstep : ∀ k < 2 * u.length, R (mk k) (mk (k + 1))) :
    (hd :: tagAltAux mk sep f 0 u).IsChain fun a b => R a.1 b.1 := by
  have hbp := tagAltAux_props mk sep f 0 u
  cases ht : tagAltAux mk sep f 0 u with
  | nil =>
    have h1 := hbp.1
    rw [ht] at h1
    cases h1
  | cons y ys =>
    have hy := hbp.1
    rw [ht, List.head?_cons, Option.some.injEq] at hy
    subst hy
    rw [List.isChain_cons_cons]
    refine ⟨h0, ?_⟩
    have hch := hbp.2.2.2
    rw [ht] at hch
    exact hch.imp fun _ _ ⟨k, _, hk2, h1, h2⟩ => by
      rw [h1, h2]
      exact hstep k (by omega)

private theorem tagCurveP_mem_PWF (p : OVInstance) : ∀ x ∈ tagCurveP p, PWF p x := by
  intro x hx
  simp only [tagCurveP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | ⟨r, hr, rfl | hxr⟩) | rfl | rfl | rfl <;>
    first
    | rfl
    | exact ⟨rfl, hr.le⟩
    | exact ⟨rfl, le_refl _⟩
    | (obtain ⟨k, _, hk2, h1, h2, h3⟩ := (tagAltAux_props (PTag.pVec r) ptSA aPt 0 _).2.2.1 x hxr
       rcases x with ⟨tag, pt⟩
       rw [show tag = .pVec r k from h1]
       rw [OV.padVec_length] at hk2
       exact ⟨hr, by omega, fun he => h2 (by simpa using he), fun t ht => h3 t (by simpa using ht)⟩)

private theorem tagAltAux_ne_nil {T : Type} (mk : ℕ → T) (sep : Point2D) (f : Bool → Point2D)
    (base : ℕ) (u : List Bool) : tagAltAux mk sep f base u ≠ [] := by
  cases u <;> simp [tagAltAux]

private theorem tagCurveP_chain_wf (p : OVInstance) (hA : p.left ≠ []) :
    (tagCurveP p).IsChain (fun a b => PWF p a ∧ PWF p b ∧
      PStep (2 * p.left.length) (OV.dim p) a.1 b.1) := by
  refine isChain_and_mem ?_ (tagCurveP_mem_PWF p)
  dsimp only [tagCurveP]
  set N := 2 * p.left.length
  set d := OV.dim p
  have hN : 0 < N := by have := List.length_pos_of_ne_nil hA; omega
  obtain ⟨hmid_c, hmid_h, hmid_l⟩ := isChain_flatMap_range (R := fun a b => PStep N d a.1 b.1)
    (fun r => (.pWait r, wA) :: tagVgAAux r 0 (OV.padVec d (p.left.getD (r / 2) [])))
    (fun r => (.pWait r, wA)) (fun r => (.pVec r (2 * d), ptSA)) (n := N)
    (fun r hr => isChain_cons_tagAlt (R := PStep N d) _ _ _ _ _ (.waitVec r hr) fun k hk =>
      .vecStep r k hr (by simpa using hk))
    (fun _ _ => rfl)
    (fun r _ => by
      rw [List.getLast?_cons_of_ne_nil (tagAltAux_ne_nil _ _ _ _ _),
        (tagAltAux_props _ _ _ _ _).2.1, OV.padVec_length, Nat.zero_add])
    (fun r hr => .vecWait r (by omega))
  exact isChain_append_of_eq (a := (.pVec (N - 1) (2 * d), ptSA))
    (isChain_append_of_eq (List.isChain_cons_cons.mpr ⟨.startIn, List.isChain_singleton _⟩)
      hmid_c rfl (hmid_h hN) .inWait)
    (List.isChain_cons_cons.mpr
      ⟨.waitOut, List.isChain_cons_cons.mpr ⟨.outEnd, List.isChain_singleton _⟩⟩)
    (by simp only [List.getLast?_append, hmid_l hN, Option.some_or]) rfl
    (by convert PStep.vecWait (N := N) (d := d) (N - 1) (by omega); omega)

private theorem tagQBlock_props (p : OVInstance) (c : ℕ) :
    (tagQBlock p c).head? = some (.qTagL c, tagPt (decide (c % 2 = 1))) ∧
    (tagQBlock p c).getLast? = some (.qTagR c, tagPt (decide (c % 2 = 1))) ∧
    (∀ y ∈ tagQBlock p c, QWF p y) ∧
    (tagQBlock p c).IsChain (fun a b => QStep (OV.dim p) a.1 b.1) := by
  set d := OV.dim p
  simp only [tagQBlock]
  split_ifs with hgood
  · have hp := tagAltAux_props (QTag.qVec c) ptSB bPt 0
      (OV.padVec d (p.right.getD ((c - 2 * p.left.length) / 2) []))
    refine ⟨rfl, by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl,
      fun y hy => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (rfl | hy) | rfl
      · rfl
      · obtain ⟨l, _, hl2, h1, h2, h3⟩ := hp.2.2.1 y hy
        rcases y with ⟨tag, pt⟩
        rw [show tag = .qVec c l from h1]
        rw [OV.padVec_length] at hl2
        exact ⟨hgood.1, hgood.2, by omega, fun he => h2 (by simpa using he),
          fun t ht => h3 t (by simpa using ht)⟩
      · rfl
    · exact isChain_append_of_eq
        (isChain_cons_tagAlt (R := QStep d) _ _ _ _ _ (.tagLVec c) fun l hl =>
          .vecStep c l (by simpa using hl))
        (List.isChain_singleton _)
        (by rw [List.getLast?_cons_of_ne_nil (tagAltAux_ne_nil _ _ _ _ _),
          hp.2.1, OV.padVec_length, Nat.zero_add])
        rfl (.vecTagR c)
  · refine ⟨rfl, rfl, fun y hy => ?_, by simp [QStep.tagLBad, QStep.badTagR]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> rfl

private theorem tagCurveQ_chain_wf (p : OVInstance) (hA : p.left ≠ []) :
    (tagCurveQ p).IsChain (fun a b => QWF p a ∧ QWF p b ∧ QStep (OV.dim p) a.1 b.1) := by
  obtain ⟨hc, hh, _⟩ := isChain_flatMap_range (R := fun a b => QStep (OV.dim p) a.1 b.1)
    (fun c => tagQBlock p c ++ [(.qWait (c + 1), wB)])
    (fun c => (.qTagL c, tagPt (decide (c % 2 = 1)))) (fun c => (.qWait (c + 1), wB))
    (n := 4 * p.left.length + 2 * p.right.length)
    (fun c _ => isChain_append_of_eq (tagQBlock_props p c).2.2.2 (List.isChain_singleton _)
      (tagQBlock_props p c).2.1 rfl (.tagRWait c))
    (fun c _ => by simp only [List.head?_append, (tagQBlock_props p c).1, Option.some_or])
    (fun c _ => by simp) (fun c _ => .waitTagL (c + 1))
  refine isChain_and_mem (show (tagCurveQ p).IsChain _ from
    isChain_append_of_eq (List.isChain_singleton (QTag.qWait 0, wB)) hc rfl
      (hh (by have := List.length_pos_of_ne_nil hA; omega)) (.waitTagL 0)) fun y hy => ?_
  simp only [tagCurveQ, List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil,
    or_false] at hy
  rcases hy with rfl | ⟨c, _, hy | rfl⟩ <;> first | rfl | exact (tagQBlock_props p c).2.2.1 y hy

private def SafePos (p : OVInstance) : PTag × Point2D → QTag × Point2D → Prop
  | (.pStart, _), _ => True
  | (.pGateIn, _), (.qTagL c, _) => c % 2 = 1
  | (.pGateIn, _), (.qTagR c, _) => c % 2 = 1
  | (.pWait r, _), (.qTagL c, _) => (r + c) % 2 = 1
  | (.pWait r, _), (.qBad c, _) => (r + c) % 2 = 1
  | (.pWait r, _), (.qVec c _, _) => (r + c) % 2 = 1
  | (.pWait r, _), (.qTagR c, _) => (r + c) % 2 = 1
  | (.pVec r _, _), (.qWait c, _) => (r + c) % 2 = 0
  | (.pVec r k, _), (.qVec c l, _) =>
      (r + c) % 2 = 1 ∧ k % 2 = l % 2 ∧ k ≤ l ∧
        (k = l → ∃ t < OV.dim p, k ≤ 2 * t ∧
          (OV.padVec (OV.dim p) (p.left.getD (r / 2) [])).getD t false = true ∧
          (OV.padVec (OV.dim p)
            (p.right.getD ((c - 2 * p.left.length) / 2) [])).getD t false = true)
  | _, _ => False

private theorem exists_collision_of_not_OV {p : OVInstance} (hno : p ∉ OV)
    {r c : ℕ} (hr : r < 2 * p.left.length)
    (hc1 : 2 * p.left.length ≤ c) (hc2 : c < 2 * p.left.length + 2 * p.right.length) :
    ∃ t < OV.dim p,
      (OV.padVec (OV.dim p) (p.left.getD (r / 2) [])).getD t false = true ∧
      (OV.padVec (OV.dim p)
        (p.right.getD ((c - 2 * p.left.length) / 2) [])).getD t false = true := by
  have hi : r / 2 < p.left.length := by omega
  have hj : (c - 2 * p.left.length) / 2 < p.right.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hnot : ¬OV.Orthogonal (OV.padVec (OV.dim p) p.left[r / 2])
      (OV.padVec (OV.dim p) p.right[(c - 2 * p.left.length) / 2]) := fun ho =>
    hno ⟨p.left[r / 2], List.getElem_mem hi, p.right[(c - 2 * p.left.length) / 2],
      List.getElem_mem hj,
      (OV.orthogonal_padVec_iff (OV.length_le_dim_of_mem_left (List.getElem_mem hi))).mp ho⟩
  simp only [OV.Orthogonal, not_forall] at hnot
  obtain ⟨t, ht⟩ := hnot
  rw [not_or] at ht
  have ht1 : (OV.padVec (OV.dim p) p.left[r / 2]).getD t false = true :=
    Bool.eq_true_of_not_eq_false ht.1
  have ht2 : (OV.padVec (OV.dim p) p.right[(c - 2 * p.left.length) / 2]).getD t false = true :=
    Bool.eq_true_of_not_eq_false ht.2
  have hlt : t < OV.dim p := by
    by_contra hge
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [OV.padVec_length]; omega)] at ht1
    exact Bool.false_ne_true ht1
  exact ⟨t, hlt, ht1, ht2⟩

private theorem not_compat_pVec_tag {p : OVInstance} {r k : ℕ} {pa : Point2D}
    (ha : PWF p (.pVec r k, pa)) (par : Bool) : ¬pointDistSq pa (tagPt par) ≤ thrSq := by
  rcases Nat.even_or_odd' k with ⟨t, h0 | h1⟩
  · rw [ha.2.2.1 (by omega)]
    cases par <;> decide
  · rw [ha.2.2.2 t h1]
    cases (OV.padVec _ _).getD t false <;> cases par <;> decide

private theorem not_compat_gate_qVec {p : OVInstance} {c l : ℕ} {pb : Point2D}
    (hb : QWF p (.qVec c l, pb)) :
    ¬pointDistSq gateIn pb ≤ thrSq ∧ ¬pointDistSq gateOut pb ≤ thrSq := by
  rcases Nat.even_or_odd' l with ⟨t, h0 | h1⟩
  · rw [hb.2.2.2.1 (by omega)]
    exact ⟨by decide, by decide⟩
  · rw [hb.2.2.2.2 t h1]
    cases (OV.padVec _ _).getD t false <;> exact ⟨by decide, by decide⟩

private theorem odd_of_compat_gateIn_tag {c : ℕ}
    (hd : pointDistSq gateIn (tagPt (decide (c % 2 = 1))) ≤ thrSq) : c % 2 = 1 := by
  cases hc : decide (c % 2 = 1)
  · rw [hc] at hd
    exact absurd hd (by decide)
  · exact of_decide_eq_true hc

private theorem not_compat_gateOut_odd_tag {c : ℕ} (hc : c % 2 = 1) :
    ¬pointDistSq gateOut (tagPt (decide (c % 2 = 1))) ≤ thrSq := by
  simp only [hc, decide_true, tagPt, ↓reduceIte]
  decide

private theorem parity_eq_of_compat_pVec_qVec {p : OVInstance} {r k c l : ℕ} {pa pb : Point2D}
    (ha : PWF p (.pVec r k, pa)) (hb : QWF p (.qVec c l, pb))
    (hd : pointDistSq pa pb ≤ thrSq) : k % 2 = l % 2 := by
  rcases Nat.even_or_odd' k with ⟨t, h0 | h1⟩ <;> rcases Nat.even_or_odd' l with ⟨s, hs0 | hs1⟩
  · omega
  · rw [ha.2.2.1 (by omega), hb.2.2.2.2 s hs1] at hd
    cases hbv : (OV.padVec (OV.dim p)
        (p.right.getD ((c - 2 * p.left.length) / 2) [])).getD s false <;>
      rw [hbv] at hd <;> exact absurd hd (by decide)
  · rw [ha.2.2.2 t h1, hb.2.2.2.1 (by omega)] at hd
    cases hau : (OV.padVec (OV.dim p) (p.left.getD (r / 2) [])).getD t false <;>
      rw [hau] at hd <;> exact absurd hd (by decide)
  · omega

private theorem safePos_stepLeft {p : OVInstance} (hno : p ∉ OV)
    {a₁ a₂ : PTag × Point2D} {b : QTag × Point2D}
    (ha₂ : PWF p a₂) (hb : QWF p b) (hstep : PStep (2 * p.left.length) (OV.dim p) a₁.1 a₂.1)
    (hsafe : SafePos p a₁ b) (hd : pointDistSq a₂.2 b.2 ≤ thrSq) : SafePos p a₂ b := by
  rcases a₁ with ⟨ta₁, pa₁⟩
  rcases a₂ with ⟨ta₂, pa₂⟩
  rcases b with ⟨tb, pb⟩
  simp only at hstep hd
  cases hstep with
  | startIn =>
    rw [ha₂] at hd
    cases tb with
    | qWait _ | qBad _ =>
      rw [hb] at hd
      exact absurd hd (by decide)
    | qTagL c | qTagR c => exact odd_of_compat_gateIn_tag (hb ▸ hd)
    | qVec _ _ => exact absurd hd (not_compat_gate_qVec hb).1
  | inWait =>
    cases tb <;> simp only [SafePos] at hsafe ⊢ <;> simpa only [Nat.zero_add] using hsafe
  | waitVec r hr =>
    cases tb with
    | qWait _ => exact absurd hsafe id
    | qTagL c | qTagR c => exact absurd (hb ▸ hd) (not_compat_pVec_tag ha₂ _)
    | qBad _ =>
      rw [ha₂.2.2.1 rfl, hb] at hd
      exact absurd hd (by decide)
    | qVec c l =>
      refine ⟨hsafe, parity_eq_of_compat_pVec_qVec ha₂ hb hd, Nat.zero_le l, fun _ => ?_⟩
      obtain ⟨t, ht, h1, h2⟩ := exists_collision_of_not_OV hno hr hb.1 hb.2.1
      exact ⟨t, ht, Nat.zero_le _, h1, h2⟩
  | vecStep r k hr hk =>
    cases tb with
    | qWait _ => exact hsafe
    | qVec c l =>
      have := parity_eq_of_compat_pVec_qVec ha₂ hb hd
      have := hsafe.2.1
      omega
    | _ => exact absurd hsafe id
  | vecWait r hr =>
    rw [ha₂.1] at hd
    cases tb with
    | qWait _ =>
      rw [hb] at hd
      exact absurd hd (by decide)
    | qVec c l =>
      obtain ⟨_, _, hle, heq⟩ := hsafe
      obtain ⟨t, ht, h2, _, _⟩ := heq (by have := hb.2.2.1; omega)
      omega
    | _ => exact absurd hsafe id
  | waitOut =>
    rw [ha₂] at hd
    cases tb with
    | qTagL c | qTagR c =>
      exact absurd (hb ▸ hd) (not_compat_gateOut_odd_tag (by simp only [SafePos] at hsafe; omega))
    | qBad _ =>
      rw [hb] at hd
      exact absurd hd (by decide)
    | qVec _ _ => exact absurd hd (not_compat_gate_qVec hb).2
    | qWait _ => exact absurd hsafe id
  | outEnd => exact absurd hsafe id

private theorem safePos_stepRight {p : OVInstance} {ta : PTag} {pa : Point2D}
    {tb₁ tb₂ : QTag} {pb₁ pb₂ : Point2D}
    (ha : PWF p (ta, pa)) (hb₂ : QWF p (tb₂, pb₂)) (hstep : QStep (OV.dim p) tb₁ tb₂)
    (hsafe : SafePos p (ta, pa) (tb₁, pb₁)) (hd : pointDistSq pa pb₂ ≤ thrSq) :
    SafePos p (ta, pa) (tb₂, pb₂) := by
  cases ta with
  | pStart => trivial
  | pGateIn => cases hstep <;> simp only [SafePos] at hsafe <;>
      first | exact absurd (hb₂ ▸ ha ▸ hd) (by decide)
            | exact absurd (ha ▸ hd) (not_compat_gate_qVec hb₂).1
  | pWait r => cases hstep <;> simp only [SafePos] at hsafe ⊢ <;>
      first | exact hsafe | exact absurd (hb₂ ▸ ha.1 ▸ hd) (by decide)
  | pVec r k => cases hstep with
    | waitTagL c | vecTagR c => exact absurd (hb₂ ▸ hd) (not_compat_pVec_tag ha _)
    | vecStep c l hl =>
      have := parity_eq_of_compat_pVec_qVec ha hb₂ hd
      exact absurd hsafe.2.1 (by omega)
    | _ => exact absurd hsafe id
  | pGateOut | pEnd => exact absurd hsafe id

private theorem safePos_stepBoth {p : OVInstance} (hno : p ∉ OV)
    {ta₁ ta₂ : PTag} {pa₁ pa₂ : Point2D} {tb₁ tb₂ : QTag} {pb₁ pb₂ : Point2D}
    (ha₂ : PWF p (ta₂, pa₂)) (hb₁ : QWF p (tb₁, pb₁)) (hb₂ : QWF p (tb₂, pb₂))
    (hA : PStep (2 * p.left.length) (OV.dim p) ta₁ ta₂) (hB : QStep (OV.dim p) tb₁ tb₂)
    (hsafe : SafePos p (ta₁, pa₁) (tb₁, pb₁)) (hd : pointDistSq pa₂ pb₂ ≤ thrSq) :
    SafePos p (ta₂, pa₂) (tb₂, pb₂) := by
  cases hA with
  | startIn => exact safePos_stepLeft (a₁ := (.pStart, pa₁)) hno ha₂ hb₂ .startIn trivial hd
  | inWait =>
    cases hB <;> simp only [SafePos] at hsafe ⊢ <;>
      first | simpa only [Nat.zero_add] using hsafe | exact absurd (hb₂ ▸ ha₂.1 ▸ hd) (by decide)
  | waitVec r hr =>
    cases hB with
    | tagRWait c => simp only [SafePos] at hsafe ⊢; omega
    | tagLVec c =>
      obtain ⟨t, ht, h1, h2⟩ := exists_collision_of_not_OV hno hr hb₂.1 hb₂.2.1
      exact ⟨hsafe, rfl, le_refl 0, fun _ => ⟨t, ht, Nat.zero_le _, h1, h2⟩⟩
    | vecStep c l hl =>
      exact ⟨hsafe, parity_eq_of_compat_pVec_qVec ha₂ hb₂ hd, Nat.zero_le _, fun h => by omega⟩
    | waitTagL _ => exact absurd hsafe id
    | tagLBad _ => exact absurd (hb₂ ▸ ha₂.2.2.1 rfl ▸ hd) (by decide)
    | badTagR _ | vecTagR _ => exact absurd (hb₂ ▸ hd) (not_compat_pVec_tag ha₂ _)
  | vecStep r k hr hk =>
    cases hB with
    | waitTagL _ | vecTagR _ => exact absurd (hb₂ ▸ hd) (not_compat_pVec_tag ha₂ _)
    | vecStep c l hl =>
      obtain ⟨hparC, hparKL, hle, heq⟩ := hsafe
      refine ⟨hparC, by omega, by omega, fun hEq' => ?_⟩
      obtain ⟨t, ht, hk_le, hu, hv⟩ := heq (by omega)
      by_cases hhit : k = 2 * t
      · rw [ha₂.2.2.2 t (by omega), hb₂.2.2.2.2 t (by omega), hu, hv] at hd
        exact absurd hd (by decide)
      · exact ⟨t, ht, by omega, hu, hv⟩
    | _ => exact absurd hsafe id
  | vecWait r hr =>
    cases hB with
    | waitTagL c => simp only [SafePos] at hsafe ⊢; omega
    | vecStep c l hl =>
      obtain ⟨_, _, hle, heq⟩ := hsafe
      obtain ⟨t, ht, h2, _, _⟩ := heq (by have := hb₁.2.2.1; omega)
      omega
    | vecTagR c =>
      obtain ⟨_, _, _, heq⟩ := hsafe
      obtain ⟨t, ht, h2, _, _⟩ := heq rfl
      omega
    | _ => exact absurd hsafe id
  | waitOut =>
    cases hB with
    | tagRWait _ | tagLBad _ => exact absurd (hb₂ ▸ ha₂ ▸ hd) (by decide)
    | badTagR c | vecTagR c =>
      exact absurd (hb₂ ▸ ha₂ ▸ hd)
        (not_compat_gateOut_odd_tag (by simp only [SafePos] at hsafe; omega))
    | tagLVec _ | vecStep _ _ _ => exact absurd (ha₂ ▸ hd) (not_compat_gate_qVec hb₂).2
    | waitTagL _ => exact absurd hsafe id
  | outEnd => exact absurd hsafe id

/-- Soundness of `ovToFrechet`: when `p ∉ OV`, no discrete Fréchet walk exists within `thrSq`. -/
theorem ovToFrechet_soundness {p : OVInstance} (hno : p ∉ OV) :
    ¬WalksUnder pointDistSq (ovToFrechet p).thresholdSq
      (ovToFrechet p).fst (ovToFrechet p).snd := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · rw [ovToFrechet_of_empty hemp]
    intro hw
    cases hw
    exact absurd (by assumption) (by decide)
  · rw [not_or] at hemp
    have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
    have hthr : (ovToFrechet p).thresholdSq = thrSq := by simp [ovToFrechet, hne]
    rw [hthr, ← map_snd_tagCurveP p hne, ← map_snd_tagCurveQ p hne, walksUnder_map_iff]
    refine not_walksUnder_of_barrier (Safe := fun a b => PWF p a ∧ QWF p b ∧ SafePos p a b)
      (tagCurveP_chain_wf p hemp.1) (tagCurveQ_chain_wf p hemp.1)
      (fun _ _ _ ⟨_, ha₂, hs⟩ ⟨_, hb, hsf⟩ hd =>
        ⟨ha₂, hb, safePos_stepLeft hno ha₂ hb hs hsf hd⟩)
      (fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, hb₂, hs⟩ ⟨ha, _, hsf⟩ hd =>
        ⟨ha, hb₂, safePos_stepRight ha hb₂ hs hsf hd⟩)
      (fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, ha₂, hA⟩ ⟨hb₁, hb₂, hB⟩ ⟨_, _, hsf⟩ hd =>
        ⟨ha₂, hb₂, safePos_stepBoth hno ha₂ hb₁ hb₂ hA hB hsf hd⟩)
      (fun a b ha hb => by
        simp only [tagCurveP, List.cons_append, List.head?_cons, Option.some.injEq] at ha
        simp only [tagCurveQ, List.head?_cons, Option.some.injEq] at hb
        subst ha
        subst hb
        exact ⟨rfl, rfl, trivial⟩)
      (fun a _ ha _ h => by
        simp only [tagCurveP, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ha
        subst ha
        exact h.2.2)

/-- **Exact equivalence (`OV → Discrete Fréchet Distance`).** For every `OV` instance `p`,
`ovToFrechet p` admits a discrete Fréchet walk within `thresholdSq` iff `p ∈ OV`. -/
theorem ovToFrechet_iff (p : OVInstance) :
    WalksUnder pointDistSq (ovToFrechet p).thresholdSq (ovToFrechet p).fst (ovToFrechet p).snd ↔
      p ∈ OV :=
  ⟨fun h => by_contra fun hno => ovToFrechet_soundness hno h, ovToFrechet_completeness⟩

/-- Membership form of `ovToFrechet_iff`. -/
theorem ovToFrechet_mem_DiscreteFrechet2D_iff (p : OVInstance) :
    ovToFrechet p ∈ DiscreteFrechet2D ↔ p ∈ OV := by
  rw [mem_DiscreteFrechet2D_iff]
  exact ovToFrechet_iff p

/-- Bottom-up DP form of `ovToFrechet_iff`. -/
theorem ovToFrechet_dp_iff (p : OVInstance) :
    (∃ d, discreteFrechetDP pointDistSq (ovToFrechet p).fst (ovToFrechet p).snd = some d ∧
      d ≤ (ovToFrechet p).thresholdSq) ↔ p ∈ OV := by
  rw [discreteFrechetDP_le_iff]
  exact ovToFrechet_iff p

/-! ### 2. Linear Output-Length Bounds -/

private theorem length_encPoint2D_le {pt : Point2D}
    (hx : pt.x.natAbs ≤ 200) (hy : pt.y.natAbs ≤ 200) :
    (encPoint2D pt).length ≤ 28 := by
  have hx' : pt.x.natAbs.size ≤ 8 :=
    (Nat.size_le_size hx).trans (by decide : (200 : ℕ).size ≤ 8)
  have hy' : pt.y.natAbs.size ≤ 8 :=
    (Nat.size_le_size hy).trans (by decide : (200 : ℕ).size ≤ 8)
  enc_len [encPoint2D_apply, encPoint2DFields, length_encIntBin]

private theorem vgA_coords_le (u : List Bool) :
    ∀ pt ∈ vgA u, pt.x.natAbs ≤ 200 ∧ pt.y.natAbs ≤ 200 := by
  induction u with
  | nil =>
    intro pt h
    rw [List.mem_singleton.mp h]
    decide
  | cons b bs ih =>
    intro pt h
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · rcases List.mem_cons.mp h with rfl | h
      · cases b <;> decide
      · exact ih pt h

private theorem vgB_coords_le (v : List Bool) (par : Bool) :
    ∀ pt ∈ vgB v par, pt.x.natAbs ≤ 200 ∧ pt.y.natAbs ≤ 200 := by
  have hi : ∀ pt ∈ vgBInner v, pt.x.natAbs ≤ 200 ∧ pt.y.natAbs ≤ 200 := by
    induction v with
    | nil =>
      intro pt h
      rw [List.mem_singleton.mp h]
      decide
    | cons b bs ih =>
      intro pt h
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · rcases List.mem_cons.mp h with rfl | h
        · cases b <;> decide
        · exact ih pt h
  intro pt h
  simp only [vgB, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with (rfl | h) | rfl <;> first | (cases par <;> decide) | exact hi pt h

/-- Linear length bound on `(ovToFrechet p).fst`. -/
theorem ovToFrechet_fst_length_le (p : OVInstance) :
    (ovToFrechet p).fst.length ≤ 5 * (p.left.length + p.right.length + 1) * (OV.dim p + 1) := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · rw [ovToFrechet_of_empty hemp]
    simp only [List.length_singleton]
    nlinarith
  · rw [not_or] at hemp
    have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
    have hsum : (p.left.flatMap fun a =>
        vgA (OV.padVec (OV.dim p) a) ++ [wA] ++ vgA (OV.padVec (OV.dim p) a) ++ [wA]).length =
        p.left.length * (4 * OV.dim p + 4) := by
      rw [List.length_flatMap]
      have : (p.left.map fun a =>
          (vgA (OV.padVec (OV.dim p) a) ++ [wA] ++ vgA (OV.padVec (OV.dim p) a) ++ [wA]).length) =
          List.replicate p.left.length (4 * OV.dim p + 4) := by
        apply List.eq_replicate_iff.mpr
        refine ⟨List.length_map .., fun n hn => ?_⟩
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hn
        simp only [List.length_append, List.length_singleton, vgA_length, OV.padVec_length]
        omega
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [ovToFrechet, ite_eq_right (fun h => absurd h (by rw [hne]; exact Bool.false_ne_true))]
    dsimp only
    rw [List.length_append, List.length_append, hsum]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- Linear length bound on `(ovToFrechet p).snd`. -/
theorem ovToFrechet_snd_length_le (p : OVInstance) :
    (ovToFrechet p).snd.length ≤ 17 * (p.left.length + p.right.length + 1) * (OV.dim p + 1) := by
  by_cases hemp : p.left = [] ∨ p.right = []
  · rw [ovToFrechet_of_empty hemp]
    simp only [List.length_singleton]
    nlinarith
  · rw [not_or] at hemp
    have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
    have hbad : (List.replicate p.left.length badPair).flatten.length = p.left.length * 8 := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      rfl
    have hgood : (p.right.flatMap fun b =>
        vgB (OV.padVec (OV.dim p) b) false ++ [wB] ++
          vgB (OV.padVec (OV.dim p) b) true ++ [wB]).length =
        p.right.length * (4 * OV.dim p + 8) := by
      rw [List.length_flatMap]
      have : (p.right.map fun b =>
          (vgB (OV.padVec (OV.dim p) b) false ++ [wB] ++
            vgB (OV.padVec (OV.dim p) b) true ++ [wB]).length) =
          List.replicate p.right.length (4 * OV.dim p + 8) := by
        apply List.eq_replicate_iff.mpr
        refine ⟨List.length_map .., fun n hn => ?_⟩
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
        simp only [List.length_append, List.length_singleton, vgB_length, OV.padVec_length]
        omega
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [ovToFrechet, ite_eq_right (fun h => absurd h (by rw [hne]; exact Bool.false_ne_true))]
    dsimp only
    rw [List.length_append, List.length_append, List.length_append, hbad, hgood]
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-- Explicit linear bound on the encoded size `(encFrechetInstance (ovToFrechet p)).length`. -/
theorem length_encFrechetInstance_ovToFrechet_le (p : OVInstance) :
    (encFrechetInstance (ovToFrechet p)).length ≤
      4000 * ((p.left.length + p.right.length + 1) * (OV.dim p + 1)) := by
  have hbad_c : ∀ pt ∈ badPair, pt.x.natAbs ≤ 200 ∧ pt.y.natAbs ≤ 200 := fun pt h => by
    simp only [badPair, vgBBad, tagPt, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with (((rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl)) | rfl <;> decide
  have hcoords : ∀ pt ∈ (ovToFrechet p).fst, pt.x.natAbs ≤ 200 ∧ pt.y.natAbs ≤ 200 := by
    by_cases hemp : p.left = [] ∨ p.right = []
    · rw [ovToFrechet_of_empty hemp]
      intro pt h
      rw [List.mem_singleton.mp h]
      decide
    · rw [not_or] at hemp
      have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
      simp only [ovToFrechet, hne, Bool.false_eq_true, ↓reduceIte, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap]
      intro pt h
      rcases h with ((rfl | rfl | rfl) | ⟨a, _, ((ha | ha) | ha) | ha⟩) | rfl | rfl <;>
        first | decide | exact vgA_coords_le _ pt ha | (rw [ha]; decide)
  have hcoordsQ : ∀ pt ∈ (ovToFrechet p).snd, pt.x.natAbs ≤ 200 ∧ pt.y.natAbs ≤ 200 := by
    by_cases hemp : p.left = [] ∨ p.right = []
    · rw [ovToFrechet_of_empty hemp]
      intro pt h
      rw [List.mem_singleton.mp h]
      decide
    · rw [not_or] at hemp
      have hne : (p.left.isEmpty || p.right.isEmpty) = false := by simp [hemp.1, hemp.2]
      simp only [ovToFrechet, hne, Bool.false_eq_true, ↓reduceIte, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten, List.mem_replicate,
        List.mem_flatMap]
      intro pt h
      rcases h with ((rfl | ⟨_, ⟨_, rfl⟩, hb⟩) | ⟨b, _, ((hb | hb) | hb) | hb⟩) |
          ⟨_, ⟨_, rfl⟩, hb⟩ <;>
        first | decide | exact hbad_c pt hb | exact vgB_coords_le _ _ pt hb | (rw [hb]; decide)
  have hthr : (ovToFrechet p).thresholdSq.size = 14 := by
    have : (ovToFrechet p).thresholdSq = thrSq := by
      unfold ovToFrechet
      split_ifs <;> rfl
    rw [this]
    decide
  have hL1 := length_encList_le encPoint2D (ovToFrechet p).fst (b := 28)
    fun pt h => length_encPoint2D_le (hcoords pt h).1 (hcoords pt h).2
  have hL2 := length_encList_le encPoint2D (ovToFrechet p).snd (b := 28)
    fun pt h => length_encPoint2D_le (hcoordsQ pt h).1 (hcoordsQ pt h).2
  have h1 := ovToFrechet_fst_length_le p
  have h2 := ovToFrechet_snd_length_le p
  rw [length_encFrechetInstance_eq, hthr]
  nlinarith

/-! ### 3. `MultiTapeTM` Time Bound, `OVH` Hardness, and `WordRAM` Lift -/

private theorem encList_vgA (u : List Bool) :
    encList encPoint2D (vgA u) =
      (u.flatMap fun b => encList encPoint2D [ptSA, aPt b]) ++ encList encPoint2D [ptSA] := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    rw [vgA, show ptSA :: aPt b :: vgA bs = [ptSA, aPt b] ++ vgA bs from rfl,
      encList_append, ih, List.flatMap_cons, List.append_assoc]

private theorem encList_vgBInner (v : List Bool) :
    encList encPoint2D (vgBInner v) =
      (v.flatMap fun b => encList encPoint2D [ptSB, bPt b]) ++ encList encPoint2D [ptSB] := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    rw [vgBInner, show ptSB :: bPt b :: vgBInner bs = [ptSB, bPt b] ++ vgBInner bs from rfl,
      encList_append, ih, List.flatMap_cons, List.append_assoc]

private theorem computableInPolyTime_encAlt (sep pt0 pt1 : Point2D) :
    ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        ((OV.padVec q.1 q.2).flatMap fun b =>
          encList encPoint2D [sep, if b then pt1 else pt0]) ++ encList encPoint2D [sep])
      (encProd encUnary (encDelimited encBits)) encBits := by
  have hd : ComputableInPolyTime (fun q : ℕ × List Bool => q.1)
      (encProd encUnary (encDelimited encBits)) encUnary := by polytime
  have hu := OV.computableInPolyTime_undelimitSnd encUnary
  have hpad : ComputableInPolyTime (fun q : ℕ × List Bool => OV.padVec q.1 q.2)
      (encProd encUnary (encDelimited encBits)) encBits :=
    OV.computableInPolyTime_padVec.comp (hd.prod hu)
  have hcore := (OV.computableInPolyTime_mapBitsConst
    (encList encPoint2D [sep, pt0]) (encList encPoint2D [sep, pt1])).comp hpad
  have hcat : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        ((OV.padVec q.1 q.2).flatMap fun b =>
          if b then encList encPoint2D [sep, pt1] else encList encPoint2D [sep, pt0]) ++
          encList encPoint2D [sep])
      (encProd encUnary (encDelimited encBits)) encBits := by polytime
  convert hcat using 1
  funext ⟨d, u⟩
  congr 1
  apply List.flatMap_congr
  intro b _
  cases b <;> rfl

private theorem computableInPolyTime_emitA :
    ComputableInPolyTime
      (fun q : ℕ × List Bool => encList encPoint2D
        (vgA (OV.padVec q.1 q.2) ++ [wA] ++ vgA (OV.padVec q.1 q.2) ++ [wA]))
      (encProd encUnary (encDelimited encBits)) encBits := by
  have hvgA : ComputableInPolyTime
      (fun q : ℕ × List Bool => encList encPoint2D (vgA (OV.padVec q.1 q.2)))
      (encProd encUnary (encDelimited encBits)) encBits := by
    convert computableInPolyTime_encAlt ptSA ptAF ptAT using 1
    funext ⟨d, u⟩
    rw [encList_vgA]
    rfl
  have hcat : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        encList encPoint2D (vgA (OV.padVec q.1 q.2)) ++ encList encPoint2D [wA] ++
          encList encPoint2D (vgA (OV.padVec q.1 q.2)) ++ encList encPoint2D [wA])
      (encProd encUnary (encDelimited encBits)) encBits := by polytime
  convert hcat using 1
  funext ⟨d, u⟩
  simp only [encList_append, List.append_assoc]

private theorem computableInPolyTime_emitB :
    ComputableInPolyTime
      (fun q : ℕ × List Bool => encList encPoint2D
        (vgB (OV.padVec q.1 q.2) false ++ [wB] ++ vgB (OV.padVec q.1 q.2) true ++ [wB]))
      (encProd encUnary (encDelimited encBits)) encBits := by
  have hinner : ComputableInPolyTime
      (fun q : ℕ × List Bool => encList encPoint2D (vgBInner (OV.padVec q.1 q.2)))
      (encProd encUnary (encDelimited encBits)) encBits := by
    convert computableInPolyTime_encAlt ptSB ptBF ptBT using 1
    funext ⟨d, v⟩
    rw [encList_vgBInner]
    rfl
  have hcat : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        encList encPoint2D [tagB0] ++ encList encPoint2D (vgBInner (OV.padVec q.1 q.2)) ++
          encList encPoint2D [tagB0, wB] ++ encList encPoint2D [tagB1] ++
          encList encPoint2D (vgBInner (OV.padVec q.1 q.2)) ++ encList encPoint2D [tagB1, wB])
      (encProd encUnary (encDelimited encBits)) encBits := by polytime
  convert hcat using 1
  funext ⟨d, v⟩
  simp only [vgB, tagPt, Bool.false_eq_true, ↓reduceIte, encList_append, List.append_assoc]
  rfl

private theorem computableInO_constBits (w : List Bool) :
    ComputableInOWithOutput (fun _ : OVInstance => w) encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ 1)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ 1) :=
  (ComputableInOWithOutput.const (encMid := encBits) w).mono 8
    (fun p => by have := OV.length_encOV_le_polyDim p (by omega : 1 ≤ 1); omega)
    (fun p => by have := OV.length_encOV_le_polyDim p (by omega : 1 ≤ 1); omega)

private theorem exists_computableInO_ovFrechetFst :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => encList encPoint2D
        ([sP, gateIn, wA] ++
          p.left.flatMap (fun a => vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
            vgA (OV.padVec (OV.dim p) a) ++ [wA]) ++ [gateOut, sP]))
      encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Em, hmid⟩ := OV.exists_computableInO_streamOV (side := fun p => p.left)
    (fun _ => by omega)
    (fun p => listMax_le fun v hv =>
      le_listMax (f := List.length) (List.mem_append_left p.right hv))
    encOV_left_inO computableInPolyTime_emitA
  refine ⟨_, (OV.computableInO_bitsAppend_polyDim
    (OV.computableInO_bitsAppend_polyDim
      (computableInO_constBits (encList encPoint2D [sP, gateIn, wA])) hmid)
    (computableInO_constBits (encList encPoint2D [gateOut, sP]))).of_enc_eq (encC := encBits)
    fun p => by simp only [encBits_apply, encList_append, encList_flatMap]⟩

private theorem exists_computableInO_ovFrechetSnd :
    ∃ E : ℕ, ComputableInOWithOutput
      (fun p : OVInstance => encList encPoint2D
        ([wB] ++ (List.replicate p.left.length badPair).flatten ++
          p.right.flatMap (fun b => vgB (OV.padVec (OV.dim p) b) false ++ [wB] ++
            vgB (OV.padVec (OV.dim p) b) true ++ [wB]) ++
          (List.replicate p.left.length badPair).flatten))
      encOV encBits
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨Eb, hbad⟩ := OV.exists_computableInO_repBlock (K := 1) (fun _ => by omega)
    OV.computableInO_lenA
    (by polytime : ComputableInPolyTime (fun _ : ℕ => encList encPoint2D badPair) encUnary encBits)
  obtain ⟨Eg, hgood⟩ := OV.exists_computableInO_streamOV (side := fun p => p.right)
    (fun _ => by omega)
    (fun p => listMax_le fun v hv =>
      le_listMax (f := List.length) (List.mem_append_right p.left hv))
    encOV_right_inO computableInPolyTime_emitB
  have hall := OV.computableInO_bitsAppend_polyDim
    (OV.computableInO_bitsAppend_polyDim
      (OV.computableInO_bitsAppend_polyDim (computableInO_constBits (encList encPoint2D [wB])) hbad)
      hgood) hbad
  refine ⟨_, hall.of_enc_eq (encC := encBits) fun p => by
    simp only [encBits_apply, encList_append, encList_flatten_replicate, encList_flatMap]⟩

end FrechetReduction

/-- **`MultiTapeTM` time and space bound for `ovToFrechet`.** `ovToFrechet` is computable in
`ComputableInOWithOutput` time and charged workspace
`O((|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E)`. -/
theorem OV.exists_computableInO_ovToFrechet :
    ∃ E : ℕ, ComputableInOWithOutput FrechetReduction.ovToFrechet encOV encFrechetInstance
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E)
      (fun p => (p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) := by
  obtain ⟨E1, hfst⟩ := FrechetReduction.exists_computableInO_ovFrechetFst
  obtain ⟨E2, hsnd⟩ := FrechetReduction.exists_computableInO_ovFrechetSnd
  have hbody := hfst.prod
    (hsnd.prod (ComputableInOWithOutput.const (encMid := encNat) FrechetReduction.thrSq))
  have hcomb := OV.computableInO_isEmpty.ite
    (ComputableInOWithOutput.const (encMid := encProd encBits (encProd encBits encNat))
      (encList encPoint2D [⟨0, 0⟩], (encList encPoint2D [⟨200, 0⟩], FrechetReduction.thrSq)))
    hbody
  have henc_eq (p : OVInstance) :
      encFrechetInstance (FrechetReduction.ovToFrechet p) =
        encProd encBits (encProd encBits encNat)
          (if p.left.isEmpty || p.right.isEmpty then
            (encList encPoint2D [⟨0, 0⟩], (encList encPoint2D [⟨200, 0⟩], FrechetReduction.thrSq))
           else
            (encList encPoint2D
              ([FrechetReduction.sP, FrechetReduction.gateIn, FrechetReduction.wA] ++
                p.left.flatMap (fun a => FrechetReduction.vgA (OV.padVec (OV.dim p) a) ++
                  [FrechetReduction.wA] ++ FrechetReduction.vgA (OV.padVec (OV.dim p) a) ++
                  [FrechetReduction.wA]) ++ [FrechetReduction.gateOut, FrechetReduction.sP]),
             (encList encPoint2D
              ([FrechetReduction.wB] ++
                (List.replicate p.left.length FrechetReduction.badPair).flatten ++
                p.right.flatMap (fun b => FrechetReduction.vgB (OV.padVec (OV.dim p) b) false ++
                  [FrechetReduction.wB] ++ FrechetReduction.vgB (OV.padVec (OV.dim p) b) true ++
                  [FrechetReduction.wB]) ++
                (List.replicate p.left.length FrechetReduction.badPair).flatten),
              FrechetReduction.thrSq))) := by
    by_cases h : p.left.isEmpty || p.right.isEmpty <;>
      simp [h, FrechetReduction.ovToFrechet, encFrechetInstance_apply, encFrechetInstanceFields,
        encProd_apply]
  set E := max E1 E2 + 1
  refine ⟨E, (hcomb.of_enc_eq henc_eq).mono 16 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := p.left.length + p.right.length
    set d := OV.dim p
    have henc := OV.length_encOV_le_polyDim p (by omega : 1 ≤ E)
    have hE1 := Nat.mul_le_mul_left (N + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ d + 1) (by omega : E1 ≤ E))
    have hE2 := Nat.mul_le_mul_left (N + 1)
      (Nat.pow_le_pow_right (by omega : 1 ≤ d + 1) (by omega : E2 ≤ E))
    dsimp only [N, d] at henc hE1 hE2 ⊢
    split_ifs <;> omega

/-- **Unconditional subquadratic Discrete Fréchet → subquadratic `OV`.** Any `L ^ (2 - ε)`-time
decider for `DiscreteFrechet2D` yields a strongly subquadratic decider for `OV`. -/
theorem DecidableInTimeO.decidableInTimeO_OV_of_discreteFrechet2D {ε : ℝ} (hε : 0 < ε)
    (hF : DecidableInTimeO DiscreteFrechet2D encFrechetInstance fun inst =>
      ((encFrechetInstance inst).length : ℝ) ^ (2 - ε)) :
    ∃ e : ℕ, DecidableInTimeO OV encOV fun p =>
      ((p.left.length + p.right.length : ℕ) : ℝ) ^ (2 - min ε 1) * (OV.dim p + 1) ^ e := by
  obtain ⟨E, hred⟩ := OV.exists_computableInO_ovToFrechet
  exact ⟨2 * E, OV.decidableInTimeO_of_reduction
    FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff hred hε hF⟩

/-- **Conditional `OVH` hardness of 2D discrete Fréchet distance (`DiscreteFrechet2D`,
encoding-length form, original 14-point lattice layout inspired by [Bringmann2014]).** Under
moderate-dimension `OVH`, for every `ε > 0`, `DiscreteFrechet2D` is not decidable in time
`O(|encFrechetInstance inst| ^ (2 - ε))`. -/
theorem not_decidableInTimeO_discreteFrechet2D_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO DiscreteFrechet2D encFrechetInstance fun inst =>
      ((encFrechetInstance inst).length : ℝ) ^ (2 - ε) := by
  obtain ⟨E, hred⟩ := OV.exists_computableInO_ovToFrechet
  exact OV.not_decidableInTimeO_of_OVH_reduction
    FrechetReduction.ovToFrechet_mem_DiscreteFrechet2D_iff hred hOVH hε

/-- **Curve-length-parameterized `OVH` hardness of 2D discrete Fréchet distance.** Under
moderate-dimension `OVH`, for every `ε > 0`, `DiscreteFrechet2D` is not decidable in time
`O((|fst| + |snd|) ^ (2 - ε) + |encFrechetInstance inst|)`. -/
theorem not_decidableInTimeO_discreteFrechet2D_size_of_OVH (hOVH : OVH) {ε : ℝ} (hε : 0 < ε) :
    ¬DecidableInTimeO DiscreteFrechet2D encFrechetInstance fun inst =>
      ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ^ (2 - ε) +
        (encFrechetInstance inst).length :=
  DecidableInTimeO.not_decidableInTimeO_size_of_length length_fst_add_snd_le_encFrechetInstance
    (fun hε' => not_decidableInTimeO_discreteFrechet2D_of_OVH hOVH hε') hε

/-- **Word-RAM transducer lift for `OV → Discrete Fréchet Distance`.** A single fixed
`Basis.additive` word-RAM program computes the encoded reduction
`encFrechetInstance (ovToFrechet p)` as a length-prefixed bit array at logarithmic word size within
`O((|p.left| + |p.right| + 1) * (OV.dim p + 1) ^ E + |encOV p|)` instructions. -/
theorem OV.exists_computesListInTime_ovToFrechet :
    ∃ (E C k' r : ℕ) (prog : Cslib.WordRAM.Program .additive r), 0 < k' ∧
      prog.ComputesListInTime (fun _ p => (encOV p).map Bool.toNat)
        (fun p _ => C * ((p.left.length + p.right.length + 1) * (OV.dim p + 1) ^ E) +
          C * (encOV p).length + C)
        (fun p w => Cslib.WordRAM.logWidth k' (encOV p).length ≤ w)
        (fun p => (encFrechetInstance (FrechetReduction.ovToFrechet p)).map Bool.toNat) := by
  obtain ⟨E, hred⟩ := OV.exists_computableInO_ovToFrechet
  obtain ⟨C, k', r, prog, hk', hprog⟩ := OV.computesListInTime_of_reduction hred
  exact ⟨E, C, k', r, prog, hk', hprog⟩

end Cslib.Complexity
