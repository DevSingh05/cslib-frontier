/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.Web.OVCommon
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Analysis.Real.Sqrt

/-!
# Discrete Fréchet Distance and 14-Point Lattice Curve Gadgets

This module provides the foundational definitions, dynamic-programming specification, and an
original 14-point integer-lattice curve layout (inspired by [Bringmann2014]) for the
`OV → DiscreteFréchet2D` reduction in
`CslibFrontier.Computability.Complexity.FineGrained.Web.OVToFrechet`:

* 2D integer lattice points `Cslib.Complexity.Point2D`, squared Euclidean distance
  `Cslib.Complexity.pointDistSq`, and its real Euclidean `Real.sqrt` bridge,
* the discrete Fréchet coupling relation `Cslib.Complexity.WalksUnder`, the Eiter–Mannila
  recursive specification `Cslib.Complexity.discreteFrechetDist`, and an executable bottom-up
  dynamic-programming specification `Cslib.Complexity.discreteFrechetDP` proved equal to
  `discreteFrechetDist` (no running-time bound is claimed for this specification),
* the generic `IsChain` reachability barrier `Cslib.Complexity.not_walksUnder_of_barrier`,
* the decision problem `Cslib.Complexity.DiscreteFrechet2D` and binary structure encoding
  `Cslib.Complexity.encFrechetInstance`,
* the 14-point integer-lattice reduction `Cslib.Complexity.FrechetReduction.ovToFrechet`, indexed
  block decompositions `pBlocks_eq_fst` and `qBlocks_eq_snd`, and the completeness theorem
  `Cslib.Complexity.FrechetReduction.ovToFrechet_completeness`.

## Scope

The curve layout `ovToFrechet` is an original 14-point integer-lattice construction motivated by
[Bringmann2014] rather than a verbatim reproduction of that paper's Euclidean coordinates.

## References

* [T. Eiter and H. Mannila, *Computing discrete Fréchet distance*][EiterMannila1994]
* [K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic
  algorithms unless SETH fails*][Bringmann2014]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### 1. 2D Discrete Fréchet Distance: Coupling, Recurrence, and Bottom-Up DP -/

/-- A 2D integer lattice point. -/
@[ext]
structure Point2D where
  /-- Horizontal coordinate. -/
  x : ℤ
  /-- Vertical coordinate. -/
  y : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- Squared Euclidean distance between two 2D integer points. -/
@[expose] def pointDistSq (p q : Point2D) : ℕ :=
  (p.x - q.x).natAbs ^ 2 + (p.y - q.y).natAbs ^ 2

/-- Squared distance from a point to itself is zero. -/
@[simp]
theorem pointDistSq_self (p : Point2D) : pointDistSq p p = 0 := by
  simp [pointDistSq]

/-- Cast `pointDistSq` to the real squared Euclidean distance. -/
theorem pointDistSq_coe_real (p q : Point2D) :
    (pointDistSq p q : ℝ) = ((p.x : ℝ) - (q.x : ℝ)) ^ 2 + ((p.y : ℝ) - (q.y : ℝ)) ^ 2 := by
  have hsq : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    have h1 : (((z.natAbs : ℤ) ^ 2 : ℤ) : ℝ) = (((z ^ 2 : ℤ)) : ℝ) :=
      congrArg Int.cast (Int.natAbs_sq z)
    simpa only [Int.cast_pow, Int.cast_natCast] using h1
  simp only [pointDistSq, Nat.cast_add, Nat.cast_pow, hsq, Int.cast_sub]

/-- An order-preserving surjective coupling (discrete Fréchet walk) between two nonempty curves
whose every matched pair has distance at most `thr`. -/
inductive WalksUnder {α β : Type*} (dist : α → β → ℕ) (thr : ℕ) : List α → List β → Prop where
  | single {a : α} {b : β} (h : dist a b ≤ thr) : WalksUnder dist thr [a] [b]
  | stepLeft {a₁ a₂ : α} {as : List α} {b : β} {bs : List β}
      (h : dist a₁ b ≤ thr) (rest : WalksUnder dist thr (a₂ :: as) (b :: bs)) :
      WalksUnder dist thr (a₁ :: a₂ :: as) (b :: bs)
  | stepRight {a : α} {as : List α} {b₁ b₂ : β} {bs : List β}
      (h : dist a b₁ ≤ thr) (rest : WalksUnder dist thr (a :: as) (b₂ :: bs)) :
      WalksUnder dist thr (a :: as) (b₁ :: b₂ :: bs)
  | stepBoth {a₁ a₂ : α} {as : List α} {b₁ b₂ : β} {bs : List β}
      (h : dist a₁ b₁ ≤ thr) (rest : WalksUnder dist thr (a₂ :: as) (b₂ :: bs)) :
      WalksUnder dist thr (a₁ :: a₂ :: as) (b₁ :: b₂ :: bs)

/-- Empty curves admit no discrete Fréchet walk. -/
@[simp]
theorem not_walksUnder_nil_left {α β : Type*} (dist : α → β → ℕ) (thr : ℕ) (ys : List β) :
    ¬WalksUnder dist thr [] ys := fun h => nomatch h

/-- Empty curves admit no discrete Fréchet walk. -/
@[simp]
theorem not_walksUnder_nil_right {α β : Type*} (dist : α → β → ℕ) (thr : ℕ) (xs : List α) :
    ¬WalksUnder dist thr xs [] := fun h => nomatch h

/-- Any valid discrete Fréchet walk respects the threshold at the starting endpoints. -/
theorem WalksUnder.head_dist {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {a : α} {as : List α} {b : β} {bs : List β}
    (h : WalksUnder dist thr (a :: as) (b :: bs)) : dist a b ≤ thr := by
  cases h <;> assumption

/-- Pull back a `WalksUnder` coupling along projections `f` and `g`. -/
theorem walksUnder_map_iff {α α' β β' : Type*} (dist : α' → β' → ℕ) (thr : ℕ)
    (f : α → α') (g : β → β') (xs : List α) (ys : List β) :
    WalksUnder dist thr (xs.map f) (ys.map g) ↔
      WalksUnder (fun a b => dist (f a) (g b)) thr xs ys := by
  constructor
  · intro h
    generalize hx : xs.map f = xs' at h
    generalize hy : ys.map g = ys' at h
    induction h generalizing xs ys with
    | single hd =>
      rcases xs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> rcases ys with _ | ⟨b, _ | ⟨_, _⟩⟩ <;>
        cases hx <;> cases hy
      exact .single hd
    | stepLeft hd _ ih =>
      rcases xs with _ | ⟨a₁, _ | ⟨a₂, as⟩⟩ <;> rcases ys with _ | ⟨b, bs⟩ <;>
        cases hx <;> cases hy
      exact .stepLeft hd (ih (a₂ :: as) (b :: bs) rfl rfl)
    | stepRight hd _ ih =>
      rcases xs with _ | ⟨a, as⟩ <;> rcases ys with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩ <;>
        cases hx <;> cases hy
      exact .stepRight hd (ih (a :: as) (b₂ :: bs) rfl rfl)
    | stepBoth hd _ ih =>
      rcases xs with _ | ⟨a₁, _ | ⟨a₂, as⟩⟩ <;> rcases ys with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩ <;>
        cases hx <;> cases hy
      exact .stepBoth hd (ih (a₂ :: as) (b₂ :: bs) rfl rfl)
  · intro h
    induction h with
    | single hd => exact .single hd
    | stepLeft hd _ ih => exact .stepLeft hd ih
    | stepRight hd _ ih => exact .stepRight hd ih
    | stepBoth hd _ ih => exact .stepBoth hd ih

/-- Generic reachability barrier ruling out `WalksUnder` along chained curves. -/
theorem not_walksUnder_of_barrier {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {AdjA : α → α → Prop} {AdjB : β → β → Prop} {Safe : α → β → Prop}
    {xs : List α} {ys : List β}
    (hA : xs.IsChain AdjA) (hB : ys.IsChain AdjB)
    (hL : ∀ a₁ a₂ b, AdjA a₁ a₂ → Safe a₁ b → dist a₂ b ≤ thr → Safe a₂ b)
    (hR : ∀ a b₁ b₂, AdjB b₁ b₂ → Safe a b₁ → dist a b₂ ≤ thr → Safe a b₂)
    (hBStep : ∀ a₁ a₂ b₁ b₂, AdjA a₁ a₂ → AdjB b₁ b₂ → Safe a₁ b₁ → dist a₂ b₂ ≤ thr →
      Safe a₂ b₂)
    (hInit : ∀ a b, xs.head? = some a → ys.head? = some b → Safe a b)
    (hEnd : ∀ a b, xs.getLast? = some a → ys.getLast? = some b → ¬Safe a b) :
    ¬WalksUnder dist thr xs ys := by
  intro hw
  have hpres : ∀ {xs ys}, WalksUnder dist thr xs ys → xs.IsChain AdjA → ys.IsChain AdjB →
      (∀ a b, xs.head? = some a → ys.head? = some b → Safe a b) →
      ∀ a b, xs.getLast? = some a → ys.getLast? = some b → Safe a b := by
    intro xs ys hw
    induction hw with
    | single _ =>
      intro _ _ h0 a b ha hb
      exact h0 a b (by simpa using ha) (by simpa using hb)
    | stepLeft _ rest ih =>
      intro hA' hB' h0
      rw [List.isChain_cons_cons] at hA'
      exact ih hA'.2 hB' fun a b ha hb => by
        simp only [List.head?_cons, Option.some.injEq] at ha hb
        subst ha
        subst hb
        exact hL _ _ _ hA'.1 (h0 _ _ rfl rfl) rest.head_dist
    | stepRight _ rest ih =>
      intro hA' hB' h0
      rw [List.isChain_cons_cons] at hB'
      exact ih hA' hB'.2 fun a b ha hb => by
        simp only [List.head?_cons, Option.some.injEq] at ha hb
        subst ha
        subst hb
        exact hR _ _ _ hB'.1 (h0 _ _ rfl rfl) rest.head_dist
    | stepBoth _ rest ih =>
      intro hA' hB' h0
      rw [List.isChain_cons_cons] at hA' hB'
      exact ih hA'.2 hB'.2 fun a b ha hb => by
        simp only [List.head?_cons, Option.some.injEq] at ha hb
        subst ha
        subst hb
        exact hBStep _ _ _ _ hA'.1 hB'.1 (h0 _ _ rfl rfl) rest.head_dist
  have hne : xs ≠ [] ∧ ys ≠ [] := by cases hw <;> simp
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne.1)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne.2)
  exact hEnd a b ha hb (hpres hw hA hB hInit a b ha hb)

/-- Eiter–Mannila recursive specification of the discrete Fréchet distance on nonempty curves. -/
@[expose] def discreteFrechetVal {α β : Type*} (dist : α → β → ℕ) :
    α → List α → β → List β → ℕ
  | a, [], b, [] => dist a b
  | a₁, a₂ :: as, b, [] => max (dist a₁ b) (discreteFrechetVal dist a₂ as b [])
  | a, [], b₁, b₂ :: bs => max (dist a b₁) (discreteFrechetVal dist a [] b₂ bs)
  | a₁, a₂ :: as, b₁, b₂ :: bs =>
      max (dist a₁ b₁)
        (min (discreteFrechetVal dist a₂ as b₁ (b₂ :: bs))
          (min (discreteFrechetVal dist a₁ (a₂ :: as) b₂ bs)
            (discreteFrechetVal dist a₂ as b₂ bs)))
termination_by _ as _ bs => as.length + bs.length

/-- Optional discrete Fréchet distance returning `none` when either curve is empty. -/
@[expose] def discreteFrechetDist {α β : Type*} (dist : α → β → ℕ) : List α → List β → Option ℕ
  | a :: as, b :: bs => some (discreteFrechetVal dist a as b bs)
  | _, _ => none

/-- Exact characterization of `discreteFrechetVal` via `WalksUnder`. -/
theorem discreteFrechetVal_le_iff {α β : Type*} (dist : α → β → ℕ) (thr : ℕ) :
    ∀ (a : α) (as : List α) (b : β) (bs : List β),
      discreteFrechetVal dist a as b bs ≤ thr ↔ WalksUnder dist thr (a :: as) (b :: bs)
  | a, [], b, [] => by
    simp only [discreteFrechetVal]
    exact ⟨.single, fun h => by cases h; assumption⟩
  | a₁, a₂ :: as, b, [] => by
    simp only [discreteFrechetVal, max_le_iff, discreteFrechetVal_le_iff dist thr a₂ as b []]
    exact ⟨fun ⟨h1, h2⟩ => .stepLeft h1 h2,
      fun h => by cases h; exact ⟨by assumption, by assumption⟩⟩
  | a, [], b₁, b₂ :: bs => by
    simp only [discreteFrechetVal, max_le_iff, discreteFrechetVal_le_iff dist thr a [] b₂ bs]
    exact ⟨fun ⟨h1, h2⟩ => .stepRight h1 h2,
      fun h => by cases h; exact ⟨by assumption, by assumption⟩⟩
  | a₁, a₂ :: as, b₁, b₂ :: bs => by
    simp only [discreteFrechetVal, max_le_iff, min_le_iff,
      discreteFrechetVal_le_iff dist thr a₂ as b₁ (b₂ :: bs),
      discreteFrechetVal_le_iff dist thr a₁ (a₂ :: as) b₂ bs,
      discreteFrechetVal_le_iff dist thr a₂ as b₂ bs]
    constructor
    · rintro ⟨hd, hL | hR | hB⟩
      · exact .stepLeft hd hL
      · exact .stepRight hd hR
      · exact .stepBoth hd hB
    · intro h
      cases h with
      | stepLeft hd hr => exact ⟨hd, Or.inl hr⟩
      | stepRight hd hr => exact ⟨hd, Or.inr (Or.inl hr)⟩
      | stepBoth hd hr => exact ⟨hd, Or.inr (Or.inr hr)⟩
termination_by _ as _ bs => as.length + bs.length

/-- Exact characterization of `discreteFrechetDist` via `WalksUnder`. -/
theorem discreteFrechetDist_le_iff {α β : Type*} (dist : α → β → ℕ) (thr : ℕ)
    (xs : List α) (ys : List β) :
    (∃ d, discreteFrechetDist dist xs ys = some d ∧ d ≤ thr) ↔ WalksUnder dist thr xs ys := by
  cases xs with
  | nil => simp [discreteFrechetDist]
  | cons a as =>
    cases ys with
    | nil => simp [discreteFrechetDist]
    | cons b bs =>
      simp only [discreteFrechetDist, Option.some.injEq, exists_eq_left',
        discreteFrechetVal_le_iff]

/-- `discreteFrechetVal` is the least threshold admitting a `WalksUnder` coupling. -/
theorem isLeast_discreteFrechetVal {α β : Type*} (dist : α → β → ℕ)
    (a : α) (as : List α) (b : β) (bs : List β) :
    IsLeast {thr : ℕ | WalksUnder dist thr (a :: as) (b :: bs)}
      (discreteFrechetVal dist a as b bs) :=
  ⟨(discreteFrechetVal_le_iff dist _ a as b bs).mp (le_refl _),
    fun _ h => (discreteFrechetVal_le_iff dist _ a as b bs).mpr h⟩

/-- Real Euclidean discrete Fréchet distance on nonempty 2D integer curves. -/
noncomputable def discreteFrechetReal (a : Point2D) (as : List Point2D)
    (b : Point2D) (bs : List Point2D) : ℝ :=
  Real.sqrt (discreteFrechetVal pointDistSq a as b bs : ℝ)

/-- Real Euclidean discrete Fréchet distance matches `WalksUnder pointDistSq` under `Real.sqrt`. -/
theorem discreteFrechetReal_le_iff (a : Point2D) (as : List Point2D)
    (b : Point2D) (bs : List Point2D) (thr : ℕ) :
    discreteFrechetReal a as b bs ≤ Real.sqrt (thr : ℝ) ↔
      WalksUnder pointDistSq thr (a :: as) (b :: bs) := by
  rw [discreteFrechetReal, Real.sqrt_le_sqrt_iff (Nat.cast_nonneg thr), Nat.cast_le,
    discreteFrechetVal_le_iff]

/-- Executable bottom-up dynamic-programming specification of discrete Fréchet distance
(returns `none` if either curve is empty; no running-time bound is proved here). -/
@[expose] def discreteFrechetDP {α β : Type*} (dist : α → β → ℕ) : List α → List β → Option ℕ
  | a :: as, b :: bs =>
      let initRow (x : α) : List ℕ :=
        (b :: bs).foldr (fun y acc =>
          match acc with
          | [] => [dist x y]
          | h :: _ => max (dist x y) h :: acc) []
      let nextRow (x : α) (below : List ℕ) : List ℕ :=
        (((b :: bs).zip below).foldr (fun (y, down) (rightRow, diagOpt) =>
          let v := match rightRow, diagOpt with
            | r :: _, some diag => max (dist x y) (min down (min r diag))
            | _, _ => max (dist x y) down
          (v :: rightRow, some down)) ([], none)).1
      ((a :: as).foldr (fun x rowOpt =>
        match rowOpt with
        | none => some (initRow x)
        | some below => some (nextRow x below)) none).bind List.head?
  | _, _ => none

private def dpValRow {α β : Type*} (dist : α → β → ℕ) (a : α) (as : List α) :
    β → List β → List ℕ
  | b, [] => [discreteFrechetVal dist a as b []]
  | b₁, b₂ :: bs => discreteFrechetVal dist a as b₁ (b₂ :: bs) :: dpValRow dist a as b₂ bs

private def dpInitRow {α β : Type*} (dist : α → β → ℕ) (x : α) (ys : List β) : List ℕ :=
  ys.foldr (fun y acc =>
    match acc with
    | [] => [dist x y]
    | h :: _ => max (dist x y) h :: acc) []

private def dpNextRowAux {α β : Type*} (dist : α → β → ℕ) (x : α) (pairs : List (β × ℕ)) :
    List ℕ × Option ℕ :=
  pairs.foldr (fun (y, down) (rightRow, diagOpt) =>
    let v := match rightRow, diagOpt with
      | r :: _, some diag => max (dist x y) (min down (min r diag))
      | _, _ => max (dist x y) down
    (v :: rightRow, some down)) ([], none)

private def dpRows {α β : Type*} (dist : α → β → ℕ) (xs : List α) (ys : List β) :
    Option (List ℕ) :=
  xs.foldr (fun x rowOpt =>
    match rowOpt with
    | none => some (dpInitRow dist x ys)
    | some below => some (dpNextRowAux dist x (ys.zip below)).1) none

private theorem dpInitRow_eq {α β : Type*} (dist : α → β → ℕ) (a : α) (b : β) (bs : List β) :
    dpInitRow dist a (b :: bs) = dpValRow dist a [] b bs := by
  induction bs generalizing b with
  | nil => simp [dpInitRow, dpValRow, discreteFrechetVal]
  | cons b₂ bs ih =>
    change (match dpInitRow dist a (b₂ :: bs) with
      | [] => [dist a b]
      | h :: _ => max (dist a b) h :: dpInitRow dist a (b₂ :: bs)) = _
    rw [ih b₂]
    cases bs <;> simp [dpValRow, discreteFrechetVal]

private theorem dpNextRowAux_eq {α β : Type*} (dist : α → β → ℕ) (a₁ a₂ : α) (as : List α)
    (b : β) (bs : List β) :
    dpNextRowAux dist a₁ ((b :: bs).zip (dpValRow dist a₂ as b bs)) =
      (dpValRow dist a₁ (a₂ :: as) b bs, some (discreteFrechetVal dist a₂ as b bs)) := by
  induction bs generalizing b with
  | nil => simp [dpNextRowAux, dpValRow, discreteFrechetVal]
  | cons b₂ bs ih =>
    have hstep := ih b₂
    simp only [dpValRow, List.zip_cons_cons, dpNextRowAux, List.foldr_cons] at hstep ⊢
    rw [hstep]
    cases bs <;> simp [dpValRow, discreteFrechetVal]

private theorem dpRows_eq {α β : Type*} (dist : α → β → ℕ) (a : α) (as : List α)
    (b : β) (bs : List β) :
    dpRows dist (a :: as) (b :: bs) = some (dpValRow dist a as b bs) := by
  induction as generalizing a with
  | nil =>
    change some (dpInitRow dist a (b :: bs)) = _
    rw [dpInitRow_eq]
  | cons a₂ as ih =>
    change (match dpRows dist (a₂ :: as) (b :: bs) with
      | none => some (dpInitRow dist a (b :: bs))
      | some below => some (dpNextRowAux dist a ((b :: bs).zip below)).1) = _
    rw [ih a₂]
    dsimp only
    rw [dpNextRowAux_eq]

/-- The executable bottom-up DP specification `discreteFrechetDP` equals `discreteFrechetDist`. -/
theorem discreteFrechetDP_eq_dist {α β : Type*} (dist : α → β → ℕ) (xs : List α) (ys : List β) :
    discreteFrechetDP dist xs ys = discreteFrechetDist dist xs ys := by
  cases xs with
  | nil => rfl
  | cons a as =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      change (dpRows dist (a :: as) (b :: bs)).bind List.head? =
        some (discreteFrechetVal dist a as b bs)
      rw [dpRows_eq]
      cases bs <;> rfl

/-- `discreteFrechetDP` decides `WalksUnder`. -/
theorem discreteFrechetDP_le_iff {α β : Type*} (dist : α → β → ℕ) (thr : ℕ)
    (xs : List α) (ys : List β) :
    (∃ d, discreteFrechetDP dist xs ys = some d ∧ d ≤ thr) ↔ WalksUnder dist thr xs ys := by
  rw [discreteFrechetDP_eq_dist]
  exact discreteFrechetDist_le_iff dist thr xs ys

/-- An instance of the 2D Euclidean discrete Fréchet distance decision problem. -/
@[ext]
structure FrechetInstance where
  /-- First polygonal curve. -/
  fst : List Point2D
  /-- Second polygonal curve. -/
  snd : List Point2D
  /-- Squared Euclidean distance threshold. -/
  thresholdSq : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The 2D Euclidean discrete Fréchet distance decision problem: `inst ∈ DiscreteFrechet2D` iff
there is a discrete Fréchet walk between `inst.fst` and `inst.snd` within squared Euclidean
distance `inst.thresholdSq`. -/
def DiscreteFrechet2D : Set FrechetInstance :=
  {inst | WalksUnder pointDistSq inst.thresholdSq inst.fst inst.snd}

/-- Membership characterization for `DiscreteFrechet2D`. -/
@[simp]
theorem mem_DiscreteFrechet2D_iff (inst : FrechetInstance) :
    inst ∈ DiscreteFrechet2D ↔ WalksUnder pointDistSq inst.thresholdSq inst.fst inst.snd :=
  Iff.rfl

/-- Canonical binary structure encoding of `Point2D` via `encIntBin`. -/
enc_structure encPoint2D : Point2D where
  x : encIntBin,
  y : encIntBin

/-- Canonical binary structure encoding of `FrechetInstance`. -/
enc_structure encFrechetInstance : FrechetInstance where
  fst : (encList encPoint2D),
  snd : (encList encPoint2D),
  thresholdSq : encNat

/-- Exact bit-length formula for `encFrechetInstance`. -/
theorem length_encFrechetInstance_eq (inst : FrechetInstance) :
    (encFrechetInstance inst).length =
      2 * (encList encPoint2D inst.fst).length +
        2 * (encList encPoint2D inst.snd).length +
        2 + inst.thresholdSq.size := by
  rw [encFrechetInstance_apply, encFrechetInstanceFields, length_encProd, length_encProd,
    length_encNat_eq_size]
  ring

/-- The combined curve length is bounded by the encoded length of `FrechetInstance`. -/
theorem length_fst_add_snd_le_encFrechetInstance (inst : FrechetInstance) :
    inst.fst.length + inst.snd.length ≤ (encFrechetInstance inst).length := by
  rw [length_encFrechetInstance_eq]
  have h1 := length_le_length_encList encPoint2D inst.fst
  have h2 := length_le_length_encList encPoint2D inst.snd
  omega

/-! ### 2. 14-Point Lattice Layout and Curve Gadgets -/

namespace FrechetReduction

/-- Shared squared Euclidean distance threshold (`δ = 100`, `δ² = 10000`). -/
@[expose] def thrSq : ℕ := 10000

/-- Start/end vertex of `P` (within `10000` of every vertex on `Q`). -/
@[expose] def sP : Point2D := ⟨0, 20⟩
/-- Entry gate of `P` (within `10000` ONLY of `tagB1`). -/
@[expose] def gateIn : Point2D := ⟨110, 165⟩
/-- Wait vertex of `P` (within `10000` of every vertex on `Q` EXCEPT `wB`). -/
@[expose] def wA : Point2D := ⟨0, 60⟩
/-- Coordinate separator on `P` (within `10000` ONLY of `wB` and `ptSB`). -/
@[expose] def ptSA : Point2D := ⟨55, -25⟩
/-- False coordinate point on `P` (within `10000` of `wB`, `ptBF`, and `ptBT`). -/
@[expose] def ptAF : Point2D := ⟨-55, -25⟩
/-- True coordinate point on `P` (within `10000` ONLY of `wB` and `ptBF`, NOT `ptBT`). -/
@[expose] def ptAT : Point2D := ⟨-75, -55⟩
/-- Exit gate of `P` (within `10000` ONLY of `tagB0`). -/
@[expose] def gateOut : Point2D := ⟨-110, 165⟩

/-- Wait vertex of `Q` (incompatible with `wA`, compatible with `ptSA`, `ptAF`, `ptAT`). -/
@[expose] def wB : Point2D := ⟨0, -60⟩
/-- Even-block tag on `Q` (compatible with `gateOut`, incompatible with `gateIn`). -/
@[expose] def tagB0 : Point2D := ⟨-50, 95⟩
/-- Odd-block tag on `Q` (compatible with `gateIn`, incompatible with `gateOut`). -/
@[expose] def tagB1 : Point2D := ⟨50, 95⟩
/-- Coordinate separator on `Q` (compatible with `ptSA`, `wA`, `sP`). -/
@[expose] def ptSB : Point2D := ⟨55, 25⟩
/-- False coordinate point on `Q` (compatible with `ptAF` and `ptAT`). -/
@[expose] def ptBF : Point2D := ⟨-55, 25⟩
/-- True coordinate point on `Q` (compatible with `ptAF`, INCOMPATIBLE with `ptAT`). -/
@[expose] def ptBT : Point2D := ⟨-35, 55⟩
/-- Interior blocker of bad blocks on `Q` (compatible with `wA` and `sP` only). -/
@[expose] def ptBad : Point2D := ⟨0, 85⟩

/-- Coordinate point on `P` for bit `b`. -/
@[expose] def aPt (b : Bool) : Point2D := if b then ptAT else ptAF

/-- Coordinate point on `Q` for bit `b`. -/
@[expose] def bPt (b : Bool) : Point2D := if b then ptBT else ptBF

/-- Block tag point on `Q` for parity bit `par`. -/
@[expose] def tagPt (par : Bool) : Point2D := if par then tagB1 else tagB0

/-- Core alternating curve for a vector `u` on `P`: `[ptSA, aPt u₀, ptSA, …, ptSA]`. -/
@[expose] def vgA : List Bool → List Point2D
  | [] => [ptSA]
  | b :: bs => ptSA :: aPt b :: vgA bs

/-- Interior alternating curve for a vector `v` on `Q`: `[ptSB, bPt v₀, ptSB, …, ptSB]`. -/
@[expose] def vgBInner : List Bool → List Point2D
  | [] => [ptSB]
  | b :: bs => ptSB :: bPt b :: vgBInner bs

/-- Tagged vector gadget on `Q` with parity `par`. -/
@[expose] def vgB (v : List Bool) (par : Bool) : List Point2D :=
  tagPt par :: vgBInner v ++ [tagPt par]

/-- Tagged bad block on `Q` with parity `par`. -/
@[expose] def vgBBad (par : Bool) : List Point2D :=
  [tagPt par, ptBad, tagPt par]

/-- Even-odd pair of bad blocks separated by `wB`. -/
@[expose] def badPair : List Point2D :=
  vgBBad false ++ [wB] ++ vgBBad true ++ [wB]

/-- Length of `vgA u`. -/
@[simp]
theorem vgA_length (u : List Bool) : (vgA u).length = 2 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons _ _ ih =>
    simp only [vgA, List.length_cons, ih]
    omega

private theorem vgBInner_length (v : List Bool) : (vgBInner v).length = 2 * v.length + 1 := by
  induction v with
  | nil => rfl
  | cons _ _ ih =>
    simp only [vgBInner, List.length_cons, ih]
    omega

/-- Length of `vgB v par`. -/
@[simp]
theorem vgB_length (v : List Bool) (par : Bool) : (vgB v par).length = 2 * v.length + 3 := by
  simp [vgB, vgBInner_length]

/-- Original 14-point integer-lattice `OV → DiscreteFrechet2D` reduction (inspired by
[Bringmann2014]). -/
@[expose] def ovToFrechet (p : OVInstance) : FrechetInstance :=
  if p.left.isEmpty || p.right.isEmpty then
    ⟨[⟨0, 0⟩], [⟨200, 0⟩], thrSq⟩
  else
    let d := OV.dim p
    let nA := p.left.length
    let P := [sP, gateIn, wA] ++
      p.left.flatMap (fun a => vgA (OV.padVec d a) ++ [wA] ++ vgA (OV.padVec d a) ++ [wA]) ++
      [gateOut, sP]
    let badSec := (List.replicate nA badPair).flatten
    let goodSec := p.right.flatMap fun b =>
      vgB (OV.padVec d b) false ++ [wB] ++ vgB (OV.padVec d b) true ++ [wB]
    let Q := [wB] ++ badSec ++ goodSec ++ badSec
    ⟨P, Q, thrSq⟩

/-- Empty-side reduction returns a fixed negative witness. -/
theorem ovToFrechet_of_empty {p : OVInstance} (h : p.left = [] ∨ p.right = []) :
    ovToFrechet p = ⟨[⟨0, 0⟩], [⟨200, 0⟩], thrSq⟩ := by
  have he : (p.left.isEmpty || p.right.isEmpty) = true := by rcases h with h | h <;> simp [h]
  simp [ovToFrechet, he]

/-- Indexed `P`-block `r` (doubled left vectors). -/
@[expose] def pBlock (p : OVInstance) (r : ℕ) : List Point2D :=
  vgA (OV.padVec (OV.dim p) (p.left.getD (r / 2) []))

/-- Indexed `Q`-block `c` (bad prefix, doubled right vectors, bad suffix). -/
@[expose] def qBlock (p : OVInstance) (c : ℕ) : List Point2D :=
  let N := 2 * p.left.length
  if N ≤ c ∧ c < N + 2 * p.right.length then
    vgB (OV.padVec (OV.dim p) (p.right.getD ((c - N) / 2) [])) (decide (c % 2 = 1))
  else
    vgBBad (decide (c % 2 = 1))

private theorem flatMap_pair_range {α β : Type*} (f : α → Bool → List β) (sep : β) (dflt : α)
    (l : List α) (base : ℕ) (hbase : base % 2 = 0) :
    (l.flatMap fun x => f x false ++ [sep] ++ f x true ++ [sep]) =
      (List.range (2 * l.length)).flatMap fun i =>
        f (l.getD (i / 2) dflt) (decide ((base + i) % 2 = 1)) ++ [sep] := by
  induction l generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_cons,
      show 2 * (xs.length + 1) = 2 + 2 * xs.length by omega,
      List.range_add, List.flatMap_append, List.flatMap_map]
    have hpre : (List.range 2).flatMap (fun i =>
        f ((x :: xs).getD (i / 2) dflt) (decide ((base + i) % 2 = 1)) ++ [sep]) =
        f x false ++ [sep] ++ f x true ++ [sep] := by
      rw [show List.range 2 = [0, 1] by rfl]
      simp [show base % 2 = 0 by omega, show (base + 1) % 2 = 1 by omega, List.append_assoc]
    rw [hpre, ih (base + 2) (by omega)]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [show (2 + i) / 2 = i / 2 + 1 by omega, show base + (2 + i) = base + 2 + i by omega]
    rfl

/-- Block decomposition of `(ovToFrechet p).fst` on nonempty instances. -/
theorem pBlocks_eq_fst (p : OVInstance)
    (hne : (p.left.isEmpty || p.right.isEmpty) = false) :
    (ovToFrechet p).fst =
      [sP, gateIn] ++
        ((List.range (2 * p.left.length)).flatMap fun r => wA :: pBlock p r) ++
        [wA, gateOut, sP] := by
  have haux : ∀ (as : List (List Bool)),
      wA :: (as.flatMap fun a => vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
        vgA (OV.padVec (OV.dim p) a) ++ [wA]) =
        ((List.range (2 * as.length)).flatMap fun r =>
          wA :: vgA (OV.padVec (OV.dim p) (as.getD (r / 2) []))) ++ [wA] := by
    intro as
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_cons,
        show 2 * (as.length + 1) = 2 + 2 * as.length by omega,
        List.range_add, List.flatMap_append, List.flatMap_map]
      have hpre : (List.range 2).flatMap
          (fun r => wA :: vgA (OV.padVec (OV.dim p) ((a :: as).getD (r / 2) []))) =
          wA :: vgA (OV.padVec (OV.dim p) a) ++ [wA] ++ vgA (OV.padVec (OV.dim p) a) := by
        rw [show List.range 2 = [0, 1] by rfl]
        simp [List.append_assoc]
      have hsuf : (List.range (2 * as.length)).flatMap
          (fun x => wA :: vgA (OV.padVec (OV.dim p) ((a :: as).getD ((2 + x) / 2) []))) =
          (List.range (2 * as.length)).flatMap
            (fun x => wA :: vgA (OV.padVec (OV.dim p) (as.getD (x / 2) []))) := by
        apply List.flatMap_congr
        intro x _
        rw [show (2 + x) / 2 = x / 2 + 1 by omega]
        rfl
      rw [hpre, hsuf, show wA :: (vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
            vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
            as.flatMap fun a => vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
              vgA (OV.padVec (OV.dim p) a) ++ [wA]) =
          (wA :: vgA (OV.padVec (OV.dim p) a) ++ [wA] ++ vgA (OV.padVec (OV.dim p) a)) ++
            (wA :: as.flatMap fun a => vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
              vgA (OV.padVec (OV.dim p) a) ++ [wA]) by simp [List.append_assoc],
        ih, ← List.append_assoc]
  simp only [ovToFrechet, hne, Bool.false_eq_true, ↓reduceIte, pBlock]
  simpa only [List.cons_append, List.nil_append, List.append_assoc] using
    congrArg (fun l => sP :: gateIn :: l ++ [gateOut, sP]) (haux p.left)

/-- Block decomposition of `(ovToFrechet p).snd` on nonempty instances. -/
theorem qBlocks_eq_snd (p : OVInstance)
    (hne : (p.left.isEmpty || p.right.isEmpty) = false) :
    (ovToFrechet p).snd =
      wB :: ((List.range (4 * p.left.length + 2 * p.right.length)).flatMap
        fun c => qBlock p c ++ [wB]) := by
  have hbad (k base : ℕ) (hb : base % 2 = 0) :
      (List.replicate k badPair).flatten =
        (List.range (2 * k)).flatMap fun i => vgBBad (decide ((base + i) % 2 = 1)) ++ [wB] := by
    have h := flatMap_pair_range (fun (_ : Unit) par => vgBBad par) wB ()
      (List.replicate k ()) base hb
    rw [List.length_replicate] at h
    simpa only [badPair, List.flatMap_replicate] using h
  have hgood := flatMap_pair_range
    (fun b par => vgB (OV.padVec (OV.dim p) b) par) wB [] p.right (2 * p.left.length) (by omega)
  simp only [ovToFrechet, hne, Bool.false_eq_true, ↓reduceIte]
  rw [show 4 * p.left.length + 2 * p.right.length =
      2 * p.left.length + 2 * p.right.length + 2 * p.left.length by omega,
    List.range_add, List.range_add, List.flatMap_append, List.flatMap_append,
    List.flatMap_map, List.flatMap_map]
  have hb1 := hbad p.left.length 0 (by omega)
  have hb2 := hbad p.left.length (2 * p.left.length + 2 * p.right.length) (by omega)
  conv_lhs =>
    arg 1
    arg 1
    arg 2
    rw [hb1]
  conv_lhs =>
    arg 1
    arg 2
    rw [hgood]
  conv_lhs =>
    arg 2
    rw [hb2]
  simp only [List.cons_append]
  congr 1
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · apply List.flatMap_congr
    intro i hi
    have := List.mem_range.mp hi
    simp only [qBlock, Nat.zero_add]
    rw [ite_eq_right (by omega)]
  · apply List.flatMap_congr
    intro i hi
    have := List.mem_range.mp hi
    simp only [qBlock]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · apply List.flatMap_congr
    intro i hi
    have := List.mem_range.mp hi
    simp only [qBlock]
    rw [ite_eq_right (by omega)]

/-! ### 3. Completeness (`p ∈ OV → WalksUnder`) -/

private theorem walksUnder_prefixRight {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {a : α} {as : List α} {ys₁ : List β} {b : β} {bs : List β}
    (hall : ∀ y ∈ ys₁, dist a y ≤ thr) (hrest : WalksUnder dist thr (a :: as) (b :: bs)) :
    WalksUnder dist thr (a :: as) (ys₁ ++ b :: bs) := by
  induction ys₁ with
  | nil => exact hrest
  | cons y ys₁ ih =>
    cases ys₁ with
    | nil => exact .stepRight (hall y List.mem_cons_self) hrest
    | cons _ _ =>
      exact .stepRight (hall y List.mem_cons_self)
        (ih fun z hz => hall z (List.mem_cons_of_mem y hz))

private theorem walksUnder_prefixLeft {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {xs₁ : List α} {a : α} {as : List α} {b : β} {bs : List β}
    (hall : ∀ x ∈ xs₁, dist x b ≤ thr) (hrest : WalksUnder dist thr (a :: as) (b :: bs)) :
    WalksUnder dist thr (xs₁ ++ a :: as) (b :: bs) := by
  induction xs₁ with
  | nil => exact hrest
  | cons x xs₁ ih =>
    cases xs₁ with
    | nil => exact .stepLeft (hall x List.mem_cons_self) hrest
    | cons _ _ =>
      exact .stepLeft (hall x List.mem_cons_self)
        (ih fun z hz => hall z (List.mem_cons_of_mem x hz))

private theorem walksUnder_suffixRight {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {a : α} {b : β} {bs : List β} (hb : dist a b ≤ thr) (hall : ∀ y ∈ bs, dist a y ≤ thr) :
    WalksUnder dist thr [a] (b :: bs) := by
  induction bs generalizing b with
  | nil => exact .single hb
  | cons b' bs ih =>
    exact .stepRight hb (ih (hall b' List.mem_cons_self)
      fun y hy => hall y (List.mem_cons_of_mem b' hy))

private theorem walksUnder_vgA_vgBInner {u v : List Bool} (hlen : u.length = v.length)
    (horth : OV.Orthogonal u v) {as : List Point2D} {b : Point2D} {bs : List Point2D}
    (hrest : WalksUnder pointDistSq thrSq (wA :: as) (b :: bs)) :
    WalksUnder pointDistSq thrSq (vgA u ++ wA :: as) (vgBInner v ++ b :: bs) := by
  induction u generalizing v with
  | nil => cases v with | nil => exact .stepBoth (by decide) hrest | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x = false ∨ y = false := by simpa [OV.Orthogonal] using horth 0
      have hd : pointDistSq (aPt x) (bPt y) ≤ thrSq := by
        cases x <;> cases y <;> simp [aPt, bPt, pointDistSq, ptAF, ptAT, ptBF, ptBT, thrSq] at hxy ⊢
      have hsub := ih (by simp at hlen; omega) fun k => by simpa [OV.Orthogonal] using horth (k + 1)
      cases xs <;> cases ys <;> exact .stepBoth (by decide) (.stepBoth hd hsub)

private theorem vgA_split_last (u : List Bool) :
    ∃ init, vgA u = init ++ [ptSA] ∧ ∀ x ∈ init, pointDistSq x wB ≤ thrSq := by
  induction u with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons b bs ih =>
    obtain ⟨init, hinit, hcompat⟩ := ih
    refine ⟨ptSA :: aPt b :: init, by simp [vgA, hinit], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · rcases List.mem_cons.mp hx with rfl | hx
      · cases b <;> decide
      · exact hcompat x hx

private theorem qBlock_compat (pt : Point2D)
    (hpt : ∀ y ∈ [tagB0, tagB1, ptSB, ptBF, ptBT, ptBad], pointDistSq pt y ≤ thrSq)
    (p : OVInstance) (c : ℕ) :
    ∀ y ∈ qBlock p c, pointDistSq pt y ≤ thrSq := by
  have hi : ∀ (v : List Bool) z, z ∈ vgBInner v → pointDistSq pt z ≤ thrSq := by
    intro v
    induction v with
    | nil =>
      intro z hz
      rw [List.mem_singleton.mp hz]
      exact hpt ptSB (by simp)
    | cons b bs ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hpt ptSB (by simp)
      · rcases List.mem_cons.mp hz with rfl | hz
        · cases b <;> exact hpt _ (by simp [bPt])
        · exact ih z hz
  unfold qBlock
  dsimp only
  split_ifs
  · intro y hy
    simp only [vgB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | hy) | rfl
    · cases decide (c % 2 = 1) <;> exact hpt _ (by simp [tagPt])
    · exact hi _ y hy
    · cases decide (c % 2 = 1) <;> exact hpt _ (by simp [tagPt])
  · intro y hy
    simp only [vgBBad, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;>
      first
      | exact hpt ptBad (by simp)
      | (cases decide (c % 2 = 1) <;> exact hpt _ (by simp [tagPt]))

private theorem qBlock_compat_wA (p : OVInstance) (c : ℕ) :
    ∀ y ∈ qBlock p c, pointDistSq wA y ≤ thrSq :=
  qBlock_compat wA (by decide) p c

private theorem qBlocks_compat_sP (p : OVInstance) (cs : List ℕ) :
    ∀ y ∈ cs.flatMap (fun c => qBlock p c ++ [wB]), pointDistSq sP y ≤ thrSq := by
  intro y hy
  obtain ⟨c, _, hyc⟩ := List.mem_flatMap.mp hy
  rcases List.mem_append.mp hyc with hyc | hyc
  · exact qBlock_compat sP (by decide) p c y hyc
  · rw [List.mem_singleton.mp hyc]
    decide

private theorem qBlock_split (p : OVInstance) (c : ℕ) :
    ∃ mid, qBlock p c = tagPt (decide (c % 2 = 1)) :: mid ++ [tagPt (decide (c % 2 = 1))] := by
  unfold qBlock
  dsimp only
  split_ifs
  · exact ⟨vgBInner _, rfl⟩
  · exact ⟨[ptBad], rfl⟩

private theorem walksUnder_skipBlock (p : OVInstance) (r : ℕ) (tag : Point2D)
    (htag : pointDistSq wA tag ≤ thrSq)
    {restP : List Point2D} {q₀ : Point2D} {restQ : List Point2D}
    (hrest : WalksUnder pointDistSq thrSq (wA :: restP) (q₀ :: restQ)) :
    WalksUnder pointDistSq thrSq (wA :: (pBlock p r ++ wA :: restP))
      (tag :: wB :: q₀ :: restQ) := by
  obtain ⟨initP, hP, hPcompat⟩ := vgA_split_last (OV.padVec (OV.dim p) (p.left.getD (r / 2) []))
  have hstep : WalksUnder pointDistSq thrSq (pBlock p r ++ wA :: restP) (wB :: q₀ :: restQ) := by
    have hP' : pBlock p r = initP ++ [ptSA] := hP
    rw [hP', List.append_assoc, List.singleton_append]
    exact walksUnder_prefixLeft hPcompat (.stepBoth (by decide) hrest)
  obtain ⟨a0, as0, ha0⟩ : ∃ a as', pBlock p r = a :: as' := by
    unfold pBlock
    cases OV.padVec (OV.dim p) (p.left.getD (r / 2) []) <;> exact ⟨ptSA, _, rfl⟩
  rw [ha0, List.cons_append] at hstep ⊢
  exact .stepBoth htag hstep

private theorem range_flatMap_shift {α : Type*} (f : ℕ → List α) (k r₀ : ℕ) :
    ((List.range (k + 1)).map (r₀ + ·)).flatMap f =
      f r₀ ++ ((List.range k).map (r₀ + 1 + ·)).flatMap f := by
  rw [show k + 1 = 1 + k by omega, List.range_add, List.map_append, List.flatMap_append]
  simp only [List.range_one, List.map_singleton, List.flatMap_singleton, Nat.add_zero, List.map_map,
    Function.comp_def, show ∀ x, r₀ + (1 + x) = r₀ + 1 + x by intro; omega]

private theorem range_flatMap_wA_cons (p : OVInstance) (k r₀ : ℕ) (rest : List Point2D) :
    ∃ t, ((List.range k).map (r₀ + ·)).flatMap (fun r => wA :: pBlock p r) ++ wA :: rest =
      wA :: t := by
  cases k with
  | zero => exact ⟨rest, rfl⟩
  | succ k' =>
    rw [range_flatMap_shift]
    exact ⟨_, rfl⟩

private theorem range_flatMap_qBlock_cons (p : OVInstance) (k c₀ : ℕ) (q₀ : Point2D)
    (rest : List Point2D) :
    ∃ q1 tQ,
      ((List.range k).map (c₀ + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++ q₀ :: rest =
        q1 :: tQ ∧
      (0 < k → q1 = tagPt (decide (c₀ % 2 = 1))) ∧ (k = 0 → q1 = q₀) := by
  cases k with
  | zero => exact ⟨q₀, rest, rfl, fun h => by omega, fun _ => rfl⟩
  | succ k' =>
    rw [range_flatMap_shift]
    obtain ⟨mid, hQ⟩ := qBlock_split p c₀
    rw [hQ]
    exact ⟨_, _, rfl, fun _ => rfl, fun h => by omega⟩

private theorem walksUnder_skipPre (p : OVInstance) (k r₀ c₀ : ℕ)
    {restP : List Point2D} {q₀ : Point2D} {restQ : List Point2D}
    (hrest : WalksUnder pointDistSq thrSq (wA :: restP) (q₀ :: restQ)) :
    WalksUnder pointDistSq thrSq
      (((List.range k).map (r₀ + ·)).flatMap (fun r => wA :: pBlock p r) ++ wA :: restP)
      (((List.range k).map (c₀ + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++ q₀ :: restQ) := by
  induction k generalizing r₀ c₀ with
  | zero => exact hrest
  | succ k ih =>
    rw [range_flatMap_shift, range_flatMap_shift]
    obtain ⟨midQ, hQ⟩ := qBlock_split p c₀
    have hQc := hQ ▸ qBlock_compat_wA p c₀
    obtain ⟨tP, htP⟩ := range_flatMap_wA_cons p k (r₀ + 1) restP
    obtain ⟨q1, tQ, hq1, _, _⟩ := range_flatMap_qBlock_cons p k (c₀ + 1) q₀ restQ
    rw [hQ]
    simp only [List.append_assoc, List.cons_append]
    refine walksUnder_prefixRight (ys₁ := tagPt (decide (c₀ % 2 = 1)) :: midQ)
      (fun y hy => hQc y (List.mem_append_left _ hy)) ?_
    rw [htP, hq1]
    exact walksUnder_skipBlock p r₀ _ (hQc _ (by simp)) (htP ▸ hq1 ▸ ih (r₀ + 1) (c₀ + 1))

private theorem walksUnder_skipPost (p : OVInstance) (k r₀ c₀ : ℕ) (tag : Point2D)
    (htag : pointDistSq wA tag ≤ thrSq)
    {restQ : List Point2D} (hrestQ : ∀ y ∈ restQ, pointDistSq sP y ≤ thrSq)
    (hlast : k = 0 → tag = tagB0) (hpar : 0 < k → (c₀ + k) % 2 = 0) :
    WalksUnder pointDistSq thrSq
      (((List.range k).map (r₀ + ·)).flatMap (fun r => wA :: pBlock p r) ++ [wA, gateOut, sP])
      (tag :: wB :: (((List.range k).map (c₀ + 1 + ·)).flatMap
        (fun c => qBlock p c ++ [wB]) ++ restQ)) := by
  induction k generalizing r₀ c₀ tag with
  | zero =>
    rw [hlast rfl]
    exact .stepLeft (by decide) (.stepLeft (by decide)
      (walksUnder_suffixRight (by decide) fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => h ▸ by decide) (hrestQ y)))
  | succ k ih =>
    rw [range_flatMap_shift, range_flatMap_shift]
    obtain ⟨midQ, hQ⟩ := qBlock_split p (c₀ + 1)
    have hQc := qBlock_compat_wA p (c₀ + 1)
    rw [hQ] at hQc ⊢
    obtain ⟨tP, htP⟩ := range_flatMap_wA_cons p k (r₀ + 1) [gateOut, sP]
    have hih := ih (r₀ + 1) (c₀ + 1) (tagPt (decide ((c₀ + 1) % 2 = 1))) (hQc _ (by simp))
      (fun hk => by subst hk; simp [tagPt, show (c₀ + 1) % 2 = 0 by have := hpar (by omega); omega])
      (fun _ => by have := hpar (by omega); omega)
    simp only [List.append_assoc, List.cons_append]
    rw [htP] at hih ⊢
    exact walksUnder_skipBlock p r₀ tag htag
      (walksUnder_prefixRight (ys₁ := tagPt (decide ((c₀ + 1) % 2 = 1)) :: midQ)
        (fun y hy => hQc y (List.mem_append_left _ hy)) hih)

private theorem qBlock_odd_good {p : OVInstance} {j : ℕ} (hj : j < p.right.length) :
    qBlock p (2 * p.left.length + 2 * j + 1) =
      tagB1 :: vgBInner (OV.padVec (OV.dim p) p.right[j]) ++ [tagB1] := by
  unfold qBlock
  dsimp only
  rw [ite_eq_left (by omega : 2 * p.left.length ≤ 2 * p.left.length + 2 * j + 1 ∧
    2 * p.left.length + 2 * j + 1 < 2 * p.left.length + 2 * p.right.length)]
  simp only [show (2 * p.left.length + 2 * j + 1) % 2 = 1 by omega, decide_true,
    show (2 * p.left.length + 2 * j + 1 - 2 * p.left.length) / 2 = j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, vgB, tagPt,
    ↓reduceIte]

private theorem vgA_eq_cons (u : List Bool) : ∃ t, vgA u = ptSA :: t := by
  cases u <;> exact ⟨_, rfl⟩

private theorem vgBInner_eq_cons (v : List Bool) : ∃ t, vgBInner v = ptSB :: t := by
  cases v <;> exact ⟨_, rfl⟩

/-- Completeness of `ovToFrechet`: every orthogonal pair yields a valid discrete Fréchet walk. -/
theorem ovToFrechet_completeness {p : OVInstance} (h : p ∈ OV) :
    WalksUnder pointDistSq (ovToFrechet p).thresholdSq (ovToFrechet p).fst (ovToFrechet p).snd := by
  obtain ⟨u, hu, v, hv, horth⟩ := h
  have hne : (p.left.isEmpty || p.right.isEmpty) = false := by
    simp [List.ne_nil_of_mem hu, List.ne_nil_of_mem hv]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rw [show (ovToFrechet p).thresholdSq = thrSq by simp [ovToFrechet, hne],
    pBlocks_eq_fst p hne, qBlocks_eq_snd p hne]
  set N := 2 * p.left.length
  set M := 4 * p.left.length + 2 * p.right.length
  set rStar := 2 * i
  set cStar := N + 2 * j + 1
  set c0 := cStar - rStar
  set kPost := N - 1 - rStar
  have hPsplit : List.range N =
      (List.range rStar).map (0 + ·) ++ [rStar] ++ (List.range kPost).map (rStar + 1 + ·) := by
    rw [show N = rStar + 1 + kPost by omega, List.range_add, List.range_add, List.range_one]
    simp [List.append_assoc]
  have hQsplit : List.range M = List.range c0 ++ (List.range rStar).map (c0 + ·) ++ [cStar] ++
      (List.range kPost).map (cStar + 1 + ·) ++
      (List.range (M - (cStar + 1 + kPost))).map (cStar + 1 + kPost + ·) := by
    rw [show M = (c0 + rStar + 1 + kPost) + (M - (cStar + 1 + kPost)) by omega,
      List.range_add, List.range_add, List.range_add, List.range_add, List.range_one]
    simp [List.append_assoc, show c0 + rStar = cStar by omega]
  rw [hPsplit, hQsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.cons_append,
    List.nil_append, show qBlock p cStar = _ from qBlock_odd_good hj,
    show pBlock p rStar = vgA (OV.padVec (OV.dim p) p.left[i]) by
      simp [pBlock, rStar, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]]
  set qRem := (List.range (M - (cStar + 1 + kPost))).map (cStar + 1 + kPost + ·)
  set qTail := vgBInner (OV.padVec (OV.dim p) p.right[j]) ++ tagB1 :: wB ::
    (((List.range kPost).map (cStar + 1 + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++
      qRem.flatMap (fun c => qBlock p c ++ [wB]))
  obtain ⟨q1, mid0, hq0, hqPos, hqZero⟩ := range_flatMap_qBlock_cons p rStar c0 tagB1 qTail
  obtain rfl : q1 = tagB1 := (Nat.eq_zero_or_pos rStar).elim hqZero fun hr => by
    rw [hqPos hr, show c0 % 2 = 1 by omega]
    rfl
  rw [hq0, ← List.cons_append]
  refine walksUnder_prefixRight (fun y hy =>
      (List.mem_cons.mp hy).elim (fun h => h ▸ by decide) (qBlocks_compat_sP p (List.range c0) y))
    (.stepLeft (by decide) ?_)
  obtain ⟨tP0, htP0⟩ := range_flatMap_wA_cons p rStar 0 (vgA (OV.padVec (OV.dim p) p.left[i]) ++
    (((List.range kPost).map (rStar + 1 + ·)).flatMap (fun r => wA :: pBlock p r) ++
      [wA, gateOut, sP]))
  simp only [List.append_eq, htP0]
  refine .stepLeft (by decide) ?_
  rw [← htP0, ← hq0]
  refine walksUnder_skipPre p rStar 0 c0 ?_
  dsimp only [qTail]
  have hpost := walksUnder_skipPost p kPost (rStar + 1) cStar tagB1 (by decide)
    (qBlocks_compat_sP p qRem) (fun hk => by omega) (fun _ => by omega)
  obtain ⟨tP, htP⟩ := range_flatMap_wA_cons p kPost (rStar + 1) [gateOut, sP]
  rw [htP] at hpost ⊢
  have hmatch := walksUnder_vgA_vgBInner (by simp)
    ((OV.orthogonal_padVec_iff (OV.length_le_dim_of_mem_left (List.getElem_mem hi))).mpr horth)
    hpost
  obtain ⟨tA, htA⟩ := vgA_eq_cons (OV.padVec (OV.dim p) p.left[i])
  obtain ⟨tB, htB⟩ := vgBInner_eq_cons (OV.padVec (OV.dim p) p.right[j])
  simp only [htA, htB, List.cons_append] at hmatch ⊢
  exact .stepBoth (by decide) hmatch

end FrechetReduction

end Cslib.Complexity
