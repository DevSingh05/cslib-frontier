/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.Web.OVCommon
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Analysis.Real.Sqrt

/-!
# Discrete Fréchet Distance and Bringmann Curve Gadgets

This module provides the foundational definitions and gadgets for the `OV → DiscreteFréchet2D`
reduction (`CslibFrontier.Computability.Complexity.FineGrained.Web.OVToFrechet`):

* 2D integer lattice points `Cslib.Complexity.Point2D`, squared Euclidean distance
  `Cslib.Complexity.pointDistSq`, and its real Euclidean `Real.sqrt` bridge,
* the discrete Fréchet coupling relation `Cslib.Complexity.WalksUnder`, the Eiter–Mannila
  recursive specification `Cslib.Complexity.discreteFrechetDist`, and an `O(|P| · |Q|)` bottom-up
  dynamic program `Cslib.Complexity.discreteFrechetDP` proved equal to `discreteFrechetDist`,
* the generic `IsChain` reachability barrier `Cslib.Complexity.not_walksUnder_of_barrier`,
* the decision problem `Cslib.Complexity.DiscreteFrechet2D` and binary encoding
  `Cslib.Complexity.encFrechetInstance`,
* the 14-point Bringmann (FOCS 2014) 2D Euclidean curve layout `ovToFrechet`, indexed block
  decompositions `pBlocks_eq_fst` and `qBlocks_eq_snd`, and the completeness theorem
  `Cslib.Complexity.FrechetReduction.ovToFrechet_completeness`.

## References

* [EiterMannila1994]
* [Bringmann2014]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### 1. 2D Discrete Fréchet Distance: Coupling, Recurrence, and Bottom-Up DP -/

/-- A 2D integer lattice point. -/
structure Point2D where
  /-- Horizontal coordinate. -/
  x : ℤ
  /-- Vertical coordinate. -/
  y : ℤ
  deriving DecidableEq, Repr

/-- Squared Euclidean distance between two 2D integer points. -/
def pointDistSq (p q : Point2D) : ℕ :=
  (p.x - q.x).natAbs ^ 2 + (p.y - q.y).natAbs ^ 2

/-- Squared distance from a point to itself is zero. -/
@[simp, scoped grind =]
theorem pointDistSq_self (p : Point2D) : pointDistSq p p = 0 := by
  simp [pointDistSq]

/-- Squared Euclidean distance is symmetric. -/
theorem pointDistSq_symm (p q : Point2D) : pointDistSq p q = pointDistSq q p := by
  have hsub : ∀ a b : ℤ, (a - b).natAbs = (b - a).natAbs := fun a b => by
    rw [← Int.natAbs_neg, neg_sub]
  simp only [pointDistSq, hsub]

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
    ¬WalksUnder dist thr [] ys := by
  intro h; cases h

/-- Empty curves admit no discrete Fréchet walk. -/
@[simp]
theorem not_walksUnder_nil_right {α β : Type*} (dist : α → β → ℕ) (thr : ℕ) (xs : List α) :
    ¬WalksUnder dist thr xs [] := by
  intro h; cases h

/-- Any valid discrete Fréchet walk respects the threshold at the starting endpoints. -/
theorem WalksUnder.head_dist {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {a : α} {as : List α} {b : β} {bs : List β}
    (h : WalksUnder dist thr (a :: as) (b :: bs)) : dist a b ≤ thr := by
  cases h <;> assumption

/-- Monotonicity of `WalksUnder` in the distance threshold. -/
theorem WalksUnder.mono {α β : Type*} {dist : α → β → ℕ} {thr₁ thr₂ : ℕ} (hle : thr₁ ≤ thr₂)
    {xs : List α} {ys : List β} (h : WalksUnder dist thr₁ xs ys) :
    WalksUnder dist thr₂ xs ys := by
  induction h with
  | single hd => exact .single (hd.trans hle)
  | stepLeft hd _ ih => exact .stepLeft (hd.trans hle) ih
  | stepRight hd _ ih => exact .stepRight (hd.trans hle) ih
  | stepBoth hd _ ih => exact .stepBoth (hd.trans hle) ih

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
      cases xs with
      | nil => cases hx
      | cons a xs' =>
        cases xs' with
        | cons _ _ => cases hx
        | nil =>
          cases ys with
          | nil => cases hy
          | cons b ys' =>
            cases ys' with
            | cons _ _ => cases hy
            | nil =>
              cases hx; cases hy; exact .single hd
    | stepLeft hd _ ih =>
      cases xs with
      | nil => cases hx
      | cons a₁ xs' =>
        cases xs' with
        | nil => cases hx
        | cons a₂ as =>
          cases ys with
          | nil => cases hy
          | cons b bs =>
            cases hx; cases hy
            exact .stepLeft hd (ih (a₂ :: as) (b :: bs) rfl rfl)
    | stepRight hd _ ih =>
      cases xs with
      | nil => cases hx
      | cons a as =>
        cases ys with
        | nil => cases hy
        | cons b₁ ys' =>
          cases ys' with
          | nil => cases hy
          | cons b₂ bs =>
            cases hx; cases hy
            exact .stepRight hd (ih (a :: as) (b₂ :: bs) rfl rfl)
    | stepBoth hd _ ih =>
      cases xs with
      | nil => cases hx
      | cons a₁ xs' =>
        cases xs' with
        | nil => cases hx
        | cons a₂ as =>
          cases ys with
          | nil => cases hy
          | cons b₁ ys' =>
            cases ys' with
            | nil => cases hy
            | cons b₂ bs =>
              cases hx; cases hy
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
        simp only [List.head?_cons, Option.some.injEq] at ha hb; subst ha; subst hb
        exact hL _ _ _ hA'.1 (h0 _ _ rfl rfl) rest.head_dist
    | stepRight _ rest ih =>
      intro hA' hB' h0
      rw [List.isChain_cons_cons] at hB'
      exact ih hA' hB'.2 fun a b ha hb => by
        simp only [List.head?_cons, Option.some.injEq] at ha hb; subst ha; subst hb
        exact hR _ _ _ hB'.1 (h0 _ _ rfl rfl) rest.head_dist
    | stepBoth _ rest ih =>
      intro hA' hB' h0
      rw [List.isChain_cons_cons] at hA' hB'
      exact ih hA'.2 hB'.2 fun a b ha hb => by
        simp only [List.head?_cons, Option.some.injEq] at ha hb; subst ha; subst hb
        exact hBStep _ _ _ _ hA'.1 hB'.1 (h0 _ _ rfl rfl) rest.head_dist
  have hne : xs ≠ [] ∧ ys ≠ [] := by cases hw <;> simp
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne.1)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne.2)
  exact hEnd a b ha hb (hpres hw hA hB hInit a b ha hb)

/-- Eiter–Mannila recursive specification of the discrete Fréchet distance on nonempty curves. -/
def discreteFrechetVal {α β : Type*} (dist : α → β → ℕ) :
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
def discreteFrechetDist {α β : Type*} (dist : α → β → ℕ) : List α → List β → Option ℕ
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

/-- First row of the bottom-up discrete Fréchet DP table (suffix maxima from the right). -/
def dpInitRow {α β : Type*} (dist : α → β → ℕ) (a : α) : β → List β → List ℕ
  | b, [] => [dist a b]
  | b₁, b₂ :: bs =>
      let tail := dpInitRow dist a b₂ bs
      max (dist a b₁) (tail.headD 0) :: tail

/-- Update one DP row from the row below (moving from the end of `xs` back to the start). -/
def dpNextRow {α β : Type*} (dist : α → β → ℕ) (a : α) :
    β → List β → List ℕ → List ℕ
  | b, [], below => [max (dist a b) (below.headD 0)]
  | b₁, b₂ :: bs, below =>
      match below with
      | [] => []
      | down :: restBelow =>
        let rightRow := dpNextRow dist a b₂ bs restBelow
        max (dist a b₁) (min down (min (rightRow.headD 0) (restBelow.headD 0))) :: rightRow

/-- Bottom-up `O(|P| · |Q|)` dynamic program computing all suffix values of `discreteFrechetVal`. -/
def dpRows {α β : Type*} (dist : α → β → ℕ) : α → List α → β → List β → List ℕ
  | a, [], b, bs => dpInitRow dist a b bs
  | a₁, a₂ :: as, b, bs => dpNextRow dist a₁ b bs (dpRows dist a₂ as b bs)

/-- `O(|P| · |Q|)` bottom-up discrete Fréchet distance algorithm. -/
def discreteFrechetDP {α β : Type*} (dist : α → β → ℕ) : List α → List β → Option ℕ
  | a :: as, b :: bs => (dpRows dist a as b bs).head?
  | _, _ => none

private theorem dpInitRow_eq {α β : Type*} (dist : α → β → ℕ) (a : α) (b : β) (bs : List β) :
    dpInitRow dist a b bs =
      discreteFrechetVal dist a [] b bs ::
        (match bs with | [] => [] | b₂ :: bs' => dpInitRow dist a b₂ bs') := by
  cases bs with
  | nil => simp [dpInitRow, discreteFrechetVal]
  | cons b₂ bs' =>
    have htail := dpInitRow_eq dist a b₂ bs'
    dsimp only [dpInitRow]
    rw [discreteFrechetVal]
    congr 1; rw [htail]; rfl

private theorem dpRows_eq {α β : Type*} (dist : α → β → ℕ) (a : α) (as : List α) :
    ∀ (b : β) (bs : List β), dpRows dist a as b bs =
      discreteFrechetVal dist a as b bs ::
        (match bs with | [] => [] | b₂ :: bs' => dpRows dist a as b₂ bs') := by
  induction as generalizing a with
  | nil => intro b bs; exact dpInitRow_eq dist a b bs
  | cons a₂ as ih =>
    intro b bs
    induction bs generalizing b with
    | nil =>
      rw [dpRows, ih a₂ b [], dpNextRow, discreteFrechetVal]; rfl
    | cons b₂ bs' ihb =>
      rw [dpRows, ih a₂ b (b₂ :: bs')]
      dsimp only [dpNextRow]
      have h1 : dpNextRow dist a b₂ bs' (dpRows dist a₂ as b₂ bs') =
          dpRows dist a (a₂ :: as) b₂ bs' := rfl
      rw [h1, discreteFrechetVal]
      congr 1
      rw [ihb b₂, ih a₂ b₂ bs']; rfl

/-- The `O(|P| · |Q|)` bottom-up DP `discreteFrechetDP` equals `discreteFrechetDist`. -/
theorem discreteFrechetDP_eq_dist {α β : Type*} (dist : α → β → ℕ) (xs : List α) (ys : List β) :
    discreteFrechetDP dist xs ys = discreteFrechetDist dist xs ys := by
  cases xs with
  | nil => rfl
  | cons a as =>
    cases ys with
    | nil => rfl
    | cons b bs => rw [discreteFrechetDP, discreteFrechetDist, dpRows_eq, List.head?_cons]

/-- `discreteFrechetDP` decides `WalksUnder`. -/
theorem discreteFrechetDP_le_iff {α β : Type*} (dist : α → β → ℕ) (thr : ℕ)
    (xs : List α) (ys : List β) :
    (∃ d, discreteFrechetDP dist xs ys = some d ∧ d ≤ thr) ↔ WalksUnder dist thr xs ys := by
  rw [discreteFrechetDP_eq_dist]; exact discreteFrechetDist_le_iff dist thr xs ys

/-- An instance of the 2D Euclidean discrete Fréchet distance decision problem. -/
structure FrechetInstance where
  /-- First polygonal curve. -/
  fst : List Point2D
  /-- Second polygonal curve. -/
  snd : List Point2D
  /-- Squared Euclidean distance threshold. -/
  thresholdSq : ℕ
  deriving DecidableEq, Repr

/-- The 2D Euclidean discrete Fréchet distance decision problem: `inst ∈ DiscreteFrechet2D` iff
there is a discrete Fréchet walk between `inst.fst` and `inst.snd` within squared Euclidean
distance `inst.thresholdSq`. -/
def DiscreteFrechet2D : Set FrechetInstance :=
  {inst | WalksUnder pointDistSq inst.thresholdSq inst.fst inst.snd}

/-- Membership characterization for `DiscreteFrechet2D`. -/
@[simp, scoped grind =]
theorem mem_DiscreteFrechet2D_iff (inst : FrechetInstance) :
    inst ∈ DiscreteFrechet2D ↔ WalksUnder pointDistSq inst.thresholdSq inst.fst inst.snd :=
  Iff.rfl

/-- Canonical binary encoding of `Point2D` via `encIntBin`. -/
def encPoint2D : Point2D ↪ List Bool :=
  ⟨fun pt => encProd encIntBin encIntBin (pt.x, pt.y), fun p q h => by
    have h' := (encProd encIntBin encIntBin).injective h
    cases p; cases q; simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2]⟩

/-- Unfold `encPoint2D`. -/
@[simp, scoped grind =]
theorem encPoint2D_apply (pt : Point2D) :
    encPoint2D pt = encProd encIntBin encIntBin (pt.x, pt.y) := rfl

/-- Canonical binary encoding of `FrechetInstance`. -/
def encFrechetInstance : FrechetInstance ↪ List Bool :=
  ⟨fun inst =>
    encProd (encProd (encList encPoint2D) (encList encPoint2D)) encNat
      ((inst.fst, inst.snd), inst.thresholdSq),
    fun a b h => by
      have h' := (encProd (encProd (encList encPoint2D) (encList encPoint2D)) encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rw [h'.1.1, h'.1.2, h'.2]⟩

/-- Exact length formula for `encFrechetInstance`. -/
theorem length_encFrechetInstance_eq (inst : FrechetInstance) :
    (encFrechetInstance inst).length =
      2 * (2 * (encList encPoint2D inst.fst).length + 1 + (encList encPoint2D inst.snd).length) +
        1 + (encNat inst.thresholdSq).length := by
  change (encProd (encProd (encList encPoint2D) (encList encPoint2D)) encNat
    ((inst.fst, inst.snd), inst.thresholdSq)).length = _
  simp only [length_encProd]

/-- Non-trivial lower bound on `(encFrechetInstance inst).length`. -/
theorem two_le_length_encFrechetInstance (inst : FrechetInstance) :
    2 ≤ (encFrechetInstance inst).length := by
  rw [length_encFrechetInstance_eq]; omega

/-! ### 2. Bringmann 2D Point Layout and Curve Gadgets -/

namespace FrechetReduction

/-- Shared squared Euclidean distance threshold (`δ = 100`, `δ² = 10000`). -/
def thrSq : ℕ := 10000

/-- Start/end vertex of `P` (within `10000` of every vertex on `Q`). -/
def sP : Point2D := ⟨0, 20⟩
/-- Entry gate of `P` (within `10000` ONLY of `tagB1`). -/
def gateIn : Point2D := ⟨110, 165⟩
/-- Wait vertex of `P` (within `10000` of every vertex on `Q` EXCEPT `wB`). -/
def wA : Point2D := ⟨0, 60⟩
/-- Coordinate separator on `P` (within `10000` ONLY of `wB` and `ptSB`). -/
def ptSA : Point2D := ⟨55, -25⟩
/-- False coordinate point on `P` (within `10000` of `wB`, `ptBF`, and `ptBT`). -/
def ptAF : Point2D := ⟨-55, -25⟩
/-- True coordinate point on `P` (within `10000` ONLY of `wB` and `ptBF`, NOT `ptBT`). -/
def ptAT : Point2D := ⟨-75, -55⟩
/-- Exit gate of `P` (within `10000` ONLY of `tagB0`). -/
def gateOut : Point2D := ⟨-110, 165⟩

/-- Wait vertex of `Q` (incompatible with `wA`, compatible with `ptSA`, `ptAF`, `ptAT`). -/
def wB : Point2D := ⟨0, -60⟩
/-- Even-block tag on `Q` (compatible with `gateOut`, incompatible with `gateIn`). -/
def tagB0 : Point2D := ⟨-50, 95⟩
/-- Odd-block tag on `Q` (compatible with `gateIn`, incompatible with `gateOut`). -/
def tagB1 : Point2D := ⟨50, 95⟩
/-- Coordinate separator on `Q` (compatible with `ptSA`, `wA`, `sP`). -/
def ptSB : Point2D := ⟨55, 25⟩
/-- False coordinate point on `Q` (compatible with `ptAF` and `ptAT`). -/
def ptBF : Point2D := ⟨-55, 25⟩
/-- True coordinate point on `Q` (compatible with `ptAF`, INCOMPATIBLE with `ptAT`). -/
def ptBT : Point2D := ⟨-35, 55⟩
/-- Interior blocker of bad blocks on `Q` (compatible with `wA` and `sP` only). -/
def ptBad : Point2D := ⟨0, 85⟩

/-- Coordinate point on `P` for bit `b`. -/
def aPt (b : Bool) : Point2D := if b then ptAT else ptAF

/-- Coordinate point on `Q` for bit `b`. -/
def bPt (b : Bool) : Point2D := if b then ptBT else ptBF

/-- Block tag point on `Q` for parity bit `par`. -/
def tagPt (par : Bool) : Point2D := if par then tagB1 else tagB0

/-- Core alternating curve for a vector `u` on `P`: `[ptSA, aPt u₀, ptSA, …, ptSA]`. -/
def vgA : List Bool → List Point2D
  | [] => [ptSA]
  | b :: bs => ptSA :: aPt b :: vgA bs

/-- Interior alternating curve for a vector `v` on `Q`: `[ptSB, bPt v₀, ptSB, …, ptSB]`. -/
def vgBInner : List Bool → List Point2D
  | [] => [ptSB]
  | b :: bs => ptSB :: bPt b :: vgBInner bs

/-- Tagged vector gadget on `Q` with parity `par`. -/
def vgB (v : List Bool) (par : Bool) : List Point2D :=
  tagPt par :: vgBInner v ++ [tagPt par]

/-- Tagged bad block on `Q` with parity `par`. -/
def vgBBad (par : Bool) : List Point2D :=
  [tagPt par, ptBad, tagPt par]

/-- Even-odd pair of bad blocks separated by `wB`. -/
def badPair : List Point2D :=
  vgBBad false ++ [wB] ++ vgBBad true ++ [wB]

/-- Length of `vgA u`. -/
@[simp, scoped grind =]
theorem vgA_length (u : List Bool) : (vgA u).length = 2 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp only [vgA, List.length_cons, ih]; omega

/-- Length of `vgBInner v`. -/
@[simp, scoped grind =]
theorem vgBInner_length (v : List Bool) : (vgBInner v).length = 2 * v.length + 1 := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp only [vgBInner, List.length_cons, ih]; omega

/-- Length of `vgB v par`. -/
@[simp, scoped grind =]
theorem vgB_length (v : List Bool) (par : Bool) : (vgB v par).length = 2 * v.length + 3 := by
  simp [vgB]

/-- The `OV → DiscreteFrechet2D` reduction (Bringmann, FOCS 2014). -/
def ovToFrechet (p : OVInstance) : FrechetInstance :=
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
def pBlock (p : OVInstance) (r : ℕ) : List Point2D :=
  vgA (OV.padVec (OV.dim p) (p.left.getD (r / 2) []))

/-- Indexed `Q`-block `c` (bad prefix, doubled right vectors, bad suffix). -/
def qBlock (p : OVInstance) (c : ℕ) : List Point2D :=
  let N := 2 * p.left.length
  if N ≤ c ∧ c < N + 2 * p.right.length then
    vgB (OV.padVec (OV.dim p) (p.right.getD ((c - N) / 2) [])) (decide (c % 2 = 1))
  else
    vgBBad (decide (c % 2 = 1))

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
    intro as; induction as with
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
        apply List.flatMap_congr; intro x _
        rw [show (2 + x) / 2 = x / 2 + 1 by omega]; rfl
      rw [hpre, hsuf]
      have hcons : wA :: (vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
            vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
            as.flatMap fun a => vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
              vgA (OV.padVec (OV.dim p) a) ++ [wA]) =
          (wA :: vgA (OV.padVec (OV.dim p) a) ++ [wA] ++ vgA (OV.padVec (OV.dim p) a)) ++
            (wA :: as.flatMap fun a => vgA (OV.padVec (OV.dim p) a) ++ [wA] ++
              vgA (OV.padVec (OV.dim p) a) ++ [wA]) := by
        simp [List.append_assoc]
      rw [hcons, ih, ← List.append_assoc]
  simp only [ovToFrechet, hne, Bool.false_eq_true, ↓reduceIte, pBlock]
  simpa only [List.cons_append, List.nil_append, List.append_assoc] using
    congrArg (fun l => sP :: gateIn :: l ++ [gateOut, sP]) (haux p.left)

/-- Block decomposition of `(ovToFrechet p).snd` on nonempty instances. -/
theorem qBlocks_eq_snd (p : OVInstance)
    (hne : (p.left.isEmpty || p.right.isEmpty) = false) :
    (ovToFrechet p).snd =
      wB :: ((List.range (4 * p.left.length + 2 * p.right.length)).flatMap
        fun c => qBlock p c ++ [wB]) := by
  have hbad : ∀ (k base : ℕ), base % 2 = 0 →
      (List.replicate k badPair).flatten =
        ((List.range (2 * k)).flatMap fun i => vgBBad (decide ((base + i) % 2 = 1)) ++ [wB]) := by
    intro k base hbase; induction k generalizing base with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, show 2 * (k + 1) = 2 + 2 * k by omega,
        List.range_add, List.flatMap_append, List.flatMap_map]
      have hpre : (List.range 2).flatMap
          (fun i => vgBBad (decide ((base + i) % 2 = 1)) ++ [wB]) = badPair := by
        rw [show List.range 2 = [0, 1] by rfl]
        simp [badPair, show base % 2 = 0 by omega, show (base + 1) % 2 = 1 by omega,
          List.append_assoc]
      rw [hpre, ih (base + 2) (by omega)]
      congr 1; apply List.flatMap_congr; intro i _
      rw [show base + (2 + i) = base + 2 + i by omega]
  have hgood : ∀ (bs : List (List Bool)) (base : ℕ), base % 2 = 0 →
      (bs.flatMap fun b => vgB (OV.padVec (OV.dim p) b) false ++ [wB] ++
        vgB (OV.padVec (OV.dim p) b) true ++ [wB]) =
      (List.range (2 * bs.length)).flatMap fun i =>
        vgB (OV.padVec (OV.dim p) (bs.getD (i / 2) [])) (decide ((base + i) % 2 = 1)) ++ [wB] := by
    intro bs base hbase; induction bs generalizing base with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_cons,
        show 2 * (bs.length + 1) = 2 + 2 * bs.length by omega,
        List.range_add, List.flatMap_append, List.flatMap_map]
      have hpre : (List.range 2).flatMap (fun i =>
          vgB (OV.padVec (OV.dim p) ((b :: bs).getD (i / 2) []))
            (decide ((base + i) % 2 = 1)) ++ [wB]) =
          vgB (OV.padVec (OV.dim p) b) false ++ [wB] ++
            vgB (OV.padVec (OV.dim p) b) true ++ [wB] := by
        rw [show List.range 2 = [0, 1] by rfl]
        simp [show base % 2 = 0 by omega, show (base + 1) % 2 = 1 by omega, List.append_assoc]
      rw [hpre, ih (base + 2) (by omega)]
      congr 1; apply List.flatMap_congr; intro i _
      rw [show (2 + i) / 2 = i / 2 + 1 by omega, show base + (2 + i) = base + 2 + i by omega]; rfl
  simp only [ovToFrechet, hne, Bool.false_eq_true, ↓reduceIte]
  rw [show 4 * p.left.length + 2 * p.right.length =
      2 * p.left.length + 2 * p.right.length + 2 * p.left.length by omega,
    List.range_add, List.range_add, List.flatMap_append, List.flatMap_append,
    List.flatMap_map, List.flatMap_map]
  have hb1 := hbad p.left.length 0 (by omega)
  have hg := hgood p.right (2 * p.left.length) (by omega)
  have hb2 := hbad p.left.length (2 * p.left.length + 2 * p.right.length) (by omega)
  conv_lhs => arg 1; arg 1; arg 2; rw [hb1]
  conv_lhs => arg 1; arg 2; rw [hg]
  conv_lhs => arg 2; rw [hb2]
  simp only [List.cons_append]
  congr 1; congr 1
  · congr 1
    · apply List.flatMap_congr; intro i hi
      have := List.mem_range.mp hi; simp only [qBlock, Nat.zero_add]; rw [ite_eq_right (by omega)]
    · apply List.flatMap_congr; intro i hi
      have := List.mem_range.mp hi; simp only [qBlock]
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · apply List.flatMap_congr; intro i hi
    have := List.mem_range.mp hi; simp only [qBlock]; rw [ite_eq_right (by omega)]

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
    | cons y' ys' =>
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
    | cons x' xs' =>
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
  | nil =>
    cases v with
    | nil => exact .stepBoth (by decide) hrest
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x = false ∨ y = false := by simpa [OV.Orthogonal] using horth 0
      have horth' : OV.Orthogonal xs ys := fun k => by simpa [OV.Orthogonal] using horth (k + 1)
      have hd : pointDistSq (aPt x) (bPt y) ≤ thrSq := by
        cases x <;> cases y <;> simp [aPt, bPt, pointDistSq, ptAF, ptAT, ptBF, ptBT, thrSq] at hxy ⊢
      have hsub := ih (by simp at hlen; omega) horth'
      cases xs <;> cases ys <;>
        exact .stepBoth (by decide) (.stepBoth hd hsub)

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

private theorem qBlock_compat_wA (p : OVInstance) (c : ℕ) :
    ∀ y ∈ qBlock p c, pointDistSq wA y ≤ thrSq := by
  have hB : ∀ (v : List Bool) (par : Bool), ∀ y ∈ vgB v par, pointDistSq wA y ≤ thrSq := by
    intro v par y hy
    have hi : ∀ (v : List Bool), ∀ z ∈ vgBInner v, pointDistSq wA z ≤ thrSq := by
      intro v; induction v with
      | nil => intro z hz; rw [List.mem_singleton.mp hz]; decide
      | cons b bs ih =>
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · decide
        · rcases List.mem_cons.mp hz with rfl | hz
          · cases b <;> decide
          · exact ih z hz
    simp only [vgB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | hy) | rfl
    · cases par <;> decide
    · exact hi v y hy
    · cases par <;> decide
  unfold qBlock; dsimp only; split_ifs
  · exact hB _ _
  · intro y hy; simp only [vgBBad, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> cases decide (c % 2 = 1) <;> decide

private theorem qBlocks_compat_sP (p : OVInstance) (cs : List ℕ) :
    ∀ y ∈ cs.flatMap (fun c => qBlock p c ++ [wB]), pointDistSq sP y ≤ thrSq := by
  have h1 : ∀ c, ∀ y ∈ qBlock p c, pointDistSq sP y ≤ thrSq := by
    intro c; unfold qBlock; dsimp only; split_ifs
    · intro y hy
      have hi : ∀ (v : List Bool) z, z ∈ vgBInner v → pointDistSq sP z ≤ thrSq := by
        intro v; induction v with
        | nil => intro z hz; rw [List.mem_singleton.mp hz]; decide
        | cons b bs ih =>
          intro z hz; rcases List.mem_cons.mp hz with rfl | hz
          · decide
          · rcases List.mem_cons.mp hz with rfl | hz
            · cases b <;> decide
            · exact ih z hz
      simp only [vgB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (rfl | hy) | rfl
      · cases decide (c % 2 = 1) <;> decide
      · exact hi _ y hy
      · cases decide (c % 2 = 1) <;> decide
    · intro y hy; simp only [vgBBad, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> cases decide (c % 2 = 1) <;> decide
  intro y hy; obtain ⟨c, _, hyc⟩ := List.mem_flatMap.mp hy
  rcases List.mem_append.mp hyc with hyc | hyc
  · exact h1 c y hyc
  · rw [List.mem_singleton.mp hyc]; decide

private theorem qBlock_split (p : OVInstance) (c : ℕ) :
    ∃ mid, qBlock p c = tagPt (decide (c % 2 = 1)) :: mid ++ [tagPt (decide (c % 2 = 1))] := by
  unfold qBlock; dsimp only; split_ifs
  · exact ⟨vgBInner _, rfl⟩
  · exact ⟨[ptBad], rfl⟩

private theorem walksUnder_stepLeft_append {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {a : α} {xs : List α} {a₂ : α} {as : List α} {b : β} {bs : List β}
    (hd : dist a b ≤ thr) (h : WalksUnder dist thr (xs ++ a₂ :: as) (b :: bs)) :
    WalksUnder dist thr (a :: (xs ++ a₂ :: as)) (b :: bs) := by
  cases xs <;> exact .stepLeft hd h

private theorem walksUnder_stepBoth_append {α β : Type*} {dist : α → β → ℕ} {thr : ℕ}
    {a : α} {xs : List α} {a₂ : α} {as : List α} {b : β} {ys : List β} {b₂ : β} {bs : List β}
    (hd : dist a b ≤ thr) (h : WalksUnder dist thr (xs ++ a₂ :: as) (ys ++ b₂ :: bs)) :
    WalksUnder dist thr (a :: (xs ++ a₂ :: as)) (b :: (ys ++ b₂ :: bs)) := by
  cases xs <;> cases ys <;> exact .stepBoth hd h

private theorem range_flatMap_wA_cons (p : OVInstance) (k r₀ : ℕ) (rest : List Point2D) :
    ∃ t, ((List.range k).map (r₀ + ·)).flatMap (fun r => wA :: pBlock p r) ++ wA :: rest =
      wA :: t := by
  cases k with
  | zero => exact ⟨rest, rfl⟩
  | succ k' =>
    rw [show k' + 1 = 1 + k' by omega, List.range_add, List.map_append, List.flatMap_append]
    simp only [List.range_one, List.map_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append]
    exact ⟨_, rfl⟩

private theorem walksUnder_skipPre (p : OVInstance) (k r₀ c₀ : ℕ)
    {restP : List Point2D} {q₀ : Point2D} {restQ : List Point2D}
    (hrest : WalksUnder pointDistSq thrSq (wA :: restP) (q₀ :: restQ)) :
    WalksUnder pointDistSq thrSq
      (((List.range k).map (r₀ + ·)).flatMap (fun r => wA :: pBlock p r) ++ wA :: restP)
      (((List.range k).map (c₀ + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++ q₀ :: restQ) := by
  induction k generalizing r₀ c₀ with
  | zero => exact hrest
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, List.range_add, List.map_append, List.map_append,
      List.flatMap_append, List.flatMap_append]
    simp only [List.range_one, List.map_singleton, List.flatMap_singleton, Nat.add_zero,
      List.map_map, Function.comp_def, List.flatMap_map,
      show ∀ x, r₀ + (1 + x) = r₀ + 1 + x by intro; omega,
      show ∀ x, c₀ + (1 + x) = c₀ + 1 + x by intro; omega, List.append_assoc, List.cons_append]
    obtain ⟨midQ, hQ⟩ := qBlock_split p c₀
    obtain ⟨initP, hP, hPcompat⟩ := vgA_split_last (OV.padVec (OV.dim p) (p.left.getD (r₀ / 2) []))
    have hQcompat := qBlock_compat_wA p c₀
    rw [hQ] at hQcompat ⊢
    simp only [List.cons_append, List.append_assoc]
    refine walksUnder_prefixRight (ys₁ := tagPt (decide (c₀ % 2 = 1)) :: midQ)
      (fun y hy => hQcompat y (List.mem_append_left _ hy)) ?_
    have hPne : ∃ a as', pBlock p r₀ = a :: as' := by
      unfold pBlock; cases OV.padVec (OV.dim p) (p.left.getD (r₀ / 2) []) <;> exact ⟨ptSA, _, rfl⟩
    obtain ⟨a0, as0, ha0⟩ := hPne
    have hstep : WalksUnder pointDistSq thrSq
        (pBlock p r₀ ++
          (List.flatMap (fun x => wA :: pBlock p (r₀ + 1 + x)) (List.range k) ++ wA :: restP))
        (wB :: (List.flatMap (fun x => qBlock p (c₀ + 1 + x) ++ [wB]) (List.range k) ++
          q₀ :: restQ)) := by
      have hP' : pBlock p r₀ = initP ++ [ptSA] := hP
      rw [hP', List.append_assoc, List.singleton_append]
      refine walksUnder_prefixLeft hPcompat ?_
      have hnext := ih (r₀ + 1) (c₀ + 1)
      simp only [List.flatMap_map] at hnext
      exact walksUnder_stepBoth_append (by decide) hnext
    rw [ha0, List.cons_append] at hstep ⊢
    exact .stepBoth (hQcompat _ (by simp)) hstep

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
      (walksUnder_suffixRight (by decide) fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · decide
        · exact hrestQ y hy))
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, List.range_add, List.map_append, List.map_append,
      List.flatMap_append, List.flatMap_append]
    simp only [List.range_one, List.map_singleton, List.flatMap_singleton, Nat.add_zero,
      List.map_map, Function.comp_def, List.flatMap_map,
      show ∀ x, r₀ + (1 + x) = r₀ + 1 + x by intro; omega,
      show ∀ x, c₀ + 1 + (1 + x) = c₀ + 1 + 1 + x by intro; omega, List.append_assoc,
      List.cons_append]
    obtain ⟨midQ, hQ⟩ := qBlock_split p (c₀ + 1)
    obtain ⟨initP, hP, hPcompat⟩ := vgA_split_last (OV.padVec (OV.dim p) (p.left.getD (r₀ / 2) []))
    have hQcompat := qBlock_compat_wA p (c₀ + 1)
    rw [hQ] at hQcompat ⊢
    simp only [List.cons_append, List.append_assoc]
    have hstep : WalksUnder pointDistSq thrSq
        (pBlock p r₀ ++
          (List.flatMap (fun x => wA :: pBlock p (r₀ + 1 + x)) (List.range k) ++
            [wA, gateOut, sP]))
        (wB :: (tagPt (decide ((c₀ + 1) % 2 = 1)) :: midQ ++
          tagPt (decide ((c₀ + 1) % 2 = 1)) :: wB ::
            (List.flatMap (fun x => qBlock p (c₀ + 1 + 1 + x) ++ [wB]) (List.range k) ++
              restQ))) := by
      have hP' : pBlock p r₀ = initP ++ [ptSA] := hP
      rw [hP', List.append_assoc, List.singleton_append]
      refine walksUnder_prefixLeft hPcompat ?_
      have hih := ih (r₀ + 1) (c₀ + 1) (tagPt (decide ((c₀ + 1) % 2 = 1)))
        (hQcompat _ (by simp))
        (fun hk => by
          subst hk; have hp0 : (c₀ + 1) % 2 = 0 := by have := hpar (by omega); omega
          simp [tagPt, hp0])
        (fun _ => by have := hpar (by omega); omega)
      obtain ⟨tP, htP⟩ := range_flatMap_wA_cons p k (r₀ + 1) [gateOut, sP]
      simp only [List.flatMap_map] at hih htP
      rw [htP] at hih ⊢
      exact .stepBoth (by decide)
        (walksUnder_prefixRight (ys₁ := tagPt (decide ((c₀ + 1) % 2 = 1)) :: midQ)
          (fun y hy => hQcompat y (List.mem_append_left _ hy)) hih)
    have hPne : ∃ a as', pBlock p r₀ = a :: as' := by
      unfold pBlock; cases OV.padVec (OV.dim p) (p.left.getD (r₀ / 2) []) <;> exact ⟨ptSA, _, rfl⟩
    obtain ⟨a0, as0, ha0⟩ := hPne
    rw [ha0, List.cons_append] at hstep ⊢
    exact .stepBoth htag hstep

/-- Completeness of `ovToFrechet`: every orthogonal pair yields a valid discrete Fréchet walk. -/
theorem ovToFrechet_completeness {p : OVInstance} (h : p ∈ OV) :
    WalksUnder pointDistSq (ovToFrechet p).thresholdSq (ovToFrechet p).fst (ovToFrechet p).snd := by
  obtain ⟨u, hu, v, hv, horth⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hne : (p.left.isEmpty || p.right.isEmpty) = false := by
    simp [List.ne_nil_of_length_pos (by omega : 0 < p.left.length),
      List.ne_nil_of_length_pos (by omega : 0 < p.right.length)]
  have hthr : (ovToFrechet p).thresholdSq = thrSq := by simp [ovToFrechet, hne]
  rw [hthr, pBlocks_eq_fst p hne, qBlocks_eq_snd p hne]
  set N := 2 * p.left.length; set M := 4 * p.left.length + 2 * p.right.length
  set rStar := 2 * i; set c0 := N + 2 * j + 1 - rStar
  set cStar := N + 2 * j + 1; set kPost := N - 1 - rStar
  have hPsplit : List.range N = List.range rStar ++ [rStar] ++
      (List.range kPost).map (rStar + 1 + ·) := by
    rw [show N = rStar + 1 + kPost by omega, List.range_add, List.range_add, List.range_one]
    simp [List.append_assoc]
  have hQsplit : List.range M = List.range c0 ++ (List.range rStar).map (c0 + ·) ++
      [cStar] ++ (List.range kPost).map (cStar + 1 + ·) ++
      (List.range (M - (cStar + 1 + kPost))).map (cStar + 1 + kPost + ·) := by
    rw [show M = (c0 + rStar + 1 + kPost) + (M - (cStar + 1 + kPost)) by omega,
      List.range_add, List.range_add, List.range_add, List.range_add, List.range_one]
    simp only [List.map_singleton, Nat.add_zero, show c0 + rStar = cStar by omega]
    simp [List.append_assoc]
  rw [hPsplit, hQsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.cons_append,
    List.nil_append]
  have hqStar : qBlock p cStar =
      tagB1 :: vgBInner (OV.padVec (OV.dim p) p.right[j]) ++ [tagB1] := by
    unfold qBlock; dsimp only
    rw [ite_eq_left
      (by omega : 2 * p.left.length ≤ cStar ∧ cStar < 2 * p.left.length + 2 * p.right.length)]
    simp only [show cStar % 2 = 1 by omega, decide_true,
      show (cStar - 2 * p.left.length) / 2 = j by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, vgB, tagPt,
      ↓reduceIte]
  have hq0 : ∃ mid0, ((List.range rStar).map (c0 + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++
      (qBlock p cStar ++ wB ::
        (((List.range kPost).map (cStar + 1 + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++
          ((List.range (M - (cStar + 1 + kPost))).map (cStar + 1 + kPost + ·)).flatMap
            (fun c => qBlock p c ++ [wB]))) = tagB1 :: mid0 := by
    rcases Nat.eq_zero_or_pos rStar with hr | hr
    · rw [hr, hqStar]
      simp only [List.range_zero, List.map_nil, List.flatMap_nil, List.nil_append,
        List.cons_append, List.append_assoc]
      exact ⟨_, rfl⟩
    · obtain ⟨r', hr'⟩ : ∃ r', rStar = 1 + r' := ⟨rStar - 1, by omega⟩
      rw [hr', List.range_add, List.map_append, List.flatMap_append]
      obtain ⟨mid, hm⟩ := qBlock_split p c0
      simp only [List.range_one, List.map_singleton, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Nat.add_zero, hm, show c0 % 2 = 1 by omega, decide_true, tagPt,
        List.cons_append, List.append_assoc]
      exact ⟨_, rfl⟩
  obtain ⟨mid0, hq0⟩ := hq0
  have hQrew : wB :: ((List.range c0).flatMap (fun c => qBlock p c ++ [wB]) ++
      (((List.range rStar).map (c0 + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++
        (qBlock p cStar ++ wB ::
          (((List.range kPost).map (cStar + 1 + ·)).flatMap (fun c => qBlock p c ++ [wB]) ++
            ((List.range (M - (cStar + 1 + kPost))).map (cStar + 1 + kPost + ·)).flatMap
              (fun c => qBlock p c ++ [wB]))))) =
      (wB :: (List.range c0).flatMap (fun c => qBlock p c ++ [wB])) ++ tagB1 :: mid0 := by
    rw [List.cons_append, hq0]
  rw [hQrew]
  refine walksUnder_prefixRight (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · decide
      · exact qBlocks_compat_sP p (List.range c0) y hy)
    (.stepLeft (by decide) ?_)
  have hbody : WalksUnder pointDistSq thrSq
      ((List.range rStar).flatMap (fun r => wA :: pBlock p r) ++
        wA :: (pBlock p rStar ++
          (((List.range kPost).map (rStar + 1 + ·)).flatMap (fun r => wA :: pBlock p r) ++
            [wA, gateOut, sP])))
      (tagB1 :: mid0) := by
    rw [← hq0, show (List.range rStar).flatMap (fun r => wA :: pBlock p r) =
        ((List.range rStar).map (0 + ·)).flatMap (fun r => wA :: pBlock p r) by simp,
      hqStar, show pBlock p rStar = vgA (OV.padVec (OV.dim p) p.left[i]) by
        simp [pBlock, rStar, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]]
    simp only [List.cons_append, List.append_assoc]
    refine walksUnder_skipPre p rStar 0 c0 ?_
    have hpost := walksUnder_skipPost p kPost (rStar + 1) cStar tagB1 (by decide)
      (qBlocks_compat_sP p ((List.range (M - (cStar + 1 + kPost))).map (cStar + 1 + kPost + ·)))
      (fun hk => by omega) (fun _ => by omega)
    have horthPad := (OV.orthogonal_padVec_iff
      (OV.length_le_dim_of_mem_left (List.getElem_mem hi))).mpr horth
    obtain ⟨tP, htP⟩ := range_flatMap_wA_cons p kPost (rStar + 1) [gateOut, sP]
    rw [htP] at hpost ⊢
    have hmatch := walksUnder_vgA_vgBInner (by simp) horthPad hpost
    have hAne : ∃ t, vgA (OV.padVec (OV.dim p) p.left[i]) = ptSA :: t := by
      cases OV.padVec (OV.dim p) p.left[i] <;> exact ⟨_, rfl⟩
    have hBne : ∃ t, vgBInner (OV.padVec (OV.dim p) p.right[j]) = ptSB :: t := by
      cases OV.padVec (OV.dim p) p.right[j] <;> exact ⟨_, rfl⟩
    obtain ⟨tA, htA⟩ := hAne; obtain ⟨tB, htB⟩ := hBne
    simp only [htA, htB, List.cons_append] at hmatch ⊢
    exact .stepBoth (by decide) hmatch
  exact walksUnder_stepLeft_append (by decide) hbody

end FrechetReduction

end Cslib.Complexity
