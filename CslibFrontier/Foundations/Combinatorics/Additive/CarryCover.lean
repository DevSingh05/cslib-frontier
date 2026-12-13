/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Combinatorics.Additive.FourTriangleTransfer
import CslibFrontier.Foundations.Combinatorics.Additive.GreedySumset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Induced matchings in partial addition tables modulo four

## Main result

The original finite transfer `Cslib.Layered.four_partial` applies to arbitrary subsets
of the zero-sum triples in a power of the cyclic group of order four. It uses two
binary induced matchings. Their combined ambient size is bounded in terms of
the ratio of edge count to vertex cover size, with a logarithmic factor squared.

## Proof

Give each edge a label recording all three parity words. A cover may buy either
a whole vertex or just one label at that vertex. Vary the relative cost dyadically
to find a scale at which the cover must still buy many labels. Order the three
colors and cut the cover where the cost drops most. This singles out one color
where the label of a cross edge can be recovered from its selected vertex.

Allow individual edges as a third purchase. A second dyadic argument leaves
many edges while bounding both degrees and degrees within each label. Two
independent linear maps now suffice to separate incident competitors. Put
the entire carry correction at the distinguished color. This makes the second
map usable even when the other two marks have different parity labels.
-/

open Finset Matrix

namespace Cslib.Layered

/-! ## Covers by vertices and labeled vertices -/

section

variable {E X L : Type}

/-- The cover pays for a vertex or for the label of this edge at that vertex. -/
private def Hits (x : Fin 3 → E → X) (q : E → L) (S : Finset (Fin 3 × X))
    (D : Finset ((Fin 3 × X) × L)) (e : E) : Prop :=
  ∃ v, (v, x v e) ∈ S ∨ ((v, x v e), q e) ∈ D

open scoped Classical in
/-- Minimum cost when a vertex costs `A` and a labeled incidence costs one. -/
private noncomputable def coverCost (x : Fin 3 → E → X) (q : E → L) (A : ℕ) (F : Finset E) : ℕ :=
  Nat.find (show ∃ k : ℕ, ∃ (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)),
    (∀ e ∈ F, Hits x q S D e) ∧ A * #S + #D = k from by
    refine ⟨_, ∅, F.image (fun e => ((0, x 0 e), q e)), ?_, rfl⟩
    exact fun e he => ⟨0, Or.inr (mem_image_of_mem _ he)⟩)

private def HasShortLists [DecidableEq X] (A : ℕ) (D : Finset ((Fin 3 × X) × L)) : Prop :=
  ∀ w : Fin 3 × X, #{d ∈ D | d.1 = w} ≤ A

private theorem cost_le (x : Fin 3 → E → X) (q : E → L) (A : ℕ) (F : Finset E)
    (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L))
    (h : ∀ e ∈ F, Hits x q S D e) : coverCost x q A F ≤ A * #S + #D := by
  classical
  unfold coverCost
  exact Nat.find_min' _ ⟨S, D, h, rfl⟩

private theorem cost_witness (x : Fin 3 → E → X) (q : E → L) (A : ℕ) (F : Finset E) :
    ∃ (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)),
      (∀ e ∈ F, Hits x q S D e) ∧ A * #S + #D = coverCost x q A F := by
  classical
  unfold coverCost
  exact Nat.find_spec (p := fun k => ∃ (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)),
    (∀ e ∈ F, Hits x q S D e) ∧ A * #S + #D = k) _

private theorem cost_card (x : Fin 3 → E → X) (q : E → L) (A : ℕ) (F : Finset E) :
    coverCost x q A F ≤ #F := by
  classical
  refine (cost_le x q A F ∅ (F.image fun e => (((0 : Fin 3), x 0 e), q e))
    (fun e he => ⟨0, Or.inr (mem_image_of_mem _ he)⟩)).trans ?_
  simpa using (card_image_le (s := F) (f := fun e => (((0 : Fin 3), x 0 e), q e)) :
    #(F.image fun e => (((0 : Fin 3), x 0 e), q e)) ≤ #F)

private theorem lists_of_min [DecidableEq X] (x : Fin 3 → E → X) (q : E → L) (A : ℕ)
    (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L))
    (h : ∀ S' D', (∀ e, Hits x q S D e → Hits x q S' D' e) →
      A * #S + #D ≤ A * #S' + #D') : HasShortLists A D := by
  intro w
  have hl := h (insert w S) (D.filter fun d => d.1 ≠ w) (by
    rintro e ⟨v, hv | hv⟩
    · exact ⟨v, Or.inl (mem_insert_of_mem hv)⟩
    by_cases he : (v, x v e) = w
    · exact ⟨v, Or.inl (mem_insert.mpr (Or.inl he))⟩
    exact ⟨v, Or.inr (mem_filter.mpr ⟨hv, he⟩)⟩)
  have hc := Nat.mul_le_mul_left A (card_insert_le w S)
  rw [mul_add, mul_one] at hc
  have hd : #{d ∈ D | d.1 = w} + #{d ∈ D | d.1 ≠ w} = #D := card_filter_add_card_filter_not _
  omega

/-- A dyadic drop in the normalized price. -/
private theorem dyadic (c : ℕ → ℕ) (m l : ℕ) (hm : 0 < m)
    (h0 : m ≤ c 1) (hl : 2 * c (2 ^ l) ≤ 2 ^ l * m) :
    ∃ A : ℕ, 0 < A ∧ m * A + 2 * l * c (2 * A) ≤ 2 * l * (2 * c A) := by
  by_contra! h
  have hpos : 0 < l := by
    by_contra! hl'
    rw [show l = 0 by omega, pow_zero, one_mul] at hl
    omega
  let P (i : ℕ) := 2 ^ i * (2 * l * m)
  let Q (i : ℕ) := 2 * l * c (2 ^ i) + i * (m * 2 ^ i)
  have step (i : ℕ) : 2 * Q i < Q (i + 1) := by
    have e := h (2 ^ i) (Nat.pow_pos (by decide))
    unfold Q
    rw [pow_succ']
    calc
      _ = 2 * l * (2 * c (2 ^ i)) + 2 * i * (m * 2 ^ i) := by ring
      _ < (m * 2 ^ i + 2 * l * c (2 * 2 ^ i)) + 2 * i * (m * 2 ^ i) :=
        Nat.add_lt_add_right e _
      _ ≤ _ := by rw [show (i + 1) * (m * (2 * 2 ^ i)) =
        m * 2 ^ i + 2 * i * (m * 2 ^ i) + m * 2 ^ i by ring]; omega
  have strict (i : ℕ) : P (i + 1) < Q (i + 1) := by
    induction i with
    | zero =>
      refine lt_of_le_of_lt ?_ (step 0)
      simp only [P, Q, pow_zero, zero_mul, add_zero]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h0)
    | succ i ih =>
      refine lt_trans ?_ (step (i + 1))
      unfold P
      rw [pow_succ' _ (i + 1), mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ih (by decide)
  have bad : P l < Q l := Nat.sub_add_cancel hpos ▸ strict (l - 1)
  refine (not_le_of_gt bad) ?_
  calc
    Q l = l * (2 * c (2 ^ l)) + l * (m * 2 ^ l) := by unfold Q; ring
    _ ≤ l * (2 ^ l * m) + l * (m * 2 ^ l) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left l hl) _
    _ = P l := by unfold P; ring

end

/-! ## Choosing the color that will carry the correction -/

section

variable {E X L : Type}

private theorem residual_le (x : Fin 3 → E → X) (q : E → L) (A : ℕ) (F G : Finset E)
    (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L))
    (hc : ∀ e ∈ F, Hits x q S D e ∨ e ∈ G) :
    coverCost x q A F ≤ A * #S + #D + coverCost x q A G := by
  classical
  obtain ⟨U, C, hu, hC⟩ := cost_witness x q A G
  refine (cost_le x q A F (S ∪ U) (D ∪ C) ?_).trans ?_
  · intro e he
    rcases hc e he with ⟨v, hv | hv⟩ | hg
    · exact ⟨v, Or.inl (mem_union_left _ hv)⟩
    · exact ⟨v, Or.inr (mem_union_left _ hv)⟩
    obtain ⟨v, hv | hv⟩ := hu e hg
    · exact ⟨v, Or.inl (mem_union_right _ hv)⟩
    exact ⟨v, Or.inr (mem_union_right _ hv)⟩
  have h := Nat.mul_le_mul_left A (card_union_le S U)
  rw [mul_add] at h
  have := card_union_le D C
  omega

private theorem cut (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (A : ℕ)
    (D : Finset ((Fin 3 × X) × L)) (hc : ∀ e ∈ F, ∃ v, ((v, x v e), q e) ∈ D) :
    ∃ (w : Fin 3) (T : ℕ → Finset E),
      (∀ (k : ℕ) e, e ∈ T k ↔ e ∈ F ∧ ∀ v : Fin 3, v.val < k → ((v, x v e), q e) ∉ D) ∧
      coverCost x q A F + 3 * coverCost x q A (T (w.val + 1)) ≤ 3 * coverCost x q A (T w.val) := by
  classical
  let T (k : ℕ) := F.filter fun e => ∀ v : Fin 3, v.val < k → ((v, x v e), q e) ∉ D
  have h0 : T 0 = F := by simp [T]
  have h3 : T 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hf, hn⟩ := mem_filter.mp he
    obtain ⟨v, hv⟩ := hc e hf
    exact hn v v.isLt hv
  have hz := cost_card x q A (T 3)
  rw [h3, card_empty] at hz
  have h : ∃ w : Fin 3, coverCost x q A F + 3 * coverCost x q A (T (w.val + 1)) ≤
      3 * coverCost x q A (T w.val) := by
    by_contra! he
    have a : 3 * coverCost x q A (T 0) < coverCost x q A F + 3 * coverCost x q A (T 1) := he 0
    have b : 3 * coverCost x q A (T 1) < coverCost x q A F + 3 * coverCost x q A (T 2) := he 1
    have c : 3 * coverCost x q A (T 2) < coverCost x q A F + 3 * coverCost x q A (T 3) := he 2
    rw [h0] at a
    rw [h3] at c
    omega
  obtain ⟨w, hw⟩ := h
  exact ⟨w, T, fun _ _ => mem_filter, hw⟩

variable [DecidableEq X]

/-- Select a priority color by cutting between successive tails of the ordered cover.
A second cover of the smaller tail ensures that an assembled edge surviving the lists
has the priority color's label, even when its other marks carry different labels. -/
private theorem priority (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (A : ℕ)
    (D : Finset ((Fin 3 × X) × L)) (hd : HasShortLists A D)
    (hc : ∀ e ∈ F, ∃ v, ((v, x v e), q e) ∈ D) :
    ∃ (w : Fin 3) (R : Finset E) (Z : Finset ((Fin 3 × X) × L)),
      HasShortLists (2 * A) Z ∧ R ⊆ F ∧ coverCost x q A F ≤ 3 * coverCost x q A R ∧
      ∀ e ∈ F, ∀ i : Fin 3 → E, (∀ v, i v ∈ R) → (∀ v, x v (i v) = x v e) →
        (∀ v, ((v, x v e), q e) ∈ Z → q (i v) = q e) → e ∈ R ∧ q (i w) = q e := by
  classical
  obtain ⟨w, T, ht, hgap⟩ := cut x q F A D hc
  obtain ⟨S, U, hs, hu⟩ := cost_witness x q A (T (w.val + 1))
  have hlu : HasShortLists A U := lists_of_min x q A S U fun S' U' h => by
    rw [hu]
    exact cost_le x q _ _ _ _ (fun e he => h e (hs e he))
  let R := (T w.val).filter fun e => ¬ Hits x q S U e
  refine ⟨w, R, D ∪ U, ?_, fun e he => ((ht _ _).mp (mem_filter.mp he).1).1, ?_, ?_⟩
  · intro a
    rw [filter_union, two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hd a) (hlu a))
  · have h := residual_le x q A (T w.val) R S U (fun e he =>
      or_iff_not_imp_left.mpr fun hn => mem_filter.mpr ⟨he, hn⟩)
    omega
  intro e he i hi hx hz
  have hi' v := (mem_filter.mp (hi v)).2
  have hne : ¬ Hits x q S U e := by
    rintro ⟨v, hv | hv⟩
    · exact hi' v ⟨v, Or.inl (by rw [hx]; exact hv)⟩
    exact hi' v ⟨v, Or.inr (by rw [hx, hz v (mem_union_right _ hv)]; exact hv)⟩
  have hpre (v : Fin 3) (hv : v.val < w.val) : ((v, x v e), q e) ∉ D := by
    intro hm
    apply ((ht _ _).mp (mem_filter.mp (hi v)).1).2 v hv
    rw [hx, hz v (mem_union_left _ hm)]
    exact hm
  refine ⟨mem_filter.mpr ⟨(ht _ _).mpr ⟨he, hpre⟩, hne⟩, hz w (mem_union_left _ ?_)⟩
  by_contra hn
  apply hne
  refine hs e ((ht _ _).mpr ⟨he, ?_⟩)
  intro v hv
  by_cases h : v = w
  · exact h ▸ hn
  exact hpre v (by omega)

end

/-! ## The price of a vertex -/

section

variable {E X L : Type}

private theorem initial_price (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (m : ℕ)
    (hc : ∀ S : Finset (Fin 3 × X), #S < m → ∃ e ∈ F, ∀ v, (v, x v e) ∉ S)
    (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L))
    (hh : ∀ e ∈ F, Hits x q S D e) : m ≤ 1 * #S + #D := by
  classical
  by_contra! h
  have hs : #(S ∪ D.image Prod.fst) < m := by
    rw [one_mul] at h
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) h
  obtain ⟨e, he, hv⟩ := hc _ hs
  obtain ⟨v, hv' | hv'⟩ := hh e he
  · exact hv v (mem_union_left _ hv')
  exact hv v (mem_union_right _ (mem_image_of_mem Prod.fst hv'))

variable [DecidableEq X]

private theorem leftover (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (A : ℕ)
    (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L))
    (hh : ∀ e ∈ F, Hits x q S D e) (he : A * #S + #D = coverCost x q A F) :
    coverCost x q A (F.filter fun e => ∀ v, (v, x v e) ∉ S) = #D := by
  let G := F.filter fun e => ∀ v, (v, x v e) ∉ S
  apply le_antisymm
  · have h : ∀ e ∈ G, Hits x q ∅ D e := by
      intro e hg
      obtain ⟨hf, hs⟩ := mem_filter.mp hg
      obtain ⟨v, hv | hv⟩ := hh e hf
      · exact (hs v hv).elim
      exact ⟨v, Or.inr hv⟩
    simpa using cost_le x q A G ∅ D h
  have h : ∀ e ∈ F, Hits x q S ∅ e ∨ e ∈ G := by
    intro e hf
    by_cases hs : ∀ v, (v, x v e) ∉ S
    · exact Or.inr (mem_filter.mpr ⟨hf, hs⟩)
    push Not at hs
    obtain ⟨v, hv⟩ := hs
    exact Or.inl ⟨v, Or.inl hv⟩
  have hle := residual_le x q A F G S ∅ h
  rw [← he, card_empty, add_zero] at hle
  exact Nat.le_of_add_le_add_left hle

/-- A scale at which an optimal cover still pays substantially for individual labels. -/
private theorem vertex_scale (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (m l : ℕ)
    (hm : 0 < m) (hc : ∀ S : Finset (Fin 3 × X), #S < m → ∃ e ∈ F, ∀ v, (v, x v e) ∉ S)
    (hl : 2 * #F ≤ 2 ^ l * m) :
    ∃ (A : ℕ) (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)),
      0 < A ∧ HasShortLists A D ∧ (∀ e ∈ F, Hits x q S D e) ∧ m * A ≤ 4 * l * #D ∧
      coverCost x q A (F.filter fun e => ∀ v, (v, x v e) ∉ S) = #D := by
  have h0 : m ≤ coverCost x q 1 F := by
    obtain ⟨S, D, hh, he⟩ := cost_witness x q 1 F
    exact (initial_price x q F m hc S D hh).trans_eq he
  obtain ⟨a, ha, hgap⟩ := dyadic (fun i => coverCost x q i F) m l hm h0
    ((Nat.mul_le_mul_left 2 (cost_card x q (2 ^ l) F)).trans hl)
  obtain ⟨S, D, hh, he⟩ := cost_witness x q (2 * a) F
  refine ⟨2 * a, S, D, Nat.mul_pos (by decide) ha, ?_, hh, ?_, leftover x q F _ S D hh he⟩
  · apply lists_of_min x q (2 * a) S D
    intro U C h
    exact he.le.trans (cost_le x q _ F U C (fun e hf => h _ (hh e hf)))
  have hle := Nat.mul_le_mul_left (2 * l) (Nat.mul_le_mul_left 2 (cost_le x q a F S D hh))
  have haux : m * a + 2 * l * (2 * a * #S + #D) ≤ 2 * l * (2 * (a * #S + #D)) :=
    (by rw [he]; exact hgap.trans hle)
  have hD : m * a ≤ 2 * l * #D := by
    apply Nat.le_of_add_le_add_right (b := 2 * l * (2 * a * #S + #D))
    exact haux.trans_eq (by ring)
  calc
    _ = 2 * (m * a) := by ring
    _ ≤ 2 * (2 * l * #D) := Nat.mul_le_mul_left 2 hD
    _ = _ := by ring

end

/-! ## Paying for individual edges -/

section

variable {E X L : Type} [DecidableEq X] [DecidableEq L]

omit [DecidableEq X] [DecidableEq L] in
private theorem paid_min (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (A B : ℕ) :
    ∃ (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)) (J : Finset E),
      J ⊆ F ∧ (∀ e ∈ F, e ∈ J ↔ ¬ Hits x q S D e) ∧
      ∀ S' D' (J' : Finset E), (∀ e ∈ F, Hits x q S' D' e ∨ e ∈ J') →
        B * (A * #S + #D) + #J ≤ B * (A * #S' + #D') + #J' := by
  classical
  have ex : ∃ k : ℕ, ∃ (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)) (J : Finset E),
      (∀ e ∈ F, Hits x q S D e ∨ e ∈ J) ∧
      B * (A * #S + #D) + #J = k := ⟨_, ∅, ∅, F, fun _ h => Or.inr h, rfl⟩
  obtain ⟨S, D, J, hJ, h⟩ := Nat.find_spec ex
  refine ⟨S, D, F.filter fun e => ¬ Hits x q S D e, filter_subset _ _,
    fun e he => by simp only [mem_filter, he, true_and], ?_⟩
  intro S' D' J' h'
  have sub : (F.filter fun e => ¬ Hits x q S D e) ⊆ J := by
    intro e he
    obtain ⟨hf, hn⟩ := mem_filter.mp he
    exact (hJ e hf).resolve_left hn
  exact (Nat.add_le_add_left (card_le_card sub) _).trans
    (h.le.trans (Nat.find_min' ex ⟨S', D', J', h', rfl⟩))

private theorem paid_degree (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (A B : ℕ)
    (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)) (J : Finset E)
    (he : ∀ e ∈ F, e ∈ J ↔ ¬ Hits x q S D e)
    (hm : ∀ S' D' (J' : Finset E), (∀ e ∈ F, Hits x q S' D' e ∨ e ∈ J') →
      B * (A * #S + #D) + #J ≤ B * (A * #S' + #D') + #J') :
    (∀ v i, #{e ∈ J | x v e = x v i} ≤ A * B) ∧
    (∀ v i, #{e ∈ J | x v e = x v i ∧ q e = q i} ≤ B) := by
  constructor
  · intro v i
    let w := (v, x v i)
    have h := hm (insert w S) D (J.filter fun e => x v e ≠ x v i) (by
      intro e hf
      by_cases hx : x v e = x v i
      · exact Or.inl ⟨v, Or.inl (mem_insert.mpr (Or.inl (by rw [hx])))⟩
      by_cases h : Hits x q S D e
      · obtain ⟨c, hc⟩ := h
        exact Or.inl ⟨c, hc.imp_left (mem_insert_of_mem ·)⟩
      exact Or.inr (mem_filter.mpr ⟨(he e hf).mpr h, hx⟩))
    have hc := Nat.mul_le_mul_left B (Nat.add_le_add_left
      (Nat.mul_le_mul_left A (card_insert_le w S)) #D)
    rw [add_comm #D, add_comm #D (_ * (_ + 1)), mul_add A #S, mul_one,
      add_right_comm (A * #S) A #D, mul_add B (A * #S + #D), mul_comm B A] at hc
    have ht : #{e ∈ J | x v e = x v i} + #{e ∈ J | x v e ≠ x v i} = #J :=
      card_filter_add_card_filter_not _
    omega
  · intro v i
    let w := ((v, x v i), q i)
    have h := hm S (insert w D) (J.filter fun e => ¬ (x v e = x v i ∧ q e = q i)) (by
      intro e hf
      by_cases hx : x v e = x v i ∧ q e = q i
      · exact Or.inl ⟨v, Or.inr (mem_insert.mpr (Or.inl (by rw [hx.1, hx.2])))⟩
      by_cases h : Hits x q S D e
      · obtain ⟨c, hc⟩ := h
        exact Or.inl ⟨c, hc.imp_right (mem_insert_of_mem ·)⟩
      exact Or.inr (mem_filter.mpr ⟨(he e hf).mpr h, hx⟩))
    have hc := Nat.mul_le_mul_left B (Nat.add_le_add_left (card_insert_le w D) (A * #S))
    rw [← add_assoc, mul_add B (A * #S + #D), mul_one] at hc
    have ht := card_filter_add_card_filter_not (s := J) (fun e => x v e = x v i ∧ q e = q i)
    omega

/-- Choose a scale where paying for individual edges gives a large bounded-degree
residual set and a short list of excluded labels at each vertex. -/
private theorem edge_scale (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (A l : ℕ)
    (hp : 0 < coverCost x q A F) (hl : 2 * #F ≤ 2 ^ l * coverCost x q A F) :
    ∃ (B : ℕ) (S : Finset (Fin 3 × X)) (D : Finset ((Fin 3 × X) × L)) (J : Finset E),
      0 < B ∧ HasShortLists A D ∧ J ⊆ F ∧ (∀ e ∈ F, e ∈ J ↔ ¬ Hits x q S D e) ∧
      (∀ v i, #{e ∈ J | x v e = x v i} ≤ A * B) ∧
      (∀ v i, #{e ∈ J | x v e = x v i ∧ q e = q i} ≤ B) ∧
      coverCost x q A F * B ≤ 4 * l * #J := by
  choose S D J hs he hm using paid_min x q F A
  let C (B : ℕ) := B * (A * #(S B) + #(D B)) + #(J B)
  have cover (B : ℕ) (e : E) (hf : e ∈ F) : Hits x q (S B) (D B) e ∨ e ∈ J B :=
    or_iff_not_imp_left.mpr ((he B e hf).mpr)
  have h₁ : coverCost x q A F ≤ C 1 := by
    let U := (J 1).image fun e => (((0 : Fin 3), x 0 e), q e)
    refine (cost_le x q A F (S 1) (D 1 ∪ U) ?_).trans ?_
    · intro e hf
      rcases cover 1 e hf with ⟨v, h⟩ | hj
      · exact ⟨v, h.imp_right (mem_union_left _ ·)⟩
      exact ⟨0, Or.inr (mem_union_right _ (mem_image_of_mem _ hj))⟩
    · have hu : #U ≤ #(J 1) := card_image_le
      have hb := card_union_le (D 1) U
      simp only [C, one_mul]
      omega
  have h₂ : C (2 ^ l) ≤ #F := by
    simpa only [C, card_empty, mul_zero, zero_add] using
      hm (2 ^ l) ∅ ∅ F (fun _ hf => Or.inr hf)
  obtain ⟨B, hb, h⟩ := dyadic C _ l hp h₁ ((Nat.mul_le_mul_left 2 h₂).trans hl)
  let b := 2 * B
  have hb' : 0 < b := by unfold b; omega
  obtain ⟨hv, hq⟩ := paid_degree x q F A b (S b) (D b) (J b) (he b) (hm b)
  refine ⟨b, S b, D b, J b, hb', lists_of_min x q A (S b) (D b) ?_, hs b, he b, hv, hq, ?_⟩
  · intro S' D' h'
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right
      (hm b S' D' (J b) (fun e hf => (cover b e hf).imp_left (h' e)))) hb'
  have ht : 2 * C B ≤ C b + #(J b) := by
    refine (Nat.mul_le_mul_left 2 (hm B (S b) (D b) (J b) (cover b))).trans ?_
    unfold C b
    exact le_of_eq (by ring)
  have hi := h.trans (Nat.mul_le_mul_left (2 * l) ht)
  rw [mul_add (2 * l) (C b)] at hi
  have hs' : coverCost x q A F * B ≤ 2 * l * #(J b) := by
    rw [add_comm (coverCost x q A F * B)] at hi
    exact Nat.le_of_add_le_add_left hi
  calc
    _ = 2 * (coverCost x q A F * B) := by unfold b; ring
    _ ≤ 2 * (2 * l * #(J b)) := Nat.mul_le_mul_left _ hs'
    _ = _ := by ring

end

/-! ## Combining the two bounds -/

section

variable {E X L : Type} [DecidableEq X] [DecidableEq L]

private theorem next_scale {m l f r c : ℕ} (hl : 0 < l)
    (ht : 24 * l * f ≤ 2 ^ l * m) (hr : r ≤ f) (hm : m ≤ 12 * l * c) :
    2 * r ≤ 2 ^ l * c := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (show 0 < 12 by decide) hl)
  calc
    12 * l * (2 * r) = 24 * l * r := by ring
    _ ≤ 2 ^ l * m := (Nat.mul_le_mul_left _ hr).trans ht
    _ ≤ 2 ^ l * (12 * l * c) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

/-- A class of edges with a common priority color and controlled degrees
for both the vertex and the vertex-label projections. -/
private theorem regular_layers (x : Fin 3 → E → X) (q : E → L) (F : Finset E) (m l : ℕ)
    (hm : 0 < m) (hl : 0 < l) (ht : 24 * l * #F ≤ 2 ^ l * m)
    (hc : ∀ S : Finset (Fin 3 × X), #S < m → ∃ e ∈ F, ∀ v, (v, x v e) ∉ S) :
    ∃ (A B : ℕ) (w : Fin 3) (J : Finset E) (Z : Finset ((Fin 3 × X) × L)),
      0 < A ∧ 0 < B ∧ J ⊆ F ∧ HasShortLists (3 * A) Z ∧ m * (A * B) ≤ 48 * l ^ 2 * #J ∧
      (∀ v i, #{e ∈ J | x v e = x v i} ≤ A * B) ∧
      (∀ v i, #{e ∈ J | x v e = x v i ∧ q e = q i} ≤ B) ∧
      ∀ e ∈ F, ∀ i : Fin 3 → E, (∀ v, i v ∈ J) → (∀ v, x v (i v) = x v e) →
        (∀ v, ((v, x v e), q e) ∈ Z → q (i v) = q e) → e ∈ J ∧ q (i w) = q e := by
  obtain ⟨A, S, D, ha, hd, hcov, hd', hG⟩ := vertex_scale x q F m l hm hc
    ((Nat.mul_le_mul_right #F (show 2 ≤ 24 * l by omega)).trans ht)
  let G := F.filter fun e => ∀ v, (v, x v e) ∉ S
  have hg : ∀ e ∈ G, ∃ v, ((v, x v e), q e) ∈ D := by
    intro e he
    obtain ⟨hf, hs⟩ := mem_filter.mp he
    obtain ⟨v, hv⟩ := hcov e hf
    exact ⟨v, hv.resolve_left (hs v)⟩
  obtain ⟨w, R, U, hu, hr, hcost, hp⟩ := priority x q G A D hd hg
  have hR : R ⊆ F := hr.trans (filter_subset _ _)
  have hA : m * A ≤ 12 * l * coverCost x q A R := by
    rw [← hG] at hd'
    exact hd'.trans ((Nat.mul_le_mul_left _ hcost).trans_eq (by ring))
  have hm' : m ≤ 12 * l * coverCost x q A R := (Nat.le_mul_of_pos_right m ha).trans hA
  have hpos := Nat.pos_of_mul_pos_left (hm.trans_le hm')
  obtain ⟨B, T, V, J, hb, hv, hj, hiff, hdeg, hlabel, hB⟩ := edge_scale x q R A l hpos
    (next_scale hl ht (card_le_card hR) hm')
  refine ⟨A, B, w, J, U ∪ V, ha, hb, hj.trans hR, ?_, ?_, hdeg, hlabel, ?_⟩
  · intro a
    rw [filter_union, show 3 * A = 2 * A + A by omega]
    exact (card_union_le _ _).trans (Nat.add_le_add (hu a) (hv a))
  · rw [← mul_assoc]
    refine (Nat.mul_le_mul_right B hA).trans ?_
    rw [mul_assoc (12 * l)]
    exact (Nat.mul_le_mul_left _ hB).trans_eq (by ring)
  intro e he i hi hx hz
  have heG : e ∈ G := mem_filter.mpr ⟨he, fun v => by
    rw [← hx v]
    exact (mem_filter.mp (hr (hj (hi v)))).2 v⟩
  obtain ⟨heR, hw⟩ := hp e heG i (fun v => hj (hi v)) hx
    (fun v h => hz v (mem_union_left _ h))
  refine ⟨(hiff e heR).mpr ?_, hw⟩
  rintro ⟨v, hs⟩
  apply (hiff _ (hj (hi v))).mp (hi v)
  refine ⟨v, ?_⟩
  rw [hx]
  exact hs.imp_right fun h => by rw [hz v (mem_union_right _ h)]; exact h

end

/-! ## Independent linear maps -/

section

private theorem one_hash {L : Type} {p n : ℕ} [Fact p.Prime] (a : ℕ)
    (l : L → Fin 3 → Fin n → ZMod p) (li : Function.Injective l)
    (lz : ∀ x, l x 0 + l x 1 + l x 2 = 0) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → L → Fin 3 → Fin a → ZMod p),
      (∀ s x, f s x 0 + f s x 1 + f s x 2 = 0) ∧
      (∀ s x y v, l x v = l y v → f s x v = f s y v) ∧
      (∀ x y, x ≠ y → #{s | f s x = f s y} * p ^ a ≤ Fintype.card Ω) := by
  refine ⟨Matrix (Fin a) (Fin n) (ZMod p), inferInstance, inferInstance,
    fun M x v => M *ᵥ l x v, ?_, ?_, ?_⟩
  · intro M x
    rw [← mulVec_add, ← mulVec_add, lz, mulVec_zero]
  · intro M x y v h
    exact congrArg (fun z => M *ᵥ z) h
  intro x y h
  obtain ⟨v, hv⟩ := Function.ne_iff.mp (li.ne h)
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (GreedySumset.zero_count _ (sub_ne_zero.mpr hv) a).le
  intro M hM
  exact mem_filter.mpr ⟨mem_univ _, by
    rw [mulVec_sub]
    exact sub_eq_zero.mpr (congrFun (mem_filter.mp hM).2 v)⟩

/-- Independent linear maps preserve the two zero sums and multiply the two
collision probabilities for pairs that differ on both levels. -/
private theorem hashes {L H : Type} {p r n m a b : ℕ} [Fact p.Prime] [Fact r.Prime]
    (l : L → Fin 3 → Fin n → ZMod p) (h : H → Fin 3 → Fin m → ZMod r)
    (li : Function.Injective l) (hi : Function.Injective h)
    (lz : ∀ x, l x 0 + l x 1 + l x 2 = 0) (hz : ∀ x, h x 0 + h x 1 + h x 2 = 0) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (f : Ω → L → Fin 3 → Fin a → ZMod p) (g : Ω → H → Fin 3 → Fin b → ZMod r),
      (∀ s x, f s x 0 + f s x 1 + f s x 2 = 0) ∧
      (∀ s x, g s x 0 + g s x 1 + g s x 2 = 0) ∧
      (∀ s x y v, l x v = l y v → f s x v = f s y v) ∧
      (∀ s x y v, h x v = h y v → g s x v = g s y v) ∧
      (∀ x y, x ≠ y → #{s | f s x = f s y} * p ^ a ≤ Fintype.card Ω) ∧
      (∀ x y, x ≠ y → #{s | g s x = g s y} * r ^ b ≤ Fintype.card Ω) ∧
      (∀ x y u v, x ≠ y → u ≠ v →
        #{s | f s x = f s y ∧ g s u = g s v} * (p ^ a * r ^ b) ≤ Fintype.card Ω) := by
  obtain ⟨A, _, _, f, fz, fl, fc⟩ := one_hash a l li lz
  obtain ⟨B, _, _, g, gz, gl, gc⟩ := one_hash b h hi hz
  refine ⟨A × B, inferInstance, inferInstance, fun s => f s.1, fun s => g s.2,
    fun s => fz s.1, fun s => gz s.2, fun s => fl s.1, fun s => gl s.2, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [← univ_product_univ, filter_product_left (fun s => f s x = f s y), card_product,
      card_univ, mul_right_comm, Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (fc x y hxy)
  · intro x y hxy
    rw [← univ_product_univ, filter_product_right (fun s => g s x = g s y), card_product,
      card_univ, mul_assoc, Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (gc x y hxy)
  intro x y u v hxy huv
  rw [← univ_product_univ, filter_product (fun s => f s x = f s y) (fun s => g s u = g s v),
    card_product, mul_mul_mul_comm, Fintype.card_prod]
  exact Nat.mul_le_mul (fc x y hxy) (gc u v huv)

end

/-! ## Counting collisions -/

section

variable {E X L Ω U V : Type} [Fintype Ω]

private theorem test_count [DecidableEq Ω] {T : Type} (F : Finset T)
    (bad : T → Finset Ω) (p : ℕ) (hp : 0 < p) (hn : 18 * #F ≤ p)
    (h : ∀ t ∈ F, #(bad t) * p ≤ Fintype.card Ω) :
    18 * #(F.biUnion bad) ≤ Fintype.card Ω := by
  have ht : #(F.biUnion bad) * p ≤ #F * Fintype.card Ω := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    simpa using sum_le_sum h
  refine Nat.le_of_mul_le_mul_right ?_ hp
  rw [mul_assoc, mul_comm (Fintype.card Ω)]
  exact (Nat.mul_le_mul_left _ ht).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hn)

private theorem test_three [Nonempty Ω] (J : Finset E) (ok : E → Fin 3 → Ω → Prop)
    (h : ∀ i v, ∃ C : Finset Ω, 6 * #C ≤ Fintype.card Ω ∧ ∀ s ∉ C, ok i v s) :
    ∃ (s : Ω) (S : Finset E), S ⊆ J ∧ #J ≤ 2 * #S ∧ ∀ i ∈ S, ∀ v, ok i v s := by
  classical
  choose bad hb good using h
  have count (i : J) : 2 * #(univ.biUnion (bad i.val)) ≤ Fintype.card Ω := by
    have hsum := sum_le_sum (s := univ) (fun v _ => hb i.val v)
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hle : #(univ.biUnion (bad i.val)) ≤ ∑ v, #(bad i.val v) := card_biUnion_le
    omega
  obtain ⟨s, T, ht, hs⟩ := GreedySumset.avoid _ count
  rw [Fintype.card_coe] at ht
  refine ⟨s, T.image Subtype.val, image_subset_iff.mpr (fun i _ => i.property), ?_, ?_⟩
  · rwa [card_image_of_injective _ Subtype.val_injective]
  intro i hi v
  obtain ⟨e, he, rfl⟩ := mem_image.mp hi
  exact good e.val v s fun hm => hs e he (mem_biUnion.mpr ⟨v, mem_univ _, hm⟩)

variable [Nonempty Ω] [DecidableEq X] [DecidableEq L] [DecidableEq U] [DecidableEq V]

/-- Simultaneously rule out false list labels and collisions between incident edges.
Competitors with a common label use only the second hash. -/
private theorem separate (x : Fin 3 → E → X) (q : E → L) (J : Finset E)
    (Z : Finset ((Fin 3 × X) × L)) (A B P Q : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hp : 54 * A ≤ P) (hr : 18 * B ≤ Q) (hz : HasShortLists (3 * A) Z)
    (hd : ∀ v i, #{e ∈ J | x v e = x v i} ≤ A * B)
    (he : ∀ v i, #{e ∈ J | x v e = x v i ∧ q e = q i} ≤ B)
    (f : Ω → L → U) (g : Ω → E → V)
    (hf : ∀ x y, x ≠ y → #{s | f s x = f s y} * P ≤ Fintype.card Ω)
    (hg : ∀ x y, x ≠ y → #{s | g s x = g s y} * Q ≤ Fintype.card Ω)
    (hfg : ∀ x y u v, x ≠ y → u ≠ v →
      #{s | f s x = f s y ∧ g s u = g s v} * (P * Q) ≤ Fintype.card Ω) :
    ∃ (s : Ω) (S : Finset E), S ⊆ J ∧ #J ≤ 2 * #S ∧ ∀ i ∈ S, ∀ v,
      (∀ l, ((v, x v i), l) ∈ Z → f s l = f s (q i) → l = q i) ∧
      (∀ e ∈ J, x v e = x v i → f s (q e) = f s (q i) → g s e = g s i → e = i) := by
  classical
  refine test_three J (fun i v s => _ ∧ _) ?_
  intro i v
  let W := (Z.filter fun d => d.1 = (v, x v i)).filter fun d => d.2 ≠ q i
  let Y := (J.filter fun e => x v e = x v i ∧ q e = q i).erase i
  let R := (J.filter fun e => x v e = x v i).filter fun e => q e ≠ q i
  let C := W.biUnion fun d => univ.filter fun s => f s d.2 = f s (q i)
  let D := Y.biUnion fun e => univ.filter fun s => g s e = g s i
  let H := R.biUnion fun e => univ.filter fun s => f s (q e) = f s (q i) ∧ g s e = g s i
  have hC : 18 * #C ≤ Fintype.card Ω := by
    refine test_count W _ P (by omega) ?_ fun d h => hf _ _ (mem_filter.mp h).2
    have h : #W ≤ 3 * A := (card_filter_le _ _).trans (hz _)
    omega
  have hD : 18 * #D ≤ Fintype.card Ω := by
    refine test_count Y _ Q (by omega) ?_ fun e h => hg _ _ (mem_erase.mp h).1
    exact (Nat.mul_le_mul_left _ (card_erase_le.trans (he v i))).trans hr
  have hH : 18 * #H ≤ Fintype.card Ω := by
    refine test_count R _ (P * Q) (Nat.mul_pos (by omega) (by omega)) ?_ ?_
    · have h : #R ≤ A * B := (card_filter_le _ _).trans (hd v i)
      exact (Nat.mul_le_mul_left _ h).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul (by omega) (by omega))
    · intro e h
      have hn := (mem_filter.mp h).2
      exact hfg _ _ _ _ hn (fun heq => hn (congrArg q heq))
  refine ⟨C ∪ D ∪ H, ?_, ?_⟩
  · have h := card_union_le (C ∪ D) H
    have h' := card_union_le C D
    omega
  intro s hs
  simp only [mem_union, not_or] at hs
  constructor
  · intro l hl h
    by_contra hn
    apply hs.1.1
    exact mem_biUnion.mpr ⟨((v, x v i), l), mem_filter.mpr
      ⟨mem_filter.mpr ⟨hl, rfl⟩, hn⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  intro e hj hx hl hg'
  by_contra hn
  by_cases heq : q e = q i
  · apply hs.1.2
    exact mem_biUnion.mpr ⟨e, mem_erase.mpr ⟨hn, mem_filter.mpr ⟨hj, hx, heq⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hg'⟩⟩
  apply hs.2
  exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨hj, hx⟩, heq⟩,
    mem_filter.mpr ⟨mem_univ _, hl, hg'⟩⟩

end

/-! ## Recovering edges using two translated templates -/

section

variable {E X L : Type}

private theorem mark {G : Type} [AddCommGroup G] [Fintype G] (S : Finset E)
    (f : E → Fin 3 → G) (hf : ∀ i, f i 0 + f i 1 + f i 2 = 0)
    {r : ℕ} (y : Fin 3 → Fin r → G)
    (ht : ∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k) :
    ∃ U ⊆ S, #S * r ≤ #U * Fintype.card G ^ 2 ∧
      ∀ e, ∀ i : Fin 3 → E, (∀ v, i v ∈ U) → (∀ v, f (i v) v = f e v) →
        ∀ v, f e = f (i v) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, empty_subset _, by simp, fun _ _ hi => (notMem_empty _ (hi 0)).elim⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨U, hu, hn, g, c, hg, hc⟩ :=
    QuotientIsolation.translate_template S (fun v i => f i v) hf y ht
  refine ⟨U, hu, by simpa using hn, ?_⟩
  intro e i hi he
  have eq (v) : f e v = g v (c (i v)) := (he v).symm.trans (hc _ (hi v) v)
  have hz := hf e
  rw [eq, eq, eq] at hz
  obtain ⟨h1, h2⟩ := hg _ _ _ hz
  have same (v : Fin 3) : c (i v) = c (i 1) := by
    fin_cases v
    exacts [h1, rfl, h2.symm]
  intro v
  funext w
  rw [eq, same, ← same v]
  exact (hc _ (hi v) w).symm

private theorem recover {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (x : Fin 3 → E → X) (q : E → L) (F J S : Finset E) (Z : Finset ((Fin 3 × X) × L))
    (w : Fin 3) (hs : S ⊆ J)
    (hforce : ∀ e ∈ F, ∀ i : Fin 3 → E, (∀ v, i v ∈ J) → (∀ v, x v (i v) = x v e) →
      (∀ v, ((v, x v e), q e) ∈ Z → q (i v) = q e) → e ∈ J ∧ q (i w) = q e)
    (f : L → Fin 3 → G) (g : E → Fin 3 → H)
    (hf : ∀ u, f u 0 + f u 1 + f u 2 = 0) (hg : ∀ e, g e 0 + g e 1 + g e 2 = 0)
    (hl : ∀ i e v, x v i = x v e → f (q i) v = f (q e) v)
    (hh : ∀ i e v, x v i = x v e → (v = w → q i = q e) → g i v = g e v)
    (hsep : ∀ i ∈ S, ∀ v,
      (∀ l, ((v, x v i), l) ∈ Z → f l = f (q i) → l = q i) ∧
      (∀ e ∈ J, x v e = x v i → f (q e) = f (q i) → g e = g i → e = i))
    {r s : ℕ}
    (y : Fin 3 → Fin r → G) (z : Fin 3 → Fin s → H)
    (hy : ∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k)
    (hz : ∀ i j k, z 0 i + z 1 j + z 2 k = 0 ↔ i = j ∧ j = k) :
    ∃ U ⊆ J, #S * (r * s) ≤ #U * (Fintype.card G * Fintype.card H) ^ 2 ∧
      ∀ e ∈ F, ∀ i : Fin 3 → E, (∀ v, i v ∈ U) → (∀ v, x v (i v) = x v e) →
        ∀ v, i v = e := by
  obtain ⟨T, ht, hn, hlow⟩ := mark S (fun e => f (q e)) (fun _ => hf _) y hy
  obtain ⟨U, hu, hm, hhigh⟩ := mark T g hg z hz
  refine ⟨U, (hu.trans ht).trans hs, ?_, ?_⟩
  · rw [← mul_assoc]
    refine (Nat.mul_le_mul_right s hn).trans ?_
    rw [mul_right_comm, mul_pow, mul_comm (Fintype.card G ^ 2), ← mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  intro e he i hi hx
  have lo := hlow e i (fun v => hu (hi v)) (fun v => hl _ _ _ (hx v))
  have mem (v) := ht (hu (hi v))
  obtain ⟨hj, hw⟩ := hforce e he i (fun v => hs (mem v)) hx (fun v h =>
    ((hsep _ (mem v) v).1 _ (by rw [hx]; exact h) (lo v)).symm)
  have high := hhigh e i hi (fun v => hh _ _ _ (hx v) (fun eq => by rw [eq]; exact hw))
  exact fun v => ((hsep _ (mem v) v).2 _ hj (hx v).symm (lo v) (high v)).symm

end

/-! ## The binary coordinates of a residue -/

section

private def lowBit (x : ZMod 4) : ZMod 2 := x.val

private def upperBit (x : ZMod 4) : ZMod 2 := (x.val / 2 : ℕ)

private theorem digit_sum (x y z : ZMod 4) (h : x + y + z = 0) :
    lowBit x + lowBit y + lowBit z = 0 ∧
      upperBit x + upperBit y + upperBit z =
        if lowBit x = 0 ∧ lowBit y = 0 ∧ lowBit z = 0 then 0 else 1 := by
  revert x y z
  decide

/-- Concatenating both bits distinguishes vertices. On a zero-sum triple, the
sum of the concatenations is determined by the three low words alone. -/
private theorem digit (n : ℕ) :
    ∃ (l : (Fin n → ZMod 4) → Fin n → ZMod 2)
      (h : (Fin n → ZMod 4) → Fin (n + n) → ZMod 2),
      Function.Injective h ∧ (∀ x y z, x + y + z = 0 → l x + l y + l z = 0) ∧
      ∀ x y z x' y' z', x + y + z = 0 → x' + y' + z' = 0 →
        l x = l x' → l y = l y' → l z = l z' → h x + h y + h z = h x' + h y' + h z' := by
  let l (x : Fin n → ZMod 4) := lowBit ∘ x
  let u (x : Fin n → ZMod 4) := upperBit ∘ x
  refine ⟨l, fun x => Fin.append (l x) (u x), ?_, ?_, ?_⟩
  · intro x y h
    funext i
    have inj : ∀ a b, lowBit a = lowBit b → upperBit a = upperBit b → a = b := by decide
    apply inj
    · simpa only [Fin.append_left, l, Function.comp_apply] using congrFun h (Fin.castAdd n i)
    · simpa only [Fin.append_right, u, Function.comp_apply] using congrFun h (Fin.natAdd n i)
  · exact fun x y z h => funext fun i => (digit_sum _ _ _ (congrFun h i)).1
  intro x y z x' y' z' h h' hx hy hz
  refine funext (Fin.addCases (m := n) (n := n) (fun i => ?_) fun i => ?_)
  · simp only [Pi.add_apply, Fin.append_left, hx, hy, hz]
  simp only [Pi.add_apply, Fin.append_right, u, Function.comp_apply]
  rw [(digit_sum _ _ _ (congrFun h i)).2, (digit_sum _ _ _ (congrFun h' i)).2]
  simp only [l, Function.comp_def] at hx hy hz
  rw [congrFun hx i, congrFun hy i, congrFun hz i]

end

/-! ## The finite transfer -/

section

variable {n : ℕ}

private abbrev LowWord (n : ℕ) := Fin n → ZMod 2

private theorem two_determine (x y : Fin 3 → Fin n → ZMod 4)
    (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0)
    (w : Fin 3) (h : ∀ v, v ≠ w → x v = y v) : x = y := by
  have hw : x w = y w := by
    have e := hx.trans hy.symm
    fin_cases w
    · rw [h 1 (by decide), h 2 (by decide)] at e
      exact add_right_cancel (add_right_cancel e)
    · rw [h 0 (by decide), h 2 (by decide)] at e
      exact add_left_cancel (add_right_cancel e)
    · rw [h 0 (by decide), h 1 (by decide)] at e
      exact add_left_cancel e
  exact funext fun v => if he : v = w then he.symm ▸ hw else h v he

private theorem layers (F : Finset (Fin 3 → Fin n → ZMod 4))
    (hf : ∀ e ∈ F, e 0 + e 1 + e 2 = 0) :
    ∃ (q : F → Fin 3 → LowWord n),
      (∀ e, q e 0 + q e 1 + q e 2 = 0) ∧
      (∀ i e : F, ∀ v, i.val v = e.val v → q i v = q e v) ∧
      ∀ w : Fin 3, ∃ g : F → Fin 3 → LowWord (n + n),
        Function.Injective g ∧ (∀ e, g e 0 + g e 1 + g e 2 = 0) ∧
        ∀ i e : F, ∀ v, i.val v = e.val v → (v = w → q i = q e) → g i v = g e v := by
  obtain ⟨l, h, hi, hl, hh⟩ := digit n
  refine ⟨fun e => l ∘ e.val, fun e => hl _ _ _ (hf _ e.property),
    fun _ _ _ e => congrArg l e, ?_⟩
  intro w
  let c (e : F) := h (e.val 0) + h (e.val 1) + h (e.val 2)
  let g (e : F) (v : Fin 3) := h (e.val v) - if v = w then c e else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i e he
    apply Subtype.ext
    refine two_determine _ _ (hf _ i.property) (hf _ e.property) w fun v hv => hi ?_
    simpa only [g, ite_eq_right hv, sub_zero] using congrFun he v
  · intro e
    fin_cases w <;> simp [g, c] <;> abel
  intro i e v he hq
  unfold g
  rw [he]
  by_cases hv : v = w
  · have hce : c i = c e := hh _ _ _ _ _ _ (hf _ i.property) (hf _ e.property)
      (congrFun (hq hv) 0) (congrFun (hq hv) 1) (congrFun (hq hv) 2)
    rw [hce]
  simp only [ite_eq_right hv]

private theorem dyad_bound (u : ℕ) (hu : 0 < u) : ∃ a : ℕ, u ≤ 2 ^ a ∧ 2 ^ a ≤ 2 * u := by
  have h : ∃ a : ℕ, u ≤ 2 ^ a := ⟨u, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases e : Nat.find h with
  | zero => simp; omega
  | succ a =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (lt_of_not_ge (Nat.find_min h (show a < Nat.find h by omega))).le

private theorem select_scale {m l t A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hj : m * (A * B) ≤ 48 * l ^ 2 * t) :
    ∃ a b : ℕ, 54 * A ≤ 2 ^ a ∧ 18 * B ≤ 2 ^ b ∧
      m * (2 ^ a * 2 ^ b) ≤ 186624 * l ^ 2 * t := by
  obtain ⟨a, ha, ha'⟩ := dyad_bound (54 * A) (by omega)
  obtain ⟨b, hb, hb'⟩ := dyad_bound (18 * B) (by omega)
  refine ⟨a, b, ha, hb, ?_⟩
  calc
    _ ≤ m * (2 * (54 * A) * (2 * (18 * B))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha' hb')
    _ = 3888 * (m * (A * B)) := by ring
    _ ≤ 3888 * (48 * l ^ 2 * t) := Nat.mul_le_mul_left _ hj
    _ = _ := by ring

private theorem pay {m d r s u C j t : ℕ} (hd : 0 < d)
    (h : m * d ≤ C * j) (hj : j ≤ 2 * t) (hu : t * (r * s) ≤ u * d ^ 2) :
    m * (r * s) ≤ 2 * C * d * u := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = (m * d) * (r * s) := by ring
    _ ≤ C * (2 * t) * (r * s) := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hj))
    _ = 2 * C * (t * (r * s)) := by ring
    _ ≤ 2 * C * (u * d ^ 2) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

/-- Transfer two binary induced matchings to an induced matching in any subset of
the zero-sum triples modulo four. The two dimensions are chosen before the templates.
Here `m` is a lower bound on vertex cover size with the three colors disjoint.
For positive `m`, one can take `l` of order `log (2 * #F / m)`.
The last condition asserts that every edge assembled from selected vertices must
equal each selected edge that supplied a vertex. -/
public theorem four_partial {n m l : ℕ} (F : Finset (Fin 3 → Fin n → ZMod 4))
    (hf : ∀ e ∈ F, e 0 + e 1 + e 2 = 0)
    (hl : 0 < l) (ht : 24 * l * #F ≤ 2 ^ l * m)
    (hc : ∀ S : Finset (Fin 3 × (Fin n → ZMod 4)), #S < m → ∃ e ∈ F, ∀ v, (v, e v) ∉ S) :
    let C := 186624 * l ^ 2
    ∃ a b : ℕ, m * (2 ^ a * 2 ^ b) ≤ C * #F ∧
      ∀ r s : ℕ, ∀ (y : Fin 3 → Fin r → Fin a → ZMod 2) (z : Fin 3 → Fin s → Fin b → ZMod 2),
      (∀ i j k, y 0 i + y 1 j + y 2 k = 0 ↔ i = j ∧ j = k) →
      (∀ i j k, z 0 i + z 1 j + z 2 k = 0 ↔ i = j ∧ j = k) →
      ∃ U ⊆ F, m * (r * s) ≤ 2 * C * (2 ^ a * 2 ^ b) * #U ∧
        ∀ e ∈ F, ∀ i : Fin 3 → (Fin 3 → Fin n → ZMod 4), (∀ v, i v ∈ U) →
          (∀ v, i v v = e v) → ∀ v, i v = e := by
  intro C
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, 0, by simp, fun _ _ _ _ _ _ =>
      ⟨∅, empty_subset _, by simp, fun _ _ _ hi => (notMem_empty _ (hi 0)).elim⟩⟩
  obtain ⟨q, hq, hloc, hh⟩ := layers F hf
  let L := {t : Fin 3 → LowWord n // t 0 + t 1 + t 2 = 0}
  let Q : F → L := fun i => ⟨q i, hq i⟩
  let x (v : Fin 3) (i : F) := i.val v
  have hcard : #(univ : Finset F) = #F := by simp
  obtain ⟨A, B, w, J, Z, ha, hb, _, hz, hj, hv, he, hforce⟩ :=
    regular_layers x Q univ m l hm hl (hcard.symm ▸ ht) (by
      intro S hs
      obtain ⟨e, hf', hn⟩ := hc S hs
      exact ⟨⟨e, hf'⟩, mem_univ _, hn⟩)
  obtain ⟨a, b, hp, hr, hd⟩ := select_scale ha hb hj
  refine ⟨a, b, hd.trans (Nat.mul_le_mul_left _ (J.card_le_univ.trans_eq
    (Fintype.card_coe F))), ?_⟩
  intro r s y z hy htz
  obtain ⟨h, hinj, hzero, hlocal⟩ := hh w
  obtain ⟨Ω, _, _, f, g, fz, gz, fl, gl, fc, gc, joint⟩ :=
    hashes (a := a) (b := b) (fun t : L => t.val) h Subtype.val_injective hinj
      (fun t => t.property) hzero
  obtain ⟨seed, S, hs, hn, hsep⟩ :=
    separate x Q J Z A B _ _ ha hb hp hr hz hv he f g fc gc joint
  obtain ⟨U, _, hu, hi⟩ := recover x Q univ J S Z w hs hforce (f seed) (g seed)
    (fz seed) (gz seed) (fun i e v h' => fl _ _ _ _ (hloc i e v h'))
    (fun i e v h' eq => gl _ _ _ _ (hlocal i e v h' fun hv' => congrArg Subtype.val (eq hv')))
    hsep y z hy htz
  refine ⟨U.image Subtype.val, image_subset_iff.mpr fun e _ => e.property, ?_, ?_⟩
  · rw [card_image_of_injective _ Subtype.val_injective]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hu
    exact pay (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hd hn hu
  intro e he' i hmem eq
  choose j hju hji using fun v => mem_image.mp (hmem v)
  have key := hi ⟨e, he'⟩ (mem_univ _) j hju (fun v => by unfold x; rw [hji, eq])
  exact fun v => (hji v).symm.trans (congrArg Subtype.val (key v))

end

end Cslib.Layered
