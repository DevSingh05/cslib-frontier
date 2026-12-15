/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.GroupTheory.Finiteness

/-!
# Syntactic monoids of codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §8] characterize the syntactic monoids
of codes in classes defined by invariant predicates on pointed monoids. A *pointed monoid* is a
pair `(M, A)` with `A ⊆ M`; a predicate on pointed monoids is *invariant*
(`PointedPredicate.IsInvariant`) if it is preserved by surjective pointed-monoid morphisms and
reflected by surjective non-erasing ones.

## Main results

* `PointedPredicate.IsInvariant.iff_syntacticMonoid` (Proposition 8.1(1)): for an invariant `P`
  and a language whose syntactic morphism is non-erasing, `P` holds on `(X*, L)` iff it holds on
  the syntactic monoid pointed by the image of `L`.
* `isInvariant_infixCondition` (Proposition 8.2 for `I_i`): the implicational condition of infix
  codes is invariant; `infixCondition_iff` shows that it defines the infix codes.
* `exists_mulEquiv_syntacticMonoid_iff` (Theorem 8.1, (1) ⇔ (2)): for an invariant `P` whose
  languages are infix codes, the syntactic monoids of the nonempty codes satisfying `P` are, up
  to isomorphism, the monoids with properties (M₀)–(M₃) whose distinguished element `c`
  satisfies `P`.
* `exists_mulEquiv_syntacticMonoid_isInfixFree_iff`: the case of infix codes.

Conditions (3) and (4) of Theorem 8.1, phrased with the core and the annihilators of `M`, are
not formalized.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory FreeMonoid

/-- A predicate on pointed monoids `(M, A)`, `A ⊆ M` [JurgensenKonstantinidis1997, §8, p. 568]. -/
abbrev PointedPredicate := ∀ (M : Type) [Monoid M], Set M → Prop

/-- A predicate `P` on pointed monoids is *invariant* [JurgensenKonstantinidis1997, §8, p. 568]
if it is preserved by surjective pointed-monoid morphisms and reflected by surjective non-erasing
ones. A pointed-monoid morphism `(M, φ⁻¹(A)) → (N, A)` is a morphism `φ : M →* N`; surjective
semigroup morphisms of monoids preserve the identity, so monoid morphisms suffice. -/
def PointedPredicate.IsInvariant (P : PointedPredicate) : Prop :=
  (∀ (M N : Type) [Monoid M] [Monoid N] (φ : M →* N), Function.Surjective φ →
    ∀ A : Set N, P M (φ ⁻¹' A) → P N A) ∧
  (∀ (M N : Type) [Monoid M] [Monoid N] (φ : M →* N), Function.Surjective φ →
    (∀ m, φ m = 1 → m = 1) → ∀ A : Set N, P N A → P M (φ ⁻¹' A))

/-- The implicational condition `I_i` of infix codes [JurgensenKonstantinidis1997, Table 8.1]:
`u ∈ A ∧ x u y ∈ A → x = 1 ∧ y = 1`. -/
def infixCondition : PointedPredicate :=
  fun M _ A => ∀ u ∈ A, ∀ x y : M, x * u * y ∈ A → x = 1 ∧ y = 1

/-- `z` is a zero of the monoid `M`. -/
def IsZeroElem {M : Type*} [Monoid M] (z : M) : Prop := ∀ m, z * m = z ∧ m * z = z

/-- `c` is a *disjunctive* element of `M` [JurgensenKonstantinidis1997, §8, p. 567]: the
principal congruence of `{c}` is the equality relation. -/
def IsDisjunctiveElem {M : Type*} [Monoid M] (c : M) : Prop :=
  ∀ m m' : M, (∀ x y, x * m * y = c ↔ x * m' * y = c) → m = m'

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_i`: the implicational condition of
infix codes is invariant. -/
theorem isInvariant_infixCondition : infixCondition.IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h u hu x y hxuy => ?_, fun M N _ _ φ _ hne A h u hu x y hxuy => ?_⟩
  · obtain ⟨u', rfl⟩ := hφ u
    obtain ⟨x', rfl⟩ := hφ x
    obtain ⟨y', rfl⟩ := hφ y
    obtain ⟨rfl, rfl⟩ := h u' hu x' y' (by simpa [map_mul] using hxuy)
    exact ⟨map_one φ, map_one φ⟩
  · have := h (φ u) hu (φ x) (φ y) (by simpa [map_mul] using hxuy)
    exact ⟨hne x this.1, hne y this.2⟩

variable {X : Type} {M : Type} [Monoid M]

/-- A language satisfying `I_i` in the free monoid is an infix code. -/
theorem isInfixFree_of_infixCondition {L : Language X}
    (h : infixCondition (FreeMonoid X) (FreeMonoid.toList ⁻¹' L)) : IsInfixFree L := by
  rintro u hu v hv ⟨p, q, rfl⟩
  obtain ⟨hp, hq⟩ := h (ofList u) hu (ofList p) (ofList q) hv
  have hp' : p = [] := by simpa using congrArg FreeMonoid.toList hp
  have hq' : q = [] := by simpa using congrArg FreeMonoid.toList hq
  simp [hp', hq']

/-- A surjective morphism whose kernel is the syntactic congruence of `L` identifies its target
with the syntactic monoid of `L`. -/
noncomputable def mulEquivSyntacticMonoid {L : Language X} {ψ : FreeMonoid X →* M}
    (hs : Function.Surjective ψ)
    (hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔ ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L) :
    M ≃* L.SyntacticMonoid :=
  (Con.quotientKerEquivOfSurjective ψ hs).symm.trans (Con.congr (MulEquiv.refl _) (by
    ext a b
    rw [Con.ker_rel, ← ofList_toList a, ← ofList_toList b, hψ]
    rfl))

private theorem mem_ctx_iff {L : Language X} (hL : IsInfixFree L) {v : List X} (hv : v ∈ L)
    (p q : List X) : p ++ v ++ q ∈ L ↔ p = [] ∧ q = [] := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; simpa using hv⟩
  have := congrArg List.length (hL v hv _ h ⟨p, q, rfl⟩)
  simp only [List.length_append] at this
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

private theorem hom_eq_iff_mem {L : Language X} {ψ : FreeMonoid X →* M}
    (hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔ ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L)
    (hL : IsInfixFree L) {u : List X} (hu : u ∈ L) (w : List X) :
    ψ (ofList w) = ψ (ofList u) ↔ w ∈ L := by
  refine ⟨fun h => by simpa using ((hψ w u).mp h [] []).mpr (by simpa using hu), fun hw => ?_⟩
  refine (hψ w u).mpr fun p q => ?_
  rw [mem_ctx_iff hL hw, mem_ctx_iff hL hu]

/-- The syntactic monoid of a nonempty infix code of nonempty words, presented by a surjective
morphism with the syntactic congruence as kernel, satisfies (M₀)–(M₃). -/
theorem syntacticConditions_of_hom [Finite X] {L : Language X} {ψ : FreeMonoid X →* M}
    (hs : Function.Surjective ψ)
    (hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔ ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L)
    (hL : IsInfixFree L) (hnil : [] ∉ L) {u : List X} (hu : u ∈ L) :
    IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ IsZeroElem (ψ (ofList (u ++ u))) ∧
      IsDisjunctiveElem (ψ (ofList u)) ∧ ψ (ofList u) ≠ 1 ∧
      (∀ z, IsZeroElem z → ψ (ofList u) ≠ z) ∧
      ∀ x y, ψ (ofList u) = x * ψ (ofList u) * y → x = 1 ∧ y = 1 := by
  have hctx : ∀ v ∈ L, ∀ p q, p ++ v ++ q ∈ L ↔ p = [] ∧ q = [] := fun v hv =>
    mem_ctx_iff hL hv
  have hmul : ∀ a b : List X, ψ (ofList a) * ψ (ofList b) = ψ (ofList (a ++ b)) := by
    intro a b; rw [ofList_append, map_mul]
  have hsurj : ∀ m, ∃ w : List X, ψ (ofList w) = m := fun m => by
    obtain ⟨a, rfl⟩ := hs m
    exact ⟨a.toList, by rw [ofList_toList]⟩
  have hmem := hom_eq_iff_mem hψ hL hu
  have hu0 : u ≠ [] := fun h => hnil (h ▸ hu)
  have hone : ∀ w, ψ (ofList w) = 1 ↔ w = [] := by
    refine fun w => ⟨fun h => ?_, by rintro rfl; simp⟩
    have h' : ψ (ofList w) = ψ (ofList []) := by simpa using h
    have := ((hψ w []).mp h' u []).mpr (by simpa using hu)
    exact ((hctx u hu [] w).mp (by simpa using this)).2
  have hres : ∀ a b, ψ (ofList (a ++ (u ++ u) ++ b)) = ψ (ofList (u ++ u)) := by
    intro a b
    have hno : ∀ a b p q, p ++ (a ++ (u ++ u) ++ b) ++ q ∉ L := fun a b p q h => by
      have := (hctx u hu (p ++ a) (u ++ b ++ q)).mp (by simpa only [List.append_assoc] using h)
      exact hu0 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp this.2).1).1
    refine (hψ _ _).mpr fun p q => ⟨fun h => (hno a b p q h).elim, fun h => ?_⟩
    exact (hno [] [] p q (by simpa using h)).elim
  refine ⟨IsMulFG.of_surjective ψ hs, fun x y hxy => ?_, fun m => ?_, fun m m' h => ?_,
    fun h => hu0 ((hone u).mp h), fun z hz hcz => ?_, fun x y h => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [hmul, hone, List.append_eq_nil_iff] at hxy
    rw [hone, hone]
    exact hxy
  · obtain ⟨w, rfl⟩ := hsurj m
    rw [hmul, hmul]
    exact ⟨by simpa using hres [] w, by simpa using hres w []⟩
  · obtain ⟨a, rfl⟩ := hsurj m
    obtain ⟨b, rfl⟩ := hsurj m'
    refine (hψ a b).mpr fun p q => ?_
    rw [← hmem, ← hmem, ← hmul, ← hmul, ← hmul, ← hmul]
    exact h _ _
  · have := (hz (ψ (ofList u))).1
    rw [← hcz, hmul, hmem] at this
    exact hu0 ((hctx u hu [] u).mp (by simpa using this)).2
  · obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨q, rfl⟩ := hsurj y
    rw [hmul, hmul, eq_comm, hmem, hctx u hu] at h
    rw [h.1, h.2]
    simp

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (2)]**: let `P` be an invariant predicate
on pointed monoids all of whose languages are infix codes. A monoid `M` is isomorphic to the
syntactic monoid of a nonempty code `L ⊆ X⁺` (over a finite alphabet `X`) on which `P` holds iff
`M` is finitely generated (M₀), `M \ {1}` is a subsemigroup (M₁), `M` has a zero (M₂), and `M`
has a disjunctive element `c ≠ 1, 0` with `c = x c y → x = y = 1` (M₃) such that `P` holds on
`(M, {c})`. The element `c` is the image of `L`. -/
theorem exists_mulEquiv_syntacticMonoid_iff {P : PointedPredicate} (hP : P.IsInvariant)
    (hPi : ∀ (X : Type) (L : Language X), P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) →
      IsInfixFree L) (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧
        P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ∧ Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ (∃ z : M, IsZeroElem z) ∧
        ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧ (∀ z, IsZeroElem z → c ≠ z) ∧
          (∀ x y, c = x * c * y → x = 1 ∧ y = 1) ∧ P M {c} := by
  constructor
  · rintro ⟨X, hX, L, ⟨u, hu⟩, hnil, hPL, ⟨e⟩⟩
    set ψ : FreeMonoid X →* M := e.symm.toMonoidHom.comp L.homSyntacticMonoid
    have hs : Function.Surjective ψ := e.symm.surjective.comp fun m => Con.mk'_surjective m
    have hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔
        ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L := fun x y => by
      simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm.injective.eq_iff]
      exact _root_.Language.homSyntacticMonoid_iff_myhillCongruence
    obtain ⟨hfg, h1, hz, hd, hc1, hcz, hcxy⟩ :=
      syntacticConditions_of_hom hs hψ (hPi X L hPL) hnil hu
    refine ⟨hfg, h1, ⟨_, hz⟩, _, hd, hc1, hcz, hcxy, hP.1 _ _ ψ hs _ ?_⟩
    convert hPL using 1
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← ofList_toList a]
    exact hom_eq_iff_mem hψ (hPi X L hPL) hu a.toList
  · rintro ⟨hfg, h1, -, c, hd, hc1, -, -, hPc⟩
    obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
    let X : Type := {m : M // m ∈ S ∧ m ≠ 1}
    have hX : Finite X :=
      Finite.of_injective (fun x : X => (⟨x.val, x.property.1⟩ : S)) fun x y h =>
        Subtype.ext (by simpa [Subtype.ext_iff] using h)
    let ψ : FreeMonoid X →* M := FreeMonoid.lift fun x => x.val
    have hs : Function.Surjective ψ := by
      rw [← MonoidHom.mrange_eq_top, FreeMonoid.mrange_lift, eq_top_iff, ← hS,
        Submonoid.closure_le]
      intro m hm
      by_cases hm1 : m = 1
      · subst hm1
        exact Submonoid.one_mem _
      · exact Submonoid.subset_closure ⟨⟨m, hm, hm1⟩, rfl⟩
    have hne : ∀ w : FreeMonoid X, ψ w = 1 → w = 1 := by
      intro w hw
      rw [← ofList_toList w] at hw ⊢
      cases h : w.toList with
      | nil => rfl
      | cons a l =>
        rw [h, ofList_cons, map_mul] at hw
        exact (a.property.2 (h1 _ _ hw).1).elim
    let L : Language X := {w | ψ (ofList w) = c}
    have hmul : ∀ a b : List X, ψ (ofList a) * ψ (ofList b) = ψ (ofList (a ++ b)) := by
      intro a b; rw [ofList_append, map_mul]
    have hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔
        ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L := by
      refine fun x y => ⟨fun h w z => ?_, fun h => hd _ _ fun m₁ m₂ => ?_⟩
      · change ψ (ofList (w ++ x ++ z)) = c ↔ ψ (ofList (w ++ y ++ z)) = c
        rw [← hmul, ← hmul, h, hmul, hmul]
      · obtain ⟨w, rfl⟩ := hs m₁
        obtain ⟨z, rfl⟩ := hs m₂
        rw [← ofList_toList w, ← ofList_toList z, hmul, hmul, hmul, hmul]
        exact h w.toList z.toList
    obtain ⟨a, ha⟩ := hs c
    refine ⟨X, hX, L, ⟨a.toList, show ψ (ofList a.toList) = c by rw [ofList_toList]; exact ha⟩,
      fun h => hc1 ?_, ?_,
      ⟨mulEquivSyntacticMonoid hs hψ⟩⟩
    · simpa [L] using h.symm
    · convert hP.2 _ _ ψ hs hne {c} hPc using 1
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, L, Set.mem_ofPred_eq]

/-- In the free monoid, `I_i` defines exactly the infix codes. -/
theorem infixCondition_iff {L : Language X} :
    infixCondition (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ↔ IsInfixFree L := by
  refine ⟨isInfixFree_of_infixCondition, fun hL u hu x y hxuy => ?_⟩
  have := (mem_ctx_iff hL hu x.toList y.toList).mp hxuy
  rw [← ofList_toList x, ← ofList_toList y, this.1, this.2]
  exact ⟨rfl, rfl⟩

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (2), for `P = I_i`]**: a monoid is
isomorphic to the syntactic monoid of a nonempty infix code over a finite alphabet iff it has
the properties (M₀)–(M₃). -/
theorem exists_mulEquiv_syntacticMonoid_isInfixFree_iff (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧ IsInfixFree L ∧
        Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ (∃ z : M, IsZeroElem z) ∧
        ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧ (∀ z, IsZeroElem z → c ≠ z) ∧
          ∀ x y, c = x * c * y → x = 1 ∧ y = 1 := by
  have h := exists_mulEquiv_syntacticMonoid_iff isInvariant_infixCondition
    (fun _ _ => isInfixFree_of_infixCondition) M
  constructor
  · rintro ⟨X, hX, L, hne, hnil, hL, he⟩
    obtain ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy, -⟩ :=
      h.mp ⟨X, hX, L, hne, hnil, infixCondition_iff.mpr hL, he⟩
    exact ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy⟩
  · rintro ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy⟩
    obtain ⟨X, hX, L, hne, hnil, hL, he⟩ := h.mpr ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy,
      fun u hu x y hxuy => by
        rw [Set.mem_singleton_iff] at hu hxuy
        subst hu
        exact hcxy x y hxuy.symm⟩
    exact ⟨X, hX, L, hne, hnil, infixCondition_iff.mp hL, he⟩

/-- **[JurgensenKonstantinidis1997, Proposition 8.1(1)]**: if the syntactic morphism of `L` is
non-erasing, then an invariant predicate holds on `(X*, L)` iff it holds on the syntactic monoid
pointed by the image of `L`. -/
theorem PointedPredicate.IsInvariant.iff_syntacticMonoid {P : PointedPredicate}
    (hP : P.IsInvariant) {L : Language X}
    (hne : ∀ w, L.homSyntacticMonoid w = 1 → w = 1) :
    P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ↔
      P L.SyntacticMonoid (L.homSyntacticMonoid '' (FreeMonoid.toList ⁻¹' L)) := by
  have hs : Function.Surjective L.homSyntacticMonoid := fun m => Con.mk'_surjective m
  have hsat : L.homSyntacticMonoid ⁻¹' (L.homSyntacticMonoid '' (FreeMonoid.toList ⁻¹' L)) =
      FreeMonoid.toList ⁻¹' L := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro a ⟨b, hb, hab⟩
    rw [← ofList_toList a, ← ofList_toList b,
      _root_.Language.homSyntacticMonoid_iff_myhillCongruence] at hab
    have := (hab [] []).mp (by rw [List.nil_append, List.append_nil]; exact hb)
    rw [List.nil_append, List.append_nil] at this
    exact this
  constructor
  · intro h
    exact hP.1 _ _ _ hs _ (by rw [hsat]; exact h)
  · intro h
    have := hP.2 _ _ _ hs hne _ h
    rwa [hsat] at this

end Cslib.Language
