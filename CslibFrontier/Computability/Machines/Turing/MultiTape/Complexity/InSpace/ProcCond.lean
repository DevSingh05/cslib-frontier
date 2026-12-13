/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures selected by a parameter test

A conditional procedure runs one of two procedures with the same request and reply types. The
saved frame is tagged with the branch, so a resumed run continues in the procedure it started.

## Main definitions

* `Turing.MultiTapeTM.Proc.cond` runs one of two procedures selected by a parameter test.

## Main results

* `Turing.MultiTapeTM.Proc.run_cond`: the run of the branch selected by the test.
-/

public section

namespace Turing.MultiTapeTM.Proc

open ComputableInSpace

section Cond

variable {Par Q β R : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool}

/-- The view of a conditional procedure: the saved frame's tag selects the branch. -/
@[expose] def condView (k₁ k₂ : Proc encP encQ encB encR)
    (x : Par × (k₁.Z ⊕ k₂.Z) × Option β) : ((k₁.Z ⊕ k₂.Z) × Q) ⊕ R :=
  x.2.1.elim (fun z => (k₁.view (x.1, z, x.2.2)).map (Prod.map Sum.inl id) id)
    (fun z => (k₂.view (x.1, z, x.2.2)).map (Prod.map Sum.inr id) id)

/-- The branch-tagged view needs only linear space in its registers. -/
theorem condView_space (k₁ k₂ : Proc encP encQ encB encR) :
    ComputableInSpace (condView k₁ k₂) (encProcViewInput encP (encSum k₁.enc k₂.enc) encB)
      (encProcViewOutput (encSum k₁.enc k₂.enc) encQ encR)
      fun x => (encProcViewInput encP (encSum k₁.enc k₂.enc) encB x).length := by
  let ez := encSum k₁.enc k₂.enc
  let out := encProcViewOutput ez encQ encR
  have branch (k : Proc encP encQ encB encR) (tag : k.Z → k₁.Z ⊕ k₂.Z)
      (htag : ComputableInSpace tag k.enc ez fun z => (k.enc z).length) :
      ComputableInSpace (fun p : (Par × Option β) × k.Z =>
        (k.view (p.1.1, p.2, p.1.2)).map (Prod.map tag id) id)
        (encPair (encPair encP (encOption encB)) k.enc) out
        fun p => (encPair (encPair encP (encOption encB)) k.enc p).length := by
    have hp := fst (encPair encP (encOption encB)) k.enc
    have hv := budget_comp_linear k.view_space
      (budget_prod hp.fst' (budget_prod (snd (encPair encP (encOption encB)) k.enc) hp.snd'))
    have hmap : ComputableInSpace (Sum.map (Prod.map tag id) id)
        (encProcViewOutput k.enc encQ encR) out
        fun v => (encProcViewOutput k.enc encQ encR v).length :=
      (sumElim (budget_sumInl (budget_prod (budget_comp_linear htag (fst k.enc encQ))
        (snd k.enc encQ))) (budget_sumInr (budget_id (.refl _)))).of_enc_eq
        fun v => by cases v <;> rfl
    exact budget_comp_linear hmap hv
  have h₁ := branch k₁ Sum.inl (budget_sumInl (budget_id (.refl _)))
  have h₂ := branch k₂ Sum.inr (budget_sumInr (budget_id (.refl _)))
  have hx := fst encP (encPair ez (encOption encB))
  have hz := snd encP (encPair ez (encOption encB))
  exact (budget_comp_linear (sumElimSnd h₁ h₂)
    (budget_prod (budget_prod hx hz.snd') hz.fst')).of_enc_eq fun x => by
      rcases x with ⟨x, z | z, o⟩ <;> rfl

/-- Run `k₁` when the parameter test passes and `k₂` otherwise. The saved frame records the
procedure that runs. -/
@[expose] def cond (test : Par → Bool)
    (htest : ComputableInSpace test encP encBool fun x => (encP x).length)
    (k₁ k₂ : Proc encP encQ encB encR) : Proc encP encQ encB encR where
  Z := k₁.Z ⊕ k₂.Z
  enc := encSum k₁.enc k₂.enc
  start x := if test x then .inl (k₁.start x) else .inr (k₂.start x)
  view := condView k₁ k₂
  script x := if test x then k₁.script x else k₂.script x
  Saves x z q := z.elim (fun z => test x = true ∧ k₁.Saves x z q)
    (fun z => test x = false ∧ k₂.Saves x z q)
  Res x r := if test x then k₁.Res x r else k₂.Res x r
  start_space := budget_ite htest (budget_sumInl k₁.start_space) (budget_sumInr k₂.start_space)
  view_space := condView_space k₁ k₂
  follows x := by
    by_cases h : test x
    · simp only [h, ↓reduceIte]
      rw [← PFunctor.FreeM.bind_pure (k₁.script x)]
      refine Script.Follows.bind (fun c c' => c' = (Sum.inl c.1, c.2)) ?_ ?_ (k₁.all x) rfl
        (k₁.follows x)
      · rintro c _ z q rfl hz hS
        refine ⟨.inl z, ?_, ⟨trivial, hS⟩, fun _ => rfl⟩
        simp only [condView, Sum.elim_inl, hz, Sum.map_inl, Prod.map_apply, id_eq]
      · rintro c _ r rfl - hv
        change condView k₁ k₂ (x, .inl c.1, c.2) = .inr r
        simp only [condView, Sum.elim_inl, hv, Sum.map_inr, id_eq]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [← PFunctor.FreeM.bind_pure (k₂.script x)]
      refine Script.Follows.bind (fun c c' => c' = (Sum.inr c.1, c.2)) ?_ ?_ (k₂.all x) rfl
        (k₂.follows x)
      · rintro c _ z q rfl hz hS
        refine ⟨.inr z, ?_, ⟨trivial, hS⟩, fun _ => rfl⟩
        simp only [condView, Sum.elim_inr, hz, Sum.map_inl, Prod.map_apply, id_eq]
      · rintro c _ r rfl - hv
        change condView k₁ k₂ (x, .inr c.1, c.2) = .inr r
        simp only [condView, Sum.elim_inr, hv, Sum.map_inr, id_eq]
  all x := by
    by_cases h : test x
    · simpa only [h, ↓reduceIte] using k₁.all x
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using k₂.all x

/-- A conditional procedure runs the branch selected by its parameter test. -/
theorem run_cond (test : Par → Bool)
    (htest : ComputableInSpace test encP encBool fun x => (encP x).length)
    (k₁ k₂ : Proc encP encQ encB encR) {S : Type} (oracle : Q → S → β × S) (x : Par) (s : S) :
    ((cond test htest k₁ k₂).script x).run oracle s =
      if test x then (k₁.script x).run oracle s else (k₂.script x).run oracle s := by
  change (if test x then k₁.script x else k₂.script x).run oracle s = _
  split <;> rfl

end Cond

end Turing.MultiTapeTM.Proc
