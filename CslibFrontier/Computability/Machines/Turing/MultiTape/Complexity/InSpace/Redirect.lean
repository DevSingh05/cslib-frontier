/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice

/-!
# Requests answered by a subcall

A system of procedures `T` may answer some of its requests by a call into itself instead of a leaf
or a procedure of its own. The redirected system answers a selected request `q` with parameters
`p` by one subcall `target (q, p)` and returns `post ((q, p), v)` of its answer `v`; every other
request keeps its kind in `T`. The parameters of the redirected system are those of `T` next to the
request, and the waiting frames that `T` reads are those of the redirected system, where the frame
of a subcall is a request that has not started.

## Main definitions

* `Turing.MultiTapeTM.ProcSystem.Redirect`: the selected requests, the subcall and the answer.
* `Turing.MultiTapeTM.ProcSystem.redirect`: the redirected system.
* `Turing.MultiTapeTM.ProcSystem.unredirect`, `Turing.MultiTapeTM.ProcSystem.toRedirect`: frames of
  the redirected system as frames of `T`, and back.

## Main results

* `Turing.MultiTapeTM.ProcSystem.calls_redirect`: a selected request runs its subcall and answers
  `post` of its answer.
* `Turing.MultiTapeTM.ProcSystem.calls_redirect_raw`,
  `Turing.MultiTapeTM.ProcSystem.calls_redirect_proc`,
  `Turing.MultiTapeTM.ProcSystem.calls_redirect_leaf`: the other requests run as in `T`.
* `Turing.MultiTapeTM.ProcSystem.body_toRedirect`: on a request that is not selected the body
  answers like that of `T`.
* `Turing.MultiTapeTM.ProcSystem.length_encFrame_redirect`: the frame of a subcall costs the
  request and a constant.

The value of the redirected system in small space is
`Turing.MultiTapeTM.ProcSystem.computableInSpace`, since it is a system of procedures.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace Cslib.Encoding

namespace ProcSystem

variable {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}

/-- A redirection: the selected requests `sel` are answered by one subcall `target` and `post` of
its answer. Both see the request and its parameters, and `post` also the answer. -/
structure Redirect (encPar : Par ↪ List Bool) (encReq : Req ↪ List Bool) (encB : β ↪ List Bool)
    where
  /-- The requests that are answered by a subcall. -/
  sel : Req → Bool
  /-- The subcall of a request with its parameters. -/
  target : Req × Par → Req
  /-- The answer of a request with its parameters, from the answer of the subcall. -/
  post : (Req × Par) × β → β
  sel_space : ComputableInSpace sel encReq encBool fun q => (encReq q).length
  target_space : ComputableInSpace target (encProd encReq encPar) encReq fun x =>
    (encProd encReq encPar x).length
  post_space : ComputableInSpace post (encProd (encProd encReq encPar) encB) encB fun x =>
    (encProd (encProd encReq encPar) encB x).length

/-- The procedure of a selected request: one subcall, and `post` of its answer. -/
@[expose] noncomputable def Redirect.proc (D : Redirect encPar encReq encB) :
    Proc (encProd encReq encPar) encReq encB encB :=
  Proc.ask D.target D.post D.target_space D.post_space

variable (T : ProcSystem encA encPar encReq encB encS) (D : Redirect encPar encReq encB)

/-- The procedures of the redirected system: those of `T`, with the request next to their
parameters, and the procedure of the selected requests. -/
@[expose] noncomputable def redirectProc :
    T.κ ⊕ Unit → RawProc (encProd encReq encPar) encReq encB encB :=
  Sum.elim (fun k => (T.proc k).comap Prod.snd (snd encReq encPar)) fun _ => D.proc.raw

/-- A frame of the redirected system as a frame of `T`. The frame of a subcall is a request that
has not started. -/
@[expose] def unredirect : Req × Option (Σ k, (T.redirectProc D k).Z) → T.Frame
  | (q, some ⟨.inl k, z⟩) => (q, some ⟨k, z⟩)
  | (q, _) => (q, none)

section Space

/-- The frames of the redirected system as tagged words. -/
private noncomputable abbrev encWords (κ : Type) [Finite κ] :
    Req × Option (κ × List Bool) ↪ List Bool :=
  encProd encReq (encSilentOption (encProd (encFinite κ) encBits))

private theorem unredirect_space :
    let _ := T.finite
    ComputableInSpace (T.unredirect D)
      (encProd encReq (encSilentOption (encSigma (encFinite _) fun k => (T.redirectProc D k).enc)))
      T.encFrame fun f => (encProd encReq (encSilentOption
        (encSigma (encFinite _) fun k => (T.redirectProc D k).enc)) f).length := by
  let _ := T.finite
  have hwords : ComputableInSpace
      (fun f : Req × Option (Σ k, (T.redirectProc D k).Z) =>
        (f.1, f.2.map fun x => (x.1, (T.redirectProc D x.1).enc x.2)))
      (encProd encReq (encSilentOption (encSigma (encFinite _) fun k => (T.redirectProc D k).enc)))
      (encWords (encReq := encReq) (T.κ ⊕ Unit)) fun f => (encProd encReq (encSilentOption
        (encSigma (encFinite _) fun k => (T.redirectProc D k).enc)) f).length :=
    (budget_id (.refl _)).of_enc_eq fun f => by rcases f with ⟨q, _ | ⟨k, z⟩⟩ <;> rfl
  have hstep : ComputableInSpace
      (fun x : (T.κ ⊕ Unit) × List Bool =>
        (x.1.elim (fun k => some (k, x.2)) fun _ => none : Option (T.κ × List Bool)))
      (encProd (encFinite _) encBits) (encSilentOption (encProd (encFinite T.κ) encBits))
      fun x => (encProd (encFinite _) encBits x).length :=
    finite_cases (Tag := T.κ ⊕ Unit) (tag := Prod.fst)
      (branch := fun t x => t.elim (fun k => some (k, x.2)) fun _ => none) (fst _ _) fun t => by
      cases t with
      | inl k => exact budget_optionSome (budget_prod (budget_const k) (snd _ _))
      | inr _ => exact budget_const none
  have hback : ComputableInSpace
      (fun y : Req × Option ((T.κ ⊕ Unit) × List Bool) =>
        (y.1, y.2.elim none fun x => x.1.elim (fun k => some (k, x.2)) fun _ => none))
      (encWords (encReq := encReq) (T.κ ⊕ Unit)) (encWords (encReq := encReq) T.κ)
      fun y => (encWords (encReq := encReq) (T.κ ⊕ Unit) y).length :=
    budget_prod (fst _ _) (budget_comp_linear (optionElim none hstep) (snd _ _))
  refine (budget_comp_linear hback hwords).of_enc_eq fun f => ?_
  rcases f with ⟨q, _ | ⟨_ | _, z⟩⟩ <;> rfl

private theorem length_unredirect_le (f : Req × Option (Σ k, (T.redirectProc D k).Z)) :
    let _ := T.finite
    (T.encFrame (T.unredirect D f)).length ≤ (encProd encReq (encSilentOption
      (encSigma (encFinite _) fun k => (T.redirectProc D k).enc)) f).length + 2 * Nat.card T.κ := by
  let _ := T.finite
  rcases f with ⟨q, _ | ⟨_ | _, z⟩⟩
  · simp [unredirect]
  · rename_i k
    have := length_encFinite_lt k
    have hz : ((T.redirectProc D (.inl k)).enc z).length = ((T.proc k).enc z).length := rfl
    simp only [unredirect, length_encProd, encSilentOption_some, List.length_cons,
      length_encSigma]
    omega
  · simp [unredirect]
    omega

end Space

/-- **The redirected system.** A selected request is answered by its subcall and `post`; every
other request has its kind in `T`, and the parameters and leaves of `T` on the waiting frames as
frames of `T`. The parameters are the request and those of `T`. -/
@[expose] noncomputable def redirect :
    ProcSystem encA (encProd encReq encPar) encReq encB encS where
  κ := T.κ ⊕ Unit
  finite := let _ := T.finite; inferInstance
  kind q := if D.sel q then some (.inr ()) else (T.kind q).map .inl
  proc := T.redirectProc D
  leaf := fun (((q, l), s), a) => T.leaf (((q, l.map (T.unredirect D)), s), a)
  par := fun ((q, l), a) => (q, T.par ((q, l.map (T.unredirect D)), a))
  kind_space := by
    let _ := T.finite
    exact budget_ite D.sel_space (budget_const _)
      (budget_finite (fun o : Option T.κ => o.map Sum.inl) T.kind_space)
  leaf_space := by
    let _ := T.finite
    have hreg := budget_registers (encR := encProd (encProd encReq (encList (encProd encReq
      (encSilentOption (encSigma (encFinite _) fun k => (T.redirectProc D k).enc))))) encS)
      (encA := encA) (Bs := fun x => (encProd (encProd encReq (encList (encProd encReq
        (encSilentOption (encSigma (encFinite _) fun k => (T.redirectProc D k).enc))))) encS
          x.1).length + Nat.log2 (encA x.2).length) (.of_le fun _ => le_rfl)
    have hl := budget_comp_linear (listMap _ (T.unredirect_space D) (T.length_unredirect_le D))
      hreg.fst'.snd'
    exact budget_let (g := T.leaf) (S := fun a => Nat.log2 (encA a).length)
      (budget_prod (budget_prod hreg.fst'.fst' hl) hreg.snd') T.leaf_space
      (.of_le fun _ => le_rfl) (.of_le fun _ => Nat.le_add_left _ _)
  par_space := by
    let _ := T.finite
    have hreg := budget_registers (encR := encProd encReq (encList (encProd encReq
      (encSilentOption (encSigma (encFinite _) fun k => (T.redirectProc D k).enc)))))
      (encA := encA) (Bs := fun x => (encProd encReq (encList (encProd encReq
        (encSilentOption (encSigma (encFinite _) fun k => (T.redirectProc D k).enc)))) x.1).length +
          Nat.log2 (encA x.2).length) (.of_le fun _ => le_rfl)
    have hl := budget_comp_linear (listMap _ (T.unredirect_space D) (T.length_unredirect_le D))
      hreg.snd'
    exact budget_prod hreg.fst' (budget_let (g := T.par) (S := fun a => Nat.log2 (encA a).length)
      (budget_prod hreg.fst' hl) T.par_space (.of_le fun _ => le_rfl)
      (.of_le fun _ => Nat.le_add_left _ _))

/-- A frame of `T` as a frame of the redirected system. -/
@[expose] def toRedirect (f : T.Frame) : (T.redirect D).Frame :=
  (f.1, f.2.map fun x => ⟨.inl x.1, x.2⟩)

variable {T D} {W n : ℕ} {a : α} {l : List (T.redirect D).Frame} {q : Req}

@[simp]
theorem unredirect_toRedirect (f : T.Frame) : T.unredirect D (T.toRedirect D f) = f := by
  rcases f with ⟨q, _ | ⟨k, z⟩⟩ <;> rfl

theorem kind_redirect_of_sel (hq : D.sel q = true) : (T.redirect D).kind q = some (.inr ()) := by
  simp [redirect, hq]

theorem kind_redirect_of_not_sel (hq : D.sel q = false) :
    (T.redirect D).kind q = (T.kind q).map .inl := by
  simp [redirect, hq]

theorem par_redirect :
    (T.redirect D).par ((q, l), a) = (q, T.par ((q, l.map (T.unredirect D)), a)) :=
  rfl

theorem leaf_redirect {s : σ} :
    (T.redirect D).leaf (((q, l), s), a) = T.leaf (((q, l.map (T.unredirect D)), s), a) :=
  rfl

private theorem bind_untag_inl (k : T.κ) (z : Option (Σ k, (T.proc k).Z)) :
    (z.map fun x => (⟨.inl x.1, x.2⟩ : Σ k, ((T.redirect D).proc k).Z)).bind (untag (.inl k)) =
      z.bind (untag k) := by
  rcases z with _ | ⟨k', z⟩
  · rfl
  · by_cases h : k' = k
    · subst h
      rw [Option.map_some, Option.bind_some, Option.bind_some, untag_mk k']
      exact untag_mk (Z := fun k => ((T.redirect D).proc k).Z) (.inl k') z
    · rw [Option.map_some, Option.bind_some, Option.bind_some, untag_of_ne h]
      exact untag_of_ne (Z := fun k : T.κ ⊕ Unit => (T.redirectProc D k).Z)
        (fun e => h (Sum.inl_injective e)) z

/-- **On a request that is not selected the body answers like that of `T`**, on the waiting
frames as frames of `T`. -/
theorem body_toRedirect {f : T.Frame} (hf : D.sel f.1 = false) (o : Option β) (s : σ) :
    (T.redirect D).body (((((T.toRedirect D f), o), l), s), a) =
      (T.body ((((f, o), l.map (T.unredirect D)), s), a)).map
        (Sum.map (Prod.map (T.toRedirect D) (T.toRedirect D)) id) id := by
  rcases f with ⟨q, z⟩
  have hk := kind_redirect_of_not_sel (T := T) hf
  cases hT : T.kind q with
  | none =>
    rw [hT] at hk
    rw [toRedirect, body_leaf hk, body_leaf hT]
    rfl
  | some k =>
    rw [hT] at hk
    rw [toRedirect, body_proc hk, body_proc hT, bind_untag_inl]
    change (Sum.map _ id ((T.proc k).again (T.par ((q, l.map (T.unredirect D)), a))
      (z.bind (untag k)) o), s) = _
    cases (T.proc k).again (T.par ((q, l.map (T.unredirect D)), a)) (z.bind (untag k)) o <;> rfl

/-- The frame of a subcall: the request and the frame of the procedure of selected requests. -/
abbrev redirectFrame (q : Req) : (T.redirect D).Frame := (q, some ⟨.inr (), ()⟩)

/-- **A selected request runs its subcall** `target (q, p)` above its frame, where `p` are the
parameters of `T`, and answers `post` of the answer of the subcall, in the final state of the
subcall. -/
theorem calls_redirect (hq : D.sel q = true) {s : σ} {n₁ : ℕ} {t : β × σ}
    (hlen₀ : ((T.redirect D).encFrame (q, none)).length ≤ W)
    (hlen : ((T.redirect D).encFrame (redirectFrame q)).length ≤ W)
    (hs : (encS s).length ≤ W) (ht : (encS t.2).length ≤ W)
    (hn : ((T.redirect D).encFrame (redirectFrame q)).length + 1 + n₁ ≤ n)
    (hrun : Calls (T.redirect D).body (T.redirect D).encFrame encS a W (redirectFrame q :: l)
      (((D.target (q, T.par ((q, l.map (T.unredirect D)), a)), none), none), s) n₁ t) :
    Calls (T.redirect D).body (T.redirect D).encFrame encS a W l (((q, none), none), s) n
      (D.post ((q, T.par ((q, l.map (T.unredirect D)), a)), t.1), t.2) := by
  have hk := kind_redirect_of_sel (T := T) (D := D) hq
  refine .call ?_ hlen₀ hs hrun (.ret ?_ hlen ht) hn le_rfl
  · rw [body_proc hk]
    rfl
  · have hu : untag (Z := fun k => ((T.redirect D).proc k).Z)
        (show (T.redirect D).κ from .inr ()) ⟨.inr (), ()⟩ = some () := untag_mk _ _
    rw [body_proc hk, Option.bind_some, hu]
    rfl

/-- **A request of a procedure of `T` that is not selected runs that procedure**, with the
parameters of `T` on the waiting frames as frames of `T`. -/
theorem calls_redirect_raw (hq : D.sel q = false) {k : T.κ} (hk : T.kind q = some k) {p : Par}
    {Inv : σ → Prop} {oracle : Req → σ → β × σ} (hp : T.par ((q, l.map (T.unredirect D)), a) = p)
    {s : σ} {t : β × σ} (hrun : (T.proc k).RunsTo p oracle ((T.proc k).start p, none) s t)
    (hlen₀ : ((T.redirect D).encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (T.proc k).Saves p z q' →
      ((T.redirect D).encFrame (q, some ⟨.inl k, z⟩)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (T.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, ((T.redirect D).encFrame (q, some ⟨.inl k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls (T.redirect D).body (T.redirect D).encFrame encS a W
          ((q, some ⟨.inl k, z⟩) :: l) (((q', none), none), s) n₁ (oracle q' s))
    (hs : Inv s) :
    Calls (T.redirect D).body (T.redirect D).encFrame encS a W l (((q, none), none), s) n t :=
  calls_raw (P := T.redirect D) (k := Sum.inl k) (by rw [kind_redirect_of_not_sel hq, hk]; rfl)
    (p := (q, p)) (by rw [par_redirect, hp])
    (RawProc.RunsTo.comap (f := Prod.snd) (hf := snd encReq encPar) (x := (q, p)) hrun)
    hlen₀ hlen hS hchild hs

/-- **A request of a procedure of `T` with a script that is not selected runs the script.** -/
theorem calls_redirect_proc (hq : D.sel q = false) {k : T.κ} (hk : T.kind q = some k) {p : Par}
    {Inv : σ → Prop} {oracle : Req → σ → β × σ} (hp : T.par ((q, l.map (T.unredirect D)), a) = p)
    {p₀ : Proc encPar encReq encB encB} (hp₀ : T.proc k = p₀.raw)
    (hlen₀ : ((T.redirect D).encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (T.proc k).Saves p z q' →
      ((T.redirect D).encFrame (q, some ⟨.inl k, z⟩)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (T.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, ((T.redirect D).encFrame (q, some ⟨.inl k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls (T.redirect D).body (T.redirect D).encFrame encS a W
          ((q, some ⟨.inl k, z⟩) :: l) (((q', none), none), s) n₁ (oracle q' s))
    {s : σ} (hs : Inv s) :
    Calls (T.redirect D).body (T.redirect D).encFrame encS a W l (((q, none), none), s) n
      ((p₀.script p).run oracle s) :=
  calls_redirect_raw hq hk hp (hp₀ ▸ p₀.runsTo_raw p oracle s) hlen₀ hlen hS hchild hs

/-- **A leaf of `T` that is not selected** answers like the leaf, on the waiting frames as frames
of `T`. -/
theorem calls_redirect_leaf (hq : D.sel q = false) (hk : T.kind q = none) {s : σ}
    (hf : ((T.redirect D).encFrame (q, none)).length ≤ W) (hs : (encS s).length ≤ W) :
    Calls (T.redirect D).body (T.redirect D).encFrame encS a W l (((q, none), none), s) n
      (T.leaf (((q, l.map (T.unredirect D)), s), a)) :=
  calls_leaf (by rw [kind_redirect_of_not_sel hq, hk]; rfl) hf hs

/-! ### The length of the frames -/

/-- **The frame of a subcall** costs the request and a constant. -/
theorem length_encFrame_redirect (q : Req) :
    ((T.redirect D).encFrame (redirectFrame q)).length ≤
      2 * (encReq q).length + 2 * Nat.card (T.κ ⊕ Unit) + 3 := by
  let _ := T.finite
  have := length_encFinite_lt (Sum.inr () : T.κ ⊕ Unit)
  have hu : ((T.redirectProc D (.inr ())).enc ()).length = 0 := rfl
  change (encProd encReq (encSilentOption (encSigma (encFinite _)
    fun k => (T.redirectProc D k).enc)) (q, some ⟨.inr (), ()⟩)).length ≤ _
  simp only [length_encProd, encSilentOption_some, List.length_cons, length_encSigma]
  omega

/-- The frame of a procedure of `T` costs at most a constant more than in `T`. -/
theorem length_encFrame_toRedirect_le (f : T.Frame) :
    ((T.redirect D).encFrame (T.toRedirect D f)).length ≤
      (T.encFrame f).length + 2 * Nat.card (T.κ ⊕ Unit) := by
  let _ := T.finite
  rcases f with ⟨q, _ | ⟨k, z⟩⟩
  · exact Nat.le_add_right _ _
  · have := length_encFinite_lt (Sum.inl k : T.κ ⊕ Unit)
    change (encProd encReq (encSilentOption (encSigma (encFinite _)
      fun k => (T.redirectProc D k).enc)) (q, some ⟨.inl k, z⟩)).length ≤
      (encProd encReq (encSilentOption (encSigma (encFinite _)
        fun k => (T.proc k).enc)) (q, some ⟨k, z⟩)).length + _
    simp only [length_encProd, encSilentOption_some, List.length_cons, length_encSigma]
    have hz : ((T.redirectProc D (.inl k)).enc z).length = ((T.proc k).enc z).length := rfl
    omega

end ProcSystem

end Turing.MultiTapeTM
