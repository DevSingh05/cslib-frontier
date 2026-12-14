/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Requests answered by a subcall

A system of procedures `T` may answer some of its requests by calls into itself instead of a leaf
or a procedure of its own. The redirected system answers a selected request `q` with parameters
`p` by a controller that sees `(q, p)` and whose requests are subcalls into the redirected
system, for example one subcall `target (q, p)` returning `post ((q, p), v)` of its answer `v`
(`Redirect.ask`); every other request keeps its kind in `T`. The parameters of the redirected
system are those of `T` next to the request. The parameters and leaves of `T` read the waiting
requests with their local states erased, as other wrappers of this library do, so that `T`
forwards to the redirected system (`ProcSystem.redirectForwarding`) at every request that is not
selected.

## Main definitions

* `Turing.MultiTapeTM.ProcSystem.Redirect`: the selected requests and their controller.
* `Turing.MultiTapeTM.ProcSystem.Redirect.ask`: the controller of one subcall.
* `Turing.MultiTapeTM.ProcSystem.redirect`: the redirected system.
* `Turing.MultiTapeTM.ProcSystem.redirectForwarding`: `T` forwards to the redirected system at the
  requests that are not selected.
* `Turing.MultiTapeTM.ProcSystem.withLeaf`: `T` with other leaves, under another space condition.

## Main results

* `Turing.MultiTapeTM.ProcSystem.calls_redirect`: a selected request runs its controller, and
  `Turing.MultiTapeTM.ProcSystem.calls_redirect_ask` its subcall, answering `post` of its answer.
* `Turing.MultiTapeTM.ProcSystem.calls_redirect_leaf`: a leaf of `T` that is not selected answers
  like the leaf. The procedures of `T` run through `Forwarding.calls_raw` and whole runs of `T`
  through `Forwarding.calls_of_return`.
* `Turing.MultiTapeTM.ProcSystem.length_encFrame_redirect`: the frame of a selected request costs
  the request, the frame of its controller and a constant.
* `Turing.MultiTapeTM.ProcSystem.redirect_body_withLeaf`: leaves that agree with those of `T` off
  the selected requests give the same redirected body. So runs proved for a system whose leaves
  call an ideal oracle at the selected requests (with `Spaced := False`) are runs of the system
  with computable leaves.

The value of the redirected system in small space is
`Turing.MultiTapeTM.ProcSystem.computableInSpace`, since it is a system of procedures.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace Cslib.Encoding

namespace ProcSystem

variable {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}

/-- A redirection: the selected requests `sel` are answered by the controller `proc`, which sees
the request and its parameters and whose requests are subcalls into the system. -/
structure Redirect (encPar : Par ↪ List Bool) (encReq : Req ↪ List Bool) (encB : β ↪ List Bool)
    where
  /-- The requests that are answered by the controller. -/
  sel : Req → Bool
  /-- The controller of the selected requests. -/
  proc : RawProc (encPair encReq encPar) encReq encB encB
  sel_space : ComputableInSpace sel encReq encBool fun q => (encReq q).length

/-- The redirection whose controller makes one subcall `target` and returns `post` of its answer.
Both see the request and its parameters, and `post` also the answer. -/
@[expose] def Redirect.ask (sel : Req → Bool) (target : Req × Par → Req)
    (post : (Req × Par) × β → β)
    (sel_space : ComputableInSpace sel encReq encBool fun q => (encReq q).length)
    (target_space : ComputableInSpace target (encPair encReq encPar) encReq fun x =>
      (encPair encReq encPar x).length)
    (post_space : ComputableInSpace post (encPair (encPair encReq encPar) encB) encB fun x =>
      (encPair (encPair encReq encPar) encB x).length) :
    Redirect encPar encReq encB where
  sel := sel
  proc := (Proc.ask target post target_space post_space).raw
  sel_space := sel_space

variable (T : ProcSystem encA encPar encReq encB encS) (D : Redirect encPar encReq encB)

/-- The procedures of the redirected system: those of `T`, with the request next to their
parameters, and the procedure of the selected requests. -/
@[expose] def redirectProc :
    T.κ ⊕ Unit → RawProc (encPair encReq encPar) encReq encB encB :=
  Sum.elim (fun k => (T.proc k).comap Prod.snd (snd encReq encPar)) fun _ => D.proc

/-- Waiting frames as frames of `T` that have not started: only their requests are kept. -/
@[expose] def eraseFrames {Z : Type} (l : List (Req × Option Z)) : List T.Frame :=
  l.map fun f => (f.1, none)

/-- The request in control and the erased waiting frames, in linear space. -/
private theorem eraseTrace_space {Z : Type} {encZ : Z ↪ List Bool} :
    let _ := T.finite
    ComputableInSpace (fun x : Req × List (Req × Option Z) => (x.1, T.eraseFrames x.2))
      (encPair encReq (encList (encPair encReq (encOption encZ))))
      (encPair encReq (encList (encPair encReq (encOption T.encZ)))) fun x =>
        (encPair encReq (encList (encPair encReq (encOption encZ))) x).length := by
  let _ := T.finite
  exact budget_prod (fst _ _) (budget_listMap
    (budget_prod (fst encReq _) (budget_const (encB := encOption T.encZ) none)) (snd _ _))

/-- **The redirected system.** A selected request is answered by its subcall and `post`; every
other request has its kind in `T`, and the parameters and leaves of `T` on the erased waiting
frames. The parameters are the request and those of `T`. -/
@[expose] noncomputable def redirect :
    ProcSystem encA (encPair encReq encPar) encReq encB encS where
  κ := T.κ ⊕ Unit
  finite := let _ := T.finite; inferInstance
  kind q := if D.sel q then some (.inr ()) else (T.kind q).map .inl
  proc := T.redirectProc D
  leaf := fun ((x, s), a) => T.leaf (((x.1, T.eraseFrames x.2), s), a)
  par := fun (x, a) => (x.1, T.par ((x.1, T.eraseFrames x.2), a))
  kind_space := by
    let _ := T.finite
    exact budget_ite D.sel_space (budget_const _)
      (budget_finite (fun o : Option T.κ => o.map Sum.inl) T.kind_space)
  Spaced := T.Spaced
  leaf_space spaced := by
    let _ := T.finite
    let regs := encPair (encPair encReq (encList (encPair encReq (encOption
      (encSigma (encFinite (T.κ ⊕ Unit)) fun k => (T.redirectProc D k).enc))))) encS
    have cover : CoversContext regs encA fun x => (regs x.1).length + Nat.log2 (encA x.2).length :=
      .refl _
    have live := budget_registers cover
    exact budget_let (S := fun a => Nat.log2 (encA a).length)
      (budget_prod (budget_comp_linear (T.eraseTrace_space) live.fst') live.snd')
      (T.leaf_space spaced)
      cover (.of_le fun _ => Nat.le_add_left _ _)
  par_space := by
    let _ := T.finite
    let regs := encPair encReq (encList (encPair encReq (encOption
      (encSigma (encFinite (T.κ ⊕ Unit)) fun k => (T.redirectProc D k).enc))))
    have cover : CoversContext regs encA fun x => (regs x.1).length + Nat.log2 (encA x.2).length :=
      .refl _
    have trace := budget_comp_linear (T.eraseTrace_space) (budget_registers cover)
    exact budget_prod (budget_registers cover).fst'
      (budget_let (S := fun a => Nat.log2 (encA a).length) trace T.par_space cover
        (.of_le fun _ => Nat.le_add_left _ _))

variable {T D} {W n : ℕ} {a : α} {l : List (T.redirect D).Frame} {q : Req}

theorem kind_redirect_of_sel (hq : D.sel q = true) : (T.redirect D).kind q = some (.inr ()) := by
  simp [redirect, hq]

theorem kind_redirect_of_not_sel (hq : D.sel q = false) :
    (T.redirect D).kind q = (T.kind q).map .inl := by
  simp [redirect, hq]

theorem par_redirect :
    (T.redirect D).par ((q, l), a) = (q, T.par ((q, T.eraseFrames l), a)) :=
  rfl

theorem leaf_redirect {s : σ} :
    (T.redirect D).leaf (((q, l), s), a) = T.leaf (((q, T.eraseFrames l), s), a) :=
  rfl

variable (T D) in
/-- **`T` forwards to the redirected system** at the requests that are not selected: a frame of
`T` keeps its request and local state under the kind tag `Sum.inl`, and the waiting frames are
read with their local states erased. -/
@[expose] noncomputable def redirectForwarding : T.Forwarding (T.redirect D) := by
  let tag : T.κ ↪ (T.redirect D).κ := ⟨Sum.inl, Sum.inl_injective⟩
  let frame := T.forwardFrame (T.redirect D) id tag (fun _ z => z)
  refine {
    request := id
    frame := frame
    frame_request := fun _ => rfl
    waiting := T.eraseFrames
    waiting_erase := ?_
    push := fun _ _ => rfl
    admits := fun q => D.sel q = false
    step := ?_
    factor := 2 * Nat.card (T.redirect D).κ + 1
    charge := T.forwardFrame_charge (T.redirect D) id tag (fun _ z => z) 0
      (fun _ => le_rfl) (fun _ _ => le_rfl) }
  · intro l
    simp only [eraseFrames, List.map_map, Function.comp_def]
  · rintro a waiting ⟨⟨q, saved⟩, reply⟩ s hq
    have selected : (T.redirect D).kind q = (T.kind q).map tag := kind_redirect_of_not_sel hq
    cases hk : T.kind q with
    | none =>
      rw [hk, Option.map_none] at selected
      change (T.redirect D).body (((((q, (frame (q, saved)).2), reply), waiting), s), a) = _
      rw [(T.redirect D).body_leaf_of_kind selected, T.body_leaf_of_kind hk]
      rfl
    | some k =>
      rw [hk, Option.map_some] at selected
      apply T.body_forward_proc (T.redirect D) id tag (fun _ z => z) a (T.eraseFrames waiting)
        waiting q k hk selected
      intro state answer
      change (T.proc k).again (T.par ((q, T.eraseFrames waiting), a)) (state.map id) answer = _
      rw [show state.map id = state by cases state <;> rfl]
      cases (T.proc k).again (T.par ((q, T.eraseFrames waiting), a)) state answer <;> rfl

/-- A frame of `T` that has not started is forwarded unchanged. -/
@[simp]
theorem redirectForwarding_frame_none (q : Req) :
    (T.redirectForwarding D).frame (q, none) = (q, none) := by
  unfold redirectForwarding
  rfl

variable (D) in
/-- The frame of a selected request: the request and a frame `z` of the controller. -/
abbrev redirectFrame (q : Req) (z : D.proc.Z) : (T.redirect D).Frame := (q, some ⟨.inr (), z⟩)

/-- **A selected request runs the controller** with the request and the parameters `p` of `T`, if
its subcalls are answered by `oracle` (as in `ProcSystem.calls_raw`): only the frames that the
controller saves have to be short. -/
theorem calls_redirect (hq : D.sel q = true) {Inv : σ → Prop} {AnswerOk : β → Prop}
    {oracle : Req → σ → β × σ} {s : σ} {t : β × σ}
    (hrun : D.proc.RunsTo (q, T.par ((q, T.eraseFrames l), a)) oracle
      (D.proc.start (q, T.par ((q, T.eraseFrames l), a)), none) s t)
    (hlen₀ : ((T.redirect D).encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', D.proc.Saves (q, T.par ((q, T.eraseFrames l), a)) z q' →
      ((T.redirect D).encFrame (redirectFrame D q z)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, D.proc.Saves (q, T.par ((q, T.eraseFrames l), a)) z q' → Inv s →
      Inv (oracle q' s).2 ∧
        ∃ n₁, ((T.redirect D).encFrame (redirectFrame D q z)).length + 1 + n₁ ≤ n ∧
        Calls (T.redirect D).body (T.redirect D).encFrame encS a W (redirectFrame D q z :: l)
          (((q', none), none), s) n₁ (oracle q' s) AnswerOk)
    (hs : Inv s) (hanswer : AnswerOk t.1) :
    Calls (T.redirect D).body (T.redirect D).encFrame encS a W l (((q, none), none), s) n t
      AnswerOk :=
  (T.redirect D).calls_raw (kind_redirect_of_sel hq) rfl hrun hlen₀ hlen hS hchild hs hanswer

/-- An ordinary forwarding layer can run a redirected one-call controller.
Its child runs above the translated frame, with the same final state. -/
theorem Forwarding.calls_redirect_ask {Par' Req' : Type}
    {ep' : Par' ↪ List Bool} {eq' : Req' ↪ List Bool}
    {U : ProcSystem encA ep' eq' encB encS} (lift : (T.redirect D).Forwarding U)
    {sel : Req → Bool} {target : Req × Par → Req} {post : (Req × Par) × β → β}
    {selSpace targetSpace postSpace}
    (redirect : D = .ask sel target post selSpace targetSpace postSpace)
    (input : α) (waiting : List U.Frame) (request : Req) (selected : sel request = true)
    (admitted : lift.admits request) (reply : Option β) (s : σ) (out : β × σ) (width budget : ℕ)
    (AnswerOk : β → Prop) :
    let args := (request, T.par ((request, T.eraseFrames (lift.waiting waiting)), input))
    let frame := lift.frame (request, some ⟨.inr (), redirect ▸ ()⟩)
    (U.encFrame (lift.frame (request, none))).length ≤ width → (U.encFrame frame).length ≤ width →
    (encS s).length ≤ width → (encS out.2).length ≤ width → AnswerOk (post (args, out.1)) →
    Calls U.body U.encFrame encS input width (frame :: waiting)
      ((lift.frame (target args, none), none), s) budget out AnswerOk →
    Calls U.body U.encFrame encS input width waiting ((lift.frame (request, none), reply), s)
      ((U.encFrame frame).length + 1 + budget) (post (args, out.1), out.2) AnswerOk := by
  subst D
  intro args frame headRoom frameRoom stateRoom finalRoom ok child
  have kind := kind_redirect_of_sel (T := T) (q := request)
    (D := .ask sel target post selSpace targetSpace postSpace) selected
  refine .call ?_ headRoom stateRoom child (.ret ?_ frameRoom finalRoom ok) le_rfl le_rfl
  · rw [lift.body_proc input waiting admitted kind, RawProc.again_eq, Option.bind_none,
      Option.elim_none]
    rfl
  · let D' : Redirect encPar encReq encB := .ask sel target post selSpace targetSpace postSpace
    have hu : untag (Z := fun k => ((T.redirect D').proc k).Z)
        (show (T.redirect D').κ from .inr ()) ⟨.inr (), ()⟩ = some () := untag_mk _ _
    rw [lift.body_proc input waiting admitted kind, RawProc.again_eq, Option.bind_some, hu]
    rfl

private theorem redirect_body_erased (input : α) (waiting : List (T.redirect D).Frame)
    (control : (T.redirect D).Frame × Option β) (state : σ) :
    (T.redirect D).body (((control, waiting.map fun f => (f.1, none)), state), input) =
      (T.redirect D).body (((control, waiting), state), input) := by
  have same : T.eraseFrames (waiting.map fun f => (⟨f.1, none⟩ : (T.redirect D).Frame)) =
      T.eraseFrames waiting := by
    simp only [eraseFrames, List.map_map]; rfl
  obtain ⟨⟨request, saved⟩, answer⟩ := control
  cases kind : (T.redirect D).kind request with
  | none => rw [body_leaf_of_kind _ kind, body_leaf_of_kind _ kind, leaf_redirect, leaf_redirect,
      same]
  | some k => rw [body_proc_of_kind _ kind, body_proc_of_kind _ kind, par_redirect, par_redirect,
      same]

/-- **A request selected by `Redirect.ask` runs its subcall** `target (q, p)` above its frame, where
`p` are the parameters of `T`, and answers `post` of the answer of the subcall, in the final state
of the subcall. A reply `o` in the frame that has not started is ignored. -/
theorem calls_redirect_ask {sel : Req → Bool} {target : Req × Par → Req}
    {post : (Req × Par) × β → β} {sel_space target_space post_space}
    (hD : D = .ask sel target post sel_space target_space post_space)
    (hq : sel q = true) {o : Option β} {s : σ} {n₁ : ℕ} {t : β × σ} {AnswerOk : β → Prop}
    (hlen₀ : ((T.redirect D).encFrame (q, none)).length ≤ W)
    (hlen : ((T.redirect D).encFrame (q, some ⟨.inr (), hD ▸ ()⟩)).length ≤ W)
    (hs : (encS s).length ≤ W) (ht : (encS t.2).length ≤ W)
    (hn : ((T.redirect D).encFrame (q, some ⟨.inr (), hD ▸ ()⟩)).length + 1 + n₁ ≤ n)
    (hrun : Calls (T.redirect D).body (T.redirect D).encFrame encS a W
      ((q, some ⟨.inr (), hD ▸ ()⟩) :: l)
      (((target (q, T.par ((q, T.eraseFrames l), a)), none), none), s) n₁ t AnswerOk)
    (hok : AnswerOk (post ((q, T.par ((q, T.eraseFrames l), a)), t.1))) :
    Calls (T.redirect D).body (T.redirect D).encFrame encS a W l (((q, none), o), s) n
      (post ((q, T.par ((q, T.eraseFrames l), a)), t.1), t.2) AnswerOk := by
  let lift := Forwarding.erasing (T.redirect D) redirect_body_erased
  have same : T.eraseFrames (l.map fun f => (⟨f.1, none⟩ : (T.redirect D).Frame)) =
      T.eraseFrames l := by
    simp only [eraseFrames, List.map_map]; rfl
  have run := lift.calls_redirect_ask hD a l q hq trivial o s t W n₁ AnswerOk
  simp only [lift, Forwarding.erasing, id_eq, same] at run
  exact (run hlen₀ hlen hs ht hok hrun).weaken_budget hn

/-- **A leaf of `T` that is not selected** answers like the leaf, on the erased waiting frames. -/
theorem calls_redirect_leaf (hq : D.sel q = false) (hk : T.kind q = none) {s : σ}
    (hf : ((T.redirect D).encFrame (q, none)).length ≤ W) (hs : (encS s).length ≤ W)
    (AnswerOk : β → Prop := fun _ => True)
    (hanswer : AnswerOk (T.leaf (((q, T.eraseFrames l), s), a)).1 := by trivial) :
    Calls (T.redirect D).body (T.redirect D).encFrame encS a W l (((q, none), none), s) n
      (T.leaf (((q, T.eraseFrames l), s), a)) AnswerOk :=
  calls_leaf (by rw [kind_redirect_of_not_sel hq, hk]; rfl) hf hs AnswerOk hanswer

/-- **The frame of a selected request** costs the request, the frame of the controller and a
constant. -/
theorem length_encFrame_redirect (q : Req) (z : D.proc.Z) :
    ((T.redirect D).encFrame (redirectFrame D q z)).length ≤
      2 * (encReq q).length + 2 * Nat.card (T.κ ⊕ Unit) + (D.proc.enc z).length + 3 := by
  let _ := (T.redirect D).finite
  have h : ((T.redirect D).encFrame (redirectFrame D q z)).length = _ :=
    (T.redirect D).length_encFrame_some q (Sum.inr ()) z
  rw [h]
  have hk := length_encFinite_lt (α := (T.redirect D).κ) (Sum.inr ())
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 hk.le) _) (Nat.le_of_eq rfl)) 3

section WithLeaf

variable (T) in
/-- `T` with its leaves replaced by `leaf`, computable in small space under the condition
`Spaced`. With `Spaced := False`, `leaf` may call an oracle without a space bound. -/
@[expose] def withLeaf (leaf : ((Req × List T.Frame) × σ) × α → β × σ) (Spaced : Prop)
    (leaf_space : Spaced → let _ := T.finite; ComputableInSpace leaf
      (encPair (encPair (encPair encReq (encList T.encFrame)) encS) encA) (encPair encB encS)
        fun x => (encPair (encPair encReq (encList T.encFrame)) encS x.1).length +
          Nat.log2 (encA x.2).length) :
    ProcSystem encA encPar encReq encB encS :=
  { T with leaf, Spaced, leaf_space }

/-- `T₁` is `T₀` with its leaves replaced: the two systems have the same kinds, controllers and
parameters. A system built from `T₁` by a construction that takes its controllers from `T₀`
unchanged is again a leaf variant of the system built from `T₀`. -/
@[expose] def LeafVariant (T₁ T₀ : ProcSystem encA encPar encReq encB encS) : Prop :=
  ∃ leaf Spaced leaf_space, T₁ = T₀.withLeaf leaf Spaced leaf_space

theorem LeafVariant.refl (T : ProcSystem encA encPar encReq encB encS) : T.LeafVariant T :=
  ⟨T.leaf, T.Spaced, T.leaf_space, rfl⟩

theorem LeafVariant.trans {T₂ T₁ T₀ : ProcSystem encA encPar encReq encB encS}
    (h₂ : T₂.LeafVariant T₁) (h₁ : T₁.LeafVariant T₀) : T₂.LeafVariant T₀ := by
  obtain ⟨leaf, Spaced, leaf_space, rfl⟩ := h₂
  obtain ⟨_, _, _, rfl⟩ := h₁
  exact ⟨leaf, Spaced, leaf_space, rfl⟩

theorem LeafVariant.withRequestTrace {T₁ T₀ : ProcSystem encA encPar encReq encB encS}
    (h : T₁.LeafVariant T₀) : T₁.withRequestTrace.LeafVariant T₀.withRequestTrace := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact ⟨_, _, _, rfl⟩

/-- **Selected requests never reach a leaf**: if `leaf` agrees with the leaves of `T` at the
requests that are leaves of `T` and not selected, then the redirected systems of `T` and of `T`
with the leaves `leaf` have the same body. So the runs of one are the runs of the other, and a
system whose leaves at the selected requests are an ideal oracle without a space bound has the
runs of a system with computable leaves. -/
theorem redirect_body_withLeaf {leaf : ((Req × List T.Frame) × σ) × α → β × σ} {Spaced : Prop}
    {leaf_space} (hleaf : ∀ (q : Req) (l : List (T.redirect D).Frame) (s : σ) (a : α),
      D.sel q = false → T.kind q = none →
        leaf (((q, T.eraseFrames l), s), a) = T.leaf (((q, T.eraseFrames l), s), a)) :
    ((T.withLeaf leaf Spaced leaf_space).redirect D).body = (T.redirect D).body := by
  funext x
  obtain ⟨⟨⟨⟨⟨q, z⟩, o⟩, waiting⟩, s⟩, a⟩ := x
  cases hk : (T.redirect D).kind q with
  | some k =>
    have hk' : ((T.withLeaf leaf Spaced leaf_space).redirect D).kind q = some k := hk
    exact (((T.withLeaf leaf Spaced leaf_space).redirect D).body_proc_of_kind hk' z o waiting s
      a).trans ((T.redirect D).body_proc_of_kind hk z o waiting s a).symm
  | none =>
    have hk' : ((T.withLeaf leaf Spaced leaf_space).redirect D).kind q = none := hk
    refine (((T.withLeaf leaf Spaced leaf_space).redirect D).body_leaf_of_kind hk' z o waiting s
      a).trans (Eq.trans ?_ ((T.redirect D).body_leaf_of_kind hk z o waiting s a).symm)
    have hsel : D.sel q = false := by
      cases h : D.sel q
      · rfl
      · rw [kind_redirect_of_sel h] at hk
        cases hk
    have hT : T.kind q = none := by
      rw [kind_redirect_of_not_sel hsel] at hk
      exact Option.map_eq_none_iff.mp hk
    exact congrArg (Prod.map Sum.inr id) (hleaf q _ s a hsel hT)

end WithLeaf

end ProcSystem

end Turing.MultiTapeTM
