/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.NumSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Request replay for a relative numeric schedule

The numeric schedule runs beside a host procedure system. A distinguished host request
starts a numeric scope. Its waiting relative operand requests determine the active
arithmetic registers, and ordinary calls see the projected host requests. The configured
numeric controllers can resume the host to read an expression leaf.

* `ScopedSchedule.system` combines the host with a relative arithmetic schedule.
* `ScopedSchedule.numericTrace` recovers the originating host history and relative trail.
-/

public section

noncomputable section

namespace Cslib.StreamArithmetic.NumExpr.ScopedSchedule

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {ι α Par Q B S Operand : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool}
  (e : NumExpr ι) (encOperand : Operand ↪ List Bool)

/-- Tag the host request separately from the numeric schedule's request payload. -/
abbrev encRequest (eq : Q ↪ List Bool) (encOperand : Operand ↪ List Bool) :=
  encSum eq encOperand

local notation "Req" => Q ⊕ Operand
local notation "er" => encRequest eq encOperand

local notation "hostRequest" => (Sum.elim some (fun _ => none) : Req → Option Q)

/-- Recognizing a host request uses linear space in the tagged input. -/
theorem hostRequest_space :
    ComputableInSpace hostRequest er (encOption eq)
      fun q => (er q).length :=
  sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none)

variable (entry : Q → Bool)
  (entrySpace : ComputableInSpace entry eq encBool fun q => (eq q).length)

local notation "prefixStep" =>
  (fun (q : Req) (p : Bool × List Operand) =>
    Sum.elim (fun host => (entry host, []))
      (fun relative => (Prod.fst p, relative :: Prod.snd p)) q)

private noncomputable abbrev encPrefix :=
  encPair encBool (encList encOperand)

include entrySpace in
private theorem prefixStep_space :
    ComputableInSpace (fun x : (Bool × List Operand) × Req =>
      prefixStep x.2 x.1) (encPair (encPrefix encOperand) er)
      (encPrefix encOperand) fun x => (encPair (encPrefix encOperand) er x).length := by
  let ef := encPrefix encOperand
  let en := encOperand
  have host := budget_prod (budget_comp_linear entrySpace (snd ef eq))
    (budget_const (encB := encList en) [])
  have num := budget_prod (fst ef en).fst' (budget_cons (snd ef en) (fst ef en).snd')
  refine (sumElimSnd host num).of_enc_eq ?_
  rintro ⟨_, (_ | _)⟩ <;> rfl

/-- Recover the relative requests above the nearest waiting host frame.
The flag records whether that frame started a numeric schedule. -/
@[expose] def numericPrefix {Z : Type} (waiting : List (Req × Z)) :
    Bool × List Operand :=
  waiting.foldr (fun f p => prefixStep f.1 p) (false, [])

include entrySpace in
private theorem numericPrefix_space {Z : Type} (ez : Z ↪ List Bool) :
    ComputableInSpace (numericPrefix entry (Z := Z))
      (encList (encPair er ez)) (encPrefix encOperand)
      fun x => (encList (encPair er ez) x).length := by
  let ef := encPrefix encOperand
  let eg := encPair er ez
  have hstep := budget_comp_linear (prefixStep_space encOperand entry entrySpace)
    (budget_prod (fst ef eg) (snd ef eg).fst')
  refine budget_foldr (C := 2) hstep ?_ (budget_id (.refl _)) (budget_const (false, []))
  intro frame trailReg
  rcases frame with ⟨(q | q), z⟩
  · simp [eg, encPrefix]; omega
  · have size := length_le_encPair_left er ez (.inr q, z)
    simp only [encRequest, encSum_inr, List.length_cons] at size
    simp only [Sum.elim_inr, encPrefix, length_encPair, encList_cons, List.length_append,
      length_frame]
    simp only [eg, encRequest]
    omega

variable (P : ProcSystem ea ep eq eb es) (idle : Q)

/-- Drop numeric requests while preserving the ordered host requests.
A numeric current request maps to the host's idle request. -/
@[expose] def hostTrace {Z : Type} (trace : Req × List (Req × Z)) : Q × List P.Frame :=
  ((hostRequest trace.1).getD idle,
    trace.2.filterMap fun f => (hostRequest f.1).map (fun q => (q, none)))

/-- Project the current request and host history in linear space. -/
theorem hostTrace_space {Z : Type} (ez : Z ↪ List Bool) :
    let _ := P.finite
    let enc := ProcSystem.encRequestStack er ez
    ComputableInSpace (hostTrace P idle) enc
      (ProcSystem.encRequestStack eq (encOption P.encZ)) fun x => (enc x).length := by
  let _ := P.finite
  exact ProcSystem.projectRequests_space hostRequest idle
    (none : Option (Σ k, (P.proc k).Z)) (hostRequest_space encOperand)

/-- The waiting host requests, with saved locals erased. -/
@[expose] def hostWaiting {Z : Type} (waiting : List (Req × Z)) : List P.Frame :=
  (hostTrace P idle (.inl idle, waiting)).2

/-- Projection of the waiting history uses linear space. -/
theorem hostWaiting_space {Z : Type} (ez : Z ↪ List Bool) :
    let _ := P.finite
    let enc := encList (encPair er ez)
    ComputableInSpace (hostWaiting P idle) enc (encList P.encFrame)
      fun x => (enc x).length := by
  let _ := P.finite
  let enc := encList (encPair er ez)
  have trace := budget_comp_linear (hostTrace_space encOperand P idle ez).snd'
    (budget_prod (budget_const (encIn := enc) (Sum.inl idle : Req)) (budget_id (.refl _)))
  exact trace.of_enc_eq fun _ => rfl

/-- The flag says that the active numeric request has a matching root.
The result gives the older host history and the relative requests above the root. -/
@[expose] def numericTrace {Z : Type} (trace : Req × List (Req × Z)) :
    Bool × (List P.Frame × List Operand) :=
  let host := (hostTrace P idle trace).2
  match trace.1 with
  | .inl q => (entry q, host, [])
  | .inr q =>
    let p := numericPrefix entry trace.2
    (p.1, host.tail, q :: p.2)

/-- Frame the activity flag, the projected host history, and the relative request trail. -/
noncomputable abbrev encNumericTrace :=
  encPair encBool (encPair (encList P.encFrame) (encList encOperand))

include entrySpace in
/-- Recovering the numeric scope uses linear workspace in the request stack. -/
theorem numericTrace_space {Z : Type} (ez : Z ↪ List Bool) :
    let _ := P.finite
    let enc := ProcSystem.encRequestStack er ez
    ComputableInSpace (numericTrace entry P idle) enc
      (encNumericTrace encOperand P) fun x => (enc x).length := by
  let _ := P.finite
  let enc := ProcSystem.encRequestStack er ez
  let en := encOperand
  let ef := encList P.encFrame
  let el := encList (encPair er ez)
  let info := encPair ef (encPrefix encOperand)
  let trace := budget_id (enc := enc) (.refl _)
  let old := (hostTrace_space encOperand P idle ez).snd'
  let trailReg := budget_comp_linear (numericPrefix_space encOperand entry entrySpace ez)
    trace.snd'
  let common := budget_prod old trailReg
  let host := budget_prod (budget_comp_linear entrySpace (snd info eq))
    (budget_prod (fst info eq).fst' (budget_const (encB := encList en) []))
  let num := budget_prod (fst info en).snd'.fst'
    (budget_prod (budget_tail (fst info en).fst')
      (budget_cons (snd info en) (fst info en).snd'.snd'))
  refine (budget_comp_linear (sumElimSnd host num) (budget_prod common trace.fst')).of_enc_eq ?_
  rintro ⟨(_ | _), _⟩ <;> rfl

/-- Read the host parameters from the call just below the numeric root.
An empty host history supplies the idle request. -/
@[expose] def numericOwnerTrace (frames : List P.Frame) : Q × List P.Frame :=
  ((frames.headD (idle, none)).1, frames.tail)

/-- Select the owner of the numeric scope within the host history's budget. -/
theorem numericOwnerTrace_space :
    ComputableInSpace (numericOwnerTrace P idle) (encList P.encFrame)
      (ProcSystem.encRequestStack eq (encOption P.encZ))
      fun fs => (encList P.encFrame fs).length := by
  let fs := budget_id (enc := encList P.encFrame) (.refl _)
  exact budget_prod (budget_headD (idle, none) fs).fst' (budget_tail fs)

/-- Install numeric controllers on the host. A root recognizer selects histories that
configure the numeric registers. The procedure kind is chosen from the finite request tag,
and the controller receives the reconstructed host and numeric parameters. -/
@[expose] def system {Registers : Type} (encRegisters : Registers ↪ List Bool)
    (kind : Req → Option (P.κ ⊕ e.ScheduledNode))
    (kindSpace : let _ := P.finite
      ComputableInSpace kind er (encOption (encFinite (P.κ ⊕ e.ScheduledNode)))
        fun q => (er q).length)
    (proc : P.κ ⊕ e.ScheduledNode → RawProc (encPair ep (encOption encRegisters)) er eb eb)
    (zero : B)
    (configure : (List P.Frame × List Operand) × α → Option Registers)
    (configureSpace :
      ComputableInSpace configure
        (encPair (encPair (encList P.encFrame) (encList encOperand)) ea)
        (encOption encRegisters)
        fun x => (encPair (encList P.encFrame) (encList encOperand)
          x.1).length + (ea x.2).length.log2) :
    ProcSystem ea (encPair ep (encOption encRegisters)) er eb es := by
  let _ := P.finite
  let saved := encOption
    (encSigma (encFinite (P.κ ⊕ e.ScheduledNode)) fun k => (proc k).enc)
  let trace := ProcSystem.encRequestStack er saved
  refine {
    κ := P.κ ⊕ e.ScheduledNode
    finite := inferInstance
    kind := kind
    proc := proc
    par := fun (t, a) =>
      let scope := numericTrace entry P idle t
      let host := if scope.1 then numericOwnerTrace P idle scope.2.1
        else hostTrace P idle t
      (P.par (host, a), if scope.1 then configure (scope.2, a) else none)
    leaf := fun ((t, s), a) => match t.1 with
      | .inl _ => P.leaf ((hostTrace P idle t, s), a)
      | .inr _ => (zero, s)
    kind_space := kindSpace
    Spaced := P.Spaced
    leaf_space spaced := ?_
    par_space := ?_ }
  · let regs := encPair trace es
    let V (x : _ × α) := (regs x.1).length + (ea x.2).length.log2
    have cover : CoversContext regs ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have live := budget_registers cover
    have old := budget_comp_linear (hostTrace_space encOperand P idle saved) live.fst'
    have args := budget_prod old live.snd'
    have read := budget_let (S := fun a => (ea a).length.log2) args (P.leaf_space spaced) cover
      input
    have q := budget_comp_linear (hostRequest_space encOperand) live.fst'.fst'
    refine (budget_ite (budget_optionIsSome q) read
      (budget_prod (budget_const zero) live.snd')).of_enc_eq ?_
    rintro ⟨⟨⟨(_ | _), _⟩, _⟩, _⟩ <;> rfl
  · let V (x : _ × α) := (trace x.1).length + (ea x.2).length.log2
    have cover : CoversContext trace ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have regs := budget_registers cover
    have old := budget_comp_linear (hostTrace_space encOperand P idle saved) regs
    have scope := budget_comp_linear (numericTrace_space encOperand entry entrySpace P idle
      saved) regs
    let trace := budget_ite scope.fst'
      (budget_comp_linear (numericOwnerTrace_space P idle) scope.snd'.fst') old
    have host := budget_let (S := fun a => (ea a).length.log2) trace P.par_space cover input
    have num := budget_let (S := fun a => (ea a).length.log2) scope.snd' configureSpace cover input
    exact budget_prod host (budget_ite scope.fst' num (budget_const none))

/-- At a recognized root, the host replays the caller just below it. The numeric
configuration starts with an empty relative trail. -/
theorem system_root_par {Registers : Type} (encRegisters : Registers ↪ List Bool)
    (kind : Req → Option (P.κ ⊕ e.ScheduledNode))
    (kindSpace : let _ := P.finite
      ComputableInSpace kind er (encOption (encFinite (P.κ ⊕ e.ScheduledNode)))
        fun q => (er q).length)
    (proc : P.κ ⊕ e.ScheduledNode → RawProc (encPair ep (encOption encRegisters)) er eb eb)
    (zero : B)
    (configure : (List P.Frame × List Operand) × α → Option Registers)
    (configureSpace :
      ComputableInSpace configure
        (encPair (encPair (encList P.encFrame) (encList encOperand)) ea)
        (encOption encRegisters)
        fun x => (encPair (encList P.encFrame) (encList encOperand)
          x.1).length + (ea x.2).length.log2) :
    let T := system e encOperand entry entrySpace P idle encRegisters kind kindSpace proc zero
      configure configureSpace
    ∀ (a : α) (waiting : List T.Frame) {q : Q}, entry q = true →
      let owners := hostWaiting P idle waiting
      T.par ((.inl q, waiting), a) =
        (P.par (((owners.headD (idle, none)).1, owners.tail), a),
          configure ((owners, []), a)) := by
  intro T a waiting q root owners
  change (P.par ((if entry q then numericOwnerTrace P idle owners else (q, owners)), a),
    if entry q then configure ((owners, []), a) else none) = _
  rw [root]
  rfl

/-- A relative call above a configured numeric frame adds its request to the
trail. The host sees the original owner, regardless of the saved local state. -/
theorem system_child_par {Registers : Type} (encRegisters : Registers ↪ List Bool)
    (kind : Req → Option (P.κ ⊕ e.ScheduledNode))
    (kindSpace : let _ := P.finite
      ComputableInSpace kind er (encOption (encFinite (P.κ ⊕ e.ScheduledNode)))
        fun q => (er q).length)
    (proc : P.κ ⊕ e.ScheduledNode → RawProc (encPair ep (encOption encRegisters)) er eb eb)
    (zero : B)
    (configure : (List P.Frame × List Operand) × α → Option Registers)
    (configureSpace :
      ComputableInSpace configure
        (encPair (encPair (encList P.encFrame) (encList encOperand)) ea)
        (encOption encRegisters)
        fun x => (encPair (encList P.encFrame) (encList encOperand)
          x.1).length + (ea x.2).length.log2) :
    let T := system e encOperand entry entrySpace P idle encRegisters kind kindSpace proc zero
      configure configureSpace
    ∀ (a : α) (waiting : List T.Frame) (q : Req) (z : Option (Σ k, (T.proc k).Z)) (r : Operand)
      {current next : Registers},
      (T.par ((q, waiting), a)).2 = some current →
      (∀ frames trail, configure ((frames, trail), a) = some current →
        configure ((frames, r :: trail), a) = some next) →
      T.par ((.inr r, (q, z) :: waiting), a) =
        ((T.par ((q, waiting), a)).1, some next) := by
  intro T a waiting q z r current next configured descend
  let scope := numericTrace entry P idle (q, waiting)
  have extend : numericTrace entry P idle (.inr r, (q, z) :: waiting) =
      (scope.1, scope.2.1, r :: scope.2.2) := by
    cases q <;> rfl
  change (if scope.1 then configure (scope.2, a) else none) = some current at configured
  cases active : scope.1 with
  | false => simp [active] at configured
  | true =>
    have here : configure (scope.2, a) = some current := by
      simpa only [active, ↓reduceIte] using configured
    let replay (t : Bool × (List P.Frame × List Operand))
        (fallback : Q × List P.Frame) :=
      (P.par ((if t.1 then numericOwnerTrace P idle t.2.1 else fallback), a),
        if t.1 then configure (t.2, a) else none)
    change replay (numericTrace entry P idle (.inr r, (q, z) :: waiting))
      (hostTrace P idle (.inr r, (q, z) :: waiting)) =
      ((replay scope (hostTrace P idle (q, waiting))).1, some next)
    rw [extend]
    simp only [replay, active, ↓reduceIte, descend scope.2.1 scope.2.2 here]

end Cslib.StreamArithmetic.NumExpr.ScopedSchedule
