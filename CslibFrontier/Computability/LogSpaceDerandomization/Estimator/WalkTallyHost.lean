/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# A guest system beside an ordinary host

The ordinary evaluator of guarded source motion answers requests `Call Q K`. This file adds a
guest system of procedures with its own requests `WQ` beside such a host, on one stack and
shared state: the ordinary requests of the combined system are `WQ ⊕ Q`. A guest request runs
the guest's procedure or leaf on the projection of the stack to guest requests; the other
requests run the host's procedure or leaf on the projection to host requests. One selected
guest request (`isDigit`) instead runs a separate controller whose requests are host requests,
so that a guest callback can be answered by host procedures. Its parameters are computed from
the host and guest parameters and the immediate caller's guest request. The guest parameters
may read the host parameters (`couple`), for example to read the replayed row of the host.

## Main definitions

* `withGuest`: the host and the guest on one stack.

## Main results

* `withGuest_guest_kind`, `withGuest_digit_kind`, `withGuest_host_kind`: the dispatch.
* `withGuest_par`: the parameters read the projected host and guest histories.
* `guestHostTrace_cons_guest`: a waiting guest request is absent from the host replay.
* `withGuest_host_body`: a host step lifts with tagged frames and replies.
* `withGuest_guest_runsTo`, `withGuest_digit_runsTo`: runs of the guest and digit procedures
  are runs of their kinds in the combined system.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma)

namespace ActiveTrail

section Guest

variable {α ParH ParG ParD Q B WQ WB S : Type} {ea : α ↪ List Bool} {epH : ParH ↪ List Bool}
  {epG : ParG ↪ List Bool} {epD : ParD ↪ List Bool} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
  {ewq : WQ ↪ List Bool} {ewb : WB ↪ List Bool} {es : S ↪ List Bool} {K : ℕ}

/-- The host part of a combined request. -/
@[expose] def guestHostPart : Call (WQ ⊕ Q) K → Option (Call Q K)
  | .inl (.inl _) => none
  | .inl (.inr q) => some (.inl q)
  | .inr x => some (.inr x)

/-- The guest part of a combined request. -/
@[expose] def guestPart : Call (WQ ⊕ Q) K → Option WQ
  | .inl (.inl w) => some w
  | _ => none

/-- Embed a host request. -/
@[expose] def guestHostEmbed : Call Q K → Call (WQ ⊕ Q) K
  | .inl q => .inl (.inr q)
  | .inr x => .inr x

/-- The host reply carried by a combined reply. -/
@[expose] def guestHostReply : StackReply (WB ⊕ B) K → Option (StackReply B K)
  | .inl (.inl _) => none
  | .inl (.inr b) => some (.inl b)
  | .inr y => some (.inr y)

/-- The guest reply carried by a combined reply. -/
@[expose] def guestReply : StackReply (WB ⊕ B) K → Option WB
  | .inl (.inl w) => some w
  | _ => none

/-- The base host reply carried by a combined reply, for the digit controller. -/
@[expose] def guestBaseReply : StackReply (WB ⊕ B) K → Option B
  | .inl (.inr b) => some b
  | _ => none

theorem guestHostPart_space :
    ComputableInSpace (guestHostPart (WQ := WQ) (Q := Q) (K := K)) (encCall (encSum ewq eq) K)
      (encOption (encCall eq K)) fun q => (encCall (encSum ewq eq) K q).length :=
  (sumElim (sumElim (budget_const (encIn := ewq) none)
      (budget_optionSome (budget_sumInl (budget_id (enc := eq) (.refl _)))))
    (budget_optionSome (budget_sumInr (budget_id (.refl _))))).of_enc_eq
    fun q => by rcases q with (_ | _) | _ <;> rfl

theorem guestPart_space :
    ComputableInSpace (guestPart (WQ := WQ) (Q := Q) (K := K)) (encCall (encSum ewq eq) K)
      (encOption ewq) fun q => (encCall (encSum ewq eq) K q).length :=
  (sumElim (sumElim (budget_optionSome (budget_id (enc := ewq) (.refl _)))
      (budget_const (encIn := eq) none))
    (budget_const none)).of_enc_eq fun q => by rcases q with (_ | _) | _ <;> rfl

theorem guestHostEmbed_space :
    ComputableInSpace (guestHostEmbed (WQ := WQ) (Q := Q) (K := K)) (encCall eq K)
      (encCall (encSum ewq eq) K) fun q => (encCall eq K q).length :=
  (sumElim (budget_sumInl (budget_sumInr (budget_id (enc := eq) (.refl _))))
    (budget_sumInr (budget_id (.refl _)))).of_enc_eq fun q => by rcases q with _ | _ <;> rfl

theorem guestHostReply_space :
    ComputableInSpace (guestHostReply (WB := WB) (B := B) (K := K))
      (encStackReply (encSum ewb eb) K) (encOption (encStackReply eb K))
      fun r => (encStackReply (encSum ewb eb) K r).length :=
  (sumElim (sumElim (budget_const (encIn := ewb) none)
      (budget_optionSome (budget_sumInl (budget_id (enc := eb) (.refl _)))))
    (budget_optionSome (budget_sumInr (budget_id (.refl _))))).of_enc_eq
    fun r => by rcases r with (_ | _) | _ <;> rfl

theorem guestReply_space :
    ComputableInSpace (guestReply (WB := WB) (B := B) (K := K))
      (encStackReply (encSum ewb eb) K) (encOption ewb)
      fun r => (encStackReply (encSum ewb eb) K r).length :=
  (sumElim (sumElim (budget_optionSome (budget_id (enc := ewb) (.refl _)))
      (budget_const (encIn := eb) none))
    (budget_const none)).of_enc_eq fun r => by rcases r with (_ | _) | _ <;> rfl

theorem guestBaseReply_space :
    ComputableInSpace (guestBaseReply (WB := WB) (B := B) (K := K))
      (encStackReply (encSum ewb eb) K) (encOption eb)
      fun r => (encStackReply (encSum ewb eb) K r).length :=
  (sumElim (sumElim (budget_const (encIn := ewb) none)
      (budget_optionSome (budget_id (enc := eb) (.refl _))))
    (budget_const none)).of_enc_eq fun r => by rcases r with (_ | _) | _ <;> rfl

theorem guestLiftHostReply_space :
    ComputableInSpace (Sum.map Sum.inr id : StackReply B K → StackReply (WB ⊕ B) K)
      (encStackReply eb K) (encStackReply (encSum ewb eb) K)
      fun r => (encStackReply eb K r).length :=
  (sumElim (budget_sumInl (budget_sumInr (budget_id (enc := eb) (.refl _))))
    (budget_sumInr (budget_id (.refl _)))).of_enc_eq fun r => by rcases r with _ | _ <;> rfl

variable (host : ProcSystem ea epH (encCall eq K) (encStackReply eb K) es)
  (guest : ProcSystem ea epG ewq ewb es) (digit : RawProc epD eq eb ewb)
  (isDigit : WQ → Bool) (hisDigit : ComputableInSpace isDigit ewq encBool fun q => (ewq q).length)
  (couple : ParH × ParG → ParG)
  (hcouple : ComputableInSpace couple (encPair epH epG) epG fun x => (encPair epH epG x).length)
  (digitInput : (ParH × ParG) × WQ → ParD)
  (hdigitInput : ComputableInSpace digitInput (encPair (encPair epH epG) ewq) epD
    fun x => (encPair (encPair epH epG) ewq x).length)
  (hostIdle : Call Q K) (guestIdle : WQ)

local notation "eq'" => encCall (encSum ewq eq) K
local notation "eb'" => encStackReply (encSum ewb eb) K
local notation "ep'" => encPair epH (encPair epG epD)

/-- The kind of a combined request: the digit controller at the selected guest requests, a
guest kind or leaf at the other guest requests, and a host kind or leaf otherwise. -/
@[expose] def guestKind : Call (WQ ⊕ Q) K → Option (host.κ ⊕ (guest.κ ⊕ Unit))
  | .inl (.inl w) => if isDigit w then some (.inr (.inr ())) else (guest.kind w).map (.inr ∘ .inl)
  | .inl (.inr q) => (host.kind (.inl q)).map .inl
  | .inr x => (host.kind (.inr x)).map .inl

include hisDigit in
theorem guestKind_space :
    let _ := host.finite
    let _ := guest.finite
    ComputableInSpace (guestKind host guest isDigit) eq' (encOption (encFinite _))
      fun q => (eq' q).length := by
  let _ := host.finite
  let _ := guest.finite
  let out := encOption (encFinite (host.κ ⊕ (guest.κ ⊕ Unit)))
  have hostKind := budget_comp_linear (optionElim (encE := out) none (of_finite (some ∘ Sum.inl)))
    host.kind_space
  have guestKindSpace := budget_comp_linear
    (optionElim (encE := out) none (of_finite (some ∘ Sum.inr ∘ Sum.inl))) guest.kind_space
  have fromGuest := budget_ite hisDigit (budget_const (some (.inr (.inr ())))) guestKindSpace
  have fromBase := budget_comp_linear hostKind (budget_sumInl (encC := encSum (encQuery K)
    (encFinite (Callback K))) (budget_id (enc := eq) (.refl _)))
  have fromMotion := budget_comp_linear hostKind (budget_sumInr (encB := eq)
    (budget_id (enc := encSum (encQuery K) (encFinite (Callback K))) (.refl _)))
  refine (sumElim (sumElim fromGuest fromBase) fromMotion).of_enc_eq ?_
  rintro ((w | q) | x)
  · by_cases h : isDigit w
    · simp [guestKind, h, out]
    · cases hk : guest.kind w <;> simp [guestKind, h, hk, out]
  · cases hk : host.kind (.inl q) <;> simp [guestKind, hk, out]
  · cases hk : host.kind (.inr x) <;> simp [guestKind, hk, out]

/-- A host controller on the combined stack. -/
@[expose] def guestHostController (k : host.κ) : RawProc ep' eq' eb' eb' :=
  let p := (host.proc k).comap Prod.fst (fst epH _)
  let p := p.mapAnswers guestHostReply (Sum.map Sum.inr id) guestHostReply_space
    guestLiftHostReply_space
  let route : ComputableInSpace (fun x : (ParH × (ParG × ParD)) × Call Q K =>
      guestHostEmbed (WQ := WQ) x.2) (encPair ep' (encCall eq K)) eq'
      fun x => (encPair ep' (encCall eq K) x).length :=
    budget_comp_linear guestHostEmbed_space (snd ep' (encCall eq K))
  p.mapAsk (fun x => guestHostEmbed x.2) route

/-- A guest controller on the combined stack. -/
@[expose] def guestController (k : guest.κ) : RawProc ep' eq' eb' eb' :=
  let p := (guest.proc k).comap (fun x => x.2.1) (snd epH (encPair epG epD)).fst'
  let p := p.mapAnswers guestReply (fun w => .inl (.inl w)) guestReply_space
    (budget_sumInl (budget_sumInl (budget_id (.refl _))))
  p.mapAsk (fun x => .inl (.inl x.2)) (budget_sumInl (budget_sumInl (snd _ _)))

/-- The digit controller on the combined stack. Its requests are base host requests. -/
@[expose] def guestDigitController : RawProc ep' eq' eb' eb' :=
  let p := digit.comap (fun x => x.2.2) (snd epH (encPair epG epD)).snd'
  let p := p.mapAnswers guestBaseReply (fun w => .inl (.inl w)) guestBaseReply_space
    (budget_sumInl (budget_sumInl (budget_id (.refl _))))
  p.mapAsk (fun x => .inl (.inr x.2)) (budget_sumInl (budget_sumInr (snd _ _)))

/-- The host, guest and digit controllers. `Sum.elim` keeps the controllers of a host or guest
with other leaves definitionally equal. -/
@[expose] def guestStackController : host.κ ⊕ (guest.κ ⊕ Unit) → RawProc ep' eq' eb' eb' :=
  Sum.elim (guestHostController host) (Sum.elim (guestController guest)
    fun _ => guestDigitController (epH := epH) (epG := epG) (ewq := ewq) (ewb := ewb) (K := K)
      digit)

local notation "ctrl" => guestStackController host guest digit

/-- The saved local states of the combined controllers. -/
abbrev GuestSaved := Option (Σ k, (guestStackController host guest digit k).Z)

local notation "Saved" => GuestSaved host guest digit

/-- The encoding of the saved local states. -/
abbrev encGuestSaved : Saved ↪ List Bool :=
  let _ := host.finite
  let _ := guest.finite
  encOption (encSigma (encFinite (host.κ ⊕ (guest.κ ⊕ Unit))) fun k => (ctrl k).enc)

local notation "es'" => encGuestSaved host guest digit

local notation "Trace" => Call (WQ ⊕ Q) K × List (Call (WQ ⊕ Q) K × Saved)

local notation "etr" => ProcSystem.encRequestStack eq' es'

/-- The projection of a combined stack to host requests. -/
@[expose] def guestHostTrace {Z : Type} (x : Call (WQ ⊕ Q) K × List (Call (WQ ⊕ Q) K × Z)) :
    Call Q K × List host.Frame :=
  ((guestHostPart x.1).getD hostIdle,
    x.2.filterMap fun f => (guestHostPart f.1).map (fun q => (q, none)))

/-- The projection of a combined stack to guest requests. -/
@[expose] def guestTrace {Z : Type} (x : Call (WQ ⊕ Q) K × List (Call (WQ ⊕ Q) K × Z)) :
    WQ × List guest.Frame :=
  ((guestPart x.1).getD guestIdle,
    x.2.filterMap fun f => (guestPart f.1).map (fun q => (q, none)))

/-- The guest request of the immediate caller. -/
@[expose] def guestCaller {Z : Type} (x : Call (WQ ⊕ Q) K × List (Call (WQ ⊕ Q) K × Z)) : WQ :=
  match x.2 with
  | [] => guestIdle
  | f :: _ => (guestPart f.1).getD guestIdle

/-- The parameters of a combined request: the host parameters of the host history, the guest
parameters of the guest history read with the host parameters, and the digit controller's
input from both and the caller's guest request. -/
@[expose] def guestParameters {Z : Type}
    (x : (Call (WQ ⊕ Q) K × List (Call (WQ ⊕ Q) K × Z)) × α) : ParH × (ParG × ParD) :=
  let hp := host.par (guestHostTrace host hostIdle x.1, x.2)
  let gp := couple (hp, guest.par (guestTrace guest guestIdle x.1, x.2))
  (hp, gp, digitInput ((hp, gp), guestCaller guestIdle x.1))

/-- The leaf of a combined request: the guest leaf on the guest history, or the host leaf on
the host history. -/
@[expose] def guestLeaf {Z : Type}
    (x : ((Call (WQ ⊕ Q) K × List (Call (WQ ⊕ Q) K × Z)) × S) × α) :
    StackReply (WB ⊕ B) K × S :=
  match x.1.1.1 with
  | .inl (.inl _) =>
    (guest.leaf ((guestTrace guest guestIdle x.1.1, x.1.2), x.2)).map (fun w => .inl (.inl w)) id
  | _ => (host.leaf ((guestHostTrace host hostIdle x.1.1, x.1.2), x.2)).map (Sum.map Sum.inr id) id

private theorem guestHostTrace_space :
    ComputableInSpace (guestHostTrace host hostIdle (Z := Saved)) etr
      (ProcSystem.encRequestStack (encCall eq K) (encOption host.encZ))
      fun x => (etr x).length :=
  ProcSystem.projectRequests_space guestHostPart hostIdle none guestHostPart_space

private theorem guestTrace_space :
    ComputableInSpace (guestTrace guest guestIdle (Z := Saved)) etr
      (ProcSystem.encRequestStack ewq (encOption guest.encZ))
      fun x => (etr x).length :=
  ProcSystem.projectRequests_space guestPart guestIdle none guestPart_space

private theorem guestCaller_space :
    ComputableInSpace (guestCaller guestIdle (Z := Saved)) etr ewq fun x => (etr x).length := by
  let ef := encPair eq' es'
  have head := (budget_headD (.inl (.inl guestIdle), none) (snd eq' (encList ef))).fst'
  refine (budget_optionGetD guestIdle (budget_comp_linear guestPart_space head)).of_enc_eq ?_
  rintro ⟨q, _ | ⟨f, waiting⟩⟩ <;> rfl

include hcouple hdigitInput in
theorem guestParameters_space :
    ComputableInSpace (guestParameters host guest couple digitInput hostIdle guestIdle
      (Z := Saved)) (encPair etr ea) ep'
      fun x => (etr x.1).length + (ea x.2).length.log2 := by
  let V := fun x : Trace × α => (etr x.1).length + (ea x.2).length.log2
  have hc : CoversContext etr ea V := .refl _
  have logBound : (fun x : Trace × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers hc
  have hp := budget_let (S := fun a => (ea a).length.log2)
    (budget_comp_linear (guestHostTrace_space host guest digit hostIdle) regs)
    host.par_space hc logBound
  have gp := budget_let (S := fun a => (ea a).length.log2)
    (budget_comp_linear (guestTrace_space host guest digit guestIdle) regs)
    guest.par_space hc logBound
  have coupled := budget_comp_linear hcouple (budget_prod hp gp)
  have caller := budget_comp_linear (guestCaller_space host guest digit guestIdle) regs
  have dp := budget_comp_linear hdigitInput (budget_prod (budget_prod hp coupled) caller)
  exact budget_prod hp (budget_prod coupled dp)

theorem guestLeaf_space : host.Spaced ∧ guest.Spaced →
    let er := encPair etr es
    ComputableInSpace (guestLeaf host guest hostIdle guestIdle (Z := Saved)) (encPair er ea)
      (encPair eb' es) fun x => (er x.1).length + (ea x.2).length.log2 := by
  intro spaced er
  let V := fun x : (Trace × S) × α => (er x.1).length + (ea x.2).length.log2
  have hc : CoversContext er ea V := .refl _
  have logBound : (fun x : (Trace × S) × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers hc
  have g := budget_let (S := fun a => (ea a).length.log2)
    (budget_prod (budget_comp_linear (guestTrace_space host guest digit guestIdle) regs.fst')
      regs.snd') (guest.leaf_space spaced.2) hc logBound
  have h := budget_let (S := fun a => (ea a).length.log2)
    (budget_prod (budget_comp_linear (guestHostTrace_space host guest digit hostIdle) regs.fst')
      regs.snd') (host.leaf_space spaced.1) hc logBound
  have fromGuest := budget_prod (budget_sumInl (encC := encSum encBool (encMotionPayload K))
    (budget_sumInl (encC := eb) g.fst')) g.snd'
  have fromHost := budget_prod (budget_comp_linear (guestLiftHostReply_space (ewb := ewb)) h.fst')
    h.snd'
  have isGuest := budget_optionIsSome (budget_comp_linear guestPart_space regs.fst'.fst')
  refine (budget_ite isGuest fromGuest fromHost).of_enc_eq ?_
  rintro ⟨⟨⟨(q | q) | q, waiting⟩, s⟩, a⟩ <;> rfl

include hisDigit hcouple hdigitInput in
/-- **The host and the guest on one stack.** Guest requests run the guest on the guest history,
the selected guest requests run the digit controller with host requests, and the other requests
run the host on the host history. -/
@[expose] def withGuest : ProcSystem ea ep' eq' eb' es where
  κ := host.κ ⊕ (guest.κ ⊕ Unit)
  finite := let _ := host.finite; let _ := guest.finite; inferInstance
  kind := guestKind host guest isDigit
  proc := ctrl
  par := guestParameters host guest couple digitInput hostIdle guestIdle
  leaf := guestLeaf host guest hostIdle guestIdle
  kind_space := guestKind_space host guest isDigit hisDigit
  par_space := guestParameters_space host guest digit couple hcouple digitInput hdigitInput
    hostIdle guestIdle
  Spaced := host.Spaced ∧ guest.Spaced
  leaf_space := guestLeaf_space host guest digit hostIdle guestIdle

local notation "combined" =>
  withGuest host guest digit isDigit hisDigit couple hcouple digitInput hdigitInput hostIdle
    guestIdle

/-- The kind of a guest controller in the combined system. -/
@[expose] def guestKindOf (k : guest.κ) : (combined).κ := by exact .inr (.inl k)

/-- The kind of the digit controller in the combined system. -/
@[expose] def guestDigitKind : (combined).κ := by exact .inr (.inr ())

/-- The kind of a host controller in the combined system. -/
@[expose] def guestHostKindOf (k : host.κ) : (combined).κ := by exact .inl k

theorem withGuest_guest_kind {w : WQ} (hw : isDigit w = false) :
    (combined).kind (.inl (.inl w)) = (guest.kind w).map (guestKindOf host guest digit isDigit
      hisDigit couple hcouple digitInput hdigitInput hostIdle guestIdle) := by
  change (if isDigit w then _ else _) = _
  rw [hw]
  rfl

theorem withGuest_digit_kind {w : WQ} (hw : isDigit w = true) :
    (combined).kind (.inl (.inl w)) = some (guestDigitKind host guest digit isDigit hisDigit
      couple hcouple digitInput hdigitInput hostIdle guestIdle) := by
  change (if isDigit w then _ else _) = _
  rw [hw]
  rfl

theorem withGuest_host_kind (q : Call Q K) :
    (combined).kind (guestHostEmbed q) = (host.kind q).map (guestHostKindOf host guest digit
      isDigit hisDigit couple hcouple digitInput hdigitInput hostIdle guestIdle) := by
  rcases q with q | x <;> rfl

/-- The combined parameters read the projected host and guest histories. -/
theorem withGuest_par (q : Call (WQ ⊕ Q) K) (waiting : List (combined).Frame) (a : α) :
    (combined).par ((q, waiting), a) =
      guestParameters host guest couple digitInput hostIdle guestIdle ((q, waiting), a) :=
  rfl

/-- A waiting guest request is not part of the host history. -/
theorem guestHostTrace_cons_guest {Z : Type} (q : Call (WQ ⊕ Q) K) (w : WQ) (z : Z)
    (waiting : List (Call (WQ ⊕ Q) K × Z)) :
    guestHostTrace host hostIdle (q, (.inl (.inl w), z) :: waiting) =
      guestHostTrace host hostIdle (q, waiting) :=
  rfl

/-- The host history ignores the saved local states. -/
theorem guestHostTrace_erase {Z : Type} (q : Call (WQ ⊕ Q) K)
    (waiting : List (Call (WQ ⊕ Q) K × Z)) :
    guestHostTrace host hostIdle (q, waiting.map fun f => (f.1, (none : Option Z))) =
      guestHostTrace host hostIdle (q, waiting) := by
  simp only [guestHostTrace, List.filterMap_map]
  rfl

/-- The guest history ignores the saved local states. -/
theorem guestTrace_erase {Z : Type} (q : Call (WQ ⊕ Q) K)
    (waiting : List (Call (WQ ⊕ Q) K × Z)) :
    guestTrace guest guestIdle (q, waiting.map fun f => (f.1, (none : Option Z))) =
      guestTrace guest guestIdle (q, waiting) := by
  simp only [guestTrace, List.filterMap_map]
  rfl

/-- Include a host frame in the combined system with the same controller state. -/
@[expose] def guestHostFrame (f : host.Frame) : (combined).Frame :=
  (guestHostEmbed f.1, f.2.map fun ⟨k, z⟩ => ⟨.inl k, z⟩)

local notation "hostFrame" => guestHostFrame host guest digit isDigit hisDigit couple hcouple
  digitInput hdigitInput hostIdle guestIdle

/-- A host frame and its delimiter pay a uniform factor for the extra tags. -/
theorem guestHostFrame_charge (f : host.Frame) :
    let P := combined
    let _ := P.finite
    (P.encFrame (hostFrame f)).length + 1 ≤
      (2 * Nat.card P.κ + 3) * ((host.encFrame f).length + 1) := by
  intro P inst
  let _ := host.finite
  let frame := hostFrame
  let tag : host.κ ↪ P.κ := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  obtain ⟨r, saved⟩ := f
  have requestLength : (eq' (guestHostEmbed r)).length ≤ ((encCall eq K) r).length + 1 := by
    cases r <;> simp only [guestHostEmbed, encCall, encSum_inl, encSum_inr, List.length_cons] <;>
      omega
  have tagBudget : 2 * Nat.card P.κ + 2 ≤
      (2 * Nat.card P.κ + 2) * ((host.encFrame (r, saved)).length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change (P.encFrame (frame (r, saved))).length + 1 ≤
    (2 * Nat.card P.κ + 2 + 1) * ((host.encFrame (r, saved)).length + 1)
  rw [Nat.add_mul, Nat.one_mul]
  cases saved with
  | none =>
    change (P.encFrame (guestHostEmbed r, none)).length + 1 ≤ _
    simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil,
      Nat.add_zero] at tagBudget ⊢
    omega
  | some stored =>
    obtain ⟨k, z⟩ := stored
    have tagLength := (length_encFinite_lt (α := P.κ) (tag k)).le
    change (P.encFrame (guestHostEmbed r, some ⟨tag k, z⟩)).length + 1 ≤ _
    have encoded := P.length_encFrame_some (guestHostEmbed r) (tag k)
      (show (P.proc (tag k)).Z from z)
    change (P.encFrame (guestHostEmbed r, some ⟨tag k, z⟩)).length =
      2 * (eq' (guestHostEmbed r)).length + 2 * (encFinite P.κ (tag k)).length +
        ((host.proc k).enc z).length + 3 at encoded
    rw [encoded, host.length_encFrame_some]
    rw [host.length_encFrame_some] at tagBudget
    omega
/-- A host step reads the projected callers and retains the host controller's state.
Both outgoing frames and returned answers acquire the combined system's tags. -/
theorem withGuest_host_body (a : α) (l : List (combined).Frame)
    (control : host.Frame × Option (StackReply B K)) (live : S) :
    let P := combined
    let frame := hostFrame
    let replay := (guestHostTrace host hostIdle (.inl (.inl guestIdle), l)).2
    let wrap : StackReply B K → StackReply (WB ⊕ B) K := Sum.map Sum.inr id
    P.body ((((frame control.1, control.2.map wrap), l), live), a) =
      (host.body (((control, replay), live), a)).map
        (Sum.map (Prod.map frame frame) wrap) id := by
  intro P frame replay wrap
  let tag : host.κ ↪ P.κ := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let save : (Σ k, (host.proc k).Z) → Σ j, (P.proc j).Z := fun ⟨k, z⟩ => ⟨tag k, z⟩
  obtain ⟨⟨r, stored⟩, answer⟩ := control
  have projected : guestHostTrace host hostIdle (guestHostEmbed (WQ := WQ) r, l) =
      (r, replay) := by
    change ((guestHostPart (guestHostEmbed (WQ := WQ) r)).getD hostIdle, replay) = _
    cases r <;> rfl
  have selected : P.kind (guestHostEmbed r) = (host.kind r).map tag :=
    withGuest_host_kind host guest digit isDigit hisDigit couple hcouple digitInput hdigitInput
      hostIdle guestIdle r
  change P.body (((((guestHostEmbed r, stored.map save), answer.map wrap), l), live), a) = _
  cases hk : host.kind r with
  | none =>
    rw [hk, Option.map_none] at selected
    rw [P.body_leaf_of_kind selected, host.body_leaf_of_kind hk]
    have leaf : P.leaf (((guestHostEmbed r, l), live), a) =
        (host.leaf (((r, replay), live), a)).map wrap id := by
      cases r with
      | inl r =>
        change (host.leaf ((guestHostTrace host hostIdle (guestHostEmbed (.inl r), l), live),
          a)).map wrap id = _
        rw [projected]
      | inr r =>
        change (host.leaf ((guestHostTrace host hostIdle (guestHostEmbed (.inr r), l), live),
          a)).map wrap id = _
        rw [projected]
    rw [leaf]
    cases host.leaf (((r, replay), live), a)
    rfl
  | some k =>
    rw [hk, Option.map_some] at selected
    rw [P.body_proc_of_kind selected, host.body_proc_of_kind hk]
    have untagged : (stored.map save).bind (untag (Z := fun j => (P.proc j).Z) (tag k)) =
        stored.bind (untag k) := by
      have h := untag_map (Z' := fun j => (P.proc j).Z) tag (fun _ z => z) k stored
      rwa [Option.map_id_fun'] at h
    rw [untagged]
    have decode : (answer.map wrap).bind guestHostReply = answer := by
      rcases answer with _ | (_ | _) <;> rfl
    let params := P.par ((guestHostEmbed r, l), a)
    have hostParams : params.1 = host.par ((r, replay), a) := by
      change host.par (guestHostTrace host hostIdle (guestHostEmbed r, l), a) = _
      rw [projected]
    have again : (P.proc (tag k)).again params (stored.bind (untag k)) (answer.map wrap) =
        ((host.proc k).again (host.par ((r, replay), a)) (stored.bind (untag k)) answer).map
          (Prod.map id guestHostEmbed) wrap := by
      change (guestHostController host k).again _ _ _ = _
      have route := budget_comp_linear (guestHostEmbed_space (ewq := ewq))
        (snd ep' (encCall eq K))
      refine (RawProc.again_routed (host.proc k) (fst epH _) guestHostReply_space
        guestLiftHostReply_space route params _ _).trans ?_
      rw [hostParams, decode]
      rfl
    erw [again]
    cases (host.proc k).again (host.par ((r, replay), a)) (stored.bind (untag k)) answer <;>
      rfl

/-- A run of a guest procedure with guest replies is a run of its kind in the combined system. -/
theorem withGuest_guest_runsTo (k : guest.κ) (params : ParH × (ParG × ParD))
    (reply : WQ → S → WB × S) (oracle : Call (WQ ⊕ Q) K → S → StackReply (WB ⊕ B) K × S)
    (s : S) (out : WB × S)
    (run : (guest.proc k).RunsTo params.2.1 reply ((guest.proc k).start params.2.1, none) s out)
    (hanswer : ∀ w live, oracle (.inl (.inl w)) live = (reply w live).map (.inl ∘ .inl) id) :
    let routed := (combined).proc (guestKindOf host guest digit isDigit hisDigit couple hcouple
      digitInput hdigitInput hostIdle guestIdle k)
    routed.RunsTo params oracle (routed.start params, none) s
      ((Sum.inl (Sum.inl out.1) : StackReply (WB ⊕ B) K), out.2) := by
  intro routed
  let prepared := (guest.proc k).comap (fun x : ParH × (ParG × ParD) => x.2.1)
    (snd epH (encPair epG epD)).fst'
  have computed := RawProc.RunsTo.mapAnswers (encB' := eb') (encR' := eb') (p := prepared)
    (c := (prepared.start params, none))
    (oracle' := fun w => oracle (.inl (.inl w)))
    (decode := guestReply) (encode := fun w => .inl (.inl w))
    (hdecode := guestReply_space)
    (hencode := budget_sumInl (budget_sumInl (budget_id (.refl _))))
    (run.comap (snd epH (encPair epG epD)).fst')
    (by intro w live; rw [hanswer]; exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInl (budget_sumInl (snd _ _))) computed

/-- A run of the digit controller with base host replies is a run of the digit kind in the
combined system. -/
theorem withGuest_digit_runsTo (params : ParH × (ParG × ParD))
    (reply : Q → S → B × S) (oracle : Call (WQ ⊕ Q) K → S → StackReply (WB ⊕ B) K × S)
    (s : S) (out : WB × S)
    (run : digit.RunsTo params.2.2 reply (digit.start params.2.2, none) s out)
    (hanswer : ∀ q live, oracle (.inl (.inr q)) live = (reply q live).map (.inl ∘ .inr) id) :
    let routed := (combined).proc (guestDigitKind host guest digit isDigit hisDigit couple
      hcouple digitInput hdigitInput hostIdle guestIdle)
    routed.RunsTo params oracle (routed.start params, none) s
      ((Sum.inl (Sum.inl out.1) : StackReply (WB ⊕ B) K), out.2) := by
  intro routed
  let prepared := digit.comap (fun x : ParH × (ParG × ParD) => x.2.2)
    (snd epH (encPair epG epD)).snd'
  have computed := RawProc.RunsTo.mapAnswers (encB' := eb') (encR' := eb') (p := prepared)
    (c := (prepared.start params, none))
    (oracle' := fun q => oracle (.inl (.inr q)))
    (decode := guestBaseReply) (encode := fun w => .inl (.inl w))
    (hdecode := guestBaseReply_space)
    (hencode := budget_sumInl (budget_sumInl (budget_id (.refl _))))
    (run.comap (snd epH (encPair epG epD)).snd')
    (by intro q live; rw [hanswer]; exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInl (budget_sumInr (snd _ _))) computed

end Guest

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
