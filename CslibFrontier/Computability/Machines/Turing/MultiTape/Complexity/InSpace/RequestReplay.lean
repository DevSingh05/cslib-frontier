/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Compact requests with stack replay

`ProcSystem.replayRequests` reconstructs host requests in scratch space and stores the compact
requests and the original local states only while waiting for a subcall. A request determines
its static controller. Validity and the actual address are recovered from the input and waiting
requests. `ProcSystem.replayRequests_body` gives the step equation, and
`ProcSystem.replayRequests_reject` gives the zero-subcall behavior of an invalid origin.
-/

public section

noncomputable section

namespace Turing.MultiTapeTM.ProcSystem

open ComputableInSpace Cslib.Encoding

variable {α Par Req Compact B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Req ↪ List Bool} {ec : Compact ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool}

/-- Frame the active request before the list of waiting requests. -/
abbrev encRequestTrace (eq : Req ↪ List Bool) := encPair eq (encList eq)

/-- A request representation whose addresses can be recovered from the compact
waiting stack. The representative provides the static controller tag and
replay supplies the actual addresses to the host. -/
structure RequestReplay (ea : α ↪ List Bool) (eq : Req ↪ List Bool) (ec : Compact ↪ List Bool) where
  /-- Pick a representative with the request's controller. -/
  representative : Compact → Req
  /-- The representative is computable in linear space. -/
  representative_space : ComputableInSpace representative ec eq fun q => (ec q).length
  /-- Reconstruct the active and waiting requests using the compact trace and input. -/
  restore : (Compact × List Compact) × α → Req × List Req
  /-- Reconstruction uses linear space in the trace and logarithmic space in the input. -/
  restore_space : ComputableInSpace restore (encPair (encRequestTrace ec) ea)
    (encRequestTrace eq) fun x => (encRequestTrace ec x.1).length + (ea x.2).length.log2
  /-- Check that the active request has a valid origin in the waiting stack. -/
  enabled : (Compact × List Compact) × α → Bool
  /-- The origin check uses linear space in the trace and logarithmic space in the input. -/
  enabled_space : ComputableInSpace enabled (encPair (encRequestTrace ec) ea)
    encBool fun x => (encRequestTrace ec x.1).length + (ea x.2).length.log2
  /-- Represent a child request in the scope of its caller. -/
  emit : Compact × Req → Compact
  /-- Computing a child request uses linear space. -/
  emit_space : ComputableInSpace emit (encPair ec eq) ec fun x => (encPair ec eq x).length

variable (P : ProcSystem ea ep eq eb es) (r : RequestReplay ea eq ec)

/-- Frame the host parameters, the compact request and the validity bit. -/
abbrev encReplayRequestParameters (ep : Par ↪ List Bool) (ec : Compact ↪ List Bool) :=
  encPair (encPair ep ec) encBool

local notation "erPar" => encReplayRequestParameters ep ec

/-- Translate requests and reject a malformed origin before making a subcall. -/
@[expose] def compactController (fallback : B) (k : P.κ) : RawProc erPar ec eb eb :=
  let input := fst (encPair ep ec) encBool
  let args := encPair erPar eq
  let emit := budget_prod (fst erPar eq).fst'.snd' (snd erPar eq)
  let encoded : ComputableInSpace (fun x : ((Par × Compact) × Bool) × Req =>
    r.emit (x.1.1.2, x.2)) args ec fun x => (args x).length :=
    budget_comp_linear r.emit_space emit
  let raw : RawProc erPar ec eb eb :=
    ((P.proc k).comap (fun x => x.1.1) input.fst').mapAsk _ encoded
  { raw with
    view x := if x.1.2 then raw.view x else .inr fallback
    Saves x z q := x.2 = true ∧ raw.Saves x z q
    view_space := budget_ite (fst erPar _).snd' raw.view_space
      (budget_const (encB := encProcViewOutput raw.enc ec eb) (Sum.inr fallback)) }

/-- Read the active and waiting requests without the saved local states. -/
@[expose] def compactTrace {Z : Type} (x : Compact × List (Compact × Z)) :
    Compact × List Compact := (x.1, x.2.map Prod.fst)

private theorem compactTrace_space {Z : Type} (ez : Z ↪ List Bool) :
    let et := encRequestStack ec ez
    ComputableInSpace (compactTrace (Compact := Compact)) et (encRequestTrace ec)
      fun x => (et x).length := by
  intro et
  let el := encList (encPair ec ez)
  exact budget_prod (fst ec el) (budget_listMap (fst ec ez) (snd ec el))

/-- Populate the host request and waiting frames using the replayed addresses. -/
@[expose] def restoreFrames {Z : Type} (x : (Compact × List (Compact × Z)) × α) :
    Req × List P.Frame :=
  let (q, waiting) := r.restore (compactTrace x.1, x.2)
  (q, waiting.map (·, none))


private theorem restoreFrames_space {Z : Type} (ez : Z ↪ List Bool) :
    let et := encRequestStack ec ez
    let _ := P.finite
    ComputableInSpace (restoreFrames P r) (encPair et ea)
      (encRequestStack eq (encOption P.encZ)) fun x => (et x.1).length + (ea x.2).length.log2 := by
  intro et instanceFinite
  let er := encRequestTrace ec
  let ev := encRequestTrace eq
  let V (x : (Compact × List (Compact × Z)) × α) :=
    (et x.1).length + (ea x.2).length.log2
  have covers : CoversContext et ea V := .refl _
  have input : (fun x : (Compact × List (Compact × Z)) × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  let regs := budget_registers covers
  let trace := budget_comp_linear (compactTrace_space (ec := ec) ez) regs
  let restored := budget_let (S := fun a => (ea a).length.log2)
    trace r.restore_space covers input
  let frame := budget_prod (budget_id (enc := eq) (.refl _))
    (budget_const (encB := encOption P.encZ) none)
  exact (budget_prod restored.fst' (budget_listMap frame restored.snd')).of_enc_eq (fun _ => rfl)

/-- Execute host controllers with a trace-dependent representation of requests.
Only the encoded compact requests and the original local states persist over a call. -/
@[expose] def replayRequests (fallback : B) : ProcSystem ea erPar ec eb es where
  κ := P.κ
  finite := P.finite
  kind := P.kind ∘ r.representative
  proc := compactController P r fallback
  par x := ((P.par (restoreFrames P r x, x.2), x.1.1),
    r.enabled (compactTrace x.1, x.2))
  leaf x :=
    if r.enabled (compactTrace x.1.1, x.2) then
      P.leaf (((restoreFrames P r (x.1.1, x.2)), x.1.2), x.2)
    else (fallback, x.1.2)
  Spaced := P.Spaced
  kind_space := by
    let _ := P.finite
    exact (budget_comp_linear P.kind_space r.representative_space).of_enc_eq (fun _ => rfl)
  par_space := by
    let _ := P.finite
    let et := encRequestStack ec (encOption P.encZ)
    let V (x : (Compact × List (Compact × Option (Σ k, (P.proc k).Z))) × α) :=
      (et x.1).length + (ea x.2).length.log2
    have covers : CoversContext et ea V := .refl _
    have input : (fun x : (Compact × List (Compact × Option (Σ k, (P.proc k).Z))) × α =>
      (ea x.2).length.log2) ≼ V := .of_le fun _ => Nat.le_add_left _ _
    let saved := encOption P.encZ
    let restored := restoreFrames_space P r saved
    let regs := budget_registers covers
    let displayed := budget_let (S := fun a => (ea a).length.log2) restored P.par_space covers input
    let trace := budget_comp_linear (compactTrace_space (ec := ec) saved) regs
    let check := budget_let (S := fun a => (ea a).length.log2) trace r.enabled_space covers input
    exact budget_prod (budget_prod displayed regs.fst') check
  leaf_space spaced := by
    let _ := P.finite
    let et := encRequestStack ec (encOption P.encZ)
    let er := encPair et es
    let V (x : ((Compact × List (Compact × Option (Σ k, (P.proc k).Z))) × S) × α) :=
      (er x.1).length + (ea x.2).length.log2
    have covers : CoversContext er ea V := .refl _
    have input : (fun x : ((Compact × List (Compact × Option (Σ k, (P.proc k).Z))) × S) × α =>
      (ea x.2).length.log2) ≼ V := .of_le fun _ => Nat.le_add_left _ _
    let regs := budget_registers covers
    let restored := budget_let (S := fun a => (ea a).length.log2) regs.fst'
      (restoreFrames_space P r (encOption P.encZ)) covers input
    let reply := budget_let (S := fun a => (ea a).length.log2) (budget_prod restored regs.snd')
      (P.leaf_space spaced) covers input
    let trace := budget_comp_linear (compactTrace_space (ec := ec) (encOption P.encZ)) regs.fst'
    let check := budget_let (S := fun a => (ea a).length.log2) trace r.enabled_space covers input
    exact budget_ite check reply (budget_prod (budget_const fallback) regs.snd')

private theorem waitingRequests_erase {Z : Type} (waiting : List (Compact × Option Z)) :
    (waiting.map (fun f => (f.1, (none : Option Z)))).map Prod.fst = waiting.map Prod.fst := by
  rw [List.map_map]
  rfl

/-- The wrapper's scratch parameters depend only on the waiting requests and the input. -/
theorem replayRequests_par_erase (fallback : B) (a : α) (q : Compact)
    (waiting : List (replayRequests P r fallback).Frame) :
    (replayRequests P r fallback).par ((q, waiting.map fun f => (f.1, none)), a) =
      (replayRequests P r fallback).par ((q, waiting), a) := by
  simp only [replayRequests, restoreFrames, compactTrace]
  erw [waitingRequests_erase waiting]
  rfl

/-- Erasing waiting locals preserves the wrapper's leaf reply and live state. -/
theorem replayRequests_leaf_erase (fallback : B) (a : α) (q : Compact) (s : S)
    (waiting : List (replayRequests P r fallback).Frame) :
    (replayRequests P r fallback).leaf ((((q, waiting.map fun f => (f.1, none)), s), a)) =
      (replayRequests P r fallback).leaf (((q, waiting), s), a) := by
  let run (w : List Compact) :=
    let (active, waiting) := r.restore ((q, w), a)
    if r.enabled ((q, w), a) then P.leaf ((((active, waiting.map (·, none)), s), a))
    else (fallback, s)
  exact congrArg run (waitingRequests_erase waiting)

/-- Replaying requests changes only the framed request portion of a saved frame. -/
theorem replayRequests_frame_length (fallback : B) (q : Req) (c : Compact)
    (saved : Option (Σ k, (P.proc k).Z)) :
    ((replayRequests P r fallback).encFrame (c, saved)).length + 2 * (eq q).length =
      (P.encFrame (q, saved)).length + 2 * (ec c).length := by
  let _ := P.finite
  change (encPair ec (encOption P.encZ) (c, saved)).length + 2 * (eq q).length =
    (encPair eq (encOption P.encZ) (q, saved)).length + 2 * (ec c).length
  simp only [length_encPair]
  omega

/-- Once replay recovers a request with the prescribed tag, the two systems
perform the same step, with only the requests of the saved and fresh frames encoded. -/
theorem replayRequests_body (fallback : B) (a : α) (q : Compact)
    (waiting : List (replayRequests P r fallback).Frame)
    (localState : Option (Σ k, (P.proc k).Z)) (answer : Option B) (s : S)
    (enabled : r.enabled ((q, waiting.map Prod.fst), a) = true)
    (tag : P.kind (r.representative q) = P.kind (r.restore ((q, waiting.map Prod.fst), a)).1) :
    let (active, replayed) := restoreFrames P r ((q, waiting), a)
    let saved (f : P.Frame) : (replayRequests P r fallback).Frame := (q, f.2)
    let child (f : P.Frame) : (replayRequests P r fallback).Frame := (r.emit (q, f.1), f.2)
    (replayRequests P r fallback).body (((((q, localState), answer), waiting), s), a) =
      (P.body (((((active, localState), answer), replayed), s), a)).map
        (Sum.map (Prod.map saved child) id) id := by
  let R := replayRequests P r fallback
  let replayed := restoreFrames P r ((q, waiting), a)
  let stored : Option (Σ k, (R.proc k).Z) := localState
  change R.body (((((q, stored), answer), waiting), s), a) =
    (P.body (((((replayed.1, localState), answer), replayed.2), s), a)).map
      (Sum.map (Prod.map (fun f => (q, f.2)) (fun f => (r.emit (q, f.1), f.2))) id) id
  have aligned : R.kind q = P.kind replayed.1 := tag
  cases select : P.kind replayed.1 with
  | none =>
    rw [select] at aligned
    rw [R.body_leaf_of_kind aligned, P.body_leaf_of_kind select]
    change (if r.enabled ((q, waiting.map Prod.fst), a) then P.leaf ((replayed, s), a)
      else (fallback, s)).map Sum.inr id = _
    rw [ite_eq_left enabled]
    cases P.leaf ((replayed, s), a)
    rfl
  | some k =>
    rw [select] at aligned
    rw [R.body_proc_of_kind aligned, P.body_proc_of_kind select]
    let localSaved := localState.bind (untag k)
    let params := P.par (replayed, a)
    let ready := r.enabled ((q, waiting.map Prod.fst), a)
    change (((compactController P r fallback k).again ((params, q), ready)
      localSaved answer).map _ _, s) = _
    have checked : ready = true := enabled
    rw [checked]
    have step : (compactController P r fallback k).again ((params, q), true) localSaved answer =
        ((P.proc k).again params localSaved answer).map
          (Prod.map id (fun req => r.emit (q, req))) id := by
      cases localSaved <;> rfl
    rw [step]
    change (Sum.map _ id (((P.proc k).again params localSaved answer).map _ id), s) =
      (Sum.map (Prod.map _ _) id (Sum.map _ id ((P.proc k).again params localSaved answer)), s)
    cases (P.proc k).again params localSaved answer
    · rfl
    · rfl


/-- A request with no valid origin returns the fallback before saving any state. -/
theorem replayRequests_reject (fallback : B) (a : α) (q : Compact)
    (waiting : List (replayRequests P r fallback).Frame)
    (stored : Option (Σ k, ((replayRequests P r fallback).proc k).Z))
    (answer : Option B) (s : S)
    (disabled : r.enabled ((q, waiting.map Prod.fst), a) = false) :
    (replayRequests P r fallback).body (((((q, stored), answer), waiting), s), a) =
      (.inr fallback, s) := by
  let R := replayRequests P r fallback
  change R.body (((((q, stored), answer), waiting), s), a) = _
  cases selected : R.kind q with
  | none =>
    rw [R.body_leaf_of_kind selected]
    change (if r.enabled ((q, waiting.map Prod.fst), a) then _ else (fallback, s)).map
      Sum.inr id = _
    rw [disabled]
    rfl
  | some k =>
    rw [R.body_proc_of_kind selected]
    let params := P.par (restoreFrames P r ((q, waiting), a), a)
    let saved := stored.bind (untag k)
    change (((compactController P r fallback k).again
      ((params, q), r.enabled ((q, waiting.map Prod.fst), a)) saved answer).map _ _, s) = _
    rw [disabled]
    cases saved <;> rfl

end Turing.MultiTapeTM.ProcSystem

end
