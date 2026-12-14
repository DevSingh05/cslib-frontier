/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.InverseScoreProc
public import CslibFrontier.Computability.StreamArithmetic.ScopedSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Relative numeric schedules for retained ports

A host request starts a guarded port read. The numeric root receives a finite node tag,
and subsequent numeric requests record their relative displacements. The row address is
replayed from the host history. Numeric leaves forward reads to the host.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

open Cslib.StreamArithmetic Cslib.StreamArithmetic.NumExpr
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Frame the host's ordinary request or a compact numeric schedule request. -/
abbrev encPortScheduleRequest {Q : Type} (eq : Q ↪ List Bool) (e : NumExpr RowOutputInput) :=
  ScopedSchedule.encRequest eq (ScopedSchedule.encRootedOperand e)

/-- Route the guard, numeric results and lower leaf reads through a port reader's host. -/
structure PortScheduleProtocol {Q B : Type} (eq : Q ↪ List Bool) (eb : B ↪ List Bool) (K : ℕ) where
  /-- The host request that starts a guarded port read. -/
  read : Q
  /-- A host request used to replay parameters when the root has no enclosing call. -/
  idle : Q
  /-- Check that the live word permits the numeric read. -/
  guard : Q
  /-- Read the selected leaf from the host, using its ordinal and digit place. -/
  leaf : RowOutputInput → ℕ × ℕ → Q
  /-- The leaf routing is linear-space computable for each input label. -/
  leafSpace : ∀ i, ComputableInSpace (leaf i) (encPair encNat encNat) eq
    fun x => (encPair encNat encNat x).length
  /-- Recover a guard or row reply for the port reader. -/
  decodeRead : B → Option (Bool ⊕ OrdinalStack.Reply K)
  /-- Decode the guard or row reply in linear space. -/
  decodeReadSpace : ComputableInSpace decodeRead eb (encOption (encInverseScoreAnswer K))
    fun r => (eb r).length
  /-- Return the checked score digit or a rejected read to the host. -/
  encodeRead : (Bool ⊕ Dig) → B
  /-- Encode the result of the guarded read in linear space. -/
  encodeReadSpace : ComputableInSpace encodeRead ScoreTerminalTour.encProbeReply eb
    fun r => (ScoreTerminalTour.encProbeReply r).length
  /-- Return a numeric request's digit within the schedule. -/
  encodeDigit : Dig → B
  /-- Encode an internal numeric result in linear space. -/
  encodeDigitSpace : ComputableInSpace encodeDigit encDig eb fun r => (encDig r).length
  /-- Recover the digit returned by a numeric operand call. -/
  decodeDigit : B → Option Dig
  /-- Decode an internal numeric result in linear space. -/
  decodeDigitSpace : ComputableInSpace decodeDigit eb (encOption encDig) fun r => (eb r).length
  /-- Operands decode digits produced by the same numeric schedule. -/
  decodeDigit_encode : ∀ d, decodeDigit (encodeDigit d) = some d
  /-- The guarded reader recognizes the numeric schedule's digit reply. -/
  decodeRead_encodeDigit : ∀ d, decodeRead (encodeDigit d) = some (.inr (.inr (.inr (.inr d))))

namespace PortSchedule

variable {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool} {K : ℕ}
  (P : ProcSystem ea ep eq eb es) (wire : PortScheduleProtocol eq eb K)
  (e : NumExpr RowOutputInput)

local notation "Operand" => e.ScheduledNode ⊕ Option e.RelativeOperandCall
local notation "Request" => Q ⊕ Operand
local notation "er" => encPortScheduleRequest eq e
local notation "en" => encFinite e.ScheduledNode
local notation "regsEnc" => encOption (encRowOutputRegisters e)

/-- Frame the host parameters before the optional numeric registers. -/
abbrev encPortParameters (ep : Par ↪ List Bool) (e : NumExpr RowOutputInput) :=
  encPair ep (encOption (encRowOutputRegisters e))

local notation "Args" => Par × Option (RowOutputRegisters e)
local notation "argsEnc" => encPortParameters ep e
local notation "Tag" => Unit ⊕ e.ScheduledNode

private def entry (q : Q) : Bool := by
  classical
  exact decide (q = wire.read)

private theorem entry_space : ComputableInSpace (entry wire) eq encBool fun x => (eq x).length := by
  classical
  exact budget_decideEq (budget_id (.refl _)) (budget_const wire.read)

private def kind : Request → Option (P.κ ⊕ Tag)
  | .inl q => if entry wire q then some (.inr (.inl ())) else (P.kind q).map Sum.inl
  | .inr (.inl n) => some (.inr (.inr n))
  | .inr (.inr r) => r.map fun child => .inr (.inr child.node)

private theorem kind_space :
    let _ := P.finite
    ComputableInSpace (kind P wire e) er (encOption (encFinite (P.κ ⊕ Tag)))
      fun x => (er x).length := by
  let _ := P.finite
  let out := encOption (encFinite (P.κ ⊕ Tag))
  have host := budget_comp_linear (of_finite (encB := out)
    (fun k : Option P.κ => k.map Sum.inl)) P.kind_space
  have start := of_finite (encIn := en) (encB := out)
    (fun n : e.ScheduledNode => some (.inr (.inr n)))
  have child := optionElim (encE := out) none
    (budget_comp_linear start (encRelativeOperandCall_node_budget e (budget_id (.refl _))))
  refine (sumElim (budget_ite (entry_space wire) (budget_const (some (.inr (.inl ())))) host)
    (sumElim start child)).of_enc_eq ?_
  rintro (_ | (_ | (_ | _))) <;> rfl

/-- Recover the compact reader's input from the reconstructed numeric registers. -/
def readEntry (x : Args) : Option (NumericEntry e) :=
  x.2.map fun p => ⟨p.numeric.node, ⟨p.ordinal, p.numeric.place⟩⟩

private theorem readEntry_space :
    ComputableInSpace (readEntry (Par := Par) e) argsEnc (encOption (encNumericEntry e))
      fun x => (argsEnc x).length := by
  let reg := budget_id (enc := encRowOutputRegisters e) (.refl _)
  let ctx := encRowOutputRegisters_numeric_budget e reg
  have address := encEntry_mk_budget (encRowOutputRegisters_ordinal_budget e reg)
    (encScheduleContext_place_budget e ctx)
  have read := budget_optionSome
    (encNumericEntry_mk_budget e (encScheduleContext_node_budget e ctx) address)
  exact (budget_comp_linear (optionElim (encE := encOption (encNumericEntry e)) none read)
    (snd ep regsEnc)).of_enc_eq (by rintro ⟨_, _ | _⟩ <;> rfl)

/-- A compact reader sends its guard to the host and starts the numeric schedule
with a finite node tag. -/
@[expose] def rootRequest : Unit ⊕ e.ScheduledNode → Request
  | .inl () => .inl wire.guard
  | .inr n => .inr (.inl n)

private theorem rootAsk_space :
    ComputableInSpace
      (rootRequest wire e)
      (encCompactPortRead e) er fun q => (encCompactPortRead e q).length := by
  exact (sumElim (budget_const (encIn := encUnit) (Sum.inl wire.guard))
    (budget_sumInr (budget_sumInl (budget_id (.refl _))))).of_enc_eq
      (by
        rintro (guard | _)
        · cases guard
          rfl
        · rfl)

private def rootController (limit : ℕ) : RawProc argsEnc er eb eb :=
  let p := (compactPortReadProc e K limit).raw.comap (readEntry e) (readEntry_space e)
  let rooted := p.mapAnswers wire.decodeRead wire.encodeRead wire.decodeReadSpace
    wire.encodeReadSpace
  let route := budget_comp_linear (rootAsk_space wire e) (snd argsEnc (encCompactPortRead e))
  rooted.mapAsk (fun x => rootRequest wire e x.2) route

private def activeContext (x : Args) : Bool × e.ScheduleContext :=
  (x.2.isSome, x.2.elim ⟨0, none, 0, 0⟩ RowOutputRegisters.numeric)

private theorem activeContext_space :
    ComputableInSpace (activeContext (Par := Par) e) argsEnc
      (encPair encBool (encScheduleContext e)) fun x => (argsEnc x).length := by
  let source := snd ep regsEnc
  let hctx := encRowOutputRegisters_numeric_budget e (budget_id (.refl _))
  exact (budget_prod (budget_optionIsSome source)
    (budget_comp_linear (optionElim (encE := encScheduleContext e) ⟨0, none, 0, 0⟩ hctx)
      source)).of_enc_eq (by rintro ⟨_, _ | _⟩ <;> rfl)

private def leafController (n : e.ScheduledNode) (i : RowOutputInput) :
    Proc argsEnc er eb eb := by
  classical
  let reg := budget_id (enc := encRowOutputRegisters e) (.refl _)
  let ctx := encRowOutputRegisters_numeric_budget e reg
  have address := budget_prod (encRowOutputRegisters_ordinal_budget e reg)
    (encScheduleContext_place_budget e ctx)
  have route := budget_comp_linear (wire.leafSpace i) address
  have ask := budget_sumInl (encC := ScopedSchedule.encRootedOperand e) (budget_comp_linear
    (optionElim (encE := eq) wire.idle route) (snd ep regsEnc))
  have active := activeContext_space (ep := ep) e
  have node := encScheduleContext_node_budget e active.snd'
  have matchNode := budget_decideEq node (budget_const (some n))
  exact (Proc.ask _ Prod.snd ask (snd _ eb)).guard (wire.encodeDigit zeroDig)
    (budget_boolAnd active.fst' matchNode)

/-- A non-leaf node sends its relative operands to the installed numeric schedule. -/
def internalController (n : e.ScheduledNode) : RawProc argsEnc er eb eb :=
  let proc := (ScheduleContext.guardedRelativeProc n).raw.comap (activeContext e)
    (activeContext_space e)
  (proc.mapAnswers wire.decodeDigit wire.encodeDigit wire.decodeDigitSpace
    wire.encodeDigitSpace).mapAsk (fun x => .inr (.inr x.2))
    (budget_sumInr (budget_sumInr (snd argsEnc (encRelativeScheduledRequest e))))

private def numericController (n : e.ScheduledNode) : RawProc argsEnc er eb eb :=
  match n.val.leaf? with
  | some i => (leafController wire e n i).raw
  | none => internalController wire e n

private def controller (limit : ℕ) : Tag → RawProc argsEnc er eb eb
  | .inl () => rootController wire e limit
  | .inr n => numericController wire e n

private def configure (cap : α → ℕ) (owner : List P.Frame × α → Option (NumericEntry e))
    (x : (List P.Frame × List Operand) × α) : Option (RowOutputRegisters e) :=
  (ScopedSchedule.rootedTrace x.1.2).bind fun trace =>
    configureNumeric cap owner ((x.1.1, trace.operands), x.2)

private theorem configure_space (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (owner : List P.Frame × α → Option (NumericEntry e))
    (howner : ComputableInSpace owner (encPair (encList P.encFrame) ea)
      (encOption (encNumericEntry e))
      fun x => (encList P.encFrame x.1).length + (ea x.2).length.log2) :
    let traceEnc := encPair (encList P.encFrame) (encList (ScopedSchedule.encRootedOperand e))
    ComputableInSpace (configure P e cap owner) (encPair traceEnc ea) regsEnc
      fun x => (traceEnc x.1).length + (ea x.2).length.log2 := by
  intro traceEnc
  let V (x : _ × α) := (traceEnc x.1).length + (ea x.2).length.log2
  have cover : CoversContext traceEnc ea V := .refl _
  have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers cover
  have decoded := budget_comp_linear (ScopedSchedule.rootedTrace_space e) regs.snd'
  let trace := encList (encRelativeScheduledRequest e)
  have project := optionElim (encE := trace) []
    (ScopedSchedule.encRootedTrace_operands_budget e (budget_id (.refl _)))
  have params := budget_prod regs.fst' (budget_comp_linear project decoded)
  have configured := budget_let (S := fun a => (ea a).length.log2) params
    (configureNumeric_space cap hcap owner howner) cover input
  refine (budget_ite (budget_optionIsSome decoded) configured
    (budget_const (encB := regsEnc) none)).of_enc_eq ?_
  rintro ⟨⟨waiting, trail⟩, a⟩
  cases h : ScopedSchedule.rootedTrace trail <;>
    simp only [configure, h, Option.bind_none, Option.bind_some, Option.isSome_none,
      Option.isSome_some, Option.elim_some, Bool.false_eq_true, ↓reduceIte]

/-- Install the guarded port reader and its relative arithmetic on the host's stack.
The host supplies the original entry through replay and answers the arithmetic leaves. -/
def system (limit : ℕ) (cap : α → ℕ)
    (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (owner : List P.Frame × α → Option (NumericEntry e))
    (howner : ComputableInSpace owner (encPair (encList P.encFrame) ea)
      (encOption (encNumericEntry e))
      fun x => (encList P.encFrame x.1).length + (ea x.2).length.log2) :
    ProcSystem ea argsEnc er eb es :=
  ScopedSchedule.system (ScopedSchedule.encRootedOperand e) (entry wire) (entry_space wire)
    P wire.idle (encRowOutputRegisters e) (kind P wire e) (kind_space P wire e)
    (controller (ep := ep) wire e limit) (wire.encodeDigit zeroDig)
    (configure P e cap owner) (configure_space P e cap hcap owner howner)

/-- A suspended internal node requests one relative operand. The frame and
operand fit the difference of the caller and child arithmetic space charges,
with a fixed allowance for the expression and node. -/
theorem internal_saved (n : e.ScheduledNode) (host : Par) (regs : RowOutputRegisters e)
    (node : regs.numeric.node = some n)
    (legal : regs.numeric.Legal regs.numeric.cap (gapBound e)) :
    let proc := internalController (ep := ep) wire e n
    ∀ {z : proc.Z} {q : Request}, proc.Saves (host, some regs) z q →
      ∃ r : Option e.RelativeOperandCall, q = .inr (.inr r) ∧
        let child := regs.numeric.step (regs.numeric.resolveTagged r)
        child.Legal regs.numeric.cap (gapBound e) ∧ child.rank < regs.numeric.rank ∧
          child.node = r.map RelativeOperandCall.node ∧
          (proc.enc z).length + 2 * (encRelativeScheduledRequest e r).length +
            256 * child.spaceClock ≤
              256 * regs.numeric.spaceClock + n.val.slack + 512 * n.val.gap +
                4 * Nat.card e.ScheduledNode + 16 := by
  intro proc z q saved
  change ∃ r, (ScheduleContext.guardedRelativeProc n).Saves (true, regs.numeric) z r ∧
    q = .inr (.inr r) at saved
  obtain ⟨r, hs, rfl⟩ := saved
  have relative := (ScheduleContext.guardedRelativeProc_saves_iff.mp hs).2.2
  obtain ⟨safe, drop, bill⟩ := ScheduleContext.relativeProc_saved_spaceClock legal node relative
  exact ⟨r, rfl, safe, drop, ScheduleContext.relativeProc_saved_node node relative, bill⟩

section Certificates

variable (limit : ℕ) (cap : α → ℕ)
  (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
  (owner : List P.Frame × α → Option (NumericEntry e))
  (howner : ComputableInSpace owner (encPair (encList P.encFrame) ea)
    (encOption (encNumericEntry e))
    fun x => (encList P.encFrame x.1).length + (ea x.2).length.log2)

local notation "installed" => system P wire e limit cap hcap owner howner

/-- Ordinary guard and leaf requests pass through the schedule to the host. -/
noncomputable def forwarding : P.Forwarding (installed) :=
  ScopedSchedule.forwarding (ScopedSchedule.encRootedOperand e) (entry wire) (entry_space wire)
    P wire.idle (encRowOutputRegisters e) (kind P wire e) (kind_space P wire e)
    (controller (ep := ep) wire e limit) (wire.encodeDigit zeroDig)
    (configure P e cap owner) (configure_space P e cap hcap owner howner)
    (fun q h => by simp [kind, h])

/-- Saved local states do not contribute to host or arithmetic replay. -/
theorem erases_waiting :
    let T := installed
    ∀ (a : α) (q : Request) (waiting : List T.Frame),
      T.par ((q, waiting.map fun f => (f.1, none)), a) = T.par ((q, waiting), a) ∧
        ∀ s, T.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
          T.leaf (((q, waiting), s), a) :=
  ScopedSchedule.system_erases_waiting (ScopedSchedule.encRootedOperand e)
    (entry wire) (entry_space wire) P wire.idle (encRowOutputRegisters e) (kind P wire e)
    (kind_space P wire e) (controller (ep := ep) wire e limit) (wire.encodeDigit zeroDig)
    (configure P e cap owner) (configure_space P e cap hcap owner howner)

/-- An ordinary request reads host parameters from the projected history. -/
theorem host_parameters (a : α) (q : Q) (waiting : List (installed).Frame)
    (ordinary : q ≠ wire.read) :
    (installed).par ((.inl q, waiting), a) =
      (P.par ((q, ScopedSchedule.hostWaiting P wire.idle waiting), a), none) := by
  have inactive : entry wire q = false := by simp [entry, ordinary]
  simp only [system, ScopedSchedule.system, ScopedSchedule.numericTrace, inactive,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A host leaf outside the intercepted reader remains a leaf. -/
theorem host_kind_none (q : Q) (ordinary : q ≠ wire.read) (leaf : P.kind q = none) :
    (installed).kind (.inl q) = none := by
  have inactive : entry wire q = false := by simp [entry, ordinary]
  change (if entry wire q then _ else (P.kind q).map _) = _
  rw [inactive, leaf]
  rfl

/-- A host request forwards precisely when it is different from the port read. -/
theorem forwarding_admits (q : Q) :
    (forwarding P wire e limit cap hcap owner howner).admits q ↔ q ≠ wire.read := by
  change entry wire q = false ↔ q ≠ wire.read
  classical
  simp [entry]

/-- At a host call, the schedule removes numeric frames from the waiting history. -/
theorem forwarding_waiting (waiting : List (installed).Frame) :
    (forwarding P wire e limit cap hcap owner howner).waiting waiting =
      ScopedSchedule.hostWaiting P wire.idle waiting := by
  rfl

/-- A fresh host frame carries the new request tag and has no saved state. -/
theorem forwarding_fresh (q : Q) :
    (forwarding P wire e limit cap hcap owner howner).frame (q, none) = (.inl q, none) := by
  rfl

/-- An ordinary host leaf executes on the installed stack with the projected
host history. Only the distinguished read request is intercepted. -/
theorem host_leaf_calls (a : α) (waiting : List (installed).Frame) (q : Q) (s : S)
    (out : B × S) (W : ℕ) (AnswerOk : B → Prop) :
    let T := installed
    q ≠ wire.read → P.kind q = none →
    P.leaf (((q, ScopedSchedule.hostWaiting P wire.idle waiting), s), a) = out →
    (T.encFrame (.inl q, none)).length ≤ W → (es s).length ≤ W → AnswerOk out.1 →
    Calls T.body T.encFrame es a W waiting (((.inl q, none), none), s) 0 out AnswerOk := by
  intro T ordinary selected reply frameRoom stateRoom valid
  let lift := forwarding P wire e limit cap hcap owner howner
  have allowed : lift.admits q := by
    change entry wire q = false
    simp [entry, ordinary]
  have step := lift.step a waiting ((q, none), none) s allowed
  rw [P.body_leaf_of_kind selected] at step
  change T.body (((((.inl q, none), none), waiting), s), a) =
    ((.inr (P.leaf (((q, ScopedSchedule.hostWaiting P wire.idle waiting), s), a)).1),
      (P.leaf (((q, ScopedSchedule.hostWaiting P wire.idle waiting), s), a)).2) at step
  rw [reply] at step
  exact .ret step frameRoom stateRoom valid


/-- The guarded port reader's kind on the installed stack. -/
def readKind : (installed).κ := by
  change P.κ ⊕ Tag
  exact .inr (.inl ())

local notation "readerKind" => readKind P wire e limit cap hcap owner howner

/-- The host's read request dispatches to the compact reader. -/
theorem read_kind : (installed).kind (.inl wire.read) = some readerKind := by
  change (if entry wire wire.read then _ else _) = _
  have entered : entry wire wire.read = true := by simp [entry]
  rw [entered]
  rfl

/-- At the read request the numeric registers reconstruct the original entry from
the waiting host calls. The operand trail is empty. -/
theorem read_parameters (waiting : List (installed).Frame) (a : α)
    (original : NumericEntry e)
    (found : owner (ScopedSchedule.hostWaiting P wire.idle waiting, a) = some original) :
    ((installed).par ((.inl wire.read, waiting), a)).2 =
      some (replayNumeric (cap a) original []) := by
  have entered : entry wire wire.read = true := by simp [entry]
  have atRoot := ScopedSchedule.system_root_par (ScopedSchedule.encRootedOperand e)
    (entry wire) (entry_space wire) P wire.idle (encRowOutputRegisters e) (kind P wire e)
    (kind_space P wire e) (controller (ep := ep) wire e limit) (wire.encodeDigit zeroDig)
    (configure P e cap owner) (configure_space P e cap hcap owner howner) a waiting entered
  have configEq := congrArg Prod.snd atRoot
  change ((installed).par ((.inl wire.read, waiting), a)).2 =
    configure P e cap owner ((ScopedSchedule.hostWaiting P wire.idle waiting, []), a) at configEq
  rw [configEq]
  simp only [configure, ScopedSchedule.rootedTrace, List.foldr_nil, Option.bind_some,
    configureNumeric, found, Option.map_some]

/-- Starting the installed schedule keeps the reader's replayed registers. The
finite start tag selects the node without recopying its address. -/
theorem start_parameters (waiting : List (installed).Frame) (a : α)
    (z : Option (Σ k, ((installed).proc k).Z)) (original : NumericEntry e)
    (found : owner (ScopedSchedule.hostWaiting P wire.idle waiting, a) = some original) :
    (installed).par ((.inr (.inl (entryNode original)), (.inl wire.read, z) :: waiting), a) =
      (((installed).par ((.inl wire.read, waiting), a)).1,
        some (replayNumeric (cap a) original [])) := by
  exact ScopedSchedule.system_child_par (ScopedSchedule.encRootedOperand e)
    (entry wire) (entry_space wire) P wire.idle (encRowOutputRegisters e) (kind P wire e)
    (kind_space P wire e) (controller (ep := ep) wire e limit) (wire.encodeDigit zeroDig)
    (configure P e cap owner) (configure_space P e cap hcap owner howner)
    a waiting (.inl wire.read) z (.inl (entryNode original))
    (read_parameters P wire e limit cap hcap owner howner waiting a original found)
    (fun configured => configured)

/-- An operand extends the arithmetic trail in the same scope. The host
parameters and the retained ordinal stay at their original values. -/
theorem operand_parameters (waiting : List (installed).Frame) (a : α) (q : Operand)
    (z : Option (Σ k, ((installed).proc k).Z)) (r : Option e.RelativeOperandCall)
    {regs : RowOutputRegisters e}
    (configured : ((installed).par ((.inr q, waiting), a)).2 = some regs) :
    (installed).par ((.inr (.inr r), (.inr q, z) :: waiting), a) =
      (((installed).par ((.inr q, waiting), a)).1,
        some { regs with numeric := regs.numeric.stepTagged r }) := by
  apply ScopedSchedule.system_child_par (ScopedSchedule.encRootedOperand e)
    (entry wire) (entry_space wire) P wire.idle (encRowOutputRegisters e) (kind P wire e)
    (kind_space P wire e) (controller (ep := ep) wire e limit) (wire.encodeDigit zeroDig)
    (configure P e cap owner) (configure_space P e cap hcap owner howner)
    a waiting (.inr q) z (.inr r) configured
  intro scope replay
  let frames := (ScopedSchedule.hostTrace P wire.idle (.inr q, waiting)).2.tail
  let trail := (ScopedSchedule.numericPrefix (entry wire) waiting).2
  change configure P e cap owner ((frames, q :: trail), a) = some regs at replay
  change configure P e cap owner ((frames, .inr r :: q :: trail), a) = _
  unfold configure at replay ⊢
  cases h : ScopedSchedule.rootedTrace (q :: trail) with
  | none => simp [h] at replay
  | some trace =>
    rw [h, Option.bind_some] at replay
    rw [ScopedSchedule.rootedTrace_cons_operand h r, Option.bind_some]
    exact configureNumeric_cons cap owner frames trace.operands a r replay

/-- The installed reader checks the host's guard and asks for a finite start
node for an in-range port. Its digit agrees with the numeric result supplied
by the schedule above that start. -/
theorem read_runsTo (waiting : List (installed).Frame) (a : α) (s : S) (accepted : Bool)
    (oracle : Request → S → B × S)
    (narrow : Unit ⊕ e.ScheduledNode → S → (Bool ⊕ OrdinalStack.Reply K) × S)
    (read : NumericEntry e → Dig) :
    let T := installed
    let proc := T.proc readerKind
    let args := T.par ((.inl wire.read, waiting), a)
    let input := readEntry e args
    (∀ q live, wire.decodeRead (oracle (rootRequest wire e q) live).1 = some (narrow q live).1 ∧
      (oracle (rootRequest wire e q) live).2 = (narrow q live).2) →
    (input.isSome → narrow (.inl ()) s = (.inl accepted, s)) →
    (∀ original, input = some original → accepted = true → original.position.ordinal < limit →
      narrow (.inr (entryNode original)) s = (.inr (.inr (.inr (.inr (read original)))), s)) →
    let out := if accepted then
      input.elim (.inl false) (fun p =>
        .inr (if p.position.ordinal < limit then read p else zeroDig))
      else .inl false
    proc.RunsTo args oracle (proc.start args, none) s (wire.encodeRead out, s) := by
  intro T proc args input decoded guard reads out
  have run := compactPortReadProc_runsTo e K limit input s accepted narrow guard read reads
  have replay := RawProc.RunsTo.comap (x' := args) (readEntry_space (ep := ep) e) run
  have mapped := RawProc.RunsTo.mapAnswers
    (hdecode := wire.decodeReadSpace) (hencode := wire.encodeReadSpace)
    (c := (_, none)) (oracle' := fun q live => oracle (rootRequest wire e q) live) replay decoded
  exact RawProc.RunsTo.mapAsk
    (budget_comp_linear (rootAsk_space wire e) (snd argsEnc (encCompactPortRead e))) mapped

/-- The installed reader has only a guard request or a finite numeric start.
Its suspended local state has at most one bit. -/
theorem read_saves (waiting : List (installed).Frame) (a : α) :
    let T := installed
    let proc := T.proc readerKind
    let args := T.par ((.inl wire.read, waiting), a)
    ∀ {z : proc.Z} {q : Request}, proc.Saves args z q →
      ∃ original, readEntry e args = some original ∧
        (q = .inl wire.guard ∨
          (original.position.ordinal < limit ∧ q = .inr (.inl (entryNode original)))) ∧
        (proc.enc z).length ≤ 1 := by
  intro T proc args z q saved
  change ∃ r, (compactPortReadProc e K limit).Saves (readEntry e args) z r ∧
    q = rootRequest wire e r at saved
  obtain ⟨r, hs, rfl⟩ := saved
  obtain ⟨original, active, guard | start, size, _⟩ := compactPortReadProc_saves e K limit hs
  · exact ⟨original, active, .inl (guard ▸ rfl), size⟩
  · exact ⟨original, active, .inr ⟨start.1, start.2 ▸ rfl⟩, size⟩

/-- The guarded port reader keeps at most one bit in addition to its request and kind. -/
theorem readFrame_charge (a : α) (waiting : List (installed).Frame) :
    let T := installed
    let request : Request := .inl wire.read
    let proc := T.proc readerKind
    let args := T.par ((request, waiting), a)
    let charge := 2 * (er request).length + 2 * Nat.card T.κ + 5
    (T.encFrame (request, none)).length + 1 ≤ charge ∧
      ∀ {z q}, proc.Saves args z q →
        (T.encFrame (request, some ⟨readerKind, z⟩)).length + 1 ≤ charge := by
  intro T request proc args charge
  constructor
  · change (encPair er (encOption T.encZ) (request, none)).length + 1 ≤ _
    simp only [length_encPair, encOption_none, List.length_nil, charge]
    omega
  · intro z q saved
    obtain ⟨_, _, _, size⟩ := read_saves P wire e limit cap hcap owner howner waiting a saved
    let _ := T.finite
    have tagSize := length_encFinite_lt (α := T.κ) readerKind
    change (proc.enc z).length ≤ 1 at size
    rw [T.length_encFrame_some]
    change 2 * (er request).length + 2 * (encFinite T.κ readerKind).length +
      (proc.enc z).length + 3 + 1 ≤ _
    dsimp only [charge]
    omega

/-- A guarded compact read costs one bounded suspension above its guard or
numeric start. Both children may share the same stack budget because the guard
returns before the start is issued. -/
theorem read_calls (a : α) (waiting : List (installed).Frame) (s : S)
    (oracle : Request → S → B × S) (out : B) (W fuel : ℕ) (AnswerOk : B → Prop) :
    let T := installed
    let proc := T.proc readerKind
    let args := T.par ((.inl wire.read, waiting), a)
    let request := Sum.inl wire.read
    let frame (z : proc.Z) : T.Frame := (request, some ⟨readerKind, z⟩)
    let charge := 2 * (er request).length + 2 * Nat.card T.κ + 5
    proc.RunsTo args oracle (proc.start args, none) s (out, s) →
    charge ≤ W → (es s).length ≤ W → AnswerOk out →
    (∀ z original q,
      proc.Saves args z q → readEntry e args = some original →
      (q = .inl wire.guard ∨
        (original.position.ordinal < limit ∧ q = .inr (.inl (entryNode original)))) →
      (oracle q s).2 = s ∧
        Calls T.body T.encFrame es a W (frame z :: waiting)
          (((q, none), none), s) fuel (oracle q s) AnswerOk) →
    Calls T.body T.encFrame es a W waiting (((request, none), none), s) (charge + fuel)
      (out, s) AnswerOk := by
  intro T proc args request frame charge run room live accepted children
  have bounds := readFrame_charge P wire e limit cap hcap owner howner a waiting
  have entryRoom : (T.encFrame (request, none)).length ≤ W :=
    (Nat.le_succ _).trans (bounds.1.trans room)
  have saveRoom (z : proc.Z) (q : Request) (saved : proc.Saves args z q) :
      (T.encFrame (frame z)).length + 1 ≤ charge := bounds.2 saved
  refine T.calls_raw (Inv := fun state => state = s)
    (read_kind P wire e limit cap hcap owner howner) rfl run entryRoom
    (fun z q saved => (Nat.le_succ _).trans ((saveRoom z q saved).trans room))
    (fun state same => same ▸ live) ?_ rfl accepted
  intro z q state saved same
  subst state
  obtain ⟨original, active, selected, _⟩ :=
    read_saves P wire e limit cap hcap owner howner waiting a saved
  obtain ⟨restores, child⟩ := children z original q saved active selected
  exact ⟨restores, fuel, Nat.add_le_add_right (saveRoom z q saved) _, child⟩

/-- A numeric controller's tag, shared by a start and any operand at that node. -/
def arithmeticKind (n : e.ScheduledNode) : (installed).κ := by
  change P.κ ⊕ Tag
  exact .inr (.inr n)

/-- A finite start selects its arithmetic controller. -/
theorem start_kind (n : e.ScheduledNode) :
    (installed).kind (.inr (.inl n)) =
      some (arithmeticKind P wire e limit cap hcap owner howner n) := by
  rfl

/-- A relative operand's finite destination selects its arithmetic controller. -/
theorem operand_kind (q : Option e.RelativeOperandCall) :
    (installed).kind (.inr (.inr q)) =
      q.map (fun r => arithmeticKind P wire e limit cap hcap owner howner r.node) := by
  rfl

/-- Arithmetic workspace accounts for the current request, the digit place and
internal clock, and a fixed allocation for each remaining expression level. -/
noncomputable def arithmeticFuel (q : Request) (ctx : e.ScheduleContext)
    (coefficient : ℕ) : ℕ :=
  2 * (er q).length + 256 * ctx.spaceClock + coefficient * ctx.rank + 1

section Transport

variable {Frame TargetReply : Type} {ef : Frame ↪ List Bool}
  (body : (((Frame × Option TargetReply) × List Frame) × S) × α →
    ((Frame × Frame) ⊕ TargetReply) × S)
  (includeFrame : (system P wire e limit cap hcap owner howner).Frame → Frame)
  (child : (e.ScheduledNode ⊕ Option e.RelativeOperandCall) →
    (system P wire e limit cap hcap owner howner).Frame → Frame)
  (projectHistory : α → List Frame → List (system P wire e limit cap hcap owner howner).Frame)
  (answer : B → TargetReply) (factor : ℕ)

private theorem calls_arithmetic_controller (a : α) (waiting : List Frame) (q : Operand)
    (step : ∀ z b s,
      body ((((includeFrame ((.inr q : Request), z), b.map answer), waiting), s), a) =
        ((installed).body (((((.inr q, z), b), projectHistory a waiting), s), a)).map
          (Sum.map (Prod.map includeFrame (child q)) answer) id)
    {tag : (installed).κ} (kind : (installed).kind (.inr q) = some tag)
    {oracle : Request → S → B × S} {s : S} {v : B}
    {W budget : ℕ} {AnswerOk : TargetReply → Prop} :
    let proc := (installed).proc tag
    let args := (installed).par ((.inr q, projectHistory a waiting), a)
    let saved (z : proc.Z) := includeFrame ((.inr q, some ⟨tag, z⟩) : (installed).Frame)
    proc.RunsTo args oracle (proc.start args, none) s (v, s) →
    (ef (includeFrame ((.inr q : Request), none))).length ≤ W →
    (es s).length ≤ W → budget ≤ W → AnswerOk (answer v) →
    (∀ z r, proc.Saves args z r → (oracle r s).2 = s ∧
      ∃ remaining, (ef (saved z)).length + 1 + remaining ≤ budget ∧
        Calls body ef es a W (saved z :: waiting) ((child q (r, none), none), s)
          remaining ((oracle r s).map answer id) AnswerOk) →
    Calls body ef es a W waiting ((includeFrame ((.inr q : Request), none), none), s) budget
      (answer v, s) AnswerOk := by
  intro proc args saved run entry live room accept children
  have invoke (z : Option (Σ k, ((installed).proc k).Z)) (b : Option B) (s' : S) := step z b s'
  simp only [(installed).body_proc_of_kind kind] at invoke
  refine run.calls_of_control_map answer (body := body) (frame := saved)
    (child := fun r => child q (r, none)) (c₀ := (includeFrame ((.inr q : Request), none), none))
    (Inv := fun _ state => state = s) ?_ ?_ entry ?_ (fun _ _ h => h ▸ live)
    AnswerOk ?_ rfl accept
  · intro state _
    have h := invoke none none state
    rw [Option.bind_none, RawProc.again_eq, Option.elim_none] at h
    change _ = (Sum.map (Prod.map includeFrame (child q)) answer
      (Sum.map (fun x => ((.inr q, some ⟨tag, x.1⟩), (x.2, none))) id
        (proc.view (args, (proc.start args, none)))), state) at h
    cases seen : proc.view (args, (proc.start args, none)) <;> rw [seen] at h <;> exact h
  · rintro ⟨z, b⟩ state _
    have h := invoke (some ⟨tag, z⟩) b state
    rw [Option.bind_some, untag_mk, RawProc.again_eq, Option.elim_some] at h
    change _ = (Sum.map (Prod.map includeFrame (child q)) answer
      (Sum.map (fun x => ((.inr q, some ⟨tag, x.1⟩), (x.2, none))) id
        (proc.view (args, (z, b)))), state) at h
    cases seen : proc.view (args, (z, b)) <;> rw [seen] at h <;> exact h
  · intro z r h
    obtain ⟨_, remaining, bill, _⟩ := children z r h
    omega
  · intro _ z r state _ h same
    subst state
    exact children z r h

variable (step : ∀ a q waiting z b s,
    let request : Q ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall) := .inr q
    let source := system P wire e limit cap hcap owner howner
    body ((((includeFrame (request, z), b.map answer), waiting), s), a) =
      (source.body (((((request, z), b), projectHistory a waiting), s), a)).map
        (Sum.map (Prod.map includeFrame (child q)) answer) id)
  (charge : ∀ f, (ef (includeFrame f)).length ≤
    factor * ((system P wire e limit cap hcap owner howner).encFrame f).length)
  (positive : 0 < factor)

include charge positive in
private theorem charge_delimiter (f : (installed).Frame) :
    (ef (includeFrame f)).length + 1 ≤ factor * (((installed).encFrame f).length + 1) := by
  have h := charge f
  rw [Nat.mul_add, Nat.mul_one]
  omega

include step charge positive

/-- Run one internal numeric controller on the port schedule. Each operand has
lower arithmetic rank, and its actual request and suspended includeFrame are paid by
the difference of the caller and operand budgets. -/
private theorem internal_calls_map (a : α) (waiting : List Frame) (q : Operand)
    (s : S) (n : e.ScheduledNode) (regs : RowOutputRegisters e)
    (read : RowOutputInput → ℕ → Dig) (W coefficient reserve : ℕ) (AnswerOk : TargetReply → Prop) :
    let T := installed
    let childFrame := child q
    let ctx := regs.numeric
    let request : Request := .inr q
    let tag := arithmeticKind P wire e limit cap hcap owner howner n
    let args := T.par ((request, projectHistory a waiting), a)
    let proc := T.proc tag
    let budget := arithmeticFuel (eq := eq) e request ctx coefficient + reserve
    T.kind request = some tag →
    args.2 = some regs → ctx.node = some n → ctx.Legal ctx.cap (gapBound e) →
    n.val.leaf? = none →
    n.val.slack + 512 * n.val.gap + 4 * Nat.card e.ScheduledNode + 16 +
      2 * Nat.card T.κ + 8 ≤ coefficient →
    (ef (includeFrame (request, none))).length ≤ W →
    (es s).length ≤ W → factor * budget ≤ W → AnswerOk (answer (wire.encodeDigit (ctx.dig read))) →
    (∀ z r, proc.Saves args z (.inr (.inr r)) →
      let child := ctx.step (ctx.resolveTagged r)
      child.Legal ctx.cap (gapBound e) → child.rank < ctx.rank →
      child.node = r.map RelativeOperandCall.node →
      factor * (arithmeticFuel (eq := eq) e (.inr (.inr r)) child coefficient + reserve) ≤ W →
      Calls body ef es a W (includeFrame ((request, some ⟨tag, z⟩) : T.Frame) :: waiting)
        ((childFrame ((.inr (.inr r), none) : T.Frame), none), s)
        (factor * (arithmeticFuel (eq := eq) e (.inr (.inr r)) child coefficient + reserve))
        (answer (wire.encodeDigit (child.dig read)), s) AnswerOk) →
    Calls body ef es a W waiting ((includeFrame (request, none), none), s) (factor * budget)
      (answer (wire.encodeDigit (ctx.dig read)), s) AnswerOk := by
  intro T childFrame ctx request tag args proc budget selected active node legal internal enough
    entryRoom stateRoom budgetRoom accepted children
  have identified : proc = internalController (ep := ep) wire e n := by
    change numericController wire e n = _
    simp only [numericController, internal]
  let narrow (r : Option e.RelativeOperandCall) (live : S) :=
    ((ctx.step (ctx.resolveTagged r)).dig read, live)
  have agree (r : Option e.RelativeOperandCall) :
      narrow r s = n.answer ctx.place ctx.outer (fun i j live => (read i j, live))
        (ctx.resolveTagged r) s := by
    rw [← ScheduleContext.run_step node]
    exact (ScheduleContext.run_eq_dig (ctx.step (ctx.resolveTagged r)) read s).symm
  let oracle (q : Request) (live : S) : B × S :=
    match q with
    | .inr (.inr r) => (wire.encodeDigit (narrow r live).1, live)
    | _ => (wire.encodeDigit zeroDig, live)
  have run := ScheduleContext.guardedRelativeProc_runsTo true n ctx node internal
    legal.2.1 legal.2.2.1 read s narrow (fun _ _ r _ => agree r)
  have argsEq : activeContext e args = (true, ctx) := by
    simp only [activeContext, active, Option.isSome_some, Option.elim_some, ctx]
  rw [← argsEq] at run
  have withArgs := RawProc.RunsTo.comap (x' := args) (activeContext_space (ep := ep) e) run
  have tagged := RawProc.RunsTo.mapAnswers (hdecode := wire.decodeDigitSpace)
    (hencode := wire.encodeDigitSpace) (c := (_, none))
    (oracle' := fun r live => oracle (.inr (.inr r)) live) withArgs
    (fun r live => ⟨wire.decodeDigit_encode _, rfl⟩)
  have topRun : proc.RunsTo args oracle (proc.start args, none) s
      (wire.encodeDigit (ctx.dig read), s) := by
    rw [identified]
    simp only [ScheduleContext.dig, node, Option.elim_some]
    exact RawProc.RunsTo.mapAsk
      (budget_sumInr (budget_sumInr (snd argsEnc (encRelativeScheduledRequest e)))) tagged
  have bounds (z : proc.Z) (childReq : Request) (saved : proc.Saves args z childReq) :
      ∃ r : Option e.RelativeOperandCall, childReq = .inr (.inr r) ∧
        let child := ctx.step (ctx.resolveTagged r)
        child.Legal ctx.cap (gapBound e) ∧ child.rank < ctx.rank ∧
        child.node = r.map RelativeOperandCall.node ∧
        (T.encFrame (request, some ⟨tag, z⟩)).length + 1 +
          (arithmeticFuel (eq := eq) e (.inr (.inr r)) child coefficient + reserve) ≤ budget := by
    have exactArgs : args = (args.1, some regs) := Prod.ext rfl active
    have shape (z : proc.Z) (saved : proc.Saves args z childReq) :
        ∃ r : Option e.RelativeOperandCall, childReq = .inr (.inr r) ∧
          let child := ctx.step (ctx.resolveTagged r)
          child.Legal ctx.cap (gapBound e) ∧ child.rank < ctx.rank ∧
          child.node = r.map RelativeOperandCall.node ∧
          (proc.enc z).length + 2 * (encRelativeScheduledRequest e r).length +
            256 * child.spaceClock ≤
              256 * ctx.spaceClock + n.val.slack + 512 * n.val.gap +
                4 * Nat.card e.ScheduledNode + 16 := by
      revert z
      rw [identified, exactArgs]
      intro z saved
      exact internal_saved (ep := ep) wire e n args.1 regs node legal saved
    obtain ⟨r, rfl, safe, drop, dest, bill⟩ := shape z saved
    refine ⟨r, rfl, safe, drop, dest, ?_⟩
    let _ := T.finite
    have kindRoom := length_encFinite_lt (α := T.κ) tag
    have rankRoom := Nat.mul_le_mul_left coefficient (Nat.succ_le_of_lt drop)
    rw [Nat.mul_succ] at rankRoom
    rw [T.length_encFrame_some]
    change 2 * (er request).length + 2 * (encFinite T.κ tag).length + (proc.enc z).length +
      3 + 1 + (arithmeticFuel (eq := eq) e (.inr (.inr r)) (ctx.step (ctx.resolveTagged r))
        coefficient + reserve) ≤ budget
    have encoded : (er (.inr (.inr r))).length =
        (encRelativeScheduledRequest e r).length + 2 := rfl
    dsimp only [budget, arithmeticFuel]
    rw [encoded]
    omega
  refine calls_arithmetic_controller P wire e limit cap hcap owner howner body includeFrame
    child projectHistory answer a waiting q (step a q waiting) selected topRun entryRoom stateRoom
    budgetRoom accepted ?_
  intro z childReq saved
  obtain ⟨r, rfl, safe, drop, dest, paid⟩ := bounds z childReq saved
  let allowance := arithmeticFuel (eq := eq) e (.inr (.inr r))
    (ctx.step (ctx.resolveTagged r)) coefficient + reserve
  have bill := (Nat.mul_le_mul_left factor paid)
  rw [Nat.mul_add] at bill
  have delimiter := charge_delimiter P wire e limit cap hcap owner howner includeFrame
    factor charge positive ((request, some ⟨tag, z⟩) : T.Frame)
  have fee := (Nat.add_le_add_right delimiter (factor * allowance)).trans
    bill
  have fits : factor * allowance ≤ W := by omega
  exact ⟨rfl, _, fee, children z r saved safe drop dest fits⟩


/-- A scheduled leaf reads the replayed ordinal and place from the host. Its
suspension saves no local data, and the callback keeps the digit credit. -/
private theorem leaf_calls_map (a : α) (waiting : List Frame) (q : Operand)
    (s : S) (n : e.ScheduledNode) (i : RowOutputInput) (regs : RowOutputRegisters e)
    (read : RowOutputInput → ℕ → Dig) (W coefficient reserve : ℕ) (AnswerOk : TargetReply → Prop) :
    let T := installed
    let ctx := regs.numeric
    let request : Request := .inr q
    let childReq : Request := .inl (wire.leaf i (regs.ordinal, ctx.place))
    let tag := arithmeticKind P wire e limit cap hcap owner howner n
    let args := T.par ((request, projectHistory a waiting), a)
    let proc := T.proc tag
    let budget := arithmeticFuel (eq := eq) e request ctx coefficient + reserve
    let remaining := 256 * ctx.spaceClock + reserve
    T.kind request = some tag →
    args.2 = some regs → ctx.node = some n → n.val.leaf? = some i →
    2 * Nat.card T.κ + 4 ≤ coefficient →
    (ef (includeFrame (request, none))).length ≤ W →
    (es s).length ≤ W → factor * budget ≤ W →
    AnswerOk (answer (wire.encodeDigit (read i ctx.place))) →
    (∀ z, proc.Saves args z childReq →
      Calls body ef es a W (includeFrame ((request, some ⟨tag, z⟩) : T.Frame) :: waiting)
        ((child q (childReq, none), none), s) (factor * remaining)
        (answer (wire.encodeDigit (read i ctx.place)), s) AnswerOk) →
    Calls body ef es a W waiting ((includeFrame (request, none), none), s) (factor * budget)
      (answer (wire.encodeDigit (ctx.dig read)), s) AnswerOk := by
  intro T ctx request childReq tag args proc budget remaining selected active node leaf enough
    entryRoom stateRoom budgetRoom accepted callback
  let reply := wire.encodeDigit (read i ctx.place)
  let oracle : Request → S → B × S := fun _ state => (reply, state)
  let leafProc := leafController (ep := ep) wire e n i
  have identified : proc = leafProc.raw := by
    change numericController wire e n = _
    simp only [numericController, leaf, leafProc]
  have argsEq : activeContext e args = (true, ctx) := by
    simp only [activeContext, active, Option.isSome_some, Option.elim_some, ctx]
  have script : (leafProc.script args).run oracle s = (reply, s) := by
    dsimp only [leafProc, leafController]
    simp only [Proc.run_guard, argsEq, node, decide_true, Bool.and_true, ↓reduceIte,
      Proc.run_ask, oracle]
  have run : proc.RunsTo args oracle (proc.start args, none) s (reply, s) := by
    rw [identified]
    exact script ▸ leafProc.runsTo_raw args oracle s
  have value : ctx.dig read = read i ctx.place := by
    have ran := NumCtx.run_leaf (fun i j (state : S) => (read i j, state))
      (c := ⟨n.val, ctx.place, ctx.outer⟩) leaf s
    rw [NumCtx.run_eq_dig read (fun _ _ => rfl)] at ran
    simpa only [ScheduleContext.dig, node, Option.elim_some] using congrArg Prod.fst ran
  rw [value]
  have shape (z : proc.Z) (r : Request) (saved : proc.Saves args z r) :
      r = childReq ∧ (proc.enc z).length = 0 := by
    revert z
    rw [identified]
    intro z saved
    constructor
    · change (if _ then r = _ else False) at saved
      simpa only [argsEq, node, decide_true, Bool.and_true, ↓reduceIte, active,
        Option.elim_some, childReq, ctx] using saved
    · rfl
  have paid (z : proc.Z) (empty : (proc.enc z).length = 0) :
      (T.encFrame (request, some ⟨tag, z⟩)).length + 1 + remaining ≤ budget := by
    let _ := T.finite
    have tagRoom := length_encFinite_lt (α := T.κ) tag
    have positive : 0 < ctx.rank := by rw [ScheduleContext.rank_of_node node]; omega
    have rankRoom := Nat.le_mul_of_pos_right coefficient positive
    rw [T.length_encFrame_some]
    change 2 * (er request).length + 2 * (encFinite T.κ tag).length +
      (proc.enc z).length + 3 + 1 + remaining ≤ budget
    rw [empty]
    dsimp only [budget, arithmeticFuel, remaining]
    omega
  refine calls_arithmetic_controller P wire e limit cap hcap owner howner body includeFrame
    child projectHistory answer a waiting q (step a q waiting) selected run entryRoom stateRoom
    budgetRoom accepted ?_
  intro z r saved
  obtain ⟨rfl, empty⟩ := shape z r saved
  have bill := Nat.mul_le_mul_left factor (paid z empty)
  rw [Nat.mul_add] at bill
  have delimiter := charge_delimiter P wire e limit cap hcap owner howner includeFrame
    factor charge positive ((request, some ⟨tag, z⟩) : T.Frame)
  have fee := (Nat.add_le_add_right delimiter (factor * remaining)).trans
    bill
  exact ⟨rfl, _, fee, callback z saved⟩


/-- Evaluate a relative numeric schedule through a frame translation that preserves
numeric steps and operand scope. The host supplies the calls at arithmetic leaves. -/
theorem arithmetic_calls_map
    (operandFrame : ∀ q r,
      child q ((.inr (.inr r), none) : (installed).Frame) = includeFrame (.inr (.inr r), none))
    (push : ∀ a q waiting (z : Option (Σ k, ((installed).proc k).Z)),
      ∃ saved, projectHistory a (includeFrame (.inr q, z) :: waiting) =
        (.inr q, saved) :: projectHistory a waiting) :
    let T := installed
    let tag := arithmeticKind P wire e limit cap hcap owner howner
    ∃ coefficient : ℕ, ∀ (a : α) (s : S) (ordinal : ℕ) (read : RowOutputInput → ℕ → Dig)
      (W reserve : ℕ) (AnswerOk : TargetReply → Prop)
      (Stable : Operand → List Frame → e.ScheduleContext → Prop),
      (es s).length ≤ W → (∀ d, AnswerOk (answer (wire.encodeDigit d))) →
      (∀ q waiting ctx n z r,
        let next := ctx.step (ctx.resolveTagged r)
        next.Legal ctx.cap (gapBound e) → Stable q waiting ctx →
        Stable (.inr r) (includeFrame ((.inr q, some ⟨tag n, z⟩) : T.Frame) :: waiting) next) →
      (∀ q waiting ctx n i,
        let request : Request := .inr q
        let lower : Request := .inl (wire.leaf i (ordinal, ctx.place))
        let args := T.par ((request, projectHistory a waiting), a)
        args.2 = some (⟨ctx, ordinal⟩ : RowOutputRegisters e) →
        ctx.Legal ctx.cap (gapBound e) → ctx.node = some n → n.val.leaf? = some i →
        factor * (arithmeticFuel (eq := eq) e request ctx coefficient + reserve) ≤ W →
        Stable q waiting ctx →
        ∀ z, (T.proc (tag n)).Saves args z lower →
          Calls body ef es a W (includeFrame ((request, some ⟨tag n, z⟩) : T.Frame) :: waiting)
            ((child q (lower, none), none), s) (factor * (256 * ctx.spaceClock + reserve))
            (answer (wire.encodeDigit (read i ctx.place)), s) AnswerOk) →
      ∀ q waiting ctx n,
        let request : Request := .inr q
        let budget := factor * (arithmeticFuel (eq := eq) e request ctx coefficient + reserve)
        T.kind request = some (tag n) →
        (T.par ((request, projectHistory a waiting), a)).2 =
          some (⟨ctx, ordinal⟩ : RowOutputRegisters e) →
        ctx.Legal ctx.cap (gapBound e) → ctx.node = some n → budget ≤ W → Stable q waiting ctx →
        Calls body ef es a W waiting ((includeFrame (request, none), none), s)
          budget (answer (wire.encodeDigit (ctx.dig read)), s) AnswerOk := by
  intro T tag
  classical
  let _ := Fintype.ofFinite e.ScheduledNode
  let allowance (n : e.ScheduledNode) :=
    n.val.slack + 512 * n.val.gap + 4 * Nat.card e.ScheduledNode + 16 + 2 * Nat.card T.κ + 8
  let coefficient := Finset.univ.sup allowance
  have large (n : e.ScheduledNode) : allowance n ≤ coefficient :=
    Finset.le_sup (Finset.mem_univ _)
  refine ⟨coefficient, ?_⟩
  intro a s ordinal read W reserve AnswerOk Stable stateRoom encoded keeps leaf
  have entryRoom (q : Operand) (ctx : e.ScheduleContext)
      (room : factor * (arithmeticFuel (eq := eq) e (.inr q) ctx coefficient + reserve) ≤ W) :
      (ef (includeFrame ((.inr q, none) : T.Frame))).length ≤ W := by
    have bound : (T.encFrame (.inr q, none)).length ≤
        arithmeticFuel (eq := eq) e (.inr q) ctx coefficient + reserve := by
      change (encPair er (encOption T.encZ) (.inr q, none)).length ≤ _
      simp only [length_encPair, encOption_none, List.length_nil, arithmeticFuel]
      omega
    exact (charge ((.inr q, none) : T.Frame)).trans
      ((Nat.mul_le_mul_left factor bound).trans room)
  intro q waiting ctx n
  generalize measured : ctx.rank = rank
  induction rank using Nat.strong_induction_on generalizing q waiting ctx n with
  | ind rank ih =>
    intro request budget selected configured legal node room stable
    cases kind : n.val.leaf? with
    | some i =>
      have enough : 2 * Nat.card T.κ + 4 ≤ coefficient := by
        have h := large n
        dsimp only [allowance] at h
        omega
      exact leaf_calls_map P wire e limit cap hcap owner howner body includeFrame
        child projectHistory answer factor step charge positive a waiting q s n i ⟨ctx, ordinal⟩
        read W coefficient reserve AnswerOk
        selected configured node kind enough (entryRoom q ctx room) stateRoom room (encoded _)
        (leaf q waiting ctx n i configured legal node kind room stable)
    | none =>
      refine internal_calls_map P wire e limit cap hcap owner howner body includeFrame
        child projectHistory answer factor step charge positive a waiting q s n ⟨ctx, ordinal⟩
        read W coefficient reserve AnswerOk
        selected configured node legal kind (large n) (entryRoom q ctx room) stateRoom room
        (encoded _) ?_
      intro z r _ next nextLegal drop destination fits
      let suspended : T.Frame := (request, some ⟨tag n, z⟩)
      obtain ⟨localState, history⟩ := push a q waiting suspended.2
      have resolved := congrArg Prod.snd
        (operand_parameters P wire e limit cap hcap owner howner (projectHistory a waiting) a q
          localState r configured)
      rw [ScheduleContext.stepTagged_of_legal nextLegal] at resolved
      have childConfig :
          (T.par ((.inr (.inr r), projectHistory a (includeFrame suspended :: waiting)), a)).2 =
            some (⟨next, ordinal⟩ : RowOutputRegisters e) := by
        rw [show suspended = (.inr q, suspended.2) from rfl, history]
        exact resolved
      rw [operandFrame q r]
      cases r with
      | none =>
        have idle := operand_kind P wire e limit cap hcap owner howner
          (none : Option e.RelativeOperandCall)
        have idleValue : next.dig read = zeroDig := by
          simp only [ScheduleContext.dig, destination, Option.map_none, Option.elim_none]
        have returned := step a (.inr none) (includeFrame suspended :: waiting) none none s
        dsimp only at returned
        rw [(installed).body_leaf_of_kind idle] at returned
        rw [idleValue]
        exact (Calls.ret returned (entryRoom (.inr none) next fits) stateRoom
          (encoded _)).weaken_budget (Nat.zero_le _)
      | some r =>
        have kind := operand_kind P wire e limit cap hcap owner howner (some r)
        exact ih next.rank (drop.trans_eq measured) (.inr (some r))
          (includeFrame suspended :: waiting) next r.node rfl kind childConfig
          (nextLegal.1.symm ▸ nextLegal) destination fits
          (keeps q waiting ctx n z (some r) nextLegal stable)

end Transport

/-- The lower host calls that provide the input digits for one relative schedule. -/
def LeafCalls (a : α) (s : S) (ordinal : ℕ) (read : RowOutputInput → ℕ → Dig)
    (W reserve coefficient : ℕ) (AnswerOk : B → Prop) (Stable : List (installed).Frame → Prop) :
    Prop :=
  let T := installed
  let tag := arithmeticKind P wire e limit cap hcap owner howner
  ∀ q waiting ctx n i,
    let request : Request := .inr q
    let child : Request := .inl (wire.leaf i (ordinal, ctx.place))
    let args := T.par ((request, waiting), a)
    args.2 = some (⟨ctx, ordinal⟩ : RowOutputRegisters e) →
    ctx.Legal ctx.cap (gapBound e) → ctx.node = some n → n.val.leaf? = some i →
    arithmeticFuel (eq := eq) e request ctx coefficient + reserve ≤ W → Stable waiting →
    ∀ z, (T.proc (tag n)).Saves args z child →
      Calls T.body T.encFrame es a W ((request, some ⟨tag n, z⟩) :: waiting)
        (((child, none), none), s) (256 * ctx.spaceClock + reserve)
        (wire.encodeDigit (read i ctx.place), s) AnswerOk

/-- Evaluate the relative arithmetic above an installed port read. Only the
lower host calls at arithmetic leaves require certificates from the caller. -/
theorem arithmetic_calls :
    let T := installed
    let tag := arithmeticKind P wire e limit cap hcap owner howner
    ∃ coefficient : ℕ, ∀ (a : α) (s : S) (ordinal : ℕ) (read : RowOutputInput → ℕ → Dig)
      (W reserve : ℕ) (AnswerOk : B → Prop) (Stable : List T.Frame → Prop),
      (es s).length ≤ W → (∀ d, AnswerOk (wire.encodeDigit d)) →
      (∀ q waiting n z, Stable waiting → Stable ((.inr q, some ⟨tag n, z⟩) :: waiting)) →
      LeafCalls P wire e limit cap hcap owner howner a s ordinal read W reserve coefficient
        AnswerOk Stable →
      ∀ q waiting ctx n,
        let request : Request := .inr q
        let budget := arithmeticFuel (eq := eq) e request ctx coefficient + reserve
        T.kind request = some (tag n) →
        (T.par ((request, waiting), a)).2 = some (⟨ctx, ordinal⟩ : RowOutputRegisters e) →
        ctx.Legal ctx.cap (gapBound e) → ctx.node = some n → budget ≤ W → Stable waiting →
        Calls T.body T.encFrame es a W waiting (((request, none), none), s)
          budget (wire.encodeDigit (ctx.dig read), s) AnswerOk := by
  intro T tag
  have step (a : α) (q : Operand) (waiting : List T.Frame)
      (z : Option (Σ k, (T.proc k).Z)) (b : Option B) (s : S) :
      T.body (((((.inr q, z), b.map id), waiting), s), a) =
        (T.body (((((.inr q, z), b), waiting), s), a)).map
          (Sum.map (Prod.map id id) id) id := by
    rw [Option.map_id, id_eq]
    obtain ⟨step, live⟩ := T.body (((((.inr q, z), b), waiting), s), a)
    cases step <;> rfl
  have charge (f : T.Frame) : (T.encFrame (id f)).length ≤ 1 * (T.encFrame f).length := by
    rw [id_eq, Nat.one_mul]
  obtain ⟨coefficient, run⟩ := arithmetic_calls_map P wire e limit cap hcap owner howner T.body
    (id : T.Frame → T.Frame) (fun _ => id) (fun _ => (id : List T.Frame → List T.Frame))
    (id : B → B) 1 step charge Nat.one_pos (fun _ _ => rfl)
    (fun _ _ _ z => ⟨z, rfl⟩)
  refine ⟨coefficient, ?_⟩
  intro a s ordinal read W reserve AnswerOk Stable live ok keeps leaf
  have mapped := run a s ordinal read W reserve AnswerOk (fun _ waiting _ => Stable waiting)
    live ok (fun q waiting _ n z _ _ => keeps q waiting n z)
  have lifted := mapped (by simpa only [id_eq, Nat.one_mul, LeafCalls] using leaf)
  simpa only [id_eq, Nat.one_mul] using lifted

/-- The guarded reader at a recovered port normalizes its start node and sends
only the guard and that finite start request. -/
theorem configured_read_runsTo (a : α) (waiting : List (installed).Frame) (s : S)
    (original : NumericEntry e) (digit : Dig) (accepted : Bool) (guardReply : B)
    (found : owner (ScopedSchedule.hostWaiting P wire.idle waiting, a) = some original)
    (room : original.position.place + e.height * gapBound e ≤ cap a)
    (guardReply_eq : wire.decodeRead guardReply = some (.inl accepted)) :
    let T := installed
    let n := entryNode original
    let request : Request := .inl wire.read
    let proc := T.proc readerKind
    let args := T.par ((request, waiting), a)
    let oracle : Request → S → B × S :=
      fun q live => (q.elim (fun _ => guardReply) (fun _ => wire.encodeDigit digit), live)
    let result : Bool ⊕ Dig := if accepted then
      .inr (if original.position.ordinal < limit then digit else zeroDig)
      else .inl false
    readEntry e args = some ⟨some n, original.position⟩ ∧
      proc.RunsTo args oracle (proc.start args, none) s (wire.encodeRead result, s) := by
  intro T n request proc args oracle result
  have configured := read_parameters P wire e limit cap hcap owner howner waiting a original found
  let normalized : NumericEntry e := ⟨some n, original.position⟩
  have input : readEntry e args = some normalized := by
    change (T.par ((.inl wire.read, waiting), a)).2.map _ = _
    rw [configured, replayNumeric_nil_of_room _ _ room]
    rfl
  let narrow : Unit ⊕ e.ScheduledNode → S → (Bool ⊕ OrdinalStack.Reply K) × S :=
    fun q live =>
      (q.elim (fun _ => .inl accepted) (fun _ => .inr (.inr (.inr (.inr digit)))), live)
  have run := read_runsTo P wire e limit cap hcap owner howner waiting a s accepted oracle narrow
    (fun _ => digit) (by
      rintro (check | _) _
      · cases check
        exact ⟨guardReply_eq, rfl⟩
      · exact ⟨wire.decodeRead_encodeDigit digit, rfl⟩)
    (fun _ => rfl) (fun _ _ _ _ => rfl)
  change proc.RunsTo args oracle (proc.start args, none) s
    (wire.encodeRead (if accepted then (readEntry e args).elim (.inl false) (fun p =>
      .inr (if p.position.ordinal < limit then digit else zeroDig)) else .inl false), s) at run
  rw [input] at run
  exact ⟨input, run⟩

/-- A configured guarded reader runs the relative arithmetic from its replayed
port and place. Only the guard and lower host leaves are supplied by the caller. -/
theorem configured_calls :
    let T := installed
    let tag := arithmeticKind P wire e limit cap hcap owner howner
    ∃ coefficient : ℕ, ∀ (a : α) (waiting : List T.Frame) (s : S)
      (original : NumericEntry e) (read : RowOutputInput → ℕ → Dig)
      (accepted : Bool) (guardReply : B) (W reserve : ℕ) (AnswerOk : B → Prop)
      (Stable : List T.Frame → Prop),
      let n := entryNode original
      let root := replayNumeric (cap a) original []
      let ctx := root.numeric
      let request : Request := .inl wire.read
      let reader := readerKind
      let args := T.par ((request, waiting), a)
      let proc := T.proc reader
      let start : Request := .inr (.inl n)
      let frame (z : proc.Z) : T.Frame := (request, some ⟨reader, z⟩)
      let charge := 2 * (er request).length + 2 * Nat.card T.κ + 5
      let numericBudget := arithmeticFuel (eq := eq) e start ctx coefficient + reserve
      let digit := ctx.dig read
      let result : Bool ⊕ Dig := if accepted then
        .inr (if original.position.ordinal < limit then digit else zeroDig)
        else .inl false
      owner (ScopedSchedule.hostWaiting P wire.idle waiting, a) = some original →
      original.position.place + e.height * gapBound e ≤ cap a →
      charge ≤ W → numericBudget ≤ W → (es s).length ≤ W →
      wire.decodeRead guardReply = some (.inl accepted) →
      AnswerOk (wire.encodeRead result) → (∀ d, AnswerOk (wire.encodeDigit d)) →
      (∀ z, proc.Saves args z (.inl wire.guard) →
        Calls T.body T.encFrame es a W (frame z :: waiting)
          (((.inl wire.guard, none), none), s) 0 (guardReply, s) AnswerOk) →
      (∀ z, proc.Saves args z start → Stable (frame z :: waiting)) →
      (∀ q waiting n z, Stable waiting → Stable ((.inr q, some ⟨tag n, z⟩) :: waiting)) →
      LeafCalls P wire e limit cap hcap owner howner a s original.position.ordinal read
        W reserve coefficient AnswerOk Stable →
      Calls T.body T.encFrame es a W waiting (((request, none), none), s)
        (charge + numericBudget) (wire.encodeRead result, s) AnswerOk := by
  intro T tag
  obtain ⟨coefficient, arithmetic⟩ := arithmetic_calls P wire e limit cap hcap owner howner
  refine ⟨coefficient, ?_⟩
  intro a waiting s original read accepted guardReply W reserve AnswerOk Stable n root ctx request
    reader args proc start frame charge numericBudget digit result found capRoom frameRoom
    numericRoom stateRoom codecGuard valid validDigit guard ready stable leaves
  have legal : ctx.Legal ctx.cap (gapBound e) := by
    change (replayNumeric (cap a) original []).numeric.Legal
      (replayNumeric (cap a) original []).numeric.cap (gapBound e)
    rw [replayNumeric_nil_of_room _ _ capRoom]
    exact ScheduleContext.entry_legal n capRoom
  have ordinal : root.ordinal = original.position.ordinal := by
    change (replayNumeric (cap a) original []).ordinal = _
    rw [replayNumeric_nil_of_room _ _ capRoom]
  have registers : root = ⟨ctx, original.position.ordinal⟩ :=
    congrArg (RowOutputRegisters.mk ctx) ordinal
  have node : ctx.node = some n := by
    change (replayNumeric (cap a) original []).numeric.node = some n
    rw [replayNumeric_nil_of_room _ _ capRoom]
  let oracle : Request → S → B × S :=
    fun q live => (q.elim (fun _ => guardReply) (fun _ => wire.encodeDigit digit), live)
  obtain ⟨input, run⟩ := configured_read_runsTo P wire e limit cap hcap owner howner a waiting
    s original digit accepted guardReply found capRoom codecGuard
  refine read_calls P wire e limit cap hcap owner howner a waiting s oracle
    (wire.encodeRead result) W numericBudget AnswerOk run frameRoom stateRoom valid ?_
  intro z candidate q saved hinput routed
  have same := Option.some.inj (hinput.symm.trans input)
  subst candidate
  rcases routed with rfl | ⟨_, rfl⟩
  · exact ⟨rfl, (guard z saved).weaken_budget (Nat.zero_le _)⟩
  · have params := congrArg Prod.snd
      (start_parameters P wire e limit cap hcap owner howner waiting a (frame z).2 original found)
    have enough : (T.par ((start, frame z :: waiting), a)).2 =
        some ⟨ctx, original.position.ordinal⟩ :=
      params.trans (congrArg some registers)
    have selected := start_kind P wire e limit cap hcap owner howner n
    exact ⟨rfl, arithmetic a s original.position.ordinal read W reserve AnswerOk Stable stateRoom
      validDigit stable leaves (.inl n) (frame z :: waiting) ctx n selected enough legal node
      numericRoom (ready z saved)⟩

end Certificates

end PortSchedule

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack
