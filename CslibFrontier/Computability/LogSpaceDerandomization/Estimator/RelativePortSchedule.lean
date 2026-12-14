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
  let _ := T.finite
  have entryRoom : (T.encFrame (request, none)).length ≤ W := by
    change (encPair er (encOption T.encZ) (request, none)).length ≤ W
    simp only [length_encPair, encOption_none, List.length_nil]
    dsimp only [charge] at room
    omega
  have saveRoom (z : proc.Z) (q : Request) (saved : proc.Saves args z q) :
      (T.encFrame (frame z)).length + 1 ≤ charge := by
    obtain ⟨_, _, _, size⟩ := read_saves P wire e limit cap hcap owner howner waiting a saved
    have kindSize := length_encFinite_lt (α := T.κ) readerKind
    change (proc.enc z).length ≤ 1 at size
    dsimp only [frame, charge]
    rw [T.length_encFrame_some]
    change 2 * (er request).length + 2 * (encFinite T.κ readerKind).length +
      (proc.enc z).length + 3 + 1 ≤ _
    omega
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

end Certificates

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
          (proc.enc z).length + 2 * (encRelativeScheduledRequest e r).length +
            256 * child.spaceClock ≤
              256 * regs.numeric.spaceClock + n.val.slack + 512 * n.val.gap +
                4 * Nat.card e.ScheduledNode + 16 := by
  intro proc z q saved
  change ∃ r, (ScheduleContext.guardedRelativeProc n).Saves (true, regs.numeric) z r ∧
    q = .inr (.inr r) at saved
  obtain ⟨r, hs, rfl⟩ := saved
  refine ⟨r, rfl, ?_⟩
  exact ScheduleContext.relativeProc_saved_spaceClock legal node
    ((ScheduleContext.guardedRelativeProc_saves_iff.mp hs).2.2)

end PortSchedule

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack
