/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CanonicalReplay
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.IdealReader
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.NativeScoredContour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoredTerminalEvaluator
-- The exposure's source is read off the callback tag, whose chooser `routeCallback` hides.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The contour and scored routes unfold the private terminal evaluator steps.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TerminalEvaluator
-- The scored routes unfold the private scored evaluator steps.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoredTerminalEvaluator
-- The field contains the vertex set by the private `idealSetup` of the reads.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.IdealReader
-- The visits name the private reconstruction constants and operand-reader space proofs.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.UncappedPorts
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ContourCursor

/-!
# Contour runs of the scored stack over the ideal row machine

`ActiveTrail.nativeOperands_contour_graph_calls` runs a contour of the scored stack over the
native arithmetic stack, given value contracts for the stack's meaning `X` at the contour's
selector scans, child guards and exposure checks. This file discharges these contracts for the
retention bits `encodedKeep` of the reads built budget by budget (`idealReads`) and the exposure
test on the reads' streams `encodedStreams` and positions `encodedPos`, from the answers of the row
machine that `exposureReplies_ideal` describes.

The contracts are discharged at rows of the canonical form `Row.ofCall ⟨.ofTask τ, M, ofEnv σ,
port⟩`, under the machine's hypotheses of `exposureReplies_ideal` at those rows. Only the given
contour's root is assumed canonical: the roots of its paired children are canonical by
`SourceTour.replayPaired_canonical`, and the scanned owners by `TerminalFrame.replay_canonical`.
The rates are fixed by `idealReadRate`; the row ceiling and the exponent bound follow from the
bounds on the machine's scopes; the typed catalytic memory is part of the shared invariant; the
lower-budget descriptor visits and operand digits remain premises. The exposure test
`encodedExposed` is applied at every admitted canonical root that reaches an outer source,
whatever the kind of its task; nothing restricts it to correction rows, and none of the lemmas
used needs that restriction.

When the forward lookup answers paired midpoint requests by the contour's own recursive paired
row motion, at `concreteParams.k` rounds and the correction class, the lower-budget descriptor
visits are discharged too (`descriptorVisits_ideal`), by a strong induction on the clock through
`system_descriptorVisit_clamped_value`; only the operand digits remain, at every canonical row.

## Main results

* `ForwardTerminal.idealReadRate`: a read rate meeting the rate conditions of
  `exposureReplies_ideal`.
* `ForwardTerminal.encodedExposed`, `ForwardTerminal.encodedExposed_ofTask`: the exposure test
  computed from the reads, and its value at a row of a mathematical task.
* `PairedTimeLayerFamily.idealScored_contour_graph_calls`: positive-clock contours run on the
  scored stack over the native arithmetic stack, with the reads' retention bits, from a canonical
  root, when the machine answers the lower-budget visits and digits at the owners replayed from
  canonical roots.
* `PairedTimeLayerFamily.descriptorVisits_ideal`: with the paired motion as lookup, the machine's
  lower descriptor visits at canonical rows return the reads' endpoints.
* `PairedTimeLayerFamily.idealScored_contour_graph_calls_of_motion`: the contour runs with the
  paired motion as lookup, with only the operand digits at canonical rows left as premise.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib.Complexity Cslib.Probability Matrix.FourthRootHierarchyParams SourceTour
  ContributionStack

variable {α : Type} {enc : α ↪ List Bool}

/-- A read rate of the row machine that covers the clamped update overhead, the retention
expressions at the clamping exponent `r.c + 4 + r.margin` and the exposure precision
`r.precision + 24`. Twice this rate is a group rate for `exposureReplies_ideal`. -/
@[expose] noncomputable def idealReadRate (r : ReaderParams) (walk ηBits : ℕ) : ℕ :=
  max (clampedUpdateOverhead concreteParams.m walk r.N)
    (max (retentionExpressionRate concreteParams.m walk r.N (r.c + 4 + r.margin) ηBits)
      (r.precision + 24))

/-- The exposure test `retainedExposure` computed from the reads: at a row, it uses the retention
bits `encodedKeep` and the streams `encodedStreams` and positions `encodedPos` of the row's task,
budget and environment, at the cursor taken modulo `P`. A context without a row or with an
invalid stored frame exposes nothing. -/
@[expose] noncomputable def encodedExposed (F : PairedTimeLayerFamily enc) (a : α) (N P : ℕ)
    [Fact P.Prime] (p : EstimatorParams) (read : DescriptorRead concreteParams.m)
    (ζBits ηBits c margin : ℕ) (classify : RowAccessClass) (θ : ℝ) (bound precision : ℕ)
    {K : ℕ} (scope : Context concreteParams.m) (input : ℕ × Node K) : Bool :=
  match scope.row with
  | none => false
  | some r =>
    if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t then
      let τ : RowTask P concreteParams := r.task.toTask h.1 h.2
      let σ := toEnv P r.environment
      let x : ZMod P := input.1
      retainedExposure concreteParams.m p.walk concreteParams.K N r.query input.2 classify θ
        bound precision (encodedKeep F a N P p read ζBits ηBits c margin scope input.1)
        (encodedStreams F a N p read ζBits ηBits c margin τ r.query.budget σ x)
        (encodedPos F a N p ζBits ηBits c margin read τ r.query.budget σ x)
    else false

/-- At a row of a task `τ` in an environment `σ`, the exposure test computed from the reads is
`retainedExposure` with the reads' retention bits, streams and positions at the row's budget. -/
theorem encodedExposed_ofTask (F : PairedTimeLayerFamily enc) (a : α) (N P : ℕ)
    [Fact P.Prime] (p : EstimatorParams) (read : DescriptorRead concreteParams.m)
    (ζBits ηBits c margin : ℕ) (classify : RowAccessClass) (θ : ℝ) (bound precision : ℕ)
    (modulus roof : ℕ) (τ : RowTask P concreteParams) (σ : Environment P 3)
    (query : KeptVisitInput) (x : ℕ) {K : ℕ} (node : Node K) :
    let scope : Context concreteParams.m := ⟨modulus, roof, some ⟨.ofTask τ, ofEnv σ, query⟩⟩
    encodedExposed F a N P p read ζBits ηBits c margin classify θ bound precision scope
        (x, node) =
      retainedExposure concreteParams.m p.walk concreteParams.K N query node classify θ bound
        precision (encodedKeep F a N P p read ζBits ηBits c margin scope x)
        (encodedStreams F a N p read ζBits ηBits c margin τ query.budget σ x)
        (encodedPos F a N p ζBits ηBits c margin read τ query.budget σ x) := by
  have valid : (RowTaskData.ofTask τ).frame.source ≠ (RowTaskData.ofTask τ).frame.terminal ∧
      (RowTaskData.ofTask τ).frame.a ≤ (RowTaskData.ofTask τ).frame.t :=
    ⟨τ.frame.ne, τ.frame.usage_le⟩
  intro scope
  unfold encodedExposed
  dsimp only [scope]
  rw [dite_eq_left_of_eq_true (eq_true valid)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv]

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix Cslib.Probability Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
  Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal Matrix.FourthRootHierarchyParams
  Cslib.SignedDigitStream Cslib.StreamArithmetic NormalizedMoments Cslib.RowCompression
  SourceTour SourceTour.GuardedMotion.Stack SourceTour.GuardedMotion.Stack.ActiveTrail
  ContributionStack Turing.MultiTapeTM Cslib.Catalytic Cslib.Encoding

section Visits

variable {α : Type} {enc : α ↪ List Bool} {F : PairedTimeLayerFamily enc}
  {q : ReaderParams} {s : StartParams}

open Classical SourceTour SourceTour.GuardedMotion.Stack.ActiveTrail ContributionStack
  Turing.MultiTapeTM Cslib.Catalytic in
/-- **The machine's lower descriptor visits return the reads' endpoints.** For valid constants
and `concreteParams.k` correction rounds, let the forward stack's lookup answer paired midpoint
requests by motions that are, at the input, the recursive paired row motion
`terminalRecursivePairedRowMotion` with the reads' retention bits and the correction test
`encodedExposed` of the reads (at the correction class, the threshold `concreteParams.θ` and the
precision `q.precision`). Let the invariant keep the cursor in the field and the vertex memory
typed, and let the operand reader return the reads' port digits at every canonical row. Then at
every canonical row a non-exact descriptor visit with the identity endpoint map returns the
reads' endpoint `encodedEndpoint` with the reads' positions.

The proof is a strong induction on the clock. `system_descriptorVisit_clamped_value` reduces a
visit to the canonical lower rows that its terminal reads enter
(`Context.terminalRead_ofTask_eq_some`): their retention bits are the reads' by
`clampedRows_values_ideal`, whose lower visits are the induction hypothesis, and their
descriptor visits are the induction hypothesis or exact visits. At canonical rows the machine's
lookups agree with the reads' positions, by `recursiveMotion_left_eq_cappedPositionRead` at
correction rows and `candidateRow_position_eq_cappedPositionRead` elsewhere. The visited row's
clock bound, exponent and kind depth follow from the scope of the visit
(`Invocation.context_budget_le_initial`, `Invocation.context_exponent_le`,
`Invocation.context_kindBound`). -/
theorem descriptorVisits_ideal (hq : q.Valid) (hs : s.Valid concreteParams) (a : α)
    (widths : α → VertexWidths)
    (hw : ComputableInSpace widths enc encVertexWidths fun a => Nat.log2 (enc a).length)
    (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (enc a).length)
    (init : α → Context concreteParams.m)
    (hinit : ComputableInSpace init enc encContext fun a => Nat.log2 (enc a).length)
    (depth : ℕ) (hN : 0 < q.N) (hdepth : 20 + 8 * concreteParams.k ≤ depth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth concreteParams.k ≤ depth)
    {Spaced : Prop} (lookup : (Invocation concreteParams.m q.K × ℕ × VertexMemory) × α →
      Reply q.K × ℕ × VertexMemory)
    (hlookup : Spaced → ComputableInSpace lookup
      (encPair (encReadRegisters concreteParams.m q.K) enc)
      (encPair (encReply q.K) encState)
      fun x => (encReadRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length)
    (motions : α → PairedRowMotion concreteParams.m q.K)
    (fallback : (Invocation concreteParams.m q.K × ℕ × VertexMemory) × α →
      Reply q.K × ℕ × VertexMemory)
    (hread : lookup = readWithPairedMotion motions fallback)
    (rate readRate groupRate : ℕ) {limit : α → ℕ}
    (hlimit : ComputableInSpace limit enc encNat fun a => Nat.log2 (enc a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (enc a).length)
    {readValue : (Parameters concreteParams.m q.K × ℕ × VertexMemory) × α →
      Dig × ℕ × VertexMemory}
    (hvalue : Spaced → ComputableInSpace readValue
      (encPair (encOperandRegisters concreteParams.m q.K) enc)
      (encPair encDig encState)
      fun x => (encOperandRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length)
    {p : EstimatorParams} (hp : s.toParams (F.logSize a) = p)
    (hmodulus : (init a).modulus = F.modulus s a) (hroof : (init a).roof = p.roof)
    {B digitBits : ℕ} (hwidths : widths a = vertexWidths B digitBits)
    (hbits : F.modulus s a ≤ 2 ^ digitBits)
    (hrate : readRate + clampedUpdateOverhead concreteParams.m p.walk q.N ≤ groupRate)
    (hbackRate : groupRate ≤ 2 * readRate)
    (hretentionRate : retentionExpressionRate concreteParams.m p.walk q.N (q.c + 4 + q.margin)
      s.ηBits ≤ groupRate)
    (hgroupRate : groupRate ≤ rate) (hexponent : (init a).exponentAllowance ≤ limit a) :
    let P := F.modulus s a
    let read := F.idealReads q s a
    let capacity := concreteParams.K
    let b := q.c + 4 + q.margin
    let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
    let exposed := encodedExposed (K := q.K) F a q.N P p read s.ζBits s.ηBits q.c q.margin
      .correction concreteParams.θ b q.precision
    let resolve := keptSelect p.walk capacity q.N keep
    let accept (root : Context concreteParams.m) := exposedSourceGuard p concreteParams.k q.N root
      (scopedKeptOrdinal p.walk capacity q.N keep) (exposed root)
    let motion := terminalRecursivePairedRowMotion p concreteParams.k q.N depth F a resolve accept
      hN hdepth fun row => ⟨P, p.roof, some (Row.ofCall row)⟩
    let sys := systemWithNativeOperands
      (ForwardTerminal.system concreteParams.m p.walk capacity q.K q.N b s.ηBits
        concreteParams.k p enc F widths hw hwidth init hinit depth hN hdepth henv hgroup hkind
        lookup hlookup)
      F p.walk capacity q.N rate p.walk s.ζBits q.margin q.c b s.ηBits limit hlimit hlimitSize
      readValue hvalue
    motions a = motion →
    ∀ (A : sys.Meaning a),
    (∀ live : ℕ × VertexMemory, A.Inv live → live.1 < P ∧
      ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory) →
    (∀ (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P),
      let slack g := dyadicSlack (groups M) g
      let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
      let count g := descCount concreteParams.m p.walk q.N (slack g)
      let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P
        (ofEnv σ) x.val read.position
      ∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
        (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
        ∀ t ≤ groupRate * slack g, ∀ u ≤ t + 20,
        ∀ (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let operand := sys.par ((operandRoute t true u, stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs operand →
          operand.forward.context.row = some ⟨.ofTask τ, ofEnv σ, ⟨M, g, c⟩⟩ →
          operand.call = some ⟨signal, j, t⟩ →
          readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
            (slack g) P (ofEnv σ) x.val read u, live)) →
    ∀ (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P),
      let slack g := dyadicSlack (groups M) g
      let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
      let count g := descCount concreteParams.m p.walk q.N (slack g)
      let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P
        (ofEnv σ) x.val read.position
      ∀ g < groups M, ∀ j < count g, (DAt g j).kind ≠ .exact →
        ∀ (action : CandidateEndpointAction) (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let child := sys.par ((.inl (.inl (.visit (.inr j))), stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs child → child.forward.context.row = some ⟨.ofTask τ, ofEnv σ, ⟨M, g, j⟩⟩ →
          child.forward.action = action →
          (∀ v < P, child.forward.resolveEndpoint (init a) p concreteParams.k q.N v = some v) →
          let out := (endpoint g j).elim ((false, 0), live.2)
            (fun z => action.runNative (widths a) z live.2)
          A.value child live = (comparisonReply out.1, live.1, out.2) := by
  subst hp
  intro P read capacity b keep exposed resolve accept motion sys hmotion A hInv digits
  set p := s.toParams (F.logSize a)
  have : NeZero q.N := ⟨hN.ne'⟩
  obtain ⟨h0, hE, hb, -, -, Q, hQb, hQpos, hQ⟩ := idealSetup hq hs a
  have hdim : F.dim a ≤ P := by
    simpa [HierarchyBase.size, hierarchyBase] using h0
  have two : 2 ≤ P := (Fact.out : P.Prime).two_le
  have hagree (M d : ℕ) (hd : 0 < d) : read.Agrees Q q.c M d := (hQ M).2.mono hd
  -- The reads' endpoints are positions of the port system, hence in the field.
  have hend (D : Desc concreteParams.m) (τ : RowTask P concreteParams) (M d : ℕ) (hd : 0 < d)
      (σ : Environment P 3) (x : ZMod P) :
      D.encodedEndpoint F a p (.ofTask τ) q.N M d P (ofEnv σ) x.val read.position =
        (D.pos Q p τ M d σ x).map ZMod.val :=
    D.encodedEndpoint_eq_pos Q h0 hQb p τ σ x read.position (hagree M d hd).position le_top
      le_top
  have hendLt (D : Desc concreteParams.m) (τ : RowTask P concreteParams) (M d : ℕ) (hd : 0 < d)
      (σ : Environment P 3) (x : ZMod P) (z : ℕ)
      (h : D.encodedEndpoint F a p (.ofTask τ) q.N M d P (ofEnv σ) x.val read.position = some z) :
      z < P := by
    rw [hend D τ M d hd σ x] at h
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ZMod.val_lt y
  -- The motion keeps cursors in the field.
  have bounded : motion.CursorBelow P :=
    terminalRecursivePairedRowMotion_cursorBelow p concreteParams.k q.N resolve F a depth hN
      hdepth _ accept hdim fun _ => replayRoot_modulus_le concreteParams.k depth two le_rfl
  -- At correction rows, the motion reads the reads' positions.
  have hexposed (τ : RowTask P concreteParams) (σ : Environment P 3) (M port : ℕ) (x : ZMod P)
      (k : Node q.K) (_ : τ.kind.isCorrection = true)
      (_ : τ.kind.depth concreteParams.k ≤ depth) :
      exposed ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ (x.val, k) =
        retainedExposure concreteParams.m p.walk concreteParams.K q.N
          (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query k .correction concreteParams.θ
          (q.c + 4 + q.margin) q.precision
          (keep ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩ x.val)
          (encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ x)
          (encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x) := by
    refine (encodedExposed_ofTask F a q.N P p read s.ζBits s.ηBits q.c q.margin .correction
      concreteParams.θ b q.precision P p.roof τ σ (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query
      x.val k).trans ?_
    simp only [keep, Row.ofCall, encodedKeep_ofTask, ZMod.natCast_zmod_val]
    rfl
  have hmotionRead := recursiveMotion_left_eq_cappedPositionRead hq hs a depth hN hdepth exposed
    hexposed
  -- The candidate rows of stored calls, decoded with a default task off canonical calls.
  let decode (τ₀ : RowTask P concreteParams) (t : RowTaskData concreteParams.m) :
      RowTask P concreteParams :=
    if h : t.frame.source ≠ t.frame.terminal ∧ t.frame.a ≤ t.frame.t then t.toTask h.1 h.2
    else τ₀
  have decode_ofTask (τ₀ τ : RowTask P concreteParams) : decode τ₀ (.ofTask τ) = τ := by
    have valid : (RowTaskData.ofTask τ).frame.source ≠ (RowTaskData.ofTask τ).frame.terminal ∧
        (RowTaskData.ofTask τ).frame.a ≤ (RowTaskData.ofTask τ).frame.t :=
      ⟨τ.frame.ne, τ.frame.usage_le⟩
    simp only [decode]
    rw [dite_eq_left_of_eq_true (eq_true valid)]
    exact RowTaskData.toTask_ofTask τ
  let X (τ₀ : RowTask P concreteParams) (row : RowCallData concreteParams.m) (x : ℕ) :=
    encodedCandidateRow F a q.N p (decode τ₀ row.task) row.clock (toEnv P row.environment)
      (x : ZMod P) read.position fun _ _ => false
  let increment (τ₀ : RowTask P concreteParams) (row : RowCallData concreteParams.m) (x : ℕ) :=
    read.incrementDigits F a p (decode τ₀ row.task) q.N row.clock s.ζBits q.c q.margin
      (toEnv P row.environment) (x : ZMod P)
  let Y (τ₀ : RowTask P concreteParams) (row : RowCallData concreteParams.m) (x : ℕ) :=
    ClampedRowDigits.candidateRow (X τ₀ row x) capacity b s.ηBits row.clock (increment τ₀ row x)
  let position (τ₀ : RowTask P concreteParams) (row : RowCallData concreteParams.m) (x : ℕ) :=
    if row.clock = 0 then none else (Y τ₀ row x).pos (compatibleCapacity capacity
      (groups row.clock)) (groups row.clock) row.port
  let lookupAt (τ₀ : RowTask P concreteParams) (row : RowCallData concreteParams.m) (x : ℕ) :=
    if row.task.kind.isCorrection then ((motions a).left row x).map Prod.snd
    else (position τ₀ row x).map ZMod.val
  -- On canonical calls, the machine's lookup reads the port system's positions.
  have hlookupAgree (τ₀ : RowTask P concreteParams) (M d : ℕ) :
      Q.PositionReadAgrees M d depth (lookupAt τ₀) := by
    intro τ clock σ port z hd _
    have hd' : τ.kind.depth concreteParams.k ≤ depth := by exact_mod_cast hd
    rw [hQpos, ← cappedPositionRead_ofTask]
    by_cases hk : τ.kind.isCorrection = true
    · have h : ((motions a).left ⟨.ofTask τ, clock, ofEnv σ, port.val⟩ z.val).map Prod.snd =
          cappedPositionRead (P := P) F a q.N p s.ζBits s.ηBits q.c q.margin q.precision q.K read
            ⟨.ofTask τ, clock, ofEnv σ, port.val⟩ z.val := by
        rw [hmotion]
        exact hmotionRead τ clock σ port z hk hd'
      simpa only [lookupAt, RowTaskData.ofTask, hk, ↓reduceIte] using h
    · have hk' : τ.kind.isCorrection = false := Bool.eq_false_iff.mpr hk
      have h := candidateRow_position_eq_cappedPositionRead Q h0 hQb p q.precision q.K hk'
        (fun _ => (hQ _).1) hq.three_le hq.line hb rfl rfl hE read
        (fun j _ => hagree clock _ (dyadicSlack_pos _ j)) σ z port
      refine Eq.trans ?_ h
      have hk'' : (RowTaskData.ofTask τ).kind.isCorrection = false := hk'
      simp only [lookupAt, position, Y, X, increment, hk'', decode_ofTask, toEnv_ofEnv,
        ZMod.natCast_zmod_val, Bool.false_eq_true, ↓reduceIte]
      rfl
  -- At canonical rows within the depth bound, the machine's recursive visit is the reads'.
  have hvisit (τ₀ τ : RowTask P concreteParams) (M d : ℕ) (σ : Environment P 3) (hd : 0 < d)
      (D : Desc concreteParams.m) (hk : D.kind ≠ .exact) (x : ZMod P)
      (hdτ : τ.kind.depth concreteParams.k ≤ depth) :
      D.recursiveVisit p (.ofTask τ) concreteParams.k q.N M d P (ofEnv σ) (lookupAt τ₀) x.val =
        D.encodedEndpoint F a p (.ofTask τ) q.N M d P (ofEnv σ) x.val read.position := by
    rw [hend D τ M d hd σ x]
    have h := D.encodedEndpoint_eq_pos Q h0 hQb p τ σ x (lookupAt τ₀) (hlookupAgree τ₀ M d)
      (by exact_mod_cast hdepth) (by exact_mod_cast hdτ)
    unfold Desc.encodedEndpoint at h
    rwa [ite_eq_right_of_eq_false _ _ (eq_false hk)] at h
  have hbelow (live : ℕ × VertexMemory) (hl : A.Inv live) : live.1 < (init a).modulus :=
    hmodulus ▸ (hInv live hl).1
  have hbound (sub : RowCallData concreteParams.m) (x : ℕ) (t : Fin q.K) (y : ℕ)
      (hx : x < (init a).modulus) (h : (motions a).left sub x = some (t, y)) :
      y < (init a).modulus := by
    rw [hmotion] at h
    rw [hmodulus] at hx ⊢
    exact PairedRowMotion.left_cursor_lt bounded h hx
  let supplied := exactOrRecursive F q.N q.c (floorOrSupplied b s.ηBits readValue)
  have operandSpace (spaced : Spaced) := readOperands_inSpace q.N p.walk s.ζBits q.margin rate
    limit hlimit hlimitSize supplied (exactOrRecursive_inSpace F q.N q.c _
      (floorOrSupplied_inSpace b s.ηBits readValue (hvalue spaced)))
  let Good (row : RowCallData concreteParams.m) : Prop :=
    (∃ (τ : RowTask P concreteParams) (σ : Environment P 3),
      row = ⟨.ofTask τ, row.clock, ofEnv σ, row.port⟩) ∧ row.port < q.N ∧
      row.task.kind.depth concreteParams.k ≤ depth
  -- With the identity endpoint map, an observed endpoint of the reads is its plain action.
  have hconv (D : Desc concreteParams.m) (τ : RowTask P concreteParams) (M d : ℕ) (hd : 0 < d)
      (σ : Environment P 3) (x : ZMod P) (live : ℕ × VertexMemory)
      (action : CandidateEndpointAction) (resolve : ℕ → Option ℕ)
      (hres : ∀ v < P, resolve v = some v) :
      let e := D.encodedEndpoint F a p (.ofTask τ) q.N M d P (ofEnv σ) x.val read.position
      let out := e.elim ((false, 0), live.2) (fun z => action.runNative (widths a) z live.2)
      observedCandidate (widths a) id action resolve live e = (out.1, live.1, out.2) := by
    intro e out
    cases he : e with
    | none => simp [observedCandidate, out, he]
    | some z =>
      have hz := hendLt D τ M d hd σ x z he
      simp [observedCandidate, out, he, hres z hz]
  have core : ∀ M (τ : RowTask P concreteParams) (σ : Environment P 3) (g j : ℕ),
      g < groups M →
      (Desc.ofNat concreteParams.m q.N (dyadicSlack (groups M) g) j).kind ≠ .exact →
      ∀ (stack : List sys.Frame) (live : ℕ × VertexMemory),
        let child := sys.par ((.inl (.inl (.visit (.inr j))), stack), a)
        A.Inv live → A.Occurs child →
        child.forward.context.row = some ⟨.ofTask τ, ofEnv σ, ⟨M, g, j⟩⟩ →
        let out := observedCandidate (widths a) id child.forward.action
          (child.forward.resolveEndpoint (init a) p concreteParams.k q.N) live
          ((Desc.ofNat concreteParams.m q.N (dyadicSlack (groups M) g) j).encodedEndpoint F a p
            (.ofTask τ) q.N M (dyadicSlack (groups M) g) P (ofEnv σ) live.1 read.position)
        A.value child live = (comparisonReply out.1, out.2) := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
    intro τ σ g j hg hk stack live child hl ho hrow out
    obtain ⟨κ, hκ⟩ : ∃ κ, DescriptorTerminal.kindAt concreteParams.m j = some κ := by
      cases h : DescriptorTerminal.kindAt concreteParams.m j with
      | none => exact absurd ((DescriptorTerminal.kindAt_eq_none_iff _ q.N _ j).1 h) hk
      | some κ => exact ⟨κ, rfl⟩
    have hdτ : τ.kind.depth concreteParams.k ≤ depth :=
      Invocation.context_kindBound p concreteParams.k init _ a hdepth (hkind a) hrow
    have hlt : live.1 < P := (hInv live hl).1
    have hmodc : child.forward.context.modulus = P :=
      (Context.constants_reconstruct p concreteParams.k q.N init a
        (.visit (.inr j) : ForwardTerminal.Request q.K)
        (stack.filterMap (projectFrame (ForwardTerminal.system concreteParams.m p.walk capacity
          q.K q.N b s.ηBits concreteParams.k p enc F widths hw hwidth init hinit depth hN hdepth
          henv hgroup hkind lookup hlookup) p.walk capacity q.N rate))).1.trans hmodulus
    -- The lower rows below the slack: their retention bits are the reads'.
    have below (sub : RowCallData concreteParams.m) (hsub : Good sub)
        (hclock : sub.clock + dyadicSlack (groups M) g ≤ M) (live' : ℕ × VertexMemory)
        (hl' : A.Inv live') :
        ∃ (τ' : RowTask P concreteParams) (σ' : Environment P 3),
          sub = ⟨.ofTask τ', sub.clock, ofEnv σ', sub.port⟩ ∧ sub.clock < M ∧
          (∀ g'' < groups sub.clock, ∀ j'' < descCount concreteParams.m p.walk q.N
            (dyadicSlack (groups sub.clock) g''),
            (Desc.ofNat concreteParams.m q.N (dyadicSlack (groups sub.clock) g'') j'').kind ≠
              .exact →
            ∀ (action : CandidateEndpointAction) (stack'' : List sys.Frame)
              (live'' : ℕ × VertexMemory),
              let child'' := sys.par ((.inl (.inl (.visit (.inr j''))), stack''), a)
              A.Inv live'' → live''.1 = (live'.1 : ZMod P).val →
              A.Occurs child'' →
              child''.forward.context.row = some ⟨.ofTask τ', ofEnv σ', ⟨sub.clock, g'', j''⟩⟩ →
              child''.forward.action = action →
              (∀ v < P, child''.forward.resolveEndpoint (init a) p concreteParams.k q.N v =
                some v) →
              let out := ((Desc.ofNat concreteParams.m q.N (dyadicSlack (groups sub.clock) g'')
                j'').encodedEndpoint F a p (.ofTask τ') q.N sub.clock
                (dyadicSlack (groups sub.clock) g'') P (ofEnv σ') (live'.1 : ZMod P).val
                read.position).elim ((false, 0), live''.2)
                (fun z => action.runNative (widths a) z live''.2)
              A.value child'' live'' = (comparisonReply out.1, live''.1, out.2)) := by
      obtain ⟨⟨τ', σ', hcanon⟩, -, -⟩ := hsub
      have hM : sub.clock < M := by
        have := dyadicSlack_pos (groups M) g
        omega
      refine ⟨τ', σ', hcanon, hM, ?_⟩
      intro g'' hg'' j'' _ hk'' action stack'' live'' child'' hl'' hx'' ho'' hrow'' ha'' hres''
      have h := ih sub.clock hM τ' σ' g'' j'' hg'' hk'' stack'' live'' hl'' ho'' hrow''
      rw [hx''] at h
      rw [hconv _ τ' sub.clock _ (dyadicSlack_pos _ g'') σ' (live'.1 : ZMod P) live''
        child''.forward.action _ hres''] at h
      rw [← ha'']
      exact h
    have hkeep (sub : RowCallData concreteParams.m) (live' : ℕ × VertexMemory) (hsub : Good sub)
        (hclock : sub.clock + dyadicSlack (groups M) g ≤ M) (hl' : A.Inv live')
        (_ : 0 < sub.clock) (g' : ℕ) (hg' : g' < groups sub.clock) (k' : ℕ)
        (hk' : k' < descriptorCandidateCount concreteParams.m p.walk capacity q.N
          (groups sub.clock) g') (stack' : List sys.Frame) :
        let child' := sys.par ((.inl (.inl (.kept (.inl (some k')))), stack'), a)
        A.Occurs child' →
        child'.forward.context.row = some {Row.ofCall sub with query := ⟨sub.clock, g', k'⟩} →
        A.value child' live' = (.inl (.inr (.inr ((Y τ sub live'.1).keep g' k'))), live') := by
      intro child' ho' hrow'
      obtain ⟨τ', σ', hcanon, hM, visits⟩ := below sub hsub hclock live' hl'
      have hlt' := (hInv live' hl').1
      have hx' : (live'.1 : ZMod P).val = live'.1 := ZMod.val_cast_of_lt hlt'
      have budget : child'.forward.context.rowBudget ≤ (init a).rowBudget :=
        Invocation.context_budget_le_initial p concreteParams.k init _ a
      rw [Context.rowBudget_eq hrow'] at budget
      have hceil : 0 + groupRate * (sub.clock + 1) ≤ rate * ((init a).rowBudget + 1) := by
        rw [Nat.zero_add]
        exact Nat.mul_le_mul hgroupRate (Nat.succ_le_succ budget)
      rw [hcanon] at hrow'
      have hexp : τ'.frame.a ≤ limit a :=
        (Invocation.context_exponent_le p concreteParams.k init _ a hrow').trans hexponent
      have cr := clampedRows_values_ideal hq hs a concreteParams.k widths hw hwidth init hinit
        depth hN hdepth henv hgroup hkind lookup hlookup rate 0 readRate groupRate hlimit
        hlimitSize hvalue rfl hmodulus hroof hwidths hbits τ' sub.clock σ' (live'.1 : ZMod P)
        hrate hbackRate hretentionRate hceil hexp A (fun l h _ => (hInv l h).2) visits
        (fun g hg c signal j hj hk hsig hsome t ht => digits τ' sub.clock σ' (live'.1 : ZMod P)
          g hg c signal j hj hk hsig hsome t (by rwa [Nat.zero_add] at ht))
        g' hg' live' hl' hx'.symm
      refine (cr.1 k' hk' stack' ho' hrow').trans ?_
      rw [hcanon]
      simp only [Row.ofCall, encodedKeep_ofTask, Y, X, increment, decode_ofTask, toEnv_ofEnv]
      rfl
    have hdesc (target : Desc.TerminalReadCall concreteParams.m) (live' : ℕ × VertexMemory)
        (hsub : Good target.row) (hclock : target.row.clock + dyadicSlack (groups M) g ≤ M)
        (hl' : A.Inv live') (_ : 0 < target.row.clock) (g' : ℕ)
        (hg' : g' < groups target.row.clock) (j' : ℕ)
        (_ : j' < descCount concreteParams.m p.walk q.N (dyadicSlack (groups target.row.clock) g'))
        (stack' : List sys.Frame) (act : CandidateEndpointAction) (fin : ℕ → Option ℕ) :
        let child' := sys.par ((.inl (.inl (.visit (.inr j'))), stack'), a)
        A.Occurs child' →
        child'.forward.context.row =
          some {Row.ofCall target.row with query := ⟨target.row.clock, g', j'⟩} →
        child'.forward.action = act →
        (∀ v < (init a).modulus,
          child'.forward.resolveEndpoint (init a) p concreteParams.k q.N v = fin v) →
        let n := compatibleCapacity capacity (groups target.row.clock)
        let candidate := (Y τ target.row live'.1).cand n g' (CandidateRow.oldLen n g' + j')
        let out := observedCandidate (widths a) ZMod.val act fin live' candidate
        A.value child' live' = (comparisonReply out.1, out.2) := by
      intro child' ho' hrow' ha' hres' n candidate out
      obtain ⟨τ', σ', hcanon, hM, -⟩ := below target.row hsub hclock live' hl'
      obtain ⟨⟨task, clock, env, port⟩, emap⟩ := target
      simp only [RowCallData.mk.injEq] at hcanon
      obtain ⟨rfl, -, rfl, -⟩ := hcanon
      have hlt' := (hInv live' hl').1
      have hx' : (live'.1 : ZMod P).val = live'.1 := ZMod.val_cast_of_lt hlt'
      let d := dyadicSlack (groups clock) g'
      let D := Desc.ofNat concreteParams.m q.N d j'
      let endpoint := D.encodedEndpoint F a p (.ofTask τ') q.N clock d P (ofEnv σ')
        (live'.1 : ZMod P).val read.position
      -- The candidate is the reads' endpoint.
      have hcand : candidate.map ZMod.val = endpoint := by
        let X' := encodedCandidateRow F a q.N p τ' clock σ' (live'.1 : ZMod P) read.position
          fun _ _ => false
        let Y' := ClampedRowDigits.candidateRow X' capacity b s.ηBits clock
          (read.incrementDigits F a p τ' q.N clock s.ζBits q.c q.margin σ' (live'.1 : ZMod P))
        have hY' : Y' = { X' with keep := Y'.keep } := ClampedRowDigits.candidateRow_eq ..
        have hc : candidate = Y'.cand n g' (CandidateRow.oldLen n g' + j') := by
          simp only [candidate, Y, X, increment, decode_ofTask, toEnv_ofEnv]
          rfl
        have hterm : Y'.cand n g' (CandidateRow.oldLen n g' + j') = X'.term g' j' := by
          rw [hY']
          change candPos _ _ (X'.term g') _ = _
          simp [candPos]
        rw [hc, hterm]
        change (Option.map Nat.cast endpoint).map ZMod.val = _
        rw [Option.map_map]
        cases he : endpoint with
        | none => rfl
        | some z =>
          have hz := hendLt D τ' clock d (dyadicSlack_pos _ g') σ' (live'.1 : ZMod P) z he
          simp [ZMod.val_cast_of_lt hz]
      have hbelowP (z : ℕ) (hz : endpoint = some z) : z < P :=
        hendLt D τ' clock d (dyadicSlack_pos _ g') σ' (live'.1 : ZMod P) z hz
      -- Observing the candidate observes the endpoint, under any map agreeing in the field.
      have hobs (resolve : ℕ → Option ℕ) (hr : ∀ v < P, resolve v = fin v) :
          out = observedCandidate (widths a) id act resolve live' endpoint := by
        rw [← hcand]
        cases hc : candidate with
        | none => simp [out, observedCandidate, hc]
        | some z =>
          have hz : z.val < P := ZMod.val_lt z
          simp [out, observedCandidate, hc, hr _ hz]
      rw [hmodulus] at hres'
      by_cases hk : D.kind = .exact
      · have hkindAt : DescriptorTerminal.kindAt concreteParams.m j' = none :=
          (DescriptorTerminal.kindAt_eq_none_iff concreteParams.m q.N d j').2 hk
        let c := child'.forward.context
        have hconstants : c.modulus = (init a).modulus ∧ c.roof = (init a).roof :=
          Context.constants_reconstruct p concreteParams.k q.N init a
            (.visit (.inr j') : ForwardTerminal.Request q.K)
            (stack'.filterMap (projectFrame (ForwardTerminal.system concreteParams.m p.walk
              capacity q.K q.N b s.ηBits concreteParams.k p enc F widths hw hwidth init hinit
              depth hN hdepth henv hgroup hkind lookup hlookup) p.walk capacity q.N rate))
        have hp : {p with roof := c.roof} = p := by
          rw [hconstants.2, hroof]
        have hterminal : DescriptorTour.exactTerminal F a p q.N
            ⟨.ofTask τ', c.roof, clock, d, c.modulus, ofEnv σ'⟩ j' live'.1 =
            endpoint.elim (false, live'.1) (fun v => (true, v)) := by
          rw [DescriptorTour.exactTerminal_eq_endpoint, hp, hconstants.1, hmodulus]
          have he := D.encodedEndpoint_of_exact (F := F) (a := a) p (.ofTask τ') q.N clock d P
            (ofEnv σ') (live'.1 : ZMod P).val read.position hk
          change _ = (D.encodedEndpoint F a p (.ofTask τ') q.N clock d P (ofEnv σ')
            (live'.1 : ZMod P).val read.position).elim _ _
          dsimp only at he
          rw [he, hx']
        have result := system_exactVisit_value F concreteParams.m p.walk capacity q.K q.N b
          s.ηBits concreteParams.k p widths hw hwidth init hinit depth hN hdepth henv hgroup
          hkind lookup hlookup (hoperand := operandSpace) rate j' hkindAt
          ⟨.ofTask τ', ofEnv σ', ⟨clock, g', j'⟩⟩ live' endpoint A stack' ho' hl' hrow' hterminal
        refine result.trans ?_
        rw [hobs (child'.forward.resolveEndpoint (init a) p concreteParams.k q.N) hres', ← ha']
        cases endpoint <;> rfl
      · have h := ih clock hM τ' σ' g' j' hg' hk stack' live' hl' ho' hrow'
        refine h.trans ?_
        rw [hobs (child'.forward.resolveEndpoint (init a) p concreteParams.k q.N) hres', ← ha',
          ← hx']
    let readEndpoint (sub : RowCallData concreteParams.m) (map : DescEndpointMap concreteParams.m)
        (s : ℕ × VertexMemory) : (Bool × ZMod 2) × ℕ × VertexMemory :=
      let out := ((lookupAt τ sub s.1).bind map.resolve).elim ((false, 0), s.2)
        (fun v => (child.forward.resolveEndpoint (init a) p concreteParams.k q.N v).elim
          ((false, 0), s.2) (fun z => child.forward.action.runNative (widths a) z s.2))
      (out.1, s.1, out.2)
    have main := system_descriptorVisit_clamped_value F concreteParams.m p.walk capacity q.K q.N
      b s.ηBits concreteParams.k p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind
      lookup hlookup (hoperand := operandSpace) rate j (X τ) (increment τ) ZMod.val
      (fun z => hmodulus ▸ ZMod.val_lt z) Good ⟨.ofTask τ, ofEnv σ, ⟨M, g, j⟩⟩ hκ rfl live
      (hbelow live hl) hroof motions readEndpoint fallback hread hbound A stack hl ho hrow hbelow
      (fun _ _ h => Context.terminalRead_ofTask_eq_some p concreteParams.k q.N depth τ σ _ hrow
        hmodc hN hdepth hdτ h) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun sub x _ _ _ g' _ => (CandidateRow.count_eq _ _ g').trans
        (congrArg (CandidateRow.oldLen _ g' + ·) (congrFun (congrArg CandidateRow.terms
          (ClampedRowDigits.candidateRow_eq (X τ sub x) capacity b s.ηBits sub.clock
            (increment τ sub x))) g'))) hkeep
      (fun target live' hsub hclock hl' hpos g' hg' j' hj' stack' =>
        hdesc target live' hsub hclock hl' hpos g' hg' j' hj' stack' _ _)
    have e := hvisit τ τ M (dyadicSlack (groups M) g) σ (dyadicSlack_pos (groups M) g)
      (Desc.ofNat concreteParams.m q.N (dyadicSlack (groups M) g) j) hk (live.1 : ZMod P) hdτ
    rw [ZMod.val_cast_of_lt hlt] at e
    rw [hmodulus] at main
    refine main.trans ?_
    simp only [Row.slack]
    rw [e]
    rfl
  intro τ M σ x slack DAt count endpoint g hg j _ hk action stack live child hl hx ho hrow ha hres
    out
  have h := core M τ σ g j hg hk stack live hl ho hrow
  rw [hx] at h
  rw [hconv _ τ M _ (dyadicSlack_pos _ g) σ x live _ _ hres] at h
  rw [ha] at h
  exact h

end Visits

variable {α TPar : Type} {enc : α ↪ List Bool} {encTallyParams : TPar ↪ List Bool}
  (F : PairedTimeLayerFamily enc) {q : ReaderParams} {s : StartParams}
  (e : NumExpr RowOutputInput) (p : EstimatorParams) (rounds : ℕ) (widths : α → VertexWidths)
  (hw : ComputableInSpace widths enc encVertexWidths fun a => Nat.log2 (enc a).length)
  (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (enc a).length)
  (init : α → Context concreteParams.m)
  (hinit : ComputableInSpace init enc encContext fun a => Nat.log2 (enc a).length)
  (depth : ℕ) (hN : 0 < q.N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
  {Spaced : Prop} (lookup : (Invocation concreteParams.m q.K × ℕ × VertexMemory) × α →
    Reply q.K × ℕ × VertexMemory)
  (hlookup : Spaced → ComputableInSpace lookup
    (encPair (encReadRegisters concreteParams.m q.K) enc)
    (encPair (encReply q.K) ContributionStack.encState)
    fun x => (encReadRegisters concreteParams.m q.K x.1).length +
      Nat.log2 (enc x.2).length)
  (rate : ℕ)
  (tally : ProcSystem enc encTallyParams (ScoreStack.encTourCall q.K)
    (ScoreStack.encTourReply q.K) (encMotionState encVertexMemory))
  (start : α → Bool ⊕ TerminalFrame × Context concreteParams.m)
  (startSpace : ComputableInSpace start enc (encChildOrdinalCheck concreteParams.m)
    fun a => (enc a).length.log2)
  (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap enc encUnary fun a => (enc a).length.log2)
  (place : TPar → ℕ) (placeSpace : ComputableInSpace place encTallyParams encNat
    fun t => (encTallyParams t).length)
  (forward : ProductRowProc (ScoreStack.encRequest e q.K)
    (ScoreStack.encReply q.K) concreteParams.m q.K)
  (classify : RowAccessClass) (θ : ℝ) (bound : ℕ) {limit : α → ℕ}
  (hlimit : ComputableInSpace limit enc encNat fun a => Nat.log2 (enc a).length)
  (hlimitSize : limit ≼ fun a => Nat.log2 (enc a).length)
  {readValue : (Parameters concreteParams.m q.K × ℕ × VertexMemory) × α →
    Dig × ℕ × VertexMemory}
  (hvalue : Spaced → ComputableInSpace readValue
    (encPair (encOperandRegisters concreteParams.m q.K) enc)
    (encPair encDig ContributionStack.encState)
    fun x => (encOperandRegisters concreteParams.m q.K x.1).length +
      Nat.log2 (enc x.2).length)

local notation "idealBase" =>
  ForwardTerminal.system concreteParams.m p.walk concreteParams.K q.K q.N (q.c + 4 + q.margin)
    s.ηBits rounds p enc F widths hw hwidth init hinit depth hN hdepth henv hgroup hkind lookup
    hlookup

local notation "idealOps" =>
  ContributionStack.systemWithNativeOperands
      (idealBase) F p.walk concreteParams.K q.N rate p.walk s.ζBits
    q.margin q.c (q.c + 4 + q.margin) s.ηBits limit hlimit hlimitSize readValue hvalue

local notation "idealShared" =>
  OrdinalStack.sharedSystem concreteParams.m p.walk
    concreteParams.K q.K q.N start startSpace idealOps ContributionStack.Parameters.context
    (ContributionStack.Parameters.context_inSpace concreteParams.m q.K)

local notation "idealScored" =>
  withScoredOrdinalEvaluator encVertexMemory e F tally idealShared
    (ContributionStack.Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space ContributionStack.Parameters.context
      (ContributionStack.Parameters.context_inSpace concreteParams.m q.K))
    numericCap numericCapSpace place placeSpace forward p rounds concreteParams.K q.N depth hN
        hdepth classify θ
    bound q.precision

local notation "idealTrace" => ProcSystem.withRequestTrace idealScored

local notation "idealRowSpace" =>
  rowOrdinalContext_space e (ContributionStack.Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space ContributionStack.Parameters.context
      (ContributionStack.Parameters.context_inSpace concreteParams.m q.K))

local notation "idealScore" =>
  ScoreStack.system tally
    (RowOutputStack.system (e := e) idealShared numericCap numericCapSpace)
    p.walk concreteParams.K q.N classify θ bound q.precision
    ((ContributionStack.Parameters.context ∘ Prod.snd) ∘ Prod.snd) place idealRowSpace placeSpace

local notation "idealRoot" =>
  scoredTerminalRoot encVertexMemory e F idealScore
    (((ContributionStack.Parameters.context ∘ Prod.snd) ∘ Prod.snd) ∘ Prod.fst ∘ Prod.snd)
    (scoredRowRoot_space (encTallyParams := encTallyParams) (K := q.K)
      ((ContributionStack.Parameters.context ∘ Prod.snd) ∘ Prod.snd) idealRowSpace)
    forward p rounds concreteParams.K q.N depth hN hdepth classify θ bound q.precision

/-- **Positive-clock contours run on the scored stack over the ideal row machine.** This is
`nativeOperands_contour_graph_calls` with the constants `q` of the reads (`N := q.N`, the clamping
exponent `q.c + 4 + q.margin`, the exposure precision `q.precision`), the retention bits `keep`
of the reads `idealReads` (`encodedKeep`), the exposure test `exposed` of the reads
(`encodedExposed`), the field `F.modulus s a` with the roof of the estimator parameters
`p = s.toParams (F.logSize a)`, and the shared invariant: the cursor is in the field and the
vertex memory is typed (`VertexMemory.ofState`). The value contracts of the meaning `X` at the
selector scans, the child guards and the exposure checks are discharged with
`exposureReplies_ideal`, at the read rate `idealReadRate`, the group rate twice that and no
offset; the machine's clock rate `rate` must be at least the group rate (`hrate`).

The contour's root is canonical, and so are the roots of its paired children
(`SourceTour.replayPaired_canonical`) and the owners that a contour replays from a canonical root
(`TerminalFrame.replay_canonical`); every row in a scope of the machine has at most the
initial clock and an exponent within the initial allowance
(`Invocation.context_exponent_le`), which the limit `limit a` must cover.

The premises left are:
* the invariant's contracts for the forward and digit readers and the workspace bound, as in
  `nativeOperands_contour_graph_calls`;
* the given stack's root is a canonical row context `⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M,
  ofEnv σ, port⟩)⟩`;
* at every canonical owner replayed from an admitted canonical root `rootOf waiting`, the
  machine's lower-budget hypotheses of `exposureReplies_ideal`: the descriptor visits and the
  operand digits at every cursor. -/
theorem idealScored_contour_graph_calls (hq : q.Valid) (hs : s.Valid concreteParams) (hθ : 0 ≤ θ)
    (hrate : 2 * idealReadRate q p.walk s.ηBits ≤ rate) :
    ∃ c coeff : ℕ, ∀ (a : α), s.toParams (F.logSize a) = p →
      (init a).modulus = F.modulus s a → (init a).roof = p.roof →
      (init a).exponentAllowance ≤ limit a →
      ∀ {B digitBits : ℕ}, widths a = vertexWidths B digitBits →
      F.modulus s a ≤ 2 ^ digitBits →
      let P := F.modulus s a
      let capacity := concreteParams.K
      let read := F.idealReads q s a
      let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
      let exposed := encodedExposed F a q.N P p read s.ζBits s.ηBits q.c q.margin classify θ bound
        q.precision
      let groupRate := 2 * idealReadRate q p.walk s.ηBits
      let Inv (live : ℕ × VertexMemory) := live.1 < P ∧
        ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory
      ∀ space live : ℕ,
      (∀ l, Inv l → (ContributionStack.encState l).length ≤ live) →
      (∀ (i : Invocation concreteParams.m q.K) l, i.base.ValidGroup →
        (idealBase).kind i.request = none → Inv l →
        Inv ((idealBase).leaf (((i.request, i.waiting.map fun r => (r, none)), l), a)).2) →
      (∀ (i : ContributionStack.Parameters concreteParams.m q.K) l,
        i.forward.base.ValidGroup → Inv l → Inv (readValue ((i, l), a)).2) →
      c * ((init a).rowBudget + 1) ≤ space →
      ∃ X : (idealOps).Meaning a, X.Inv = Inv ∧ X.W = max (space + 1) live ∧
      ∀ word W : ℕ,
      let resolve (scope : Context concreteParams.m) (x : ℕ) := scope.query.bind fun row =>
        TerminalFrame.resolveKept concreteParams.m p.walk capacity q.N row.budget (keep scope x)
          row.producingGroup row.ordinal
      let keptRead := scopedKeptOrdinal p.walk capacity q.N keep
      let accept (root : Context concreteParams.m) :=
        exposedSourceGuard p rounds q.N root keptRead (exposed root)
      let initialRow (row : RowCallData concreteParams.m) : Context concreteParams.m :=
        ⟨P, p.roof, some (Row.ofCall row)⟩
      let moves := terminalRecursivePairedRowMotion p rounds q.N depth F a resolve accept
        hN hdepth initialRow
      let raw := terminalContourProc p rounds q.N concreteParams.m q.K F.dIn depth hN hdepth
      let input (cmd : ContourCommand q.K) (waiting : List (idealTrace).Frame) :=
        ((idealTrace).par (((.inr (.inr cmd) : TerminalCall (ScoreStack.StackRequest e q.K) q.K),
          waiting), a)).1.contour
      let rootOf (waiting : List (idealTrace).Frame) := idealRoot waiting a
      let Admitted (root : Context concreteParams.m) :=
        0 < (root.query.getD ⟨0, 0, 0⟩).budget ∧ root.modulus = P ∧ root.roof = p.roof
      let canonical (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
          Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
      c * (X.W + 1) + 2 * (encNat word).length + 1 ≤ W →
      (∀ waiting, Admitted (rootOf waiting) →
        (∃ τ M σ port, rootOf waiting = canonical τ M σ port) → ∀ frames τ M σ port,
        TerminalFrame.replay p rounds q.N (rootOf waiting) frames = some (canonical τ M σ port) →
          τ.frame.a ≤ limit a → ∀ x : ZMod P,
          let row (g i : ℕ) : Row concreteParams.m := ⟨.ofTask τ, ofEnv σ, ⟨M, g, i⟩⟩
          let slack g := dyadicSlack (groups M) g
          let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
          let count g := descCount concreteParams.m p.walk q.N (slack g)
          let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P
            (ofEnv σ) x.val read.position
          (∀ g < groups M, ∀ j < count g, (DAt g j).kind ≠ .exact →
            ∀ (action : CandidateEndpointAction) (stack : List (idealOps).Frame)
              (live : ℕ × VertexMemory),
              let child := (idealOps).par ((.inl (.inl (.visit (.inr j))), stack), a)
              X.Inv live → live.1 = x.val →
              X.Occurs child → child.forward.context.row = some (row g j) →
              child.forward.action = action →
              (∀ v < P, child.forward.resolveEndpoint (init a) p rounds q.N v = some v) →
              let out := (endpoint g j).elim ((false, 0), live.2)
                (fun z => action.runNative (widths a) z live.2)
              X.value child live = (comparisonReply out.1, live.1, out.2)) ∧
          (∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
            (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
            ∀ t ≤ groupRate * slack g, ∀ u ≤ t + 20,
            ∀ (stack : List (idealOps).Frame) (live : ℕ × VertexMemory),
              let operand := (idealOps).par ((operandRoute t true u, stack), a)
              X.Inv live → live.1 = x.val →
              X.Occurs operand → operand.forward.context.row = some (row g c) →
              operand.call = some ⟨signal, j, t⟩ →
              readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
                (slack g) P (ofEnv σ) x.val read u, live))) →
      ∀ (n : ℕ) (cmd : ContourCommand q.K) (waiting : List (idealTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ TerminalState q.K) × ℕ)
        (budget : ℕ),
      let root := rootOf waiting
      let entry : TerminalCall (ScoreStack.StackRequest e q.K) q.K := .inr (.inr cmd)
      Inv (cursor, memory) → (∃ τ M σ port, root = canonical τ M σ port) →
      raw.RunsTo (input cmd waiting)
        (terminalGraphReply p rounds q.N F a resolve (accept root) moves root)
        (raw.start (input cmd waiting), none) cursor out →
      ((idealTrace).encFrame (entry, none)).length ≤ W → budget ≤ W →
      0 < n → (root.query.getD ⟨0, 0, 0⟩).budget = n → root.modulus = P →
      root.roof = p.roof →
      2 * (encTerminalCall (ScoreStack.encRequest e q.K) q.K entry).length + coeff * n ≤ budget →
      Calls (idealTrace).body (idealTrace).encFrame (encMotionState encVertexMemory) a W
        waiting (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) (fun _ => True) := by
  obtain ⟨c, coeff, run⟩ := nativeOperands_contour_graph_calls e F concreteParams.m
    concreteParams.K q.K q.N (q.c + 4 + q.margin) s.ηBits rounds p widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind lookup hlookup rate tally start startSpace numericCap
    numericCapSpace place placeSpace forward classify θ bound q.precision p.walk s.ζBits q.margin
    q.c limit hlimit hlimitSize readValue hvalue hθ
  refine ⟨c, coeff, ?_⟩
  intro a hp hmodulus hroof hexponent B digitBits hwidths hbits P capacity read keep exposed
      groupRate
    Inv space live hlive hforward hvalueInv hcapacity
  obtain ⟨X, invEq, widthEq, contour⟩ := run (ι := ZMod P) a
    (fun mem => ∃ memory : VertexCatState B digitBits, mem = VertexMemory.ofState memory) P
    space live hlive hforward hvalueInv hcapacity
  refine ⟨X, invEq, widthEq, ?_⟩
  intro word W resolve keptRead accept initialRow moves raw input rootOf Admitted canonical hW
    machine
  -- The machine rates: the read rate `R`, the group rate `2 * R` and no offset.
  let R := idealReadRate q p.walk s.ηBits
  have overhead : clampedUpdateOverhead concreteParams.m p.walk q.N ≤ R := le_max_left _ _
  have retention : retentionExpressionRate concreteParams.m p.walk q.N (q.c + 4 + q.margin)
      s.ηBits ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have precision : q.precision + 24 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hrate' : R + clampedUpdateOverhead concreteParams.m p.walk q.N ≤ 2 * R := by omega
  have hretention' : retentionExpressionRate concreteParams.m p.walk q.N (q.c + 4 + q.margin)
      s.ηBits ≤ 2 * R := by omega
  have hplace' : q.precision + 24 ≤ 0 + R := by omega
  -- A canonical row in a scope of the machine fits the clock ceiling and the exponent limit.
  have fits (stack : List (idealOps).Frame) (τ : RowTask P concreteParams) (M : ℕ)
      (σ : Environment P 3) (port : ℕ)
      (h : ((idealOps).par ((.inl (.inl (.row .enter)), stack), a)).context.row =
        (canonical τ M σ port).row) :
      0 + 2 * R * (M + 1) ≤ rate * ((init a).rowBudget + 1) ∧ τ.frame.a ≤ limit a := by
    have budget : ((idealOps).par ((.inl (.inl (.row .enter)), stack), a)).context.rowBudget ≤
        (init a).rowBudget := Invocation.context_budget_le_initial p rounds init _ a
    have exponent := Invocation.context_exponent_le p rounds init _ a h
    rw [Context.rowBudget_eq h] at budget
    refine ⟨?_, exponent.trans hexponent⟩
    rw [Nat.zero_add]
    exact Nat.mul_le_mul hrate (Nat.succ_le_succ budget)
  have two : 2 ≤ P := (Fact.out : P.Prime).two_le
  have dim : F.dim a ≤ P := by
    obtain ⟨h0, -⟩ := idealSetup hq hs a
    simpa [HierarchyBase.size, hierarchyBase] using h0
  have typed (x : ZMod P) (l : ℕ × VertexMemory) (h : X.Inv l) (_ : l.1 = x.val) :
      ∃ memory : VertexCatState B digitBits, l.2 = VertexMemory.ofState memory :=
    (invEq ▸ h).2
  -- The retention bits of a canonical row do not depend on its port.
  have keepPort (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port port' : ℕ)
      (x : ZMod P) : keep (canonical τ M σ port') x.val = keep (canonical τ M σ port) x.val := by
    simp only [keep, canonical, Row.ofCall, encodedKeep_ofTask]
  have keepScope (k : State q.K) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
      (port : ℕ) (x : ZMod P) :
      keep (k.selectionContext (canonical τ M σ port)) x.val =
        keep (canonical τ M σ port) x.val := by
    cases k with
    | start port' =>
      simp only [State.selectionContext, canonical, Context.withOrdinal_ofCall]
      exact keepPort τ M σ port port'.val x
    | entered => rfl
  refine contour keep exposed p.roof word W (fun root => ∃ τ M σ port, root = canonical τ M σ port)
    two dim hW ?_ ?_ ?_ ?_
  · -- The lower row of a paired replay from a canonical root is canonical.
    rintro root o d u ⟨τ, M, σ, port, rfl⟩ replayed
    obtain ⟨τ', σ', row, -⟩ :=
      SourceTour.replayPaired_canonical p rounds q.N p.roof τ M σ port o d replayed
    refine ⟨τ', u.row.clock, σ', u.row.port, ?_⟩
    change (⟨P, p.roof, some (Row.ofCall u.row)⟩ : Context concreteParams.m) =
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ', u.row.clock, ofEnv σ', u.row.port⟩)⟩
    rw [← row]
  · intro cmd waiting contour selector req k owner row addr live root admitted rootGood contourTag
      selectorTag selected replayed query group history hlag hvalid inv ownerCtx i hi legal
    change TerminalFrame.replay p rounds q.N (rootOf waiting) _ = _ at replayed
    obtain ⟨τ₀, M₀, σ₀, port₀, rootEq⟩ := rootGood
    change rootOf waiting = _ at rootEq
    obtain ⟨τ, M, σ, port, rfl, -⟩ :=
      TerminalFrame.replay_canonical p rounds q.N p.roof τ₀ M₀ σ₀ port₀ (rootEq ▸ replayed)
    obtain ⟨ceiling, exponent⟩ := fits _ τ M σ port (congrArg Context.row ownerCtx)
    have answers := machine waiting admitted ⟨τ₀, M₀, σ₀, port₀, rootEq⟩ _ τ M σ port replayed
      exponent
    have xval : (live.1 : ZMod P).val = live.1 := ZMod.val_cast_of_lt inv.1
    obtain ⟨probes, -⟩ := exposureReplies_ideal hq hs a rounds widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind lookup hlookup rate 0 R (2 * R) hlimit hlimitSize
      hvalue hp hmodulus hroof hwidths hbits τ M σ (live.1 : ZMod P) port hrate' le_rfl
      hretention' ceiling exponent hplace' X (typed _) (answers _).1
      (by simpa only [Nat.zero_add] using (answers _).2)
      history.tail live (invEq ▸ inv) xval.symm (congrArg Context.row ownerCtx)
    obtain ⟨r, ownerRow, hb, hg⟩ := k.selectionContext_query query
    cases ownerRow
    have same : group = addr.replay (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query :=
      TerminalFrame.OrdinalRequest.replay_congr addr hb hg
    have value := probes addr i (hlag.trans_eq hg) (by rw [same] at hi; exact hi)
      ⟨legal, _, _, rfl⟩
    have scope := keepScope k τ M σ port (live.1 : ZMod P)
    rw [xval] at scope value
    refine value.trans ?_
    rw [scope, same]
    rfl
  · intro waiting contour selector query caller source x mem addr row root history site
      scopedKeep
      selected group probeHistory admitted rootGood route sourceTag callerTag inv hsel hlag hvalid
      ownerCtx
      i hi legal
    have valid := replayRoot_valid rounds depth
      ((idealScored).par ((.inr (.inl .idle), waiting), a)).contour.1
    have hsel' : site.elim (fun _ => none) (fun (_, owner) => owner.query) = some row := hsel
    change X.value _ _ = (.inl (.inr (.inr (i.elim false
      (keep (site.elim (fun _ => root) Prod.snd) x group.producingGroup)))), (x, mem))
    rcases hsite : site with flag | ⟨f, owner⟩
    · rw [hsite] at hsel'
      cases hsel'
    rw [hsite] at hsel' ownerCtx
    obtain ⟨node, -, check⟩ :=
      childOrdinalCheck_of_site p rounds q.N depth valid.1 valid.2.1 valid.2.2 hsite
    have replayed : TerminalFrame.replay p rounds q.N (rootOf waiting) _ = some owner :=
      (childOrdinalCheck_scope p rounds q.N root check).2
    obtain ⟨τ₀, M₀, σ₀, port₀, rootEq⟩ := rootGood
    change rootOf waiting = _ at rootEq
    obtain ⟨τ, M, σ, port, rfl, -⟩ :=
      TerminalFrame.replay_canonical p rounds q.N p.roof τ₀ M₀ σ₀ port₀ (rootEq ▸ replayed)
    cases hsel'
    obtain ⟨ceiling, exponent⟩ := fits _ τ M σ port (congrArg Context.row ownerCtx)
    have answers := machine waiting admitted ⟨τ₀, M₀, σ₀, port₀, rootEq⟩ _ τ M σ port replayed
      exponent
    have xval : (x : ZMod P).val = x := ZMod.val_cast_of_lt inv.1
    obtain ⟨probes, -⟩ := exposureReplies_ideal hq hs a rounds widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind lookup hlookup rate 0 R (2 * R) hlimit hlimitSize
      hvalue hp hmodulus hroof hwidths hbits τ M σ (x : ZMod P) port hrate' le_rfl
      hretention' ceiling exponent hplace' X (typed _) (answers _).1
      (by simpa only [Nat.zero_add] using (answers _).2)
      probeHistory.tail (x, mem) (invEq ▸ inv) xval.symm (congrArg Context.row ownerCtx)
    have value := probes addr i hlag hi ⟨legal, _, _, rfl⟩
    rw [xval] at value
    exact value
  · intro waiting contour selector query source w x mem root history admitted rootGood route
      sourceTag inv
    -- The root replays itself; it is canonical.
    obtain ⟨τ, M, σ, port, rootEq⟩ := rootGood
    have answers := machine waiting admitted ⟨τ, M, σ, port, rootEq⟩ [] τ M σ port
      (congrArg some rootEq)
    change root = _ at rootEq
    obtain ⟨node, hnode⟩ : ∃ node, guardedSource query = some node := by
      cases h : guardedSource query with
      | none => simp [routeCallback, chooseCallback, h] at route
      | some node => exact ⟨node, rfl⟩
    have xval : (x : ZMod P).val = x := ZMod.val_cast_of_lt inv.1
    let cap := compatibleCapacity capacity 1 0
    let streams := encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ (x : ZMod P)
    let pos := encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ (x : ZMod P)
    let row := (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query
    have ideal (waiting : List (idealOps).Frame) (ctx : ((idealOps).par
        ((.inl (.inl (.row .enter)), waiting), a)).context = root) := by
      obtain ⟨ceiling, exponent⟩ := fits _ τ M σ port (congrArg Context.row (ctx.trans rootEq))
      have answers := (answers exponent (x : ZMod P))
      exact exposureReplies_ideal hq hs a rounds widths hw hwidth init hinit depth hN hdepth henv
        hgroup hkind lookup hlookup rate 0 R (2 * R) hlimit hlimitSize hvalue hp hmodulus
        hroof hwidths hbits τ M σ (x : ZMod P) port hrate' le_rfl hretention' ceiling exponent
        hplace' X (typed _) answers.1 (by simpa only [Nat.zero_add] using answers.2) waiting
        (x, mem) (invEq ▸ inv) xval.symm (congrArg Context.row (ctx.trans rootEq))
    have keepRoot : keep root x = keep (canonical τ M σ port) (x : ZMod P).val := by
      rw [rootEq, xval]
    refine ⟨row, node, streams, pos, fun req s => match req with
      | .inr (.inl r) =>
          (TerminalFrame.ordinalRetentionReply concreteParams.m p.walk capacity q.N row
          (fun req i live => (i.elim false (keep root x (row.producingGroup - req.lag)), live))
          r s).map (fun answer => .inr (.inl answer)) id
      | .inr (.inr (.inr (.inr (.inr (.inr ⟨.currentClamp, i⟩), call)))) =>
          (.inr (.inr (.inr (streams.firstRankOperand pos i call.place))), s)
      | .inr (.inr (.inr (.inr (.inl (.finalRank false), call)))) =>
          (.inr (.inr (.inr (streams.finalRankDigits pos capacity cap call.place))), s)
      | _ => (.inr (.inr (.inr zeroDig)), s), ?_, hnode, ?_, fun _ => rfl, rfl,
      fun _ _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · rw [rootEq]
      rfl
    · rw [rootEq]
      exact encodedExposed_ofTask F a q.N P p read s.ζBits s.ηBits q.c q.margin classify θ bound
        q.precision P p.roof τ σ _ x node
    · intro caller addr _ group probeHistory ownerCtx hlag _ i hi legal
      obtain ⟨probes, -⟩ := ideal _ ownerCtx
      rw [keepRoot]
      exact probes addr i hlag hi ⟨legal, _, _, rfl⟩
    · intro caller r _ hr probeHistory answer ownerCtx legal
      obtain ⟨-, idle, first, rank⟩ := ideal _ ownerCtx
      rcases hr with (rfl | ⟨i, hi, j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · have v := idle ⟨legal, _, _, rfl⟩
        simp only [answer, v, true_and]
      · have v := first i hi j hj ⟨legal, _, _, rfl⟩
        simp only [answer, v, true_and]
        rfl
      · have v := rank j hj ⟨legal, _, _, rfl⟩
        simp only [answer, v, true_and]
        rfl

/-- **Positive-clock contours over the ideal row machine whose lookup is the paired motion.**
This is `idealScored_contour_graph_calls` at `concreteParams.k` rounds, the correction class,
the threshold `concreteParams.θ` and the clamping exponent `q.c + 4 + q.margin` as score bound,
for a forward lookup that answers paired midpoint requests by motions
(`readWithPairedMotion motions fallback`) that are, at the input, the contour's own paired row
motion `moves`. Its premise on the machine's lower-budget descriptor visits is discharged by
`descriptorVisits_ideal`; the premise left on the machine is that the operand reader returns
the reads' port digits, now at every canonical row of the field rather than at the owners
replayed from admitted roots. -/
theorem idealScored_contour_graph_calls_of_motion (hq : q.Valid) (hs : s.Valid concreteParams)
    (hrounds : rounds = concreteParams.k) (hclassify : classify = .correction)
    (hθc : θ = concreteParams.θ) (hbound : bound = q.c + 4 + q.margin)
    (motions : α → PairedRowMotion concreteParams.m q.K)
    (fallback : (Invocation concreteParams.m q.K × ℕ × VertexMemory) × α →
      Reply q.K × ℕ × VertexMemory)
    (hread : lookup = readWithPairedMotion motions fallback)
    (hrate : 2 * idealReadRate q p.walk s.ηBits ≤ rate) :
    ∃ c coeff : ℕ, ∀ (a : α), s.toParams (F.logSize a) = p →
      (init a).modulus = F.modulus s a → (init a).roof = p.roof →
      (init a).exponentAllowance ≤ limit a →
      ∀ {B digitBits : ℕ}, widths a = vertexWidths B digitBits →
      F.modulus s a ≤ 2 ^ digitBits →
      let P := F.modulus s a
      let capacity := concreteParams.K
      let read := F.idealReads q s a
      let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
      let exposed := encodedExposed F a q.N P p read s.ζBits s.ηBits q.c q.margin classify θ bound
        q.precision
      let groupRate := 2 * idealReadRate q p.walk s.ηBits
      let Inv (live : ℕ × VertexMemory) := live.1 < P ∧
        ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory
      ∀ space live : ℕ,
      (∀ l, Inv l → (ContributionStack.encState l).length ≤ live) →
      (∀ (i : Invocation concreteParams.m q.K) l, i.base.ValidGroup →
        (idealBase).kind i.request = none → Inv l →
        Inv ((idealBase).leaf (((i.request, i.waiting.map fun r => (r, none)), l), a)).2) →
      (∀ (i : ContributionStack.Parameters concreteParams.m q.K) l,
        i.forward.base.ValidGroup → Inv l → Inv (readValue ((i, l), a)).2) →
      c * ((init a).rowBudget + 1) ≤ space →
      ∃ X : (idealOps).Meaning a, X.Inv = Inv ∧ X.W = max (space + 1) live ∧
      ∀ word W : ℕ,
      let resolve (scope : Context concreteParams.m) (x : ℕ) := scope.query.bind fun row =>
        TerminalFrame.resolveKept concreteParams.m p.walk capacity q.N row.budget (keep scope x)
          row.producingGroup row.ordinal
      let keptRead := scopedKeptOrdinal p.walk capacity q.N keep
      let accept (root : Context concreteParams.m) :=
        exposedSourceGuard p rounds q.N root keptRead (exposed root)
      let initialRow (row : RowCallData concreteParams.m) : Context concreteParams.m :=
        ⟨P, p.roof, some (Row.ofCall row)⟩
      let moves := terminalRecursivePairedRowMotion p rounds q.N depth F a resolve accept
        hN hdepth initialRow
      let raw := terminalContourProc p rounds q.N concreteParams.m q.K F.dIn depth hN hdepth
      let input (cmd : ContourCommand q.K) (waiting : List (idealTrace).Frame) :=
        ((idealTrace).par (((.inr (.inr cmd) : TerminalCall (ScoreStack.StackRequest e q.K) q.K),
          waiting), a)).1.contour
      let rootOf (waiting : List (idealTrace).Frame) := idealRoot waiting a
      let canonical (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
          Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
      c * (X.W + 1) + 2 * (encNat word).length + 1 ≤ W →
      motions a = moves →
      (∀ (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P),
        let row (g i : ℕ) : Row concreteParams.m := ⟨.ofTask τ, ofEnv σ, ⟨M, g, i⟩⟩
        let slack g := dyadicSlack (groups M) g
        let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
        let count g := descCount concreteParams.m p.walk q.N (slack g)
        let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P
          (ofEnv σ) x.val read.position
        ∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
          (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
          ∀ t ≤ groupRate * slack g, ∀ u ≤ t + 20,
          ∀ (stack : List (idealOps).Frame) (live : ℕ × VertexMemory),
            let operand := (idealOps).par ((operandRoute t true u, stack), a)
            X.Inv live → live.1 = x.val →
            X.Occurs operand → operand.forward.context.row = some (row g c) →
            operand.call = some ⟨signal, j, t⟩ →
            readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
              (slack g) P (ofEnv σ) x.val read u, live)) →
      ∀ (n : ℕ) (cmd : ContourCommand q.K) (waiting : List (idealTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ TerminalState q.K) × ℕ)
        (budget : ℕ),
      let root := rootOf waiting
      let entry : TerminalCall (ScoreStack.StackRequest e q.K) q.K := .inr (.inr cmd)
      Inv (cursor, memory) → (∃ τ M σ port, root = canonical τ M σ port) →
      raw.RunsTo (input cmd waiting)
        (terminalGraphReply p rounds q.N F a resolve (accept root) moves root)
        (raw.start (input cmd waiting), none) cursor out →
      ((idealTrace).encFrame (entry, none)).length ≤ W → budget ≤ W →
      0 < n → (root.query.getD ⟨0, 0, 0⟩).budget = n → root.modulus = P →
      root.roof = p.roof →
      2 * (encTerminalCall (ScoreStack.encRequest e q.K) q.K entry).length + coeff * n ≤ budget →
      Calls (idealTrace).body (idealTrace).encFrame (encMotionState encVertexMemory) a W
        waiting (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) (fun _ => True) := by
  subst hrounds hclassify hθc hbound
  obtain ⟨c, coeff, run⟩ := idealScored_contour_graph_calls (F := F) (e := e) (p := p)
    (rounds := concreteParams.k) (widths := widths) (hw := hw) (hwidth := hwidth) (init := init)
    (hinit := hinit) (depth := depth) (hN := hN) (hdepth := hdepth) (henv := henv)
    (hgroup := hgroup) (hkind := hkind) (lookup := lookup) (hlookup := hlookup) (rate := rate)
    (tally := tally) (start := start) (startSpace := startSpace) (numericCap := numericCap)
    (numericCapSpace := numericCapSpace) (place := place) (placeSpace := placeSpace)
    (forward := forward) (classify := .correction) (θ := concreteParams.θ)
    (bound := q.c + 4 + q.margin) (hlimit := hlimit) (hlimitSize := hlimitSize)
    (hvalue := hvalue) hq hs (by positivity) hrate
  refine ⟨c, coeff, ?_⟩
  intro a hp hmodulus hroof hexponent B digitBits hwidths hbits P capacity read keep exposed
      groupRate Inv space live hlive hforward hvalueInv hcapacity
  obtain ⟨X, invEq, widthEq, contour⟩ :=
    run a hp hmodulus hroof hexponent hwidths hbits space live hlive hforward hvalueInv hcapacity
  refine ⟨X, invEq, widthEq, ?_⟩
  intro word W resolve keptRead accept initialRow moves raw input rootOf canonical hW
    hmotion digits
  -- The machine rates of `idealScored_contour_graph_calls`: the read rate `R` and twice it.
  let R := idealReadRate q p.walk s.ηBits
  have overhead : clampedUpdateOverhead concreteParams.m p.walk q.N ≤ R := le_max_left _ _
  have retention : retentionExpressionRate concreteParams.m p.walk q.N (q.c + 4 + q.margin)
      s.ηBits ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have visits := descriptorVisits_ideal hq hs a widths hw hwidth init hinit depth hN hdepth
    henv hgroup hkind lookup hlookup motions fallback hread rate R (2 * R) hlimit hlimitSize
    hvalue hp hmodulus hroof hwidths hbits (by omega) le_rfl (by omega) hrate hexponent hmotion X
    (fun l h => by rw [invEq] at h; exact h) digits
  exact contour word W hW fun _ _ _ _ τ M σ _ _ _ x => ⟨visits τ M σ x, digits τ M σ x⟩

end Cslib.Complexity.PairedTimeLayerFamily
