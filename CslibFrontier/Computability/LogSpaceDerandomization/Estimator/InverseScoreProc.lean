/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputStack
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Inverse score digit reads

The retained-score procedure gets its source, row and digit place from the waiting tally
request and the replayed row context. Its first call checks the live word. On acceptance
it uses the existing ordinal, exposure and row-output routes.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

open Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open SourceTour.GuardedMotion.Stack.ActiveTrail

variable {m K capacity : ℕ} {e : NumExpr RowOutputInput}

/-- The score input frames the retained row query and recovered source before the digit place. -/
abbrev encScoreInput (K : ℕ) := encPair (SourceTour.encRetainedSourceInput K) encNat

/-- The replayed row context precedes the tally precision and waiting tour request. -/
abbrev encReplayedScoreInput (m K : ℕ) :=
  encPair (encContext (m := m)) (encPair encNat (SourceTour.encScoredQuery K))

/-- A forward or reverse read selects the originating source and its absolute digit place.
The row query comes from the current row context. The live word is checked by the procedure. -/
def replayedScoreInput (c : Context m) (t : ℕ)
    (waiting : ScoreTerminalTour.Request (SourceTour.Node K) (SourceTour.Candidate K)) :
    Option ((KeptVisitInput × SourceTour.Node K) × ℕ) :=
  c.query.bind fun q => (ScoreTerminalTour.digitOffset t waiting 0).map fun (origin, i) =>
    ((q, origin), t + 4 - i)

/-- Replaying the waiting request to select the score input uses space linear in
the encoded row, precision and request. -/
theorem replayedScoreInput_space :
    ComputableInSpace (fun (c, t, waiting) => replayedScoreInput c t waiting)
      (encReplayedScoreInput m K) (encOption (encScoreInput K))
      fun x => (encReplayedScoreInput m K x).length := by
  let er := SourceTour.encScoredQuery K
  let eh := encPair encNat er
  have hc := fst (encContext (m := m)) eh
  have hq := budget_query hc
  have ht := (snd (encContext (m := m)) eh).fst'
  have hw := (snd (encContext (m := m)) eh).snd'
  have hoff := budget_comp_linear ScoreTerminalTour.digitOffset_inSpace
    (budget_prod ht (budget_prod hw (budget_const 0)))
  let ep := encPair encNat encKeptVisitInput
  let ed := encPair (SourceTour.encNode K) encNat
  let eo := encOption ed
  have hp := fst ep ed
  have hf := snd ep ed
  have hout := budget_optionSome (budget_prod (budget_prod hp.snd' hf.fst')
    (budget_natSub (budget_natAdd hp.fst' (budget_const 4)) hf.snd'))
  have hchosen := optionElimSnd (budget_const none) hout
  let pair := encPair encNat eo
  have hswap := fst pair encKeptVisitInput
  have hrow := budget_comp_linear hchosen
    (budget_prod (budget_prod hswap.fst' (snd pair encKeptVisitInput)) hswap.snd')
  have h := budget_comp_linear (optionElimSnd (budget_const none) hrow)
    (budget_prod (budget_prod ht hoff) hq)
  refine h.of_enc_eq ?_
  rintro ⟨c, t, waiting⟩
  unfold replayedScoreInput
  cases hq : c.query <;> cases hoff : ScoreTerminalTour.digitOffset t waiting 0 <;>
    simp [hq, hoff, encScoreInput, SourceTour.encRetainedSourceInput]

/-- A successful live selection gives the same input when the stack replays the
waiting request with the word register omitted. -/
theorem replayedScoreInput_of_offset {c : Context m} {q : KeptVisitInput} {t word i : ℕ}
    {waiting : ScoreTerminalTour.Request (SourceTour.Node K) (SourceTour.Candidate K)}
    {origin : SourceTour.Node K} (hq : c.query = some q)
    (hoff : ScoreTerminalTour.digitOffset t waiting word = some (origin, i)) :
    replayedScoreInput c t waiting = some ((q, origin), t + 4 - i) := by
  have hw := ScoreTerminalTour.digitOffset_zero hoff
  subst word
  simp [replayedScoreInput, hq, hoff]

/-- The replayed row context precedes the tally precision and waiting walk request. -/
abbrev encReplayedPortScoreInput (m K : ℕ) :=
  encPair (encContext (m := m)) (encPair encNat (encScoredWalkQuery K))

private def scoreStartOrdinal : WalkState K → Option ℕ
  | .node (.select (.start port)) => some port.val
  | _ => none

private theorem scoreStartOrdinal_space (K : ℕ) :
    ComputableInSpace (scoreStartOrdinal (K := K)) (encWalkState K) (encOption encNat)
      fun x => (encWalkState K x).length := by
  let ordinal := fun port : Fin K => some port.val
  have mapped := budget_finite_encFinite (encC := encOption encNat) ordinal
    (budget_id (enc := encFinite (Fin K)) (.refl _))
  have start := budget_comp_linear (optionElim none mapped) (encState_start_field0?_inSpace K)
  have select := budget_comp_linear (optionElim none start)
    (encTerminalState_select_field0?_inSpace K)
  refine (budget_comp_linear (optionElim none select)
    (encWalkState_node_field0?_inSpace K)).of_enc_eq ?_
  rintro (_ | (k | _ | _ | _))
  · rfl
  · cases k <;> rfl
  all_goals rfl

/-- Recover the port position selected by a waiting scored request. The row guard
and schedule node are supplied separately. -/
def replayedPortScorePosition (t : ℕ)
    (waiting : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) : Option Entry := do
  let (origin, offset) ← ScoreTerminalTour.digitOffset t waiting 0
  let ordinal ← scoreStartOrdinal origin
  return ⟨ordinal, t + 4 - offset⟩

/-- The scored port position is reconstructed in linear space from its precision
and waiting request. It does not need the enclosing row or the input. -/
theorem replayedPortScorePosition_space (K : ℕ) :
    ComputableInSpace (fun x => replayedPortScorePosition (K := K) x.1 x.2)
      (encPair encNat (encScoredWalkQuery K)) (encOption encEntry)
      fun x => (encPair encNat (encScoredWalkQuery K) x).length := by
  let er := encScoredWalkQuery K
  have ht := fst encNat er
  have hw := snd encNat er
  have hoff := budget_comp_linear ScoreTerminalTour.digitOffset_inSpace
    (budget_prod ht (budget_prod hw (budget_const 0)))
  let ed := encPair (encWalkState K) encNat
  let ep := encPair encNat ed
  have hport := budget_comp_linear (scoreStartOrdinal_space K) (snd encNat ed).fst'
  have hplace := budget_natSub (budget_natAdd (fst encNat ed) (budget_const 4))
    (snd encNat ed).snd'
  have entry := encEntry_mk_budget (snd ep encNat) (budget_comp_linear hplace (fst ep encNat))
  have choose := optionElimSnd (budget_const (encIn := ep) none)
    (budget_optionSome entry)
  have digit := optionElimSnd (budget_const (encIn := encNat) none)
    (budget_comp_linear choose (budget_prod (budget_id (enc := ep) (.refl _)) hport))
  refine (budget_comp_linear digit (budget_prod ht hoff)).of_enc_eq ?_
  rintro ⟨t, waiting⟩
  unfold replayedPortScorePosition
  cases hoff : ScoreTerminalTour.digitOffset t waiting 0 with
  | none => simp [hoff]
  | some found =>
    obtain ⟨origin, offset⟩ := found
    cases hs : scoreStartOrdinal origin <;> simp [hoff, hs]

/-- The scored port position is the origin's port and the requested precision
minus the offset, including the score word's four leading places. -/
theorem replayedPortScorePosition_of_offset {t word offset : ℕ} {port : Fin K}
    {waiting : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)}
    (hoff : ScoreTerminalTour.digitOffset t waiting word =
      some (.node (.select (.start port)), offset)) :
    replayedPortScorePosition t waiting = some ⟨port.val, t + 4 - offset⟩ := by
  have hw := ScoreTerminalTour.digitOffset_zero hoff
  subst word
  simp [replayedPortScorePosition, hoff, scoreStartOrdinal]

/-- Replay the scheduled entry of a scored walk digit request. Only a start port in an active
row supplies an entry. The live word is checked by the procedure. -/
def replayedPortScoreInput (e : NumExpr RowOutputInput) (c : Context m) (t : ℕ)
    (waiting : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (node : Option e.ScheduledNode := none) : Option (NumericEntry e) :=
  c.query.bind fun _ => (replayedPortScorePosition t waiting).map fun position => ⟨node, position⟩

/-- Replay uses space linear in the encoded row, precision and waiting walk request. -/
theorem replayedPortScoreInput_space (e : NumExpr RowOutputInput)
    (node : Option e.ScheduledNode := none) :
    ComputableInSpace (fun (c, t, waiting) => replayedPortScoreInput e c t waiting node)
      (encReplayedPortScoreInput m K) (encOption (encNumericEntry e))
      fun x => (encReplayedPortScoreInput m K x).length := by
  let et := encPair encNat (encScoredWalkQuery K)
  have hrow := budget_optionIsSome (budget_query (fst (encContext (m := m)) et))
  have input := budget_comp_linear (replayedPortScorePosition_space K)
    (snd (encContext (m := m)) et)
  have entry := encNumericEntry_mk_budget e (budget_const node) (budget_id (enc := encEntry)
    (.refl _))
  have choose := optionElim (encE := encOption (encNumericEntry e)) none (budget_optionSome entry)
  refine (budget_ite hrow (budget_comp_linear choose input) (budget_const none)).of_enc_eq ?_
  rintro ⟨c, t, waiting⟩
  unfold replayedPortScoreInput
  cases hq : c.query <;> cases hs : replayedPortScorePosition t waiting <;> simp [hq, hs]

/-- At a start-port origin the replay reads that port at the offset's absolute place. -/
theorem replayedPortScoreInput_of_offset (e : NumExpr RowOutputInput)
    {c : Context m} {q : KeptVisitInput} {t word offset : ℕ} {port : Fin K}
    {waiting : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)}
    (node : Option e.ScheduledNode) (hq : c.query = some q)
    (hoff : ScoreTerminalTour.digitOffset t waiting word =
      some (.node (.select (.start port)), offset)) :
    replayedPortScoreInput e c t waiting node =
      some ⟨node, ⟨port.val, t + 4 - offset⟩⟩ := by
  simp [replayedPortScoreInput, hq, replayedPortScorePosition_of_offset hoff]

/-- The guard tag has no payload. Recursive requests carry their existing row routes. -/
abbrev encInverseScoreRequest (e : NumExpr RowOutputInput) (K : ℕ) :=
  encSum encUnit (encRequest e K)

/-- Tag the guard reply separately from ordinary ordinal and row replies. -/
abbrev encInverseScoreAnswer (K : ℕ) := encSum encBool (OrdinalStack.encReply K)

private abbrev scoreAnswer : Bool ⊕ OrdinalStack.Reply K → OrdinalStack.Reply K :=
  Sum.elim (fun _ => .inl false) id

private def admitsRead (answer : Bool ⊕ OrdinalStack.Reply K) : Bool :=
  answer.elim id (fun _ => false)

private def inverseBody {I Q : Type} {eq : Q ↪ List Bool} {input : I ↪ List Bool}
    (reader : Proc input eq (OrdinalStack.encReply K) encDig) :
    Proc input (encSum encUnit eq) (encInverseScoreAnswer K)
      ScoreTerminalTour.encProbeReply :=
  let call := reader.mapAsk (Sum.inr ∘ Prod.snd) (budget_sumInr (snd _ _))
  let reply := call.mapAns scoreAnswer
    (sumElim (budget_const (Sum.inl false : OrdinalStack.Reply K)) (budget_id (.refl _)))
  reply.map (Sum.inr ∘ Prod.snd) (budget_sumInr (snd _ _))

private def emptyScoreInput (K : ℕ) : (KeptVisitInput × SourceTour.Node K) × ℕ :=
  ((⟨0, 0, 0⟩, .motion (.complete [])), 0)

private def inverseWith {I Q : Type} {eq : Q ↪ List Bool} {input : I ↪ List Bool}
    (reader : Proc input eq (OrdinalStack.encReply K) encDig) (empty : I) :
    Proc (encOption input) (encSum encUnit eq)
      (encInverseScoreAnswer K) ScoreTerminalTour.encProbeReply :=
  let k := inverseBody reader
  let guarded := k.askGuard (.inl ()) (.inl false) admitsRead
    (sumElim (budget_id (.refl _)) (budget_const false))
  let hp := budget_id (enc := encOption (input)) (.refl _)
  let lifted : Proc (encOption (input)) (encSum encUnit eq)
      (encInverseScoreAnswer K) ScoreTerminalTour.encProbeReply :=
    guarded.comap (fun q => q.getD empty)
      (budget_optionGetD empty hp)
  lifted.guard (.inl false) (budget_optionIsSome hp)

/-- Execute a recovered inverse read only after checking the live word. A missing replay
or rejected guard gives a negative reply. -/
def inverseScoreProc (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ) (c : RowAccessClass)
    (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    Proc (encOption (encScoreInput K)) (encInverseScoreRequest e K)
      (encInverseScoreAnswer K) ScoreTerminalTour.encProbeReply :=
  inverseWith (scoreProc e m walk capacity N K c θ b precision node) (emptyScoreInput K)

/-- Execute a walk score read using the replayed numeric entry after checking the live word. -/
def inversePortScoreProc (e : NumExpr RowOutputInput) (K limit : ℕ) :
    Proc (encOption (encNumericEntry e)) (encInverseScoreRequest e K)
      (encInverseScoreAnswer K) ScoreTerminalTour.encProbeReply :=
  inverseWith (numericEntryProc e K limit) ⟨none, ⟨0, 0⟩⟩

private theorem inverseWith_runsTo_of_guard {S I Q : Type} {eq : Q ↪ List Bool} {ei : I ↪ List Bool}
    (reader : Proc ei eq (OrdinalStack.encReply K) encDig) (empty : I)
    (input : Option I) (s : S) (accepted : Bool)
    (oracle : Unit ⊕ Q → S →
      (Bool ⊕ OrdinalStack.Reply K) × S)
    (hguard : input.isSome → oracle (.inl ()) s = (.inl accepted, s))
    (read : I → Dig)
    (hread : ∀ params, input = some params → accepted = true →
      let k := reader
      let scoreOracle := fun req live =>
        (oracle (.inr req) live).map (Sum.elim (fun _ => .inl false) id) id
      k.raw.RunsTo params scoreOracle (k.start params, none) s (read params, s)) :
    let k := inverseWith reader empty
    k.raw.RunsTo input oracle (k.start input, none) s
      (if accepted then input.elim (.inl false) (fun p => .inr (read p)) else .inl false, s) := by
  intro k
  have h := k.runsTo_raw input oracle s
  suffices he : (k.script input).run oracle s =
      (if accepted then input.elim (.inl false) (fun p => .inr (read p)) else .inl false, s) by
    rwa [he] at h
  change ((inverseWith reader empty).script input).run
    oracle s = _
  rw [inverseWith, Proc.run_guard]
  cases input with
  | none => cases accepted <;> simp
  | some params =>
    rw [show (some params).isSome = true from rfl, ite_eq_left rfl, Proc.script_comap]
    change ((Proc.askGuard (inverseBody reader) _ _ _ _).script
      params).run oracle s = _
    rw [Proc.askGuard_script (inverseBody reader)
      (.inl ()) (.inl false) admitsRead
      (sumElim (budget_id (.refl _)) (budget_const false)) params, Script.run_ask, hguard rfl]
    by_cases hw : accepted = true
    · simp only [hw, admitsRead, Sum.elim_inl, id_eq, ↓reduceIte, Option.elim_some]
      rw [inverseBody, Proc.script_map, Script.run_bind]
      let scoreOracle := fun req live => (oracle (.inr req) live).map scoreAnswer id
      let mapped := fun req live => (oracle req live).map scoreAnswer id
      rw [Proc.run_mapAns _ _ (oracle := mapped) (fun _ _ => rfl)]
      rw [Script.run_ret]
      let base := reader
      change Prod.map Sum.inr id (((base.script params).mapAsk Sum.inr).run mapped s) = _
      rw [Proc.run_mapAsk Sum.inr _ (oracle := scoreOracle) (fun _ _ => rfl),
        (base.runsTo_raw params scoreOracle s).unique (hread params rfl hw)]
      rfl
    · simp [hw, admitsRead, Script.run_ret]

private theorem inverseWith_runsTo {S I Q : Type} {eq : Q ↪ List Bool} {ei : I ↪ List Bool}
    (reader : Proc ei eq (OrdinalStack.encReply K) encDig) (empty : I)
    (input : Option I) (s : ℕ × S)
    (oracle : Unit ⊕ Q → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply K) × (ℕ × S))
    (hguard : input.isSome → oracle (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (read : I → Dig)
    (hread : ∀ params, input = some params → s.1 = 0 →
      let k := reader
      let scoreOracle := fun req live =>
        (oracle (.inr req) live).map (Sum.elim (fun _ => .inl false) id) id
      k.raw.RunsTo params scoreOracle (k.start params, none) s (read params, s)) :
    let k := inverseWith reader empty
    k.raw.RunsTo input oracle (k.start input, none) s
      (if s.1 = 0 then input.elim (.inl false) (fun p => .inr (read p)) else .inl false, s) := by
  have answer params selected (checked : decide (s.1 = 0) = true) :=
    hread params selected (of_decide_eq_true checked)
  simpa only [decide_eq_true_eq] using
    inverseWith_runsTo_of_guard reader empty input s (decide (s.1 = 0)) oracle hguard read answer

/-- The live guard either rejects without any score call or runs the retained-score reader
at the replayed source and place. A missing replay makes no calls at all. -/
theorem inverseScoreProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (input : Option ((KeptVisitInput × SourceTour.Node K) × ℕ)) (s : ℕ × S)
    (oracle : Unit ⊕ Request e K → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply K) × (ℕ × S))
    (hguard : input.isSome → oracle (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (read : ((KeptVisitInput × SourceTour.Node K) × ℕ) → Dig)
    (node : Option e.ScheduledNode := none)
    (hread : ∀ params, input = some params → s.1 = 0 →
      let k := scoreProc e m walk capacity N K c θ b precision node
      let scoreOracle := fun req live =>
        (oracle (.inr req) live).map (Sum.elim (fun _ => .inl false) id) id
      k.raw.RunsTo params scoreOracle (k.start params, none) s (read params, s)) :
    let k := inverseScoreProc e m walk capacity N K c θ b precision node
    k.raw.RunsTo input oracle (k.start input, none) s
      (if s.1 = 0 then input.elim (.inl false) (fun p => .inr (read p)) else .inl false, s) :=
  inverseWith_runsTo _ _ input s oracle hguard read hread

/-- The guarded walk score reader returns the requested digit at a replayed start port
and preserves the live state. -/
theorem inversePortScoreProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (K limit : ℕ)
    (input : Option (NumericEntry e)) (s : ℕ × S)
    (oracle : Unit ⊕ Request e K → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply K) × (ℕ × S))
    (hguard : input.isSome → oracle (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (read : NumericEntry e → Dig)
    (hread : ∀ entry, input = some entry → s.1 = 0 → entry.position.ordinal < limit →
      oracle (.inr (.inr (.inl entry))) s = (.inr (.inr (.inr (.inr (read entry)))), s)) :
    let k := inversePortScoreProc e K limit
    k.raw.RunsTo input oracle (k.start input, none) s
      (if s.1 = 0 then
        input.elim (.inl false) (fun p =>
          .inr (if p.position.ordinal < limit then read p else zeroDig))
        else .inl false, s) := by
  apply inverseWith_runsTo _ _ input s oracle hguard
  intro entry he hz
  apply numericEntryProc_runsTo
  intro hi
  rw [hread entry he hz hi]
  rfl

/-- The scored tour's inverse probe can use the composed retained-score run as its digit
callback. The live guard rejects malformed words before any row read. -/
theorem inverseProbe_runsTo_with_score {S φ β : Type}
    (motion : Tour S (SourceTour.Node K) (SourceTour.Candidate K) φ β)
    (motionReply : φ → S → β × S) (e : NumExpr RowOutputInput)
    (walk capacity N : ℕ) (kind : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (root : Context m) (q : KeptVisitInput) (hq : root.query = some q)
    (t : ℕ) (origin : SourceTour.Node K) (i w : ℕ) (digit : Dig) (s : ℕ × S)
    (read : SourceTour.Node K → S → ℕ → Dig)
    (oracle : Unit ⊕ Request e K → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply K) × (ℕ × S))
    (hguard : oracle (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (hread : ∀ origin j, s.1 = 0 →
      let body := scoreProc e m walk capacity N K kind θ b precision
      let params := ((q, origin), j)
      let ask := fun req live => (oracle (.inr req) live).map (Sum.elim (fun _ => .inl false) id) id
      body.raw.RunsTo params ask (body.start params, none) s (read origin s.2 j, s)) :
    let k := ScoreTerminalTour.inverseProbe
      (encK := SourceTour.encNode K) (encI := SourceTour.encCandidate K)
    let waiting := ScoreTerminalTour.Request.pre (.score origin (.pending i w digit)) (.score .read)
    let score := inverseScoreProc e m walk capacity N K kind θ b precision
    let routed : ScoreTerminalTour.ProbeRequest → ℕ × S →
        (Bool ⊕ Dig) × (ℕ × S) :=
      fun tag live => match tag with
        | .guard => (.inl (ScoreTerminalTour.inverseProbeOffset t waiting live.1).isSome, live)
        | .digit => (score.script (replayedScoreInput root t waiting)).run oracle live
    k.raw.RunsTo waiting routed (k.start waiting, none) s
      (ScoreTerminalTour.reply motion t read motionReply waiting s) := by
  intro k waiting score routed
  exact (ScoreTerminalTour.inverseProbe_runsTo motion t read motionReply routed origin i w digit s
    rfl (fun a j hoff => by
      have hw : s.1 = 0 := by
        by_contra hn
        rw [ScoreTerminalTour.inverseProbeOffset_ne_zero t waiting hn] at hoff
        cases hoff
      have hselect : replayedScoreInput root t waiting = some ((q, a), t + 4 - j) :=
        replayedScoreInput_of_offset hq (ScoreTerminalTour.digitOffset_of_inverseProbeOffset t hoff)
      change (score.script (replayedScoreInput root t waiting)).run oracle s = _
      rw [hselect]
      have h := inverseScoreProc_runsTo e m walk capacity N K kind θ b precision
        (some ((q, a), t + 4 - j)) s oracle (fun _ => hguard)
        (fun ⟨(_, source), place⟩ => read source s.2 place) none
        (fun params he valid => by
          obtain rfl := Option.some.inj he
          exact hread a (t + 4 - j) valid)
      simpa only [hw, ↓reduceIte, Option.elim_some] using
        (score.runsTo_raw (some ((q, a), t + 4 - j)) oracle s).unique h)).1

private theorem inverseWith_saves {I Q : Type} {eq : Q ↪ List Bool} {ei : I ↪ List Bool}
    (body : Proc ei eq (OrdinalStack.encReply K) encDig) (empty : I) :
    let k := inverseWith body empty
    ∀ {input : Option I} {z : k.Z}
      {req : Unit ⊕ Q}, k.Saves input z req →
      ∃ params, input = some params ∧
        ((req = .inl () ∧ (k.enc z).length = 0) ∨
          ∃ source frame, req = .inr source ∧ body.Saves params frame source ∧
            (k.enc z).length + 2 * (encSum encUnit eq req).length + 1 =
              (body.enc frame).length + 2 * (eq source).length + 4) := by
  intro k input z req hs
  cases input with
  | none => exact False.elim hs
  | some params =>
    refine ⟨params, rfl, ?_⟩
    rcases Proc.askGuard_saves (inverseBody body)
        (.inl ()) (.inl false) admitsRead
        (sumElim (budget_id (.refl _)) (budget_const false))
        (p := params) (q := req) hs with h | ⟨frame, hf, hlen⟩
    · exact .inl h
    · obtain ⟨source, hsource, rfl⟩ : ∃ source, body.Saves params frame source ∧
          req = .inr source := hf
      refine .inr ⟨source, frame, rfl, hsource, ?_⟩
      change (k.enc z).length = (body.enc frame).length + 1 at hlen
      rw [hlen]
      simp only [encSum_inr, List.length_cons]
      omega

/-- A guarded digit read saves an empty guard frame. A recursive call carries the
retained-score frame and its original request, each with a dispatch tag. -/
theorem inverseScoreProc_saves (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    let k := inverseScoreProc e m walk capacity N K c θ b precision node
    let body := scoreProc e m walk capacity N K c θ b precision node
    ∀ {input : Option ((KeptVisitInput × SourceTour.Node K) × ℕ)} {z : k.Z}
      {req : Unit ⊕ Request e K}, k.Saves input z req →
      ∃ params, input = some params ∧
        ((req = .inl () ∧ (k.enc z).length = 0) ∨
          ∃ source frame, req = .inr source ∧ body.Saves params frame source ∧
            (k.enc z).length + 2 * (encInverseScoreRequest e K req).length + 1 =
              (body.enc frame).length + 2 * (encRequest e K source).length + 4) :=
  inverseWith_saves _ _

/-- The guarded port read suspends only for a live-word guard or its selected numeric
entry. The local payload has at most one bit. -/
theorem inversePortScoreProc_saves (e : NumExpr RowOutputInput) (K limit : ℕ) :
    let k := inversePortScoreProc e K limit
    ∀ {input : Option (NumericEntry e)} {z : k.Z}
      {req : Unit ⊕ Request e K}, k.Saves input z req →
      ∃ entry, input = some entry ∧
        (req = .inl () ∨ (entry.position.ordinal < limit ∧
          req = .inr (.inr (.inl entry)))) ∧ (k.enc z).length ≤ 1 := by
  intro k input z req saved
  obtain ⟨entry, he, guard | ⟨source, frame, rfl, hs, size⟩⟩ :=
    inverseWith_saves (numericEntryProc e K limit) ⟨none, ⟨0, 0⟩⟩ saved
  · exact ⟨entry, he, .inl guard.1, guard.2.le.trans (by decide)⟩
  · obtain ⟨hi, rfl, hf⟩ := numericEntryProc_saves e K limit hs
    let r : Request e K := .inr (.inl entry)
    change (k.enc z).length + 2 * (encInverseScoreRequest e K (.inr r)).length + 1 =
      ((numericEntryProc e K limit).enc frame).length + 2 * (encRequest e K r).length + 4 at size
    rw [show (encInverseScoreRequest e K (.inr r)).length = (encRequest e K r).length + 1
      by simp only [encInverseScoreRequest, length_encSum, Sum.elim_inr], hf] at size
    exact ⟨entry, he, .inr ⟨hi, rfl⟩, by omega⟩

/-- A guard request or the finite node that starts the port's relative schedule.
The port ordinal and digit place are supplied by replay. -/
abbrev encCompactPortRead (e : NumExpr RowOutputInput) :=
  encSum encUnit (encFinite e.ScheduledNode)

/-- The guarded score reader sends only the selected finite node to its numeric
callee. The full entry is used to decide the ordinal guard in scratch. -/
def compactPortReadProc (e : NumExpr RowOutputInput) (K limit : ℕ) :
    Proc (encOption (encNumericEntry e)) (encCompactPortRead e)
      (encInverseScoreAnswer K) ScoreTerminalTour.encProbeReply :=
  inverseWith (numericEntryWithRoute e K limit entryNode (entryNode_space e)) ⟨none, ⟨0, 0⟩⟩

/-- A compact score reader returns the scheduled port digit after the live-word and
ordinal checks, preserving the shared state. -/
theorem compactPortReadProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (K limit : ℕ)
    (input : Option (NumericEntry e)) (s : S) (accepted : Bool)
    (oracle : Unit ⊕ e.ScheduledNode → S →
      (Bool ⊕ OrdinalStack.Reply K) × S)
    (hguard : input.isSome → oracle (.inl ()) s = (.inl accepted, s))
    (read : NumericEntry e → Dig)
    (hread : ∀ entry, input = some entry → accepted = true → entry.position.ordinal < limit →
      oracle (.inr (entryNode entry)) s = (.inr (.inr (.inr (.inr (read entry)))), s)) :
    let k := compactPortReadProc e K limit
    k.raw.RunsTo input oracle (k.start input, none) s
      (if accepted then
        input.elim (.inl false) (fun p =>
          .inr (if p.position.ordinal < limit then read p else zeroDig))
        else .inl false, s) := by
  apply inverseWith_runsTo_of_guard _ _ input s accepted oracle hguard
  intro entry he hz
  apply numericEntryWithRoute_runsTo
  intro hi
  rw [hread entry he hz hi]
  rfl

/-- The guard and finite node requests occupy a fixed number of bits.
A waiting reader saves at most one bit in addition to the request tag. -/
theorem compactPortReadProc_saves (e : NumExpr RowOutputInput) (K limit : ℕ) :
    let k := compactPortReadProc e K limit
    ∀ {input : Option (NumericEntry e)} {z : k.Z}
      {req : Unit ⊕ e.ScheduledNode}, k.Saves input z req →
      ∃ entry, input = some entry ∧
        (req = .inl () ∨ (entry.position.ordinal < limit ∧ req = .inr (entryNode entry))) ∧
        (k.enc z).length ≤ 1 ∧
        (encCompactPortRead e req).length ≤ Nat.card e.ScheduledNode + 1 := by
  intro k input z req saved
  obtain ⟨entry, he, guard | ⟨source, frame, rfl, hs, size⟩⟩ :=
    inverseWith_saves (numericEntryWithRoute e K limit entryNode (entryNode_space e))
      ⟨none, ⟨0, 0⟩⟩ saved
  · obtain ⟨rfl, size⟩ := guard
    exact ⟨entry, he, .inl rfl, size.le.trans (by decide), Nat.le_add_left ..⟩
  · obtain ⟨hi, rfl, length⟩ := numericEntryWithRoute_saves e K limit entryNode
      (entryNode_space e) hs
    change (k.enc z).length + 2 * (encCompactPortRead e (.inr (entryNode entry))).length + 1 =
      ((numericEntryWithRoute e K limit entryNode (entryNode_space e)).enc frame).length +
        2 * (encFinite e.ScheduledNode (entryNode entry)).length + 4 at size
    rw [length] at size
    simp only [encCompactPortRead, length_encSum, Sum.elim_inr] at size
    have request := (length_encFinite_lt (entryNode entry)).le
    exact ⟨entry, he, .inr ⟨hi, rfl⟩, by omega, Nat.add_le_add_right request _⟩

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

end
