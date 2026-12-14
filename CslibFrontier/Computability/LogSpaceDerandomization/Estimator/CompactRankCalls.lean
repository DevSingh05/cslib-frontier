/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CompactRankPort

/-!
# Bucket rank on compact estimator frames

A structural rank request keeps its rank or pass tag and the controller's local state.
The two-pass rank uses the shared bucket controller, with its tally calls certified
on the compact estimator stack. Guarded detector calls use the same rank proof after
replaying the selected score row and projecting the detector history.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace ActiveTrail

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.StreamArithmetic
open ContributionStack ScoreStack.BucketRank RowOutputStack

variable {K : ℕ} (e : NumExpr RowOutputInput)

local notation "Host" => WalkCall (WalkTallyRequest e K) K
local notation "Ranked" => RoutedRequest (Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall))
local notation "encRanked" => encWalkPortRankRequest e K
local notation "Packed" => Ranked ⊕ PortLeafRequest
local notation "PortCall" => Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)
local notation "CompactCall" => PortCall ⊕ PortLeafRequest
local notation "Compact" => RoutedRequest CompactCall
local notation "physical" => encCompactPortRankRequest e K
local notation "encPacked" => encSum encRanked encPortLeafRequest

variable {α : Type} {ea : α ↪ List Bool} (roof : α → ℕ)
  (roofSpace : ComputableInSpace roof ea encUnary fun a => (ea a).length.log2)

section PassCalls

variable {Par S B : Type} {ep : Par ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool}
  (P : ProcSystem ea ep (encRankPortCall e K) eb (encPair encNat es))
  (protocol : Protocol (encRankPortCall e K) eb) (k : ℕ)
  (fallback : RoutedReply B k)

local notation "ranked" => routedSystem protocol P k roof roofSpace
local notation "compact" => compactPortEvaluator e roof roofSpace (ranked) fallback
local notation "frame" => compactPortFrame e roof roofSpace (ranked) fallback
local notation "history" => compactPortFrameHistory e roof roofSpace (ranked) fallback
local notation "passFrame" => routedPassFrame protocol P k roof roofSpace

/-- A compact rank pass calls its tally and returns the tally's reply unchanged. -/
theorem compactPortEvaluator_rankPass_calls (enabled : protocol.isTally protocol.tally)
    (a : α) (previous : Bool) (waiting : List (compact).Frame)
    (s : ℕ × S) (reply : B) (W n fuel : ℕ) (AnswerOk : RoutedReply B k → Prop) :
    let pass := passFrame previous
    let live := frame pass
    let req : Ranked := .inl protocol.tally
    let result : RoutedReply B k := .inr (.inr reply)
    ((compact).encFrame live).length ≤ W →
    ((compact).encFrame live).length + 1 + n ≤ fuel →
    (encPair encNat es s).length ≤ W →
    Calls (compact).body (compact).encFrame (encPair encNat es) a W (live :: waiting)
      ((frame (req, none), none), s) n (result, s) AnswerOk →
    Calls (compact).body (compact).encFrame (encPair encNat es) a W waiting
      ((frame (pass.1, none), none), s) fuel (result, s) AnswerOk := by
  intro pass live req result fits cost room child
  let call : RankEntry PortCall ⊕ PassCall PortCall := .inr (previous, .inr protocol.tally)
  have tag : pass.1 = .inr call := routedPassFrame_request protocol P k roof roofSpace previous
  have entry : ((compact).encFrame (frame (pass.1, none))).length ≤ W := by
    refine le_trans ?_ fits
    let _ := (compact).finite
    change (encPair physical (encOption (compact).encZ) ((live.1, none))).length ≤
      (encPair physical (encOption (compact).encZ) live).length
    simp only [length_encPair, encOption_none, List.length_nil]
    omega
  have dispatch := compactPortEvaluator_rank_body e roof roofSpace (ranked) fallback a call
    waiting none none s
  rw [← tag, routed_pass_request protocol P k roof roofSpace enabled a previous (history a waiting)
    s] at dispatch
  have returned := compactPortEvaluator_rank_body e roof roofSpace (ranked) fallback a call
    waiting pass.2 (some result) s
  rw [← tag, Prod.eta, routed_pass_return protocol P k roof roofSpace enabled a previous
    (history a waiting) s result] at returned
  exact .call dispatch entry room child (.ret returned fits room child.answer_ok) cost le_rfl

/-- The compact pass exposes the same scoped tally history and precision marker
as the ordinary rank projection. -/
theorem compactPortEvaluator_rankPass_history (a : α) (entry : RankEntry PortCall)
    (previous : Bool) (waiting : List (compact).Frame)
    (saved : Option (Σ k, ((ranked).proc k).Z)) :
    let root : (ranked).Frame := (.inr (.inl entry), saved)
    routedHistory protocol P k roof roofSpace a
      (history a (frame (passFrame previous) :: frame root :: waiting)) =
      routedPassHistory protocol P k roof roofSpace entry previous a (history a waiting) := by
  intro root
  have trace : history a (frame (passFrame previous) :: frame root :: waiting) =
      (passFrame previous :: root :: history a waiting).map (fun f => (f.1, none)) := by
    rw [compactPortFrameHistory_cons, compactPortFrameHistory_cons, List.map_cons, List.map_cons,
      compactPortFrameHistory_erase]
  rw [trace, routedHistory_erase_waiting, routedHistory_pass]

/-- Both passes of the compact rank restore the live word and return the rank
digit from saturated tally counts at the two pass precisions. -/
theorem compactPortEvaluator_rank_calls_of_counts (enabled : protocol.isTally protocol.tally)
    (encodeCount : ℕ → B) (decodeCount : ∀ n, protocol.count (encodeCount n) = some n)
    (AnswerOk : α → RoutedReply B k → Prop)
    (digitOk : ∀ a d, AnswerOk a (.inl d))
    (wordOk : ∀ a r, AnswerOk a (.inr (.inl r))) :
    ∃ C : ℕ, ∀ (entry : RankEntry PortCall) (a : α) (waiting : List (compact).Frame)
      (bucket : ℕ → ℕ → Fin (k + 1)) (count : Bool → ℕ → Fin (k + 1))
      (s : S) (W tallyFuel fuel : ℕ),
      let u := min entry.place (roof a)
      let route : Ranked := .inr (.inl entry)
      let kind := routedRankKind protocol P k roof roofSpace
      let proc := (ranked).proc kind
      let params := (ranked).par ((route, history a waiting), a)
      let root (z : proc.Z) : (ranked).Frame := (route, some ⟨kind, z⟩)
      let pass (previous : Bool) := frame (passFrame previous)
      let allowance := max ((compact).encFrame (pass false)).length
        ((compact).encFrame (pass true)).length
      (∀ previous q, let v := if previous then u - 1 else u
        0 < q → q ≤ 2 ^ v → count previous q = bucket v q) →
      2 * (encRanked route).length + C + 3 ≤ W → allowance ≤ W →
      2 * (encRanked route).length + C + 2 + (allowance + 1 + tallyFuel) ≤ fuel →
      (encPair encNat es (2 ^ u, s)).length ≤ W →
      (∀ z previous q, q ≤ 2 ^ u →
        proc.Saves params z (.inr (.inr (previous, .inr protocol.tally))) →
        Calls (compact).body (compact).encFrame (encPair encNat es) a W
          (pass previous :: frame (root z) :: waiting)
          ((frame ((.inl protocol.tally, none) : (ranked).Frame), none), q, s) tallyFuel
          (.inr (.inr (encodeCount (count previous q).val)), q, s) (AnswerOk a)) →
      Calls (compact).body (compact).encFrame (encPair encNat es) a W waiting
        ((frame (route, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => (bucket v q).val) k u), 0, s) (AnswerOk a) := by
  obtain ⟨C, run⟩ := routed_rank_calls_of_tally_map protocol P k roof roofSpace (compact).body
    frame history 2 (compactPortEvaluator_rank_body e roof roofSpace (ranked) fallback)
    (fun a f waiting => ⟨none, compactPortFrameHistory_cons e roof roofSpace (ranked)
      fallback a f waiting⟩)
    (compactPortFrame_charge e roof roofSpace (ranked) fallback)
    encodeCount decodeCount AnswerOk digitOk wordOk
  refine ⟨C, ?_⟩
  intro entry a waiting bucket count s W tallyFuel fuel u route kind proc params root pass allowance
    hcount hframe hpass hcost hmax children
  refine run entry a waiting bucket count s W (allowance + 1 + tallyFuel) fuel hcount hframe
    hcost hmax ?_
  intro z previous q hq saved
  have passFits : ((compact).encFrame (pass previous)).length ≤ allowance := by
    cases previous
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..
  have live : (encPair encNat es (q, s)).length ≤ W := by
    simp only [length_encPair] at hmax ⊢
    have length := Turing.MultiTapeTM.length_encNat_mono (show q ≤ 2 ^ u from hq)
    omega
  exact compactPortEvaluator_rankPass_calls e roof roofSpace P protocol k fallback enabled a
    previous (frame (root z) :: waiting) (q, s) (encodeCount (count previous q).val) W tallyFuel
    (allowance + 1 + tallyFuel) (AnswerOk a) (passFits.trans hpass)
    (Nat.add_le_add_right (Nat.add_le_add_right passFits 1) tallyFuel) live
    (children z previous q hq saved)

end PassCalls

section NativeRank

open Cslib.Complexity

variable {α RPar C : Type} {ea : α ↪ List Bool} {encRPar : RPar ↪ List Bool}
  (ec : C ↪ List Bool) {m : ℕ}
  (F : PairedTimeLayerFamily ea)
  (row : ProcSystem ea encRPar (RowOutputStack.encRequest e K)
    (OrdinalStack.encReply K) (encPair encNat ec))
  (replayRow : RPar → Context m)
  (hcontext : ComputableInSpace replayRow encRPar encContext fun x => (encRPar x).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K) (ScoreStack.encReply K) m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
  (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision k : ℕ)
  (cap : α → ℕ) (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
  (unitScore : Option e.ScheduledNode) (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)

local notation "relative" => nativeRelativeWalkRankEvaluator ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace
local notation "protocol" =>
  Protocol.liftRequests (walkTallyRankProtocol e K) (NumExpr.ScopedSchedule.encRootedOperand e)
local notation "nativeRank" => routedSystem protocol relative k cap hcap
local notation "compactRank" => withNativeCompactWalkRank e ec F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
  numericCap numericCapSpace
local notation "frame" => compactPortFrame e cap hcap nativeRank (Sum.inl zeroDig)
local notation "history" => compactPortFrameHistory e cap hcap nativeRank (Sum.inl zeroDig)
local notation "rankKind" => routedRankKind protocol relative k cap hcap
local notation "rankPass" => routedPassFrame protocol relative k cap hcap
local notation "tallyParams" => nativeRelativeWalkRankParams ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
  numericCap numericCapSpace

/-- The selected pass on a compact native rank reconstructs the scoped row
and precision of the ordinary arithmetic rank. -/
noncomputable def nativeCompactWalkRankPassParams (entry : RankEntry PortCall) (previous : Bool)
    (a : α) (waiting : List (compactRank).Frame) : RankTallyParams m :=
  let fs := routedPassHistory protocol relative k cap hcap entry previous a (history a waiting)
  tallyParams fs a

local notation "passParams" => nativeCompactWalkRankPassParams e ec F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace

/-- The tally's physical pass and rank frames replay the selected pass parameters. -/
theorem nativeCompactWalkRankPass_parameters (entry : RankEntry PortCall) (previous : Bool)
    (a : α) (waiting : List (compactRank).Frame)
    (saved : Option (Σ k, ((nativeRank).proc k).Z)) :
    let root : (nativeRank).Frame := (.inr (.inl entry), saved)
    let seen := compactRankHostHistory e relative protocol k cap hcap (.inl zeroDig) a
      (frame (rankPass previous) :: frame root :: waiting)
    tallyParams seen a = passParams entry previous a waiting := by
  intro root seen
  have replay := compactPortEvaluator_rankPass_history e cap hcap relative protocol k
    (.inl zeroDig) a entry previous waiting saved
  unfold seen
  rw [compactRankHostHistory_project, replay]
  rfl

/-- A compact pass selects the capped precision, or its predecessor for the first pass. -/
theorem nativeCompactWalkRankPass_place (entry : RankEntry PortCall) (previous : Bool)
    (a : α) (waiting : List (compactRank).Frame) :
    let t := min entry.place (cap a)
    (passParams entry previous a waiting).place = if previous then t - 1 else t := by
  intro t
  let fs := routedPassHistory protocol relative k cap hcap entry previous a (history a waiting)
  have resolved := nativeRelativeWalkRankPass_place ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace entry previous a (history a waiting)
  change (tallyParams fs a).place = _
  rw [nativeRelativeWalkRankParams_project]
  exact resolved

/-- The compact rank returns the rank digit from restoring native tally replies
at its two reconstructed pass precisions. -/
theorem nativeCompactWalkRank_calls_of_tallies
    (AnswerOk : α → RoutedReply (WalkTallyTopReply K) k → Prop)
    (digitOk : ∀ a d, AnswerOk a (.inl d))
    (wordOk : ∀ a r, AnswerOk a (.inr (.inl r))) :
    ∃ R : ℕ, ∀ (rank : RankEntry PortCall) (a : α) (waiting : List (compactRank).Frame)
      (count : ℕ → ℕ → ℕ) (s : ℕ × C) (W n fuel : ℕ),
      let u := min rank.place (cap a)
      let entry : Ranked := .inr (.inl rank)
      let kind := rankKind
      let proc := (nativeRank).proc kind
      let params := (nativeRank).par ((entry, history a waiting), a)
      let root (z : proc.Z) : (nativeRank).Frame := (entry, some ⟨kind, z⟩)
      let pass (previous : Bool) := frame (rankPass previous)
      let passCharge := max ((compactRank).encFrame (pass false)).length
        ((compactRank).encFrame (pass true)).length
      passCharge ≤ W →
      2 * (encRanked entry).length + R + 3 ≤ W →
      2 * (encRanked entry).length + R + 2 + (passCharge + 1 + n) ≤ fuel →
      (encMotionState ec (2 ^ u, s)).length ≤ W →
      (∀ z previous q, q ≤ 2 ^ u →
        proc.Saves params z (.inr (.inr (previous, .inr (protocol).tally))) →
        Calls (compactRank).body (compactRank).encFrame (encMotionState ec)
          a W (pass previous :: frame (root z) :: waiting)
          ((frame ((.inl (protocol).tally, none) : (nativeRank).Frame), none), q, s) n
          (.inr (.inr (walkTallyLift (some (.inl
            (min k (count (passParams rank previous a waiting).place q)))))), q, s)
          (AnswerOk a)) →
      Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W waiting
        ((frame (entry, none), none), 0, s) fuel
        (.inl (scoreBucketRankDigit (fun v q => min k (count v q)) k u), 0, s)
        (AnswerOk a) := by
  let encodeCount (j : ℕ) : WalkTallyTopReply K := walkTallyLift (some (.inl j))
  obtain ⟨R, drive⟩ := compactPortEvaluator_rank_calls_of_counts e cap hcap relative protocol k
    (.inl zeroDig) ((Protocol.liftRequests_isTally_tally _ _).trans
      (walkTallyRankProtocol_isTally e K)) encodeCount
    (fun n => by rw [Protocol.liftRequests_count]; exact walkTallyRankProtocol_count e n)
    AnswerOk digitOk wordOk
  refine ⟨R, ?_⟩
  intro rank a waiting count s W n fuel u entry kind proc params root pass passCharge
    hpass hentry hcost hmax children
  let bucket (v q : ℕ) : Fin (k + 1) := ⟨min k (count v q), Nat.lt_succ_of_le (Nat.min_le_left ..)⟩
  let passCount (previous : Bool) := bucket (if previous then u - 1 else u)
  refine drive rank a waiting bucket passCount s W n fuel (fun _ _ _ _ => rfl)
    hentry hpass hcost hmax ?_
  intro z previous q bound saved
  have place := nativeCompactWalkRankPass_place e ec F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace rank previous a waiting
  have child := children z previous q bound saved
  rw [place] at child
  exact child

/-- A tally above a compact rank pass evaluates the walk bucket at that pass's
replayed owner and capped precision. -/
theorem nativeCompactWalkRank_pass_tally (entry : RankEntry PortCall) (previous : Bool)
    (a : α) (waiting : List (compactRank).Frame)
    (saved : Option (Σ k, ((nativeRank).proc k).Z))
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
    (word cursor : ℕ) (memory : C) (W fuel : ℕ) (Inv : ℕ × ℕ × C → Prop)
    (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let root : (nativeRank).Frame := (.inr (.inl entry), saved)
    let active := frame (rankPass previous) :: frame root :: waiting
    let params := passParams entry previous a waiting
    let owner := replayRoot rounds depth params.owner
    let count := nativeWalkBucketCount F a p rounds N owner capacity keep exposed moves read
      cursor params.place word
    let result : RoutedReply (WalkTallyTopReply K) k :=
      .inr (.inr (walkTallyLift (some (.inl (min k count)))))
    NativeCompactWalkTallyChildren e ec F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      active a keep exposed moves read W fuel Inv AnswerOk →
    Inv (word, cursor, memory) → AnswerOk result →
    Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W active
      ((frame ((.inl (protocol).tally, none) : (nativeRank).Frame), none), word, cursor, memory)
      fuel (result, word, cursor, memory) AnswerOk := by
  intro root active params owner count result children live accepted
  have found := nativeCompactWalkRankPass_parameters e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace entry previous a waiting saved
  have run := nativeCompactWalkTally_entry_calls e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace active a keep exposed moves read word cursor memory W fuel Inv
    AnswerOk children live
  dsimp only at found run
  rw [nativeRelativeWalkRankParams_waiting] at found
  rw [found] at run
  rw [Protocol.liftRequests_tally, walkTallyRankProtocol_tally]
  exact run accepted

local notation "scoreLift" => nativeRelativeWalkRankForwarding ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
  numericCap numericCapSpace
local notation "walkHost" => nativeWalkRankEvaluator ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "walkRaw" => nativeWalkRankTally m p rounds N capacity K depth F.dIn k hN hdepth
local notation "walkFrame" => nativeWalkRankFrame ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "probeFrame" => nativeWalkRankProbeFrame ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "scoreFrame" => compactRankBaseFrame e relative protocol k cap hcap (Sum.inl zeroDig)
local notation "scoreReplay" => compactPortProtocol (K := K) e cap hcap

private theorem nativeCompactWalkRank_score_frame_request (f : (walkHost).Frame) :
    (scoreReplay).representative (scoreFrame ((scoreLift).frame f)).1 = .inl (.inl f.1) := by
  let L := scoreLift
  have fresh := nativeRelativeWalkRankForwarding_fresh ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace f.1
  have route : (L.frame f).1 = .inl f.1 :=
    (L.frame_request f).trans ((L.frame_request (f.1, none)).symm.trans (congrArg Prod.fst fresh))
  change (scoreReplay).representative (scoreFrame (L.frame f)).1 = _
  rw [compactRankBaseFrame_request, compactPortProtocol_representative_ordinary, route]

/-- A port reader above a native rank pass sees the actual saved probe, tally, pass
and rank requests. The finite arithmetic start therefore has the prefix required
by the compact operand replay. -/
theorem nativeCompactWalkRankPass_port_trace (scope : PortScheduleScope e K)
    (waiting : List (compactRank).Frame) (z : (walkRaw).Z)
    (saved : Option (Σ k, ((nativeRank).proc k).Z)) :
    let root : (nativeRank).Frame := (.inr (.inl scope.rank), saved)
    let passWaiting := frame (rankPass scope.previous) :: frame root :: waiting
    let scoredWaiting := scoreFrame ((scoreLift).frame (probeFrame scope.query true)) ::
      scoreFrame ((scoreLift).frame (walkFrame z)) :: passWaiting
    (.inl (.inr (.inl scope.root)) : Ranked) :: .inl (.inl (walkPortScheduleProtocol e).read) ::
      (scoredWaiting.map fun f => (scoreReplay).representative f.1) =
        scope.requests e [] ++ waiting.map fun f => (scoreReplay).representative f.1 := by
  intro root passWaiting scoredWaiting
  have tally := nativeWalkRankFrame_request ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore z
  have probe := nativeWalkRankProbeFrame_request ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore scope.query true
  have pass := routedPassFrame_request protocol relative k cap hcap scope.previous
  unfold scoredWaiting passWaiting
  simp only [List.map_cons, nativeCompactWalkRank_score_frame_request, probe, tally]
  have frameRequest (f : (nativeRank).Frame) : (scoreReplay).representative (frame f).1 = f.1 := by
    exact compactPortProtocol_representative_ordinary e cap hcap f.1
  let representative (f : (compactRank).Frame) := (scoreReplay).representative f.1
  have rest : (frame root :: waiting).map representative = root.1 :: waiting.map representative :=
    (List.map_cons ..).trans (congrArg (· :: waiting.map representative) (frameRequest root))
  erw [frameRequest (rankPass scope.previous), rest, pass, Protocol.liftRequests_tally,
    walkTallyRankProtocol_tally, walkPortScheduleProtocol_read]
  rfl

section NativeRankPortDigit

local notation "scoreNumericEntry" => nativeWalkRankNumericEntry ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "scoreNumericSpace" => nativeWalkRankNumericEntry_space ec e F row replayRow
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "scoreLimit" => NormalizedMoments.compatibleCapacity capacity 1 0
local notation "scoreWire" => walkPortScheduleProtocol e (K := K)
open ScoreTerminalTour in
/-- A digit callback in a compact rank pass starts the native port arithmetic at
the exposed origin's replayed address. Its relative requests retain the same
arithmetic scope until it reaches the supplied row leaves. -/
theorem nativeCompactWalkRankPass_port_digit_calls :
    let T := compactRank
    ∃ factor coefficient : ℕ, 0 < factor ∧
      ∀ (rank : RankEntry PortCall) (previous : Bool) (a : α) (waiting : List T.Frame)
        (saved : Option (Σ k, ((nativeRank).proc k).Z)) (z : (walkRaw).Z)
        (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
        (port : Fin K) (offset : ℕ) (read : RowOutputInput → ℕ → Dig)
        (W reserve : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop),
        let params := passParams rank previous a waiting
        let request : PortCall := .inl (scoreWire).read
        let guardRequest : PortCall := .inl (scoreWire).guard
        let node := if ScoreStack.scoreOwner params.owner then unitScore else none
        let position : RowOutputStack.Entry := ⟨port.val, params.place + 4 - offset⟩
        let original : NumericEntry e := ⟨node, position⟩
        let scope : PortScheduleScope e K :=
          ⟨rank, previous, q, entryNode original, position⟩
        let root : (nativeRank).Frame := (.inr (.inl rank), saved)
        let passWaiting := frame (rankPass previous) :: frame root :: waiting
        let digitWaiting := scoreFrame ((scoreLift).frame (probeFrame q true)) ::
          scoreFrame ((scoreLift).frame (walkFrame z)) :: passWaiting
        let older := waiting.map fun f => (scoreReplay).representative f.1
        let numeric := (replayNumeric (numericCap a) original []).numeric
        let start : PortCall := .inr (.inl (entryNode original))
        let charge := (2 * Nat.card (nativeRank).κ + 7) *
          (2 * (encRankPortCall e K request).length + 2 * Nat.card (relative).κ + 5)
        let fuel := factor * (PortSchedule.arithmeticFuel (eq := encWalkTallyTopCall e K) e
          start numeric coefficient + reserve)
        let result := if port.val < scoreLimit then numeric.dig read else zeroDig
        let guardReply : WalkTallyTopReply K := .inl (.inl (.inr (.inl (.inr (.inl true)))))
        let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
        let Stable (q : e.ScheduledNode ⊕ Option e.RelativeOperandCall)
            (frames : List T.Frame) (ctx : e.ScheduleContext) :=
          compactPortArithmeticReplayed e cap hcap scope older q (frames.map Prod.fst) ctx
        params.owner.query.isSome = true →
        digitOffset params.place q s.1 = some (.node (.select (.start port)), offset) →
        position.place + e.height * NumExpr.gapBound e ≤ numericCap a →
        charge ≤ W → fuel ≤ W → (encMotionState ec s).length ≤ W →
        (T.encFrame (scoreFrame (guardRequest, none))).length ≤ W →
        let reply := wrap (.inl (.inl (.inl (.inr (.inr result)))))
        AnswerOk (wrap guardReply) → AnswerOk reply →
        (∀ d, AnswerOk (wrap ((scoreWire).encodeDigit d))) →
        CompactPortLeafCalls e (encPair encNat ec) (walkHost) scoreLimit k cap hcap numericCap
          numericCapSpace scoreNumericEntry scoreNumericSpace a s port.val read W reserve AnswerOk
          Stable factor coefficient →
        Calls T.body T.encFrame (encMotionState ec) a W digitWaiting
          ((scoreFrame ((scoreLift).frame ((scoreWire).read, none)), none), s)
          (charge + fuel) (reply, s) AnswerOk := by
  intro T
  obtain ⟨factor, coefficient, positive, drive⟩ := nativeCompactWalkRank_port_digit_calls e ec F
    row replayRow hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k
    cap hcap unitScore numericCap numericCapSpace
  refine ⟨factor, coefficient, positive, ?_⟩
  intro rank previous a waiting saved z q s port offset read W reserve AnswerOk params request
    guardRequest node position original scope root passWaiting digitWaiting older numeric start
    charge fuel result guardReply wrap Stable active offsetEq room front budget live
    guardRoom reply guardOk outOk digitOk leaves
  have replayed := nativeCompactWalkRankPass_parameters e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace rank previous a waiting saved
  dsimp only at replayed
  rw [nativeRelativeWalkRankParams_waiting] at replayed
  obtain ⟨visit, owner⟩ := Option.isSome_iff_exists.mp active
  have location := nativeCompactWalkRank_probe_numeric_entry e ec F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a passWaiting z q port s.1 offset (visit := visit)
  dsimp only at replayed location
  rw [replayed] at location
  have numericEntry := location owner offsetEq
  have placeEq := nativeCompactWalkRankPass_place e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace rank previous a waiting
  let u := min rank.place (cap a)
  have located : replayedPortScorePosition (if previous then u - 1 else u) q = some position := by
    dsimp only at placeEq
    change replayedPortScorePosition (if previous then min rank.place (cap a) - 1 else
      min rank.place (cap a)) q = some position
    rw [← placeEq]
    exact replayedPortScorePosition_of_offset offsetEq
  have trail := nativeCompactWalkRankPass_port_trace e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace scope waiting z saved
  have codec : wrap ((scoreWire).encodeRead (.inr result)) = reply := by
    rw [walkPortScheduleProtocol_encode_read]
  have readOk : AnswerOk (wrap ((scoreWire).encodeRead (.inr result))) := by
    rw [codec]
    exact outOk
  have ran := drive a digitWaiting s original scope older read W reserve AnswerOk numericEntry room
    rfl rfl located trail (digitOffset_zero offsetEq) front budget live guardRoom
    guardOk readOk digitOk leaves
  have fresh := nativeRelativeWalkRankForwarding_fresh ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace (scoreWire).read
  change Calls T.body T.encFrame (encMotionState ec) a W digitWaiting
    ((scoreFrame (request, none), none), s) (charge + fuel)
    (wrap ((scoreWire).encodeRead (.inr result)), s) AnswerOk at ran
  rw [codec] at ran
  rw [fresh]
  exact ran

open ScoreTerminalTour in
private theorem nativeCompactWalkRank_score_frame_bounds :
    ∃ B : ℕ, ∀ (z : (walkRaw).Z) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)),
      let T := compactRank
      let physicalFrame := scoreFrame ∘ (scoreLift).frame
      let guard : Host := .inl (.inl (.inl (.inr (.inr .guard))))
      let tallyFee := (T.encFrame (physicalFrame (walkFrame z))).length + 1
      let credit := B * (((walkRaw).enc z).length + (encScoredWalkQuery K q).length + 1)
      tallyFee + ((T.encFrame (physicalFrame (walkTallyRequest e q, none))).length + 1) ≤ credit ∧
      tallyFee + ((T.encFrame (physicalFrame (guard, none))).length + 1) ≤ credit ∧
      ∀ phase, tallyFee + ((T.encFrame (physicalFrame (probeFrame q phase))).length + 1) ≤
        credit := by
  let P := walkHost
  let lift := scoreLift
  let factor := (2 * Nat.card (nativeRank).κ + 7) * lift.factor
  let overhead := 2 * Nat.card P.κ + 2 * Nat.card ProbeRequest + 15
  refine ⟨factor * (2 * overhead), ?_⟩
  intro z q T physicalFrame guard tallyFee credit
  let tallySize := ((walkRaw).enc z).length
  let size := (encScoredWalkQuery K q).length
  have rate : 2 ≤ 2 * overhead := by dsimp only [overhead]; omega
  have linear : 2 * (tallySize + size) + 2 * overhead ≤
      (2 * overhead) * (tallySize + size + 1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ rate) _
  have tally := nativeWalkRankFrame_charge ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore z
  change (P.encFrame (walkFrame z)).length + 1 ≤ tallySize + 2 * Nat.card P.κ + 12 at tally
  let forwarded := compactRankForwarded_frame_charge e relative protocol k cap hcap
    (.inl zeroDig) lift
  have bound (f : P.Frame) (h : (P.encFrame f).length + 1 ≤ 2 * size + overhead) :
      tallyFee + ((T.encFrame (physicalFrame f)).length + 1) ≤ credit := by
    have source : ((P.encFrame (walkFrame z)).length + 1) + ((P.encFrame f).length + 1) ≤
        2 * (tallySize + size) + 2 * overhead := by
      dsimp only [overhead] at h ⊢
      omega
    calc
      _ ≤ factor * ((P.encFrame (walkFrame z)).length + 1) +
          factor * ((P.encFrame f).length + 1) := Nat.add_le_add (forwarded _) (forwarded f)
      _ ≤ credit := by
        rw [← Nat.mul_add]
        exact (Nat.mul_le_mul_left factor (source.trans linear)).trans_eq (Nat.mul_assoc ..).symm
  refine ⟨bound _ ?_, bound _ ?_, fun phase => bound (probeFrame q phase) ?_⟩
  · simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil]
    change 2 * (size + 5) + 1 + 0 + 1 ≤ 2 * size + overhead
    dsimp only [overhead]
    omega
  · simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil]
    change 2 * ((encFinite ProbeRequest .guard).length + 5) + 1 + 0 + 1 ≤ 2 * size + overhead
    have tag := length_encFinite_lt ProbeRequest.guard
    dsimp only [overhead]
    omega
  · have source := nativeWalkRankProbeFrame_charge ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore q phase
    change (P.encFrame (probeFrame q phase)).length + 1 ≤ 2 * size + 2 * Nat.card P.κ + 15
      at source
    dsimp only [overhead]
    omega

open ScoreTerminalTour in
/-- Run a non-motion score request above a native compact rank pass. A live
digit offset identifies the start port and the compact schedule runs its arithmetic.
The caller supplies the lower row reads, the value they should produce, and the budget.
For a digit child the saved tally and probe are charged to the relative offset. -/
theorem nativeCompactWalkRankPass_score_calls :
    ∃ B factor coefficient : ℕ, 0 < factor ∧
    ∀ (rank : RankEntry PortCall) (previous : Bool) (a : α)
    (waiting : List (compactRank).Frame)
    (saved : Option (Σ k, ((nativeRank).proc k).Z)) (z : (walkRaw).Z)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
    (W fuel : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop),
    let T := compactRank
    let P := walkHost
    let lift := scoreLift
    let params := passParams rank previous a waiting
    let root : (nativeRank).Frame := (.inr (.inl rank), saved)
    let passWaiting := frame (rankPass previous) :: frame root :: waiting
    let tallyWaiting := scoreFrame (lift.frame (walkFrame z)) :: passWaiting
    let physicalFrame := scoreFrame ∘ lift.frame
    let ask := walkTallyRequest e q
    let tallyFee := (T.encFrame (physicalFrame (walkFrame z))).length + 1
    let credit := B * (((walkRaw).enc z).length + (encScoredWalkQuery K q).length + 1)
    let guard : Host := .inl (.inl (.inl (.inr (.inr .guard))))
    let guardHistory : List P.Frame := (ask, none) :: (walkTallyEntry e, none) ::
      lift.waiting (compactRankHostHistory e relative protocol k cap hcap (.inl zeroDig)
        a passWaiting)
    let guardOut := P.leaf (((guard, guardHistory), s), a)
    let owner := replayRoot rounds depth params.owner
    let graph := walkGraph p rounds N owner capacity keep exposed moves F a
    let step := walkGraphReply p rounds N owner capacity keep exposed moves F a
    let motion := walkTallyMotion C graph
    let out := ScoreTerminalTour.reply motion params.place (fun n (x : ℕ × C) => read n x.1)
      (fun r (x : ℕ × C) => (step r x.1).map id (·, x.2)) q s
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    (walkRaw).Saves params z q → scoredWalkQuery q = none →
    credit ≤ W → credit ≤ fuel →
    (encMotionState ec s).length ≤ W → AnswerOk (wrap (walkTallyLift out.1)) →
    (usesProbe q →
      (encMotionState ec out.2).length ≤ W ∧
      AnswerOk (wrap guardOut.1)) →
    (∀ port offset, digitOffset params.place q s.1 = some (.node (.select (.start port)), offset) →
      offset ≤ params.place + 4 →
      ∃ (reserve : ℕ) (readRow : RowOutputInput → ℕ → Dig),
        let node := if ScoreStack.scoreOwner params.owner then unitScore else none
        let position : RowOutputStack.Entry := ⟨port.val, params.place + 4 - offset⟩
        let original : NumericEntry e := ⟨node, position⟩
        let scope : PortScheduleScope e K := ⟨rank, previous, q, entryNode original, position⟩
        let older := waiting.map fun f => (scoreReplay).representative f.1
        let numeric := (replayNumeric (numericCap a) original []).numeric
        let request : PortCall := .inl (scoreWire).read
        let start : PortCall := .inr (.inl (entryNode original))
        let readerCharge := (2 * Nat.card (nativeRank).κ + 7) *
          (2 * (encRankPortCall e K request).length + 2 * Nat.card (relative).κ + 5)
        let arithmeticFuel := factor * (PortSchedule.arithmeticFuel (eq := encWalkTallyTopCall e K)
          e start numeric coefficient + reserve)
        let frameCharge := B * (330 * (offset + 1) + 24 * (8 * K + 30) + 18 * Nat.card Dig +
          4 * (encNat (k + 1)).length)
        let result := if port.val < scoreLimit then numeric.dig readRow else zeroDig
        let Stable (r : e.ScheduledNode ⊕ Option e.RelativeOperandCall)
            (frames : List T.Frame) (ctx : e.ScheduleContext) :=
          compactPortArithmeticReplayed e cap hcap scope older r (frames.map Prod.fst) ctx
        params.owner.query.isSome = true ∧
        position.place + e.height * NumExpr.gapBound e ≤ numericCap a ∧
        readerCharge ≤ W ∧ arithmeticFuel ≤ W ∧
        (T.encFrame (scoreFrame (.inl (scoreWire).guard, none))).length ≤ W ∧
        frameCharge + (readerCharge + arithmeticFuel) ≤ fuel ∧
        result = read (.node (.select (.start port))) s.2.1 position.place ∧
        AnswerOk (wrap (.inl (.inl (.inr (.inl (.inr (.inl true))))))) ∧
        AnswerOk (wrap (.inl (.inl (.inl (.inr (.inr result)))))) ∧
        (∀ d, AnswerOk (wrap ((scoreWire).encodeDigit d))) ∧
        CompactPortLeafCalls e (encPair encNat ec) (walkHost) scoreLimit k cap hcap numericCap
          numericCapSpace scoreNumericEntry scoreNumericSpace a s port.val readRow W reserve
          AnswerOk Stable factor coefficient) →
    ∃ remaining, tallyFee + remaining ≤ fuel ∧
      Calls T.body T.encFrame (encMotionState ec) a W tallyWaiting
        ((physicalFrame (ask, none), none), s) remaining (wrap (walkTallyLift out.1), out.2)
        AnswerOk := by
  obtain ⟨B, bounds⟩ := nativeCompactWalkRank_score_frame_bounds e ec F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  obtain ⟨factor, coefficient, positive, driveDigit⟩ := nativeCompactWalkRankPass_port_digit_calls
    e ec F row replayRow hcontext forward p rounds capacity N depth hN hdepth classify θ b precision
    k cap hcap unitScore numericCap numericCapSpace
  refine ⟨B, factor, coefficient, positive, ?_⟩
  intro rank previous a waiting saved z q s keep exposed moves read W fuel AnswerOk T P lift
    params root passWaiting tallyWaiting physicalFrame ask tallyFee credit guard
    guardHistory guardOut owner graph step motion out wrap suspends noMotion width budget live
    accepted probeRoom children
  let phaseFrame (phase : Bool) := physicalFrame (probeFrame q phase)
  obtain ⟨scoreCost, guardCost, phaseCost⟩ := bounds z q
  change tallyFee + ((T.encFrame (physicalFrame (ask, none))).length + 1) ≤ credit at scoreCost
  have tallyFits : tallyFee ≤ fuel := (Nat.le_add_right ..).trans (scoreCost.trans budget)
  have room : (T.encFrame (physicalFrame (ask, none))).length ≤ W := by omega
  let remaining := fuel - tallyFee
  refine ⟨remaining, by dsimp only [remaining]; omega, ?_⟩
  have replayed := nativeCompactWalkRankPass_parameters e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace rank previous a waiting saved
  dsimp only at replayed
  rw [nativeRelativeWalkRankParams_waiting] at replayed
  let reads (n : WalkState K) (x : ℕ × C) := read n x.1
  let movesAt (r : WalkRequest K) (x : ℕ × C) := (step r x.1).map id (·, x.2)
  have marks : motion.mark = walkMark :=
    walkTallyMotion_walkGraph_mark (C := C) p rounds N owner capacity keep exposed moves F a
  cases probe : usesProbe q with
  | false =>
    have run := nativeCompactWalkRank_local_score_calls e ec F row replayRow hcontext forward p
      rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace motion marks reads movesAt passWaiting z a q s
      probe noMotion W AnswerOk
    dsimp only at run
    rw [replayed] at run
    exact (run room live accepted).weaken_budget (Nat.zero_le _)
  | true =>
    obtain ⟨outRoom, guardOk⟩ := probeRoom probe
    change tallyFee + ((T.encFrame (physicalFrame (guard, none))).length + 1) ≤ credit at guardCost
    have guardRoom : (T.encFrame (physicalFrame (guard, none))).length ≤ W := by omega
    have paid (phase : Bool) : tallyFee + ((T.encFrame (phaseFrame phase)).length + 1) ≤ credit :=
      phaseCost phase
    have phases (phase : Bool) : (T.encFrame (phaseFrame phase)).length ≤ W := by
      have charge := paid phase
      omega
    have cost : (T.encFrame (phaseFrame false)).length + 1 ≤ remaining := by
      have charge := paid false
      dsimp only [remaining]
      omega
    obtain ⟨_, savedBounds⟩ := nativeWalkRankTally_saved_bounds m F p rounds N capacity K depth
      k hN hdepth
    have savedBounds := (savedBounds params).2 a keep exposed moves read suspends s.1 s.2.1
    have run := nativeCompactWalkRank_probe_calls e ec F row replayRow hcontext forward p
      rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace motion marks reads movesAt passWaiting z a q s W remaining probe AnswerOk
    dsimp only at run
    rw [replayed] at run
    apply run room guardRoom phases live outRoom cost guardOk accepted
    intro origin offset located
    obtain ⟨_, ⟨port, rfl⟩, offsetBound, rawCost⟩ := savedBounds.2.2.2 located
    obtain ⟨reserve, readRow, active, capRoom, readRoom, arithmeticRoom, wordRoom, digitCost,
      value, wordOk, readOk, digitOk, leaves⟩ := children port offset located offsetBound
    have runDigit := driveDigit rank previous a waiting saved z q s port offset readRow W reserve
      AnswerOk active located capRoom readRoom arithmeticRoom live wordRoom wordOk readOk digitOk
      leaves
    let digit := read (.node (.select (.start port))) s.2.1 (params.place + 4 - offset)
    change _ = digit at value
    rw [value, walkPortScheduleProtocol_read] at runDigit
    have charge := (paid true).trans (Nat.mul_le_mul_left B rawCost)
    refine ⟨_, ?_, runDigit⟩
    have total := (Nat.add_le_add_right charge _).trans digitCost
    have hp : params = passParams rank previous a waiting := rfl
    rw [walkPortScheduleProtocol_read] at digitCost
    change (T.encFrame (phaseFrame true)).length + 1 + (_ + _) ≤ fuel - tallyFee
    rw [← hp]
    omega

end NativeRankPortDigit

section NativeDetector

open DetectorPrefix

local notation "relativeScope" => DetectorScopeRouting.liftRequests (walkDetectorScopeRouting e K)
  (NumExpr.ScopedSchedule.encRootedOperand e)
local notation "compactScope" => DetectorScopeRouting.liftRequests relativeScope encPortLeafRequest
local notation "compactIdle" => (Sum.inl (Sum.inl (Sum.inl (walkTallyEntry e))) : Compact)
local notation "compactOwner" => (fun x => nativeRelativeWalkRankParent (Prod.fst (Prod.fst x)))
local notation "compactOwnerSpace" =>
  budget_comp_linear (nativeRelativeWalkRankParent_space _ _) (ComputableInSpace.fst' (fst _ _))
variable (scale : ℕ)

local notation "detectors" => withNativeCompactWalkDetectors e ec F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap scale unitScore
  numericCap numericCapSpace

/-- A guarded compact detector calls the compact rank entry that encodes its logical
scope. The rank receives the projected physical stack and the released row budget. -/
private theorem nativeCompactWalkDetector_digit_calls_of_rank :
    let S := detectors
    let D := 2 * Nat.card S.κ + 3
    ∃ B : ℕ, ∀ (a : α) (r : VectorPrefixRequest) (waiting : List S.Frame)
      (word cursor : ℕ) (memory : C) (W W' coefficient reserve : ℕ)
      (rankDigit : RankEntry PortCall → Dig)
      (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop),
      let q : DetectorPrefix.Request Compact := .inr (.inr r)
      let check : DetectorPrefix.Request Compact := .inr (.inr ⟨.check, none⟩)
      let (_, roof, parent, site, current) := S.par ((q, waiting), a)
      let state := (word, cursor, memory)
      let fits := (current.operandPlan p.walk).any fun plan =>
        parent.row.any fun row =>
          (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
      let guard : RoutedReply (WalkTallyTopReply K) k :=
        .inl (if word = 0 ∧ fits then toDig 1 else zeroDig)
      let entry := detectorRankEntry relativeScope p.A p.walk scale rounds roof parent site current
      let reply := if digitGuardAccepted guard then
        entry.elim (.inl zeroDig) fun rank => .inl (rankDigit rank)
        else .inl zeroDig
      let allowance := 2 * (DetectorPrefix.encRequest physical q).length +
        4 * (encNat current.place).length +
        4 * (encOption encIndexedDigitOffset current.pending).length +
        coefficient * (parent.rowBudget + 1) + reserve
      let older := ordinaryWaiting (m := m) (A := p.A) (walk := p.walk) (scale := scale)
        (rounds := rounds) ec (encWalkTallyTopReply K) compactScope compactRank compactIdle
        compactOwner compactOwnerSpace cap hcap waiting
      2 * B ≤ coefficient → D * (W + 1) ≤ W' → D * allowance ≤ W' →
      r.call = .digit → current.call ≠ .noop →
      (encMotionState ec state).length ≤ W' →
      (S.encFrame (q, none)).length ≤ W' → (S.encFrame (check, none)).length ≤ W' →
      AnswerOk guard → AnswerOk reply →
      (∀ lower rank, word = 0 → fits = true → entry = some rank →
        compactOwner ((compactRank).par ((compactIdle, older), a)) = parent →
        RankTallyParams.replayDetector p.walk scale rounds roof parent site current = some lower →
        lower.owner.rowBudget + current.slack ≤ parent.rowBudget →
        let request := includePortRankRequest e (.inr (.inl rank))
        let fuel := 2 * (physical request).length +
          coefficient * (lower.owner.rowBudget + 1) + reserve
        Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W older
          (((request, none), none), 0, cursor, memory) fuel
          (.inl (rankDigit rank), 0, cursor, memory) AnswerOk) →
      Calls S.body S.encFrame (encMotionState ec) a W' waiting
        (((q, none), none), state) (D * allowance) (reply, state) AnswerOk := by
  intro S D
  let replay := compactPortProtocol (K := K) e cap hcap
  have parErase := ProcSystem.replayRequests_par_erase nativeRank replay (.inl zeroDig)
  have leafErase := ProcSystem.replayRequests_leaf_erase nativeRank replay (.inl zeroDig)
  obtain ⟨B, drive⟩ := system_digit_calls_of_rank (m := m) (walk := p.walk) (scale := scale)
    (rounds := rounds) ec (encWalkTallyTopReply K) compactScope compactRank cap hcap compactIdle
    compactOwner compactOwnerSpace p N parErase (fun a q fs s => leafErase a q s fs)
  refine ⟨B, ?_⟩
  intro a r waiting word cursor memory W W' coefficient reserve digit AnswerOk q check
  let physicalDigit (rank : RankEntry CompactCall) : Dig :=
    match replay.representative (.inr (.inl rank)) with
    | .inr (.inl logical) => digit logical
    | _ => zeroDig
  have digit_encoded (rank : RankEntry PortCall) :
      physicalDigit (rank.map Sum.inl) = digit rank := by
    unfold physicalDigit
    rw [← includePortRankRequest_rank, compactPortProtocol_representative_ordinary]
  have run := drive a r waiting word cursor memory W W' coefficient reserve physicalDigit AnswerOk
  have answer (entry : Option (RankEntry PortCall)) :
      ((entry.map (RankEntry.map Sum.inl)).elim (.inl zeroDig)
        (fun rank => .inl (physicalDigit rank)) : RoutedReply (WalkTallyTopReply K) k) =
        entry.elim (.inl zeroDig) (fun rank => .inl (digit rank)) := by
    cases entry with
    | none => rfl
    | some rank => exact congrArg Sum.inl (digit_encoded rank)
  simp only [detectorRankEntry_liftRequests relativeScope encPortLeafRequest, answer] at run
  intro coefficientRoom liftRoom width active notNoop stateRoom entryRoom checkRoom
    guardOk replyOk children
  refine run coefficientRoom liftRoom width active notNoop stateRoom entryRoom checkRoom
    guardOk replyOk ?_
  intro lower rank clear walked found ownerReplay selected drop
  obtain ⟨logical, selectedEntry, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [digit_encoded, ← includePortRankRequest_rank]
  exact children lower logical clear walked selectedEntry ownerReplay selected drop

private theorem nativeCompactWalkRank_pass_detector_owner
    (roof : ℕ) (parent : Context m) (site : DetectorSite) (current : VectorPrefixContext)
    (a : α) (waiting : List (compactRank).Frame)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a =>
        let P := nativeScoredRow ec e F row replayRow hcontext p rounds capacity N depth
          hN hdepth classify θ b precision k cap hcap unitScore
        replayRow ((P.par ((scoredOrdinalCall (.inr (.inl none)), frames), a)).2.1))
      (fun r => (scoredOrdinalCall (.inr (.inr (.inl (.inl r)))), none)))
    (parentEq : compactOwner ((compactRank).par ((compactIdle, waiting), a)) = parent)
    {rank : RankEntry PortCall}
    (found : detectorRankEntry relativeScope p.A p.walk scale rounds roof parent site current =
      some rank) {detector : RankTallyParams m}
    (selected : RankTallyParams.replayDetector p.walk scale rounds roof parent site current =
      some detector) (previous : Bool) :
    (passParams rank previous a waiting).owner = detector.owner := by
  let idle : Ranked := .inl (.inl (walkTallyEntry e))
  have idleTag : includePortRankRequest e idle = compactIdle :=
    includePortRankRequest_host e (walkTallyEntry e)
  have replayIdle := compactPortEvaluator_ordinary_par e cap hcap nativeRank (.inl zeroDig)
    a idle waiting
  rw [idleTag] at replayIdle
  have parentReplay : nativeRelativeWalkRankParent
      ((nativeRank).par ((idle, history a waiting), a)) = parent :=
    (congrArg nativeRelativeWalkRankParent replayIdle).symm.trans parentEq
  have outer := nativeRelativeWalkRank_parent ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace a (history a waiting)
  obtain ⟨selectedOwner, recovered, _, scopes⟩ :=
    nativeRelativeWalkRankPassParams_detector ec e F row replayRow hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace scale roof parent site current a (history a waiting) replay
      (outer.symm.trans parentReplay) found
  have ownerEq := congrArg RankTallyParams.owner (Option.some.inj (recovered.symm.trans selected))
  unfold nativeCompactWalkRankPassParams
  rw [nativeRelativeWalkRankParams_project]
  exact (scopes previous).1.trans ownerEq

/-- A guarded compact detector returns the saturated walk rank digit after evaluating
both passes at the selected row. The supplied children are the immediate saved
tally calls on the physical compact stack. -/
theorem nativeCompactWalkDetector_digit_calls_of_tallies
    (replay : Context.ScopeReplay p rounds N
      (fun frames a =>
        let P := nativeScoredRow ec e F row replayRow hcontext p rounds capacity N depth
          hN hdepth classify θ b precision k cap hcap unitScore
        replayRow ((P.par ((scoredOrdinalCall (.inr (.inl none)), frames), a)).2.1))
      (fun r => (scoredOrdinalCall (.inr (.inr (.inl (.inl r)))), none)))
    (AnswerOk : α → RoutedReply (WalkTallyTopReply K) k → Prop)
    (digitOk : ∀ a d, AnswerOk a (.inl d))
    (wordOk : ∀ a r, AnswerOk a (.inr (.inl r))) :
    let S := detectors
    let D := 2 * Nat.card S.κ + 3
    ∃ B R : ℕ, ∀ (a : α) (r : VectorPrefixRequest) (waiting : List S.Frame)
      (word cursor : ℕ) (memory : C) (W W' coefficient reserve : ℕ)
      (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
      (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig),
      let q : DetectorPrefix.Request Compact := .inr (.inr r)
      let check : DetectorPrefix.Request Compact := .inr (.inr ⟨.check, none⟩)
      let (_, roof, parent, site, current) := S.par ((q, waiting), a)
      let state := (word, cursor, memory)
      let fits := (current.operandPlan p.walk).any fun plan =>
        parent.row.any fun row =>
          (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
      let guard : RoutedReply (WalkTallyTopReply K) k :=
        .inl (if word = 0 ∧ fits then toDig 1 else zeroDig)
      let entry := detectorRankEntry relativeScope p.A p.walk scale rounds roof parent site current
      let selected := RankTallyParams.replayDetector p.walk scale rounds roof parent site current
      let count (params : RankTallyParams m) := nativeWalkBucketCount F a p rounds N
        (replayRoot rounds depth params.owner) capacity keep exposed moves read cursor
      let digit (rank : RankEntry PortCall) := selected.elim zeroDig fun params =>
        scoreBucketRankDigit (fun t w => min k (count params t w)) k (min rank.place (cap a))
      let reply := if digitGuardAccepted guard then
        entry.elim (.inl zeroDig) fun rank => .inl (digit rank)
        else .inl zeroDig
      let allowance := 2 * (DetectorPrefix.encRequest physical q).length +
        4 * (encNat current.place).length +
        4 * (encOption encIndexedDigitOffset current.pending).length +
        coefficient * (parent.rowBudget + 1) + reserve
      let older := ordinaryWaiting (m := m) (A := p.A) (walk := p.walk) (scale := scale)
        (rounds := rounds) ec (encWalkTallyTopReply K) compactScope compactRank compactIdle
        compactOwner compactOwnerSpace cap hcap waiting
      2 * B ≤ coefficient → D * (W + 1) ≤ W' → D * allowance ≤ W' →
      r.call = .digit → current.call ≠ .noop →
      (encMotionState ec state).length ≤ W' →
      (S.encFrame (q, none)).length ≤ W' → (S.encFrame (check, none)).length ≤ W' →
      (∀ params rank, word = 0 → fits = true → entry = some rank → selected = some params →
        params.owner.rowBudget + current.slack ≤ parent.rowBudget →
        let u := min rank.place (cap a)
        let request : Ranked := .inr (.inl rank)
        let fuel := 2 * (physical (includePortRankRequest e request)).length +
          coefficient * (params.owner.rowBudget + 1) + reserve
        let proc := (nativeRank).proc rankKind
        let par := (nativeRank).par ((request, history a older), a)
        let pass (previous : Bool) := frame (rankPass previous)
        let passCharge := max ((compactRank).encFrame (pass false)).length
          ((compactRank).encFrame (pass true)).length
        ∃ tallyFuel,
          passCharge ≤ W ∧ 2 * (encRanked request).length + R + 3 ≤ W ∧
          2 * (encRanked request).length + R + 2 + (passCharge + 1 + tallyFuel) ≤ fuel ∧
          (encMotionState ec (2 ^ u, cursor, memory)).length ≤ W ∧
          ∀ z previous w, w ≤ 2 ^ u →
            proc.Saves par z (.inr (.inr (previous, .inr (protocol).tally))) →
            let root : (nativeRank).Frame := (request, some ⟨rankKind, z⟩)
            let active := pass previous :: frame root :: older
            let actual := passParams rank previous a older
            ∃ Inv : ℕ × ℕ × C → Prop,
              NativeCompactWalkTallyChildren e ec F row replayRow hcontext forward p rounds
                capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
                numericCapSpace active a keep exposed moves read W tallyFuel Inv (AnswerOk a) ∧
              Inv (w, cursor, memory) ∧
              AnswerOk a (.inr (.inr (walkTallyLift (some (.inl
                (min k (count actual actual.place w)))))))) →
      Calls S.body S.encFrame (encMotionState ec) a W' waiting
        (((q, none), none), state) (D * allowance) (reply, state) (AnswerOk a) := by
  intro S D
  obtain ⟨B, driveDigit⟩ := nativeCompactWalkDetector_digit_calls_of_rank e ec F row replayRow
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace scale
  obtain ⟨R, driveRank⟩ := nativeCompactWalkRank_calls_of_tallies e ec F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace AnswerOk digitOk wordOk
  refine ⟨B, R, ?_⟩
  intro a r waiting word cursor memory W W' coefficient reserve keep exposed moves read q check
    coefficientRoom liftRoom width active notNoop stateRoom entryRoom checkRoom runs
  let args := S.par ((q, waiting), a)
  let roof := args.2.1
  let parent := args.2.2.1
  let site := args.2.2.2.1
  let current := args.2.2.2.2
  let selected := RankTallyParams.replayDetector p.walk scale rounds roof parent site current
  let count (params : RankTallyParams m) := nativeWalkBucketCount F a p rounds N
    (replayRoot rounds depth params.owner) capacity keep exposed moves read cursor
  let digit (rank : RankEntry PortCall) := selected.elim zeroDig fun params =>
    scoreBucketRankDigit (fun t w => min k (count params t w)) k (min rank.place (cap a))
  have replyOk (guard : RoutedReply (WalkTallyTopReply K) k) (entry : Option (RankEntry PortCall)) :
      AnswerOk a (if digitGuardAccepted guard then
        entry.elim (.inl zeroDig) (fun rank => .inl (digit rank)) else .inl zeroDig) := by
    split
    · cases entry
      all_goals exact digitOk a _
    · exact digitOk a _
  refine driveDigit a r waiting word cursor memory W W' coefficient reserve digit (AnswerOk a)
    coefficientRoom liftRoom width active notNoop stateRoom entryRoom checkRoom (digitOk a _)
    (replyOk _ _) ?_
  intro params rank clear walked found ownerReplay selectedEq drop request fuel
  obtain ⟨work, hpass, hentry, hcost, hmax, tallies⟩ :=
    runs params rank clear walked found selectedEq drop
  let older := ordinaryWaiting (m := m) (A := p.A) (walk := p.walk) (scale := scale)
    (rounds := rounds) ec (encWalkTallyTopReply K) compactScope compactRank compactIdle
    compactOwner compactOwnerSpace cap hcap waiting
  have ran := driveRank rank a older (count params) (cursor, memory) W work fuel
    hpass hentry hcost hmax (fun z previous w bound saved => by
      have agrees := nativeCompactWalkRank_pass_detector_owner e ec F row replayRow hcontext
        forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
        numericCap numericCapSpace scale roof parent site current a older replay ownerReplay
        found selectedEq previous
      let rankFrame : (nativeRank).Frame := (.inr (.inl rank), some ⟨rankKind, z⟩)
      let active := frame (rankPass previous) :: frame rankFrame :: older
      obtain ⟨Inv, children, live, accepted⟩ := tallies z previous w bound saved
      have child := nativeCompactWalkRank_pass_tally e ec F row replayRow hcontext forward p
        rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
        numericCapSpace rank previous a older rankFrame.2 keep exposed moves read w cursor memory
        W work Inv (AnswerOk a) children live accepted
      change Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W active
        ((frame ((.inl (protocol).tally, none) : (nativeRank).Frame), none), w, cursor, memory)
        work (.inr (.inr (walkTallyLift (some (.inl
          (min k (count (passParams rank previous a older) (passParams rank previous a older).place
            w)))))), w, cursor, memory) (AnswerOk a) at child
      have countEq : count (passParams rank previous a older) = count params := by
        unfold count
        rw [agrees]
      rwa [countEq] at child)
  have digitEq : digit rank =
      scoreBucketRankDigit (fun t w => min k (count params t w)) k (min rank.place (cap a)) := by
    unfold digit
    rw [show selected = some params from selectedEq]
    rfl
  rw [digitEq]
  exact ran

end NativeDetector

end NativeRank


end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
