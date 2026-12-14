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
on the compact estimator stack.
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

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
