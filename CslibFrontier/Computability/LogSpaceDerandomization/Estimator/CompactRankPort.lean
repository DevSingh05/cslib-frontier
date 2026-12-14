/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RankPortReplay
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorPrefixStack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RequestReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSpan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import Mathlib.Data.List.TakeDrop

/-!
# Compact row leaves for the scored port schedule

A rank's numeric leaf saves its coordinate or rank tag and the selected port ordinal.
`withNativeCompactWalkRank` and `withNativeCompactWalkDetectors` recover the port address from the
physical rank and operand trail. Only the newest compact leaf is assigned its digit place in the
scratch trace sent to the row evaluator. An active compact call checks its recovered node
and ordinal before using the reconstructed address.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace ActiveTrail

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.StreamArithmetic
open ContributionStack ScoreStack.BucketRank RowOutputStack

variable {K : ℕ} (e : NumExpr RowOutputInput)

/-- The clamped coordinate or padded rank selected at a port expression leaf. -/
structure PortLeafRequest where
  /-- A coordinate bit selects the corresponding clamp. The empty tag selects the padded rank. -/
  signal : Option (Fin 2)
  /-- The retained port ordinal selected at the leaf. -/
  ordinal : ℕ

/-- Encode a row input and port ordinal as a compact leaf. The padded rank uses ordinal zero. -/
def PortLeafRequest.ofInput : RowOutputInput → ℕ → PortLeafRequest
  | .rank, _ => ⟨none, 0⟩
  | .first, ordinal => ⟨some 0, ordinal⟩
  | .second, ordinal => ⟨some 1, ordinal⟩

/-- Frame the optional coordinate tag before the binary port ordinal. -/
enc_structure encPortLeafRequest : PortLeafRequest where
  signal : (encOption (encFinite (Fin 2))), ordinal : encNat

local notation "Host" => WalkCall (WalkTallyRequest e K) K
local notation "Ranked" => RoutedRequest (Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall))
local notation "encRanked" => encWalkPortRankRequest e K
local notation "Packed" => Ranked ⊕ PortLeafRequest
/-- The arithmetic and ordinary ranked requests in the port scheduler. -/
abbrev encRankPortCall (K : ℕ) :=
  encPortScheduleRequest (encWalkTallyTopCall e K) e

/-- The compact leaf tag is a new ordinary request in the same rank stack. -/
abbrev encCompactRankPortCall (K : ℕ) := encSum (encRankPortCall e K) encPortLeafRequest

/-- Tag a compact ordinary request separately from its rank entry and pass callbacks. -/
abbrev encCompactPortRankRequest (K : ℕ) := encRoutedRequest (encCompactRankPortCall e K)

local notation "PortCall" => Host ⊕ (e.ScheduledNode ⊕ Option e.RelativeOperandCall)
local notation "CompactCall" => PortCall ⊕ PortLeafRequest
local notation "Compact" => RoutedRequest CompactCall
local notation "physical" => encCompactPortRankRequest e K
local notation "encPacked" => encSum encRanked encPortLeafRequest

private def compactLeafInput : Option (Fin 2) → RowOutputInput
  | none => .rank
  | some i => if i = 0 then .first else .second

/-- The arithmetic input selected by a compact row leaf tag. -/
def PortLeafRequest.input (leaf : PortLeafRequest) : RowOutputInput :=
  compactLeafInput leaf.signal

/-- Rebuild the ordinary ranked row leaf at its replayed binary digit place. -/
def portLeafRoute (leaf : PortLeafRequest) (place : ℕ) : Ranked :=
  relativeRankOrdinalCall e (.inr (.inr (rowOutputLeafRoute leaf.ordinal leaf.input place)))

private theorem portLeafRoute_space :
    let enc := encPair encPortLeafRequest encNat
    ComputableInSpace (fun x => portLeafRoute e (K := K) x.1 x.2) enc encRanked
      fun x => (enc x).length := by
  intro enc
  let input := fst encPortLeafRequest encNat
  have signal := encPortLeafRequest_signal_budget input
  let er := encPair encNat encNat
  let build (i : RowOutputInput) := budget_rowOutputLeafRoute (K := K) i
    (fst encNat encNat) (snd encNat encNat)
  let decode := optionElimSnd (build .rank) (budget_ite
    (budget_finite (encC := encBool) (fun n : Fin 2 => decide (n = 0))
      (snd er (encFinite (Fin 2)))) (budget_comp_linear (build .first) (fst er (encFinite (Fin 2))))
      (budget_comp_linear (build .second) (fst er (encFinite (Fin 2)))))
  let route := budget_comp_linear decode
    (budget_prod (budget_prod (encPortLeafRequest_ordinal_budget input)
      (snd encPortLeafRequest encNat)) signal)
  have tagged : ComputableInSpace _ enc encRanked fun x => (enc x).length :=
    budget_sumInl (budget_sumInl (budget_sumInl (budget_sumInl (budget_sumInr
      (budget_sumInr (budget_sumInr (budget_sumInl (budget_sumInr (budget_sumInr route)))))))))
  refine tagged.of_enc_eq ?_
  rintro ⟨⟨_ | n, i⟩, t⟩
  · rfl
  · by_cases h : n = 0 <;> simp [portLeafRoute, relativeRankOrdinalCall,
      PortLeafRequest.input, compactLeafInput, h]

private def representative (q : Packed) : Ranked :=
  q.elim id fun leaf => portLeafRoute e leaf 0

private theorem representative_space :
    ComputableInSpace (representative e (K := K)) encPacked encRanked
      fun q => (encPacked q).length := by
  have port := budget_comp_linear (portLeafRoute_space e (K := K))
    (budget_prod (budget_id (enc := encPortLeafRequest) (.refl _)) (budget_const 0))
  exact (sumElim (budget_id (.refl _)) port).of_enc_eq (by rintro (_ | _) <;> rfl)

private def isOrdinary (q : Packed) : Bool := q.elim (fun _ => true) (fun _ => false)

private theorem isOrdinary_space : ComputableInSpace (isOrdinary e (K := K)) encPacked encBool
    fun q => (encPacked q).length := sumElim (budget_const true) (budget_const false)

private def rootFallback : Ranked := .inl (.inl (walkTallyEntry e))

private def repairNewest (roof : ℕ) (trace : List Packed) : List Ranked :=
  let (newer, rest) := trace.span (isOrdinary e)
  let older := rest.tail.map (representative e)
  let leaf := rest.headD (.inl (rootFallback e))
  let suffix := leaf.elim (fun _ => []) fun leaf =>
    let regs := replayWalkPortRegisters e roof older
    let place := regs.elim (roof + 1) fun entry => entry.numeric.place
    portLeafRoute e leaf place :: older
  newer.map (representative e) ++ suffix


private theorem repairNewest_space :
    let ec := encList encPacked
    let enc := encPair encNat ec
    ComputableInSpace (fun x => repairNewest e (K := K) x.1 x.2) enc (encList encRanked)
      fun x => (enc x).length := by
  intro ec enc
  let er := encList encRanked
  let input := snd encNat ec
  let span := budget_comp_linear (listSpan encPacked (isOrdinary e) (isOrdinary_space e)) input
  let first := budget_headD (.inl (rootFallback e) : Packed) span.snd'
  let older := budget_listMap (representative_space e) (budget_tail span.snd')
  let newer := budget_listMap (representative_space e) span.fst'
  let params := budget_prod (fst encNat ec) older
  let replayed := budget_comp_linear (replayWalkPortRegisters_space e) params
  let read := encRowOutputRegisters_numeric_budget e (budget_id (.refl _))
  let place := optionElimSnd (fst encNat er)
    (budget_comp_linear (NumExpr.encScheduleContext_place_budget e read)
      (snd (encPair encNat er) (encRowOutputRegisters e)))
  let addressed := budget_comp_linear place
    (budget_prod (budget_prod (budget_natSucc (fst encNat ec)) older) replayed)
  let args := encPair encNat er
  let make := budget_comp_linear (portLeafRoute_space e (K := K))
    (budget_prod (snd args encPortLeafRequest) (fst args encPortLeafRequest).fst')
  let atLeaf := budget_cons make (fst args encPortLeafRequest).snd'
  let choose := sumElimSnd (budget_const (encIn := encPair args encRanked) []) atLeaf
  let suffix := budget_comp_linear choose (budget_prod (budget_prod addressed older) first)
  refine (budget_comp_linear (listAppend encRanked) (budget_prod newer suffix)).of_enc_eq ?_
  rintro ⟨roof, trace⟩
  unfold repairNewest
  cases trace.span (isOrdinary e)
  rfl


private def unpackRoute : Ranked → Option (Route K)
  | .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl (.inr (.inr route))))))))) => some route
  | _ => none

private theorem unpackRoute_space :
    ComputableInSpace (unpackRoute e (K := K)) encRanked (encOption (encRoute K))
      fun q => (encRanked q).length := by
  have run : ComputableInSpace _ encRanked (encOption (encRoute K)) fun q => (encRanked q).length :=
    sumElim (sumElim (sumElim (sumElim
      (sumElim (budget_const none) (sumElim (budget_const none)
        (sumElim (budget_const none) (sumElim (sumElim (budget_const none)
          (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _)))))
          (budget_const none))))) (budget_const none)) (budget_const none))
      (budget_const none)) (budget_const none)
  refine run.of_enc_eq ?_
  rintro (((((u | (h | (g | (((a | (b | c)) | d))))) | f) | m) | n) | v) <;> rfl

private def isPaddedRank : RowReadKind → Bool
  | .finalRank false => true
  | _ => false

private def isCurrentClamp : RawRowReadKind → Bool
  | .currentClamp => true
  | _ => false

private def portLeafAddress (target : RowReadTarget × RowSignalRead) : Option PortLeafRequest :=
  match target.1 with
  | .inl kind => if isPaddedRank kind then some ⟨none, 0⟩ else none
  | .inr (.inr address) =>
    if isCurrentClamp address.kind then some ⟨some target.2.signal, address.index⟩ else none
  | .inr (.inl _) => none

private theorem portLeafAddress_space :
    ComputableInSpace portLeafAddress encRowReadCall (encOption encPortLeafRequest)
      fun q => (encRowReadCall q).length := by
  let trigger := of_finite (encIn := encFinite RowReadKind) (encB := encOption encPortLeafRequest)
    fun r : RowReadKind => if isPaddedRank r then some ⟨none, 0⟩ else none
  let absolute := budget_comp_linear trigger (fst (encFinite RowReadKind) encRowSignalRead)
  let target := fst encRawRowAddress encRowSignalRead
  let mode := encRawRowAddress_kind_budget target
  let index := encRawRowAddress_index_budget target
  let signal := encRowSignalRead_signal_budget (snd encRawRowAddress encRowSignalRead)
  let emit := budget_optionSome (encPortLeafRequest_mk_budget (budget_optionSome signal) index)
  let raw := budget_ite (budget_finite (encC := encBool)
    isCurrentClamp mode) emit (budget_const none)
  have route : ComputableInSpace _ encRowReadCall _ fun x => (encRowReadCall x).length :=
    sumElimFst absolute (sumElimFst (budget_const none) raw)
  refine route.of_enc_eq ?_
  rintro ⟨_ | (_ | _), read⟩ <;> rfl

private def numericCaller (q : Packed) : Bool :=
  match q with
  | .inl (.inl (.inr _)) => true
  | _ => false

private theorem numericCaller_space :
    ComputableInSpace (numericCaller e (K := K)) encPacked encBool
      fun x => (encPacked x).length := by
  have run : ComputableInSpace _ encPacked encBool fun x => (encPacked x).length :=
    sumElim (sumElim (sumElim (budget_const false) (budget_const true))
      (budget_const false)) (budget_const false)
  exact run.of_enc_eq (by rintro (((_ | _) | _) | _) <;> rfl)

private def encodePortChild (x : Packed × Ranked) : Packed :=
  if numericCaller e x.1 then
    let address := (unpackRoute e x.2).bind fun r => r.rowRead.bind portLeafAddress
    address.elim (.inl x.2) .inr
  else .inl x.2

private theorem encodePortChild_space :
    let ec := encPair encPacked encRanked
    ComputableInSpace (encodePortChild e (K := K)) ec encPacked fun x => (ec x).length := by
  intro ec
  let choose := budget_comp_linear (numericCaller_space e) (fst encPacked encRanked)
  let request := snd encPacked encRanked
  let route := budget_comp_linear (unpackRoute_space e) request
  let decode := optionElim none (budget_comp_linear (optionElim none portLeafAddress_space)
    (rowRead_inSpace K))
  let tagged := budget_comp_linear decode route
  let address := optionElimSnd (budget_sumInl (encC := encPortLeafRequest)
    (budget_id (.refl _))) (budget_sumInr (encB := encRanked) (snd encRanked encPortLeafRequest))
  have done := budget_ite choose (budget_comp_linear address (budget_prod request tagged))
    (budget_sumInl request)
  refine done.of_enc_eq ?_
  rintro ⟨q, req⟩
  unfold encodePortChild
  cases numericCaller e q
  · rfl
  · cases unpackRoute e req with
    | none => rfl
    | some route => cases hp : route.rowRead <;> simp [hp]




section MapRankCall

variable {Q Q' : Type} {eq : Q ↪ List Bool} {eq' : Q' ↪ List Bool}
  (map : Q → Q')

private def mapRankCall : RoutedRequest Q → RoutedRequest Q'
  | .inl q => .inl (map q)
  | .inr (.inl r) => .inr (.inl (r.map map))
  | .inr (.inr (p, q)) => .inr (.inr (p, q.map id map))

private theorem mapRankCall_space
    (hmap : ComputableInSpace map eq eq' fun q => (eq q).length) :
    let source := encRoutedRequest eq
    ComputableInSpace (mapRankCall map) source (encRoutedRequest eq')
      fun x => (source x).length := by
  intro source
  let rank := encRankEntry eq
  let ecmd := encFinite ScoreBucketProc.Request
  let path := encSum ecmd eq
  let request := budget_id (enc := rank) (.refl _)
  let scope := encRankEntry_scope_budget eq request
  let mapped := optionElim none (budget_optionSome hmap)
  let tagged := encRankEntry_mk_budget eq' (encRankEntry_place_budget eq request)
    (budget_comp_linear mapped scope)
  let rebase := sumElim (budget_sumInl (encC := eq') (budget_id (enc := ecmd) (.refl _)))
    (budget_sumInr hmap)
  let pass := budget_prod (fst encBool path) (budget_comp_linear rebase (snd encBool path))
  have result : ComputableInSpace _ source (encRoutedRequest eq') fun x => (source x).length :=
    sumElim (budget_sumInl hmap) (sumElim (budget_sumInr (budget_sumInl tagged))
      (budget_sumInr (budget_sumInr pass)))
  refine result.of_enc_eq ?_
  rintro (_ | (⟨t, _ | q⟩ | ⟨previous, _ | _⟩)) <;> rfl

end MapRankCall

/-- Include an ordinary ranked request in the compact rank's request language. -/
def includePortRankRequest (q : Ranked) : Compact := mapRankCall Sum.inl q

/-- A rank entry includes its ordinary scope and performs no port-address compression. -/
theorem includePortRankRequest_rank (entry : RankEntry PortCall) :
    includePortRankRequest e (.inr (.inl entry)) = .inr (.inl (entry.map Sum.inl)) := by
  rfl

/-- An ordinary walk request keeps its host request under the compact route tags. -/
theorem includePortRankRequest_host (q : Host) :
    includePortRankRequest e (.inl (.inl q)) = .inl (.inl (.inl q)) := by
  rfl

private def packEvent (q : Packed) : Compact :=
  q.elim (includePortRankRequest e) fun leaf => .inl (.inr leaf)

private theorem packEvent_space :
    ComputableInSpace (packEvent e (K := K)) encPacked physical
      fun x => (encPacked x).length := by
  have embed := mapRankCall_space (eq' := encCompactRankPortCall e K) Sum.inl
    (budget_sumInl (budget_id (enc := encRankPortCall e K) (.refl _)))
  exact (sumElim embed (budget_sumInl (budget_sumInr (budget_id (.refl _))))).of_enc_eq
    (by rintro (_ | _) <;> rfl)

private def defaultPortCall : PortCall := .inl (walkTallyEntry e)

private def unpackEvent (q : Compact) : Packed :=
  match q with
  | .inl (.inr leaf) => .inr leaf
  | other => .inl (mapRankCall (Sum.elim id fun _ => defaultPortCall e) other)

private theorem unpackEvent_space :
    ComputableInSpace (unpackEvent e (K := K)) physical encPacked
      fun x => (physical x).length := by
  let ek := encCompactRankPortCall e K
  let coerce := Sum.elim id (fun _ : PortLeafRequest => defaultPortCall (K := K) e)
  have hcoerce : ComputableInSpace coerce ek (encRankPortCall e K) fun a => (ek a).length :=
    sumElim (budget_id (.refl _)) (budget_const (encIn := encPortLeafRequest) _)
  let lowered := mapRankCall_space coerce hcoerce
  let erm := encSum (encRankEntry ek) (encPassCall ek)
  have addressed : ComputableInSpace _ ek encPacked fun x => (ek x).length :=
    sumElim (budget_sumInl (budget_sumInl (budget_id (.refl _))))
      (budget_sumInr (budget_id (.refl _)))
  have tagged : ComputableInSpace _ physical encPacked fun x => (physical x).length :=
    sumElim addressed (budget_sumInl (budget_comp_linear lowered
      (budget_sumInr (encB := ek) (budget_id (enc := erm) (.refl _)))))
  exact tagged.of_enc_eq (by rintro ((_ | _) | (_ | _)) <;> rfl)

private theorem mapRankCall_map {Q Q' Q'' : Type} (f : Q' → Q'') (g : Q → Q')
    (q : RoutedRequest Q) : mapRankCall f (mapRankCall g q) = mapRankCall (f ∘ g) q := by
  rcases q with q | (⟨t, _ | q⟩ | ⟨p, _ | _⟩) <;> rfl

private theorem mapRankCall_id {Q : Type} (q : RoutedRequest Q) : mapRankCall id q = q := by
  rcases q with q | (⟨t, _ | q⟩ | ⟨p, _ | _⟩) <;> rfl

private theorem unpackEvent_ordinary (q : Ranked) :
    unpackEvent e (includePortRankRequest e q) = .inl q := by
  let coerce := Sum.elim id (fun _ : PortLeafRequest => defaultPortCall (K := K) e)
  have decoded : mapRankCall coerce (mapRankCall Sum.inl q) = q := by
    rw [mapRankCall_map]
    exact mapRankCall_id q
  rcases q with q | (rank | pass)
  all_goals exact congrArg Sum.inl decoded


variable {α : Type} {ea : α ↪ List Bool} (roof : α → ℕ)
  (roofSpace : ComputableInSpace roof ea encUnary fun a => (ea a).length.log2)

private def recoverPortTrace (x : (Packed × List Packed) × α) : Ranked × List Ranked :=
  let trace := repairNewest e (roof x.2) (x.1.1 :: x.1.2)
  (trace.headD (rootFallback e), trace.tail)

include roofSpace in
private theorem recoverPortTrace_space :
    let ec := ProcSystem.encRequestTrace encPacked
    ComputableInSpace (recoverPortTrace e (K := K) roof) (encPair ec ea)
      (ProcSystem.encRequestTrace encRanked) fun x => (ec x.1).length + (ea x.2).length.log2 := by
  intro ec
  let V (x : (Packed × List Packed) × α) := (ec x.1).length + (ea x.2).length.log2
  have covers : CoversContext ec ea V := .refl _
  have capRoom : (fun x : (Packed × List Packed) × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  let cap := budget_unaryToNat (budget_ofInput roofSpace covers capRoom)
  let request := budget_registers covers
  let trace := budget_comp_linear (repairNewest_space e)
    (budget_prod cap (budget_cons request.fst' request.snd'))
  exact budget_prod (budget_headD (rootFallback e) trace) (budget_tail trace)

private theorem repairNewest_port (roof : ℕ) (newer : List Ranked) (leaf : PortLeafRequest)
    (older : List Packed) :
    let waiting := older.map (representative e)
    let place := (replayWalkPortRegisters e roof waiting).elim (roof + 1) (·.numeric.place)
    repairNewest e roof (newer.map Sum.inl ++ Sum.inr leaf :: older) =
      newer ++ portLeafRoute e leaf place :: waiting := by
  intro waiting place
  have span (u : List Ranked) :
      (u.map Sum.inl ++ Sum.inr leaf :: older).span (isOrdinary e) =
        (u.map Sum.inl, Sum.inr leaf :: older) := by
    rw [List.span_eq_takeWhile_dropWhile]
    induction u with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, List.cons_append, List.takeWhile_cons, List.dropWhile_cons,
        isOrdinary, Sum.elim_inl, ↓reduceIte]
      exact congrArg (fun parts : List Packed × List Packed => (Sum.inl q :: parts.1, parts.2)) ih
  unfold repairNewest
  rw [span newer]
  simp only [List.map_map, List.headD_cons, List.tail_cons, Sum.elim_inr]
  rw [show representative e ∘ (Sum.inl : Ranked → Packed) = id from rfl, List.map_id]


private theorem encodePortChild_leaf (q : e.ScheduledNode ⊕ Option e.RelativeOperandCall)
    (input : Option (Fin 2)) (ordinal place : ℕ) :
    encodePortChild e (K := K) (.inl (.inl (.inr q)), portLeafRoute e ⟨input, ordinal⟩ place) =
      .inr ⟨input, input.elim 0 (fun _ => ordinal)⟩ := by
  cases input with
  | none => rfl
  | some i => fin_cases i <;> rfl

private def checkPortFrame (x : PortLeafRequest × RowOutputRegisters e) : Bool :=
  x.2.numeric.node.elim false fun n =>
    decide (n.val.leaf? = some (compactLeafInput x.1.signal)) &&
      (!x.1.signal.isSome || decide (x.1.ordinal = x.2.ordinal))

private theorem checkPortFrame_space :
    let er := encRowOutputRegisters e
    let enc := encPair encPortLeafRequest er
    ComputableInSpace (checkPortFrame e) enc encBool fun x => (enc x).length := by
  intro er enc
  let en := encFinite e.ScheduledNode
  let base := fst encPortLeafRequest er
  let regs := snd encPortLeafRequest er
  let args := fst enc en
  let signal := encPortLeafRequest_signal_budget args.fst'
  let ordinal := encPortLeafRequest_ordinal_budget args.fst'
  let expected := encRowOutputRegisters_ordinal_budget e args.snd'
  let command := budget_finite (encC := encBool)
    (fun s : Option (Fin 2) × e.ScheduledNode =>
      decide (s.2.val.leaf? = some (compactLeafInput s.1))) (budget_prod signal (snd enc en))
  let right := budget_boolOr (budget_boolNot (budget_optionIsSome signal))
    (budget_natEq ordinal expected)
  let matched := optionElimSnd (budget_const false) (budget_boolAnd command right)
  let numeric := encRowOutputRegisters_numeric_budget e regs
  refine (budget_comp_linear matched (budget_prod (budget_id (.refl _))
    (NumExpr.encScheduleContext_node_budget e numeric))).of_enc_eq ?_
  intro x
  rfl

private def portValid (x : (Packed × List Packed) × α) : Bool :=
  x.1.1.elim (fun _ => true) fun port =>
    (replayWalkPortRegisters e (roof x.2) (x.1.2.map (representative e))).elim false
      (fun regs => checkPortFrame e (port, regs))

include roofSpace in
private theorem portValid_space :
    let ec := ProcSystem.encRequestTrace encPacked
    ComputableInSpace (portValid e (K := K) roof) (encPair ec ea)
      encBool fun x => (ec x.1).length + (ea x.2).length.log2 := by
  intro ec
  let V (x : (Packed × List Packed) × α) := (ec x.1).length + (ea x.2).length.log2
  have covers : CoversContext ec ea V := .refl _
  have capRoom : (fun x : (Packed × List Packed) × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  let cap := budget_unaryToNat (budget_ofInput roofSpace covers capRoom)
  let request := budget_registers covers
  let projected := budget_listMap (representative_space e) request.snd'
  let replay := budget_comp_linear (replayWalkPortRegisters_space e) (budget_prod cap projected)
  let er := encOption (encRowOutputRegisters e)
  let check := optionElimSnd (budget_const false) (checkPortFrame_space e)
  let corner : ComputableInSpace _ (encPair er encPacked) encBool
      fun x => (encPair er encPacked x).length := sumElimSnd (budget_const true)
    (budget_comp_linear check (budget_prod (snd er encPortLeafRequest) (fst er encPortLeafRequest)))
  refine (budget_comp_linear corner (budget_prod replay request.fst')).of_enc_eq ?_
  rintro ⟨⟨q, waiting⟩, a⟩
  cases q with
  | inl => rfl
  | inr tag => rfl

private def unpackTrace (x : Compact × List Compact) : Packed × List Packed :=
  (unpackEvent e x.1, x.2.map (unpackEvent e))

private theorem unpackTrace_space :
    let enc := ProcSystem.encRequestTrace physical
    ComputableInSpace (unpackTrace e (K := K)) enc (ProcSystem.encRequestTrace encPacked)
      fun x => (enc x).length := by
  intro enc
  let waiting := encList physical
  exact budget_prod (budget_comp_linear (unpackEvent_space e) (fst physical waiting))
    (budget_listMap (unpackEvent_space e) (snd physical waiting))

/-- The scored port schedule stores coordinate and ordinal tags at row leaves.
The newest leaf recovers its precision from the physical rank and operand trail. -/
def compactPortProtocol : ProcSystem.RequestReplay ea encRanked physical where
  representative := representative e ∘ unpackEvent e
  representative_space :=
    (budget_comp_linear (representative_space e (K := K)) (unpackEvent_space e)).of_enc_eq
      (fun _ => rfl)
  restore x := recoverPortTrace e roof (unpackTrace e x.1, x.2)
  restore_space := by
    let enc := ProcSystem.encRequestTrace physical
    have covers : CoversContext enc ea _ := .refl _
    let inputRoom := BigOLe.of_le (fun x : (Compact × List Compact) × α =>
      Nat.le_add_left (ea x.2).length.log2 (enc x.1).length)
    let trace := budget_comp_linear (unpackTrace_space e) (budget_registers covers)
    exact budget_let (S := fun a => (ea a).length.log2) trace
      (recoverPortTrace_space e roof roofSpace) covers inputRoom
  enabled x := portValid e roof (unpackTrace e x.1, x.2)
  enabled_space := by
    let enc := ProcSystem.encRequestTrace physical
    have covers : CoversContext enc ea _ := .refl _
    let inputRoom := BigOLe.of_le (fun x : (Compact × List Compact) × α =>
      Nat.le_add_left (ea x.2).length.log2 (enc x.1).length)
    let trace := budget_comp_linear (unpackTrace_space e) (budget_registers covers)
    exact budget_let (S := fun a => (ea a).length.log2) trace
      (portValid_space e roof roofSpace) covers inputRoom
  emit x := packEvent e (encodePortChild e (unpackEvent e x.1, x.2))
  emit_space := budget_comp_linear (packEvent_space e)
    (budget_comp_linear (encodePortChild_space e)
      (budget_prod (budget_comp_linear (unpackEvent_space e) (fst physical encRanked))
        (snd physical encRanked)))

/-- The selected port leaf sees the replayed address while every older port leaf
provides only its row address to the waiting projection. -/
theorem compactPortProtocol_restore (a : α) (leaf : PortLeafRequest) (older : List Compact)
    (regs : RowOutputRegisters e)
    (recovered : replayWalkPortRegisters e (roof a)
      (older.map (compactPortProtocol e roof roofSpace).representative) = some regs) :
    (compactPortProtocol e roof roofSpace).restore ((.inl (.inr leaf), older), a) =
      (portLeafRoute e leaf regs.numeric.place,
        older.map (compactPortProtocol e roof roofSpace).representative) := by
  let waiting := older.map (unpackEvent e)
  have replay := repairNewest_port e (roof a) [] leaf waiting
  change repairNewest e (roof a) (.inr leaf :: waiting) = _ at replay
  have projected : waiting.map (representative e) =
      older.map (compactPortProtocol e roof roofSpace).representative := List.map_map ..
  have found : replayWalkPortRegisters e (roof a) (waiting.map (representative e)) =
    some regs := projected ▸ recovered
  rw [found] at replay
  change (recoverPortTrace e roof ((.inr leaf, waiting), a)) = _
  unfold recoverPortTrace
  rw [replay, projected]
  rfl


/-- A recovered leaf has the requested arithmetic input and port ordinal. The
padded rank has no ordinal because it is common to the whole row. -/
theorem compactPortProtocol_accept_leaf (a : α) (leaf : PortLeafRequest) (older : List Compact)
    (regs : RowOutputRegisters e) (n : e.ScheduledNode)
    (recovered : replayWalkPortRegisters e (roof a)
      (older.map (compactPortProtocol e roof roofSpace).representative) = some regs)
    (selected : regs.numeric.node = some n) (input : n.val.leaf? = some leaf.input)
    (ordinal : leaf.signal.isSome → leaf.ordinal = regs.ordinal) :
    (compactPortProtocol e roof roofSpace).enabled ((.inl (.inr leaf), older), a) = true := by
  let waiting := (older.map (unpackEvent e)).map (representative e)
  have exactWaiting : waiting = older.map (compactPortProtocol e roof roofSpace).representative :=
    List.map_map ..
  have found : replayWalkPortRegisters e (roof a) waiting = some regs := exactWaiting ▸ recovered
  change (replayWalkPortRegisters e (roof a) waiting).elim false _ = true
  rw [found]
  change checkPortFrame e (leaf, regs) = true
  unfold checkPortFrame
  dsimp only
  rw [selected]
  change (decide (n.val.leaf? = some leaf.input) &&
    (!leaf.signal.isSome || decide (leaf.ordinal = regs.ordinal))) = true
  simp only [input, decide_true, Bool.true_and]
  cases signal : leaf.signal with
  | none => rfl
  | some i => simp [ordinal (by rw [signal]; rfl)]

/-- Install the compact row leaf requests on a rank system. -/
@[expose] def compactPortEvaluator {Par Reply State : Type} {ep : Par ↪ List Bool}
    {eb : Reply ↪ List Bool} {es : State ↪ List Bool}
    (P : ProcSystem ea ep encRanked eb es) (fallback : Reply) :=
  P.replayRequests (compactPortProtocol e roof roofSpace) fallback



/-- An admitted compact port leaf executes the reconstructed ordinary row request.
The host's local state is saved with the compact coordinate and ordinal tag. -/
theorem compactPortEvaluator_leaf_body {Par Reply State : Type} {ep : Par ↪ List Bool}
    {eb : Reply ↪ List Bool} {es : State ↪ List Bool}
    (P : ProcSystem ea ep encRanked eb es) (fallback : Reply) (a : α) (leaf : PortLeafRequest)
    (waiting : List (compactPortEvaluator e roof roofSpace P fallback).Frame)
    (saved : Option (Σ k, (P.proc k).Z)) (answer : Option Reply) (state : State)
    (regs : RowOutputRegisters e) (n : e.ScheduledNode)
    (recovered : replayWalkPortRegisters e (roof a)
      (waiting.map fun f => (compactPortProtocol e roof roofSpace).representative f.1) = some regs)
    (selected : regs.numeric.node = some n) (input : n.val.leaf? = some leaf.input)
    (ordinal : leaf.signal.isSome → leaf.ordinal = regs.ordinal)
    (kind : P.kind (portLeafRoute e leaf 0) = P.kind (portLeafRoute e leaf regs.numeric.place)) :
    let r := compactPortProtocol e roof roofSpace
    let T := compactPortEvaluator e roof roofSpace P fallback
    let q : Compact := .inl (.inr leaf)
    let history : List P.Frame := waiting.map fun f => (r.representative f.1, none)
    T.body (((((q, saved), answer), waiting), state), a) =
      (P.body
        (((((portLeafRoute e leaf regs.numeric.place, saved), answer), history), state), a)).map
          (Sum.map (Prod.map (fun f => (q, f.2)) (fun f => (r.emit (q, f.1), f.2))) id) id := by
  intro r T q history
  have found : replayWalkPortRegisters e (roof a) (List.map r.representative
      (waiting.map Prod.fst)) = some regs := by
    rw [List.map_map]
    exact recovered
  have replay := compactPortProtocol_restore e roof roofSpace a leaf (waiting.map Prod.fst)
    regs found
  have admits := compactPortProtocol_accept_leaf e roof roofSpace a leaf (waiting.map Prod.fst)
    regs n found selected input ordinal
  have tag : P.kind (r.representative q) = P.kind (r.restore ((q, waiting.map Prod.fst), a)).1 := by
    change P.kind (portLeafRoute e leaf 0) = P.kind (r.restore ((q, waiting.map Prod.fst), a)).1
    rw [show r.restore ((q, waiting.map Prod.fst), a) = _ from replay]
    exact kind
  have body := P.replayRequests_body r fallback a q waiting saved answer state admits tag
  have trace : ProcSystem.restoreFrames P r ((q, waiting), a) =
      (portLeafRoute e leaf regs.numeric.place, history) := by
    change ((r.restore ((q, waiting.map Prod.fst), a)).1,
      (r.restore ((q, waiting.map Prod.fst), a)).2.map (·, none)) = _
    rw [show r.restore ((q, waiting.map Prod.fst), a) = _ from replay]
    simp only [history, List.map_map]
    rfl
  erw [trace] at body
  exact body

/-- The selected numeric leaf asks for a coordinate and ordinal without its digit place. -/
theorem compactPortProtocol_emit_leaf (q : e.ScheduledNode ⊕ Option e.RelativeOperandCall)
    (input : Option (Fin 2)) (ordinal place : ℕ) :
    (compactPortProtocol e roof roofSpace).emit
      (includePortRankRequest e (.inl (.inr q)), portLeafRoute e (K := K) ⟨input, ordinal⟩ place) =
      .inl (.inr ⟨input, input.elim 0 (fun _ => ordinal)⟩) := by
  change packEvent e (encodePortChild e (.inl (.inl (.inr q)),
    portLeafRoute e ⟨input, ordinal⟩ place)) = _
  rw [encodePortChild_leaf]
  rfl

/-- The tag of a real port leaf fits a fixed bound once its ordinal is in the port alphabet. -/
theorem encPortLeafRequest_length_le (q : PortLeafRequest) (h : q.ordinal ≤ K) :
    (encPortLeafRequest q).length ≤ 6 + (encNat K).length := by
  have encoded : (encOption (encFinite (Fin 2)) q.signal).length ≤ 2 := by
    rcases q.signal with _ | k
    · decide
    · simp only [encOption_some, List.length_cons]
      have size := length_encFinite_lt k
      have two : Nat.card (Fin 2) = 2 := by simp
      omega
  have ordinal := Turing.MultiTapeTM.length_encNat_mono h
  simp only [encPortLeafRequest_apply, length_encPair]
  omega

/-- The projection keeps an ordinary request verbatim. -/
theorem compactPortProtocol_representative_ordinary (q : Ranked) :
    (compactPortProtocol e roof roofSpace).representative (includePortRankRequest e q) = q := by
  change representative e (unpackEvent e (includePortRankRequest e q)) = q
  rw [unpackEvent_ordinary]
  rfl

private theorem repairNewest_cons_ordinary (limit : ℕ) (q : Ranked) (waiting : List Packed) :
    repairNewest e limit (.inl q :: waiting) = q :: repairNewest e limit waiting := by
  simp only [repairNewest, List.span_eq_takeWhile_dropWhile, List.takeWhile_cons,
    List.dropWhile_cons, isOrdinary, Sum.elim_inl, ↓reduceIte, List.map_cons, List.cons_append]
  rfl

/-- The row history available to an ordinary controller, with the most recent compact
leaf's address rebuilt. The active ordinary request has no effect on this history. -/
def compactPortHistory (a : α) (waiting : List Compact) : List Ranked :=
  repairNewest e (roof a) (waiting.map (unpackEvent e))

/-- Pushing an ordinary request adds exactly that request to the replayed history. -/
theorem compactPortHistory_cons_ordinary (a : α) (q : Ranked) (waiting : List Compact) :
    compactPortHistory e roof a (includePortRankRequest e q :: waiting) =
      q :: compactPortHistory e roof a waiting := by
  unfold compactPortHistory
  rw [List.map_cons, unpackEvent_ordinary, repairNewest_cons_ordinary]

/-- The newest saved compact leaf recovers its place. Earlier compact leaves
contribute their representative requests to this replay. -/
theorem compactPortHistory_cons_leaf (a : α) (leaf : PortLeafRequest) (waiting : List Compact)
    (regs : RowOutputRegisters e)
    (recovered : replayWalkPortRegisters e (roof a)
      (waiting.map (compactPortProtocol e roof roofSpace).representative) = some regs) :
    compactPortHistory e roof a (.inl (.inr leaf) :: waiting) =
      portLeafRoute e leaf regs.numeric.place ::
        waiting.map (compactPortProtocol e roof roofSpace).representative := by
  have replay := repairNewest_port e (roof a) [] leaf (waiting.map (unpackEvent e))
  dsimp only [List.map_nil, List.nil_append] at replay
  have representatives : (waiting.map (unpackEvent e)).map (representative e) =
      waiting.map (compactPortProtocol e roof roofSpace).representative := by
    rw [List.map_map]
    rfl
  rw [representatives, recovered] at replay
  exact replay

/-- The active compact numeric registers agree with scratch replay of the current trail. -/
def compactPortArithmeticReplayed (scope : PortScheduleScope e K) (older : List Ranked)
    (q : e.ScheduledNode ⊕ Option e.RelativeOperandCall) (waiting : List Compact)
    (ctx : e.ScheduleContext) : Prop :=
  scope.Replayed e older
    (.inl (.inr q) :: waiting.map (compactPortProtocol e roof roofSpace).representative) ctx

/-- The compact arithmetic scope is preserved when a numeric request suspends
and its relative operand becomes active. -/
theorem compactPortArithmeticReplayed_operand {scope : PortScheduleScope e K} {older : List Ranked}
    {q : e.ScheduledNode ⊕ Option e.RelativeOperandCall} {waiting : List Compact}
    {ctx : e.ScheduleContext} (operand : Option e.RelativeOperandCall)
    (same : compactPortArithmeticReplayed e roof roofSpace scope older q waiting ctx) :
    compactPortArithmeticReplayed e roof roofSpace scope older (.inr operand)
      (includePortRankRequest e (.inl (.inr q)) :: waiting)
      (ctx.step (ctx.resolveTagged operand)) := by
  unfold compactPortArithmeticReplayed at same ⊢
  rw [List.map_cons, compactPortProtocol_representative_ordinary]
  exact same.operand e operand

/-- A compact row leaf sees the same registers as the scheduled operand it serves. -/
theorem compactPortArithmeticReplayed_registers {scope : PortScheduleScope e K}
    {older : List Ranked}
    {q : e.ScheduledNode ⊕ Option e.RelativeOperandCall} {waiting : List Compact}
    {ctx : e.ScheduleContext} (a : α)
    (located : replayedPortScorePosition
      (if scope.previous then min scope.rank.place (roof a) - 1 else min scope.rank.place (roof a))
        scope.query = some scope.position)
    (same : compactPortArithmeticReplayed e roof roofSpace scope older q waiting ctx) :
    replayWalkPortRegisters e (roof a)
      ((includePortRankRequest e (.inl (.inr q)) :: waiting).map
        (compactPortProtocol e roof roofSpace).representative) =
      some ⟨{ ctx with cap := 0 }, scope.position.ordinal⟩ := by
  rw [List.map_cons, compactPortProtocol_representative_ordinary]
  exact PortScheduleScope.Replayed.registers e (roof a) same located

/-- An ordinary request is retained verbatim and uses the ordinary history. -/
theorem compactPortProtocol_restore_ordinary (a : α) (q : Ranked) (waiting : List Compact) :
    (compactPortProtocol e roof roofSpace).restore
      ((includePortRankRequest e q, waiting), a) = (q, compactPortHistory e roof a waiting) := by
  let rest := waiting.map (unpackEvent e)
  change recoverPortTrace e roof ((unpackEvent e (includePortRankRequest e q), rest), a) = _
  unfold recoverPortTrace
  rw [unpackEvent_ordinary, repairNewest_cons_ordinary]
  rfl

/-- An ordinary step executes with the replayed history, leaving its saved local state
and output state unchanged. A new child is encoded according to its caller. -/
theorem compactPortEvaluator_ordinary_body {Par Reply State : Type} {ep : Par ↪ List Bool}
    {eb : Reply ↪ List Bool} {es : State ↪ List Bool}
    (P : ProcSystem ea ep encRanked eb es) (fallback : Reply) (a : α) (q : Ranked)
    (waiting : List (compactPortEvaluator e roof roofSpace P fallback).Frame)
    (saved : Option (Σ k, (P.proc k).Z)) (answer : Option Reply) (state : State) :
    let r := compactPortProtocol e roof roofSpace
    let T := compactPortEvaluator e roof roofSpace P fallback
    let active := includePortRankRequest e q
    let history : List P.Frame := (compactPortHistory e roof a (waiting.map Prod.fst)).map (·, none)
    T.body (((((active, saved), answer), waiting), state), a) =
      (P.body (((((q, saved), answer), history), state), a)).map
        (Sum.map (Prod.map (fun f => (active, f.2)) (fun f => (r.emit (active, f.1), f.2))) id)
        id := by
  intro r T active history
  have replay : r.restore ((active, waiting.map Prod.fst), a) =
      (q, compactPortHistory e roof a (waiting.map Prod.fst)) :=
    compactPortProtocol_restore_ordinary e roof roofSpace a q _
  have admits : r.enabled ((active, waiting.map Prod.fst), a) = true := by
    change portValid e roof ((unpackEvent e active, _), a) = true
    rw [show unpackEvent e active = .inl q from unpackEvent_ordinary e q]
    rfl
  have tag : P.kind (r.representative active) =
      P.kind (r.restore ((active, waiting.map Prod.fst), a)).1 := by
    rw [replay, show r.representative active = q from
      compactPortProtocol_representative_ordinary e roof roofSpace q]
  have body := P.replayRequests_body r fallback a active waiting saved answer state admits tag
  have trace : ProcSystem.restoreFrames P r ((active, waiting), a) = (q, history) := by
    change ((r.restore ((active, waiting.map Prod.fst), a)).1,
      (r.restore ((active, waiting.map Prod.fst), a)).2.map (·, none)) = _
    rw [replay]
  erw [trace] at body
  exact body

private theorem compactPortProtocol_emit_host (request : Host)
    (child : Ranked) :
    (compactPortProtocol e roof roofSpace).emit
      (includePortRankRequest e ((.inl (.inl request) : Ranked)), child) =
      includePortRankRequest e child := by
  change packEvent e (encodePortChild e
    (unpackEvent e (includePortRankRequest e ((.inl (.inl request) : Ranked))), child)) = _
  rw [unpackEvent_ordinary]
  rfl

/-- The descendants of an ordinary walk controller retain their ordinary requests
on the compact rank stack. The suspended controller retains its local state. -/
private theorem compactPortEvaluator_host_step {Par Reply State : Type} {ep : Par ↪ List Bool}
    {eb : Reply ↪ List Bool} {es : State ↪ List Bool}
    (P : ProcSystem ea ep encRanked eb es) (fallback : Reply) (a : α)
    (request : Host)
    (waiting : List (compactPortEvaluator e roof roofSpace P fallback).Frame)
    (saved : Option (Σ k, (P.proc k).Z)) (answer : Option Reply) (state : State) :
    let T := compactPortEvaluator e roof roofSpace P fallback
    let q := (.inl (.inl request) : Ranked)
    let active := includePortRankRequest e q
    let history : List P.Frame := (compactPortHistory e roof a (waiting.map Prod.fst)).map (·, none)
    T.body (((((active, saved), answer), waiting), state), a) =
      (P.body (((((q, saved), answer), history), state), a)).map
        (Sum.map (Prod.map (fun f => (active, f.2)) (fun f => (includePortRankRequest e f.1, f.2)))
          id) id := by
  intro T q active history
  have step := compactPortEvaluator_ordinary_body e roof roofSpace P fallback a q waiting
    saved answer state
  change T.body (((((active, saved), answer), waiting), state), a) = _
  let source := P.body (((((q, saved), answer), history), state), a)
  refine step.trans (congrArg (fun emit => source.map
    (Sum.map (Prod.map (fun f => (active, f.2)) emit) id) id) ?_)
  funext f
  exact Prod.ext (compactPortProtocol_emit_host e roof roofSpace request f.1) rfl

/-- An ordinary leaf that gives the same answer at every waiting scope remains a leaf
on the compact rank stack. -/
theorem compactPortEvaluator_ordinary_leaf {Par Reply State : Type} {ep : Par ↪ List Bool}
    {eb : Reply ↪ List Bool} {es : State ↪ List Bool}
    (P : ProcSystem ea ep encRanked eb es) (fallback : Reply) (a : α) (q : Ranked)
    (state : State) (out : Reply × State) (hostKind : P.kind q = none)
    (hostLeaf : ∀ l, P.leaf (((q, l), state), a) = out) :
    let T := compactPortEvaluator e roof roofSpace P fallback
    let ask := includePortRankRequest e q
    T.kind ask = none ∧ ∀ l : List T.Frame, T.leaf (((ask, l), state), a) = out := by
  intro T ask
  have selected : T.kind ask = none := by
    exact (congrArg P.kind (compactPortProtocol_representative_ordinary e roof roofSpace q)).trans
      hostKind
  refine ⟨selected, fun l => ?_⟩
  have body := compactPortEvaluator_ordinary_body e roof roofSpace P fallback a q l none none state
  let history : List P.Frame := (compactPortHistory e roof a (l.map Prod.fst)).map (·, none)
  change T.body (((((ask, none), none), l), state), a) =
    (P.body (((((q, none), none), history), state), a)).map _ id at body
  rw [T.body_leaf_of_kind selected, P.body_leaf_of_kind hostKind, hostLeaf] at body
  have answer := congrArg Prod.fst body
  have live := congrArg Prod.snd body
  exact Prod.ext (Sum.inr.inj answer) live

/-- A compact request without a recovered numeric origin is rejected. -/
theorem compactPortProtocol_no_address (a : α) (leaf : PortLeafRequest) (older : List Compact)
    (missing : replayWalkPortRegisters e (roof a)
      (older.map (compactPortProtocol e roof roofSpace).representative) = none) :
    (compactPortProtocol e roof roofSpace).enabled ((.inl (.inr leaf), older), a) = false := by
  change (replayWalkPortRegisters e (roof a) ((older.map (unpackEvent e)).map
    (representative e))).elim false _ = false
  rw [List.map_map]
  erw [missing]
  rfl


/-- The compact ordinary inclusion adds at most one bit to a ranked request. -/
theorem includePortRankRequest_length_le (q : Ranked) :
    (physical (includePortRankRequest e q)).length ≤ (encRanked q).length + 1 := by
  rcases q with q | (⟨t, _ | opt⟩ | ⟨previous, command | req⟩)
  · exact Nat.le_refl _
  · exact Nat.le_succ _
  · have size : (physical (includePortRankRequest e (.inr (.inl ⟨t, some opt⟩)))).length =
        (encRanked (.inr (.inl ⟨t, some opt⟩))).length + 1 := by
      simp only [encCompactPortRankRequest, encWalkPortRankRequest,
        encRoutedRequest, includePortRankRequest, mapRankCall, RankEntry.map, encRankEntry_apply,
        Option.map_some,
        length_encPair, encSum_inl, encSum_inr, encOption_some, List.length_cons, encRankPortCall]
      omega
    exact size.le
  · exact Nat.le_succ _
  · have size : (physical (includePortRankRequest e (.inr (.inr (previous, .inr req))))).length =
        (encRanked (.inr (.inr (previous, .inr req)))).length + 1 := by
      simp only [encCompactPortRankRequest, encWalkPortRankRequest,
        encRoutedRequest, includePortRankRequest, mapRankCall, encPassCall, length_encPair,
        encSum_inl, encSum_inr, List.length_cons, Sum.map_inr, encRankPortCall]
      omega
    exact size.le

section RankFrames

variable {Par Reply State : Type} {ep : Par ↪ List Bool} {eb : Reply ↪ List Bool}
  {es : State ↪ List Bool} (P : ProcSystem ea ep (encWalkPortRankRequest e K) eb es)
  (fallback : Reply)

local notation "T" => compactPortEvaluator e roof roofSpace P fallback
local notation "r" => compactPortProtocol e roof roofSpace

/-- Put a ranked frame on the compact stack without changing its local state. -/
@[expose] def compactPortFrame (f : P.Frame) : (T).Frame := (includePortRankRequest e f.1, f.2)

local notation "frame" => compactPortFrame e roof roofSpace P fallback

/-- The ordinary encoding adds at most two bits to a stack frame. -/
theorem compactPortFrame_charge (f : P.Frame) :
    ((T).encFrame (frame f)).length ≤ (P.encFrame f).length + 2 := by
  have bill := P.replayRequests_frame_length r fallback f.1 (includePortRankRequest e f.1) f.2
  change ((T).encFrame (frame f)).length + 2 * (encRanked f.1).length =
    (P.encFrame f).length + 2 * (physical (includePortRankRequest e f.1)).length at bill
  have tag := includePortRankRequest_length_le e f.1
  omega

/-- The ranked requests and their rebuilt history visible to the compact controller. -/
def compactPortFrameHistory (a : α) (waiting : List (T).Frame) : List P.Frame :=
  (compactPortHistory e roof a (waiting.map Prod.fst)).map (·, none)

local notation "history" => compactPortFrameHistory e roof roofSpace P fallback

/-- The rank history reconstructed in scratch has no stored local states. -/
theorem compactPortFrameHistory_erase (a : α) (waiting : List (T).Frame) :
    (history a waiting).map (fun f => (f.1, none)) = history a waiting := by
  unfold compactPortFrameHistory
  rw [List.map_map]
  rfl

/-- An active ordinary request receives the host parameters from the rebuilt history. -/
theorem compactPortEvaluator_ordinary_par (a : α) (q : Ranked) (waiting : List (T).Frame) :
    ((T).par ((includePortRankRequest e q, waiting), a)).1.1 =
      P.par ((q, history a waiting), a) := by
  have replay := compactPortProtocol_restore_ordinary e roof roofSpace a q (waiting.map Prod.fst)
  change P.par (ProcSystem.restoreFrames P r ((includePortRankRequest e q, waiting), a), a) = _
  unfold ProcSystem.restoreFrames
  change P.par (((((r).restore ((includePortRankRequest e q, waiting.map Prod.fst), a)).1,
    ((r).restore ((includePortRankRequest e q, waiting.map Prod.fst), a)).2.map (·, none)), a)) = _
  rw [replay]
  rfl

/-- The saved ordinary frame pushes exactly its ranked request into the rebuilt history. -/
theorem compactPortFrameHistory_cons (a : α) (f : P.Frame) (waiting : List (T).Frame) :
    history a (frame f :: waiting) = (f.1, none) :: history a waiting := by
  unfold compactPortFrameHistory
  rw [List.map_cons, show (frame f).1 = includePortRankRequest e f.1 from rfl,
    compactPortHistory_cons_ordinary, List.map_cons]

/-- The rank entry and its pass callbacks emit ordinary frames, so their steps
run through the compact encoding without interpreting any operand address. -/
theorem compactPortEvaluator_rank_body (a : α) (q : RankEntry PortCall ⊕ PassCall PortCall)
    (waiting : List (T).Frame) (saved : Option (Σ k, (P.proc k).Z)) (answer : Option Reply)
    (state : State) :
    (T).body ((((frame (.inr q, saved), answer), waiting), state), a) =
      (P.body (((((.inr q, saved), answer), history a waiting), state), a)).map
        (Sum.map (Prod.map frame frame) id) id := by
  have body := compactPortEvaluator_ordinary_body e roof roofSpace P fallback a (.inr q)
    waiting saved answer state
  dsimp only at body
  change (T).body ((((frame (.inr q, saved), answer), waiting), state), a) = _ at body
  refine body.trans ?_
  change ((P.body (((((.inr q, saved), answer), history a waiting), state), a)).map _ id) = _
  rcases stepped : P.body (((((.inr q, saved), answer), history a waiting), state), a) with
    ⟨(⟨parent, child⟩ | reply), live⟩
  · have kept := (P.body_call_frames stepped).1
    have ordinary : (r).emit (includePortRankRequest e (.inr q), child.1) =
        includePortRankRequest e child.1 := by
      change packEvent e (encodePortChild e
        (unpackEvent e (includePortRankRequest e (.inr q)), child.1)) = _
      rw [unpackEvent_ordinary]
      rfl
    change (Sum.inl ((includePortRankRequest e (.inr q), parent.2),
      ((r).emit (includePortRankRequest e (.inr q), child.1), child.2)), live) =
      (Sum.inl ((includePortRankRequest e parent.1, parent.2),
        (includePortRankRequest e child.1, child.2)), live)
    rw [kept, ordinary]
  · rfl

end RankFrames
section HostController

variable {α Par B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eb : B ↪ List Bool} {es : S ↪ List Bool}
  (P : ProcSystem ea ep (encRankPortCall e K) eb (encPair encNat es))
  (protocol : Protocol (encRankPortCall e K) eb) (k : ℕ)
  (cap : α → ℕ) (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
  (fallback : RoutedReply B k)

local notation "rankStack" => routedSystem protocol P k cap hcap
local notation "compactStack" => compactPortEvaluator e cap hcap rankStack fallback
local notation "rankFrame" => routedBaseFrame protocol P k cap hcap

/-- Include an ordinary controller frame in the compact rank. -/
def compactRankBaseFrame (f : P.Frame) : (compactStack).Frame :=
  let frame := rankFrame f
  (includePortRankRequest e frame.1, frame.2)

/-- The request of a child of a rank controller is encoded in the caller's scope. -/
def compactRankChildFrame (parent : PortCall) (f : P.Frame) : (compactStack).Frame :=
  let frame := rankFrame f
  let r := compactPortProtocol (K := K) e cap hcap
  (r.emit (includePortRankRequest e (.inl parent), frame.1), frame.2)

/-- The history used by an ordinary controller on the compact rank. -/
def compactRankHostHistory (a : α) (waiting : List (compactStack).Frame) : List P.Frame :=
  routedHistory protocol P k cap hcap a
    (compactPortFrameHistory e cap hcap (rankStack) fallback a waiting)

/-- The compact rank's host reads the rank projection of its rebuilt waiting frames. -/
theorem compactRankHostHistory_project (a : α) (waiting : List (compactStack).Frame) :
    compactRankHostHistory e P protocol k cap hcap fallback a waiting =
      routedHistory protocol P k cap hcap a
        (compactPortFrameHistory e cap hcap (rankStack) fallback a waiting) := by
  rfl

local notation "liftFrame" => compactRankBaseFrame e P protocol k cap hcap fallback
local notation "hostHistory" => compactRankHostHistory e P protocol k cap hcap fallback

/-- The saved ordinary frame retains its original request inside both wrappers. -/
theorem compactRankBaseFrame_request (f : P.Frame) :
    (liftFrame f).1 = includePortRankRequest e (.inl f.1) := by
  change includePortRankRequest e (rankFrame f).1 = _
  rw [routedBaseFrame_request]

/-- A kept ordinary suspension adds its request to the compact rank's replay. -/
theorem compactRankHostHistory_cons (a : α) (f : P.Frame) (waiting : List (compactStack).Frame)
    (keep : protocol.keep f.1) :
    hostHistory a (liftFrame f :: waiting) = (f.1, none) :: hostHistory a waiting := by
  let rest : List (rankStack).Frame :=
    (compactPortHistory e cap a (waiting.map Prod.fst)).map (·, none)
  have replay := compactPortHistory_cons_ordinary e cap a (.inl f.1) (waiting.map Prod.fst)
  unfold compactRankHostHistory compactPortFrameHistory
  rw [List.map_cons, compactRankBaseFrame_request, replay, List.map_cons]
  have keepRequest := routedHistory_cons protocol P k cap hcap a (f.1, none) rest keep
  rw [routedBaseFrame_fresh] at keepRequest
  exact keepRequest

/-- A kept forwarded suspension contributes its request to the source controller's
waiting history even though the compact replay erases waiting local states. -/
theorem compactRankForwarded_history_cons {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (a : α) (f : source.Frame) (waiting : List (compactStack).Frame)
    (keep : protocol.keep (lift.request f.1)) :
    lift.waiting (hostHistory a (liftFrame (lift.frame f) :: waiting)) =
      (f.1, none) :: lift.waiting (hostHistory a waiting) := by
  have kept : protocol.keep (lift.frame f).1 = true := by
    rwa [lift.frame_request]
  rw [compactRankHostHistory_cons e P protocol k cap hcap fallback a (lift.frame f) waiting kept]
  have erased : lift.waiting (((lift.frame f).1, none) :: hostHistory a waiting) =
      lift.waiting (lift.frame f :: hostHistory a waiting) := by
    rw [← lift.waiting_erase (((lift.frame f).1, none) :: hostHistory a waiting),
      ← lift.waiting_erase (lift.frame f :: hostHistory a waiting)]
    rfl
  rw [erased, lift.push]

/-- An ordinary call starts on the compact rank at its included request. -/
theorem compactRankBaseFrame_fresh (q : PortCall) :
    liftFrame (q, none) = (includePortRankRequest e (.inl q), none) := by
  unfold compactRankBaseFrame
  rw [routedBaseFrame_fresh]
  rfl

/-- The rank and compact request tags add uniform overhead to an ordinary frame. -/
theorem compactRankBaseFrame_charge (f : P.Frame) :
    ((compactStack).encFrame (liftFrame f)).length + 1 ≤
      (2 * Nat.card (rankStack).κ + 7) * ((P.encFrame f).length + 1) := by
  let source := rankFrame f
  let r := compactPortProtocol (K := K) e cap hcap
  have lengths := (rankStack).replayRequests_frame_length r fallback
    source.1 (includePortRankRequest e source.1) source.2
  have tag : (physical (includePortRankRequest e source.1)).length =
      (encRanked source.1).length + 1 := by
    change (physical (includePortRankRequest e (rankFrame f).1)).length = _
    rw [routedBaseFrame_request]
    rfl
  have charge := routedBaseFrame_charge protocol P k cap hcap f
  change ((compactStack).encFrame (liftFrame f)).length + 2 * (encRanked source.1).length =
    ((rankStack).encFrame source).length +
      2 * (physical (includePortRankRequest e source.1)).length at lengths
  rw [tag] at lengths
  change ((rankStack).encFrame source).length + 1 ≤
    (2 * Nat.card (rankStack).κ + 5) * ((P.encFrame f).length + 1) at charge
  rw [show 2 * Nat.card (rankStack).κ + 7 = 2 * Nat.card (rankStack).κ + 5 + 2 by omega,
    Nat.add_mul]
  omega

/-- A scheduled operand request keeps its finite tags on the compact rank. -/
theorem compactRankChildFrame_operand
    (parent child : e.ScheduledNode ⊕ Option e.RelativeOperandCall) :
    compactRankChildFrame e P protocol k cap hcap fallback (.inr parent) (.inr child, none) =
      (includePortRankRequest e (.inl (.inr child)), none) := by
  unfold compactRankChildFrame
  rw [routedBaseFrame_fresh]
  change (packEvent e (encodePortChild e
    (unpackEvent e (includePortRankRequest e (.inl (.inr parent))), .inl (.inr child))), none) = _
  rw [unpackEvent_ordinary]
  rfl

/-- A numeric controller's row leaf stores its signal and ordinal, with the
padded rank using ordinal zero. The digit place is recovered when it runs. -/
theorem compactRankChildFrame_portLeaf (parent : e.ScheduledNode ⊕ Option e.RelativeOperandCall)
    (signal : Option (Fin 2)) (ordinal place : ℕ) :
    let leaf : PortLeafRequest := ⟨signal, ordinal⟩
    let request : PortCall := .inl (.inl (.inl (walkTallyOrdinalCall e
      (.inr (.inr (rowOutputLeafRoute ordinal leaf.input place))))))
    compactRankChildFrame e P protocol k cap hcap fallback (.inr parent) (request, none) =
      (.inl (.inr ⟨signal, signal.elim 0 (fun _ => ordinal)⟩), none) := by
  intro leaf request
  unfold compactRankChildFrame
  rw [routedBaseFrame_fresh]
  exact Prod.ext (compactPortProtocol_emit_leaf e cap hcap parent signal ordinal place) rfl

private theorem compactRankBase_body (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    (q : PortCall) (z : Option (Σ j, (P.proc j).Z)) (answer : Option B) (s : ℕ × S) :
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    (compactStack).body ((((liftFrame (q, z), answer.map wrap), waiting), s), a) =
      (P.body (((((q, z), answer), hostHistory a waiting), s), a)).map
        (Sum.map (Prod.map liftFrame (compactRankChildFrame e P protocol k cap hcap fallback q))
          wrap) id := by
  intro wrap
  let rest : List (rankStack).Frame := (compactPortHistory e cap a (waiting.map Prod.fst)).map
    (·, none)
  let caller := rankFrame (q, z)
  have request : (.inl q : Ranked) = caller.1 :=
    (routedBaseFrame_request protocol P k cap hcap (q, z)).symm
  have rank := routed_ordinary_body protocol P k cap hcap a rest hpar hleaf
    ((q, z), answer) s
  have compact := compactPortEvaluator_ordinary_body e cap hcap rankStack fallback a (.inl q)
    waiting caller.2 (answer.map wrap) s
  dsimp only at compact
  rw [request] at compact
  refine compact.trans ?_
  change ((rankStack).body ((((caller, answer.map wrap), rest), s), a)).map _ id = _
  rw [rank]
  change ((P.body (((((q, z), answer), hostHistory a waiting), s), a)).map _ _).map _ _ = _
  rcases stepped : P.body (((((q, z), answer), hostHistory a waiting), s), a) with
    ⟨(⟨saved, child⟩ | reply), live⟩
  · have retained := (P.body_call_frames stepped).1
    rw [← request]
    let emit := compactRankChildFrame e P protocol k cap hcap fallback q
    let tag := (Sum.inl : (compactStack).Frame × (compactStack).Frame →
      (compactStack).Frame × (compactStack).Frame ⊕ RoutedReply B k)
    change (tag ((includePortRankRequest e (.inl q), (rankFrame saved).2), emit child), live) =
      (tag ((includePortRankRequest e (rankFrame saved).1, (rankFrame saved).2), emit child), live)
    rw [routedBaseFrame_request, retained]
  · rfl

private theorem compactRankChildFrame_host (q : Host) (f : P.Frame) :
    compactRankChildFrame e P protocol k cap hcap fallback (.inl q) f = liftFrame f := by
  unfold compactRankChildFrame compactRankBaseFrame
  change ((compactPortProtocol e cap hcap).emit
    (includePortRankRequest e (.inl (.inl q)), (rankFrame f).1), (rankFrame f).2) = _
  rw [compactPortProtocol_emit_host]
  rfl

private theorem compactRankHost_body (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    (q : Host) (z : Option (Σ j, (P.proc j).Z)) (answer : Option B) (s : ℕ × S) :
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    (compactStack).body ((((liftFrame (.inl q, z), answer.map wrap), waiting), s), a) =
      (P.body (((((.inl q, z), answer), hostHistory a waiting), s), a)).map
        (Sum.map (Prod.map liftFrame liftFrame) wrap) id := by
  have emit := funext (compactRankChildFrame_host e P protocol k cap hcap fallback q)
  have step := compactRankBase_body e P protocol k cap hcap fallback a waiting hpar hleaf
    (.inl q) z answer s
  rw [emit] at step
  exact step

/-- A forwarded frame and its delimiter fit in a constant multiple of the source frame. -/
theorem compactRankForwarded_frame_charge {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (f : source.Frame) :
    ((compactStack).encFrame (liftFrame (lift.frame f))).length + 1 ≤
      ((2 * Nat.card (rankStack).κ + 7) * lift.factor) * ((source.encFrame f).length + 1) := by
  have outer := compactRankBaseFrame_charge e P protocol k cap hcap fallback (lift.frame f)
  have inner := Nat.mul_le_mul_left (2 * Nat.card (rankStack).κ + 7) (lift.charge f)
  exact outer.trans (inner.trans_eq (Nat.mul_assoc ..).symm)

/-- The compact wrapper pays for a forwarded suspension and its outgoing request
by scaling the source charge, including the delimiter at each frame. -/
theorem compactRankForwarded_charge {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (f : source.Frame) (child : SourceCall) :
    let factor := (2 * Nat.card (rankStack).κ + 7) * lift.factor
    let suspended := liftFrame (lift.frame f)
    let fresh := liftFrame (lift.frame (child, none))
    ((compactStack).encFrame suspended).length + 1 + 2 * (physical fresh.1).length ≤
      factor * ((source.encFrame f).length + 1 + 2 * (esQ child).length + 2) := by
  intro factor suspended fresh
  let frameCharge := compactRankForwarded_frame_charge e P protocol k cap hcap fallback lift
  have size : 2 * (physical fresh.1).length ≤ ((compactStack).encFrame fresh).length + 1 := by
    let _ := (compactStack).finite
    change 2 * (physical fresh.1).length ≤
      (encPair physical (encOption (compactStack).encZ) fresh).length + 1
    rw [length_encPair]
    omega
  have childCharge : 2 * (physical fresh.1).length ≤ factor * (2 * (esQ child).length + 2) := by
    have paid := frameCharge (child, none)
    have encoded : (source.encFrame (child, none)).length + 1 = 2 * (esQ child).length + 2 := by
      simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil]
    rw [encoded] at paid
    exact size.trans paid
  calc
    _ ≤ factor * ((source.encFrame f).length + 1) + factor * (2 * (esQ child).length + 2) :=
      Nat.add_le_add (frameCharge f) childCharge
    _ = _ := by rw [← Nat.mul_add, ← Nat.add_assoc]

private theorem compactRankForwarded_leaf_calls {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {q : SourceCall} {host : Host} (route : lift.request q = .inl host)
    (allowed : lift.admits q) (kind : source.kind q = none) (s : ℕ × S)
    {out : B × ℕ × S} {AnswerOk : RoutedReply B k → Prop} {W : ℕ} :
    let ask := liftFrame (lift.frame (q, none))
    let history := lift.waiting (hostHistory a waiting)
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    source.leaf (((q, history), s), a) = out →
    ((compactStack).encFrame ask).length ≤ W →
    (encPair encNat es s).length ≤ W → AnswerOk (wrap out.1) →
    Calls (compactStack).body (compactStack).encFrame (encPair encNat es) a W waiting
      ((ask, none), s) 0 (out.map wrap id) AnswerOk := by
  intro ask history wrap value entry width accepted
  let f := lift.frame (q, none)
  have aligned : f = (.inl host, f.2) := Prod.ext ((lift.frame_request _).trans route) rfl
  have forwarded := compactRankHost_body e P protocol k cap hcap fallback a waiting hpar hleaf
    host f.2 none s
  rw [← aligned, lift.step a (hostHistory a waiting) ((q, none), none) s allowed,
    source.body_leaf_of_kind kind] at forwarded
  change (compactStack).body ((((ask, none), waiting), s), a) = _ at forwarded
  change _ = Prod.map (Sum.map (Prod.map liftFrame liftFrame) wrap) id
    (Prod.map (Sum.map (Prod.map lift.frame lift.frame) id) id
      (Prod.map Sum.inr id (source.leaf (((q, history), s), a)))) at forwarded
  rw [value] at forwarded
  exact .ret forwarded entry width accepted

private theorem compactRankForwarded_encoded_body_proc {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {q : SourceCall}
    {tag : source.κ} (allowed : lift.admits q) (kind : source.kind q = some tag)
    (stored : Option (Σ k, (source.proc k).Z)) (answer : Option B) (s : ℕ × S) :
    let proc := source.proc tag
    let args := source.par ((q, lift.waiting (hostHistory a waiting)), a)
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    let frame (z : proc.Z) := liftFrame (lift.frame (q, some ⟨tag, z⟩))
    let fresh (child : SourceCall) :=
      compactRankChildFrame e P protocol k cap hcap fallback (lift.request q)
        (lift.frame (child, none))
    let asking := liftFrame (lift.frame (q, stored))
    (compactStack).body ((((asking, answer.map wrap), waiting), s), a) =
      (((proc.again args (stored.bind (untag tag)) answer).map
        (fun (localState, child) => (frame localState, fresh child)) wrap), s) := by
  intro proc args wrap frame fresh asking
  let f := lift.frame (q, stored)
  have aligned : f = (lift.request q, f.2) := Prod.ext (lift.frame_request _) rfl
  have forwarded := compactRankBase_body e P protocol k cap hcap fallback a waiting hpar hleaf
    (lift.request q) f.2 answer s
  rw [← aligned] at forwarded
  change (compactStack).body ((((liftFrame f, answer.map wrap), waiting), s), a) = _
  rw [forwarded, lift.body_proc a (hostHistory a waiting) allowed kind]
  rcases proc.again args (stored.bind (untag tag)) answer with _ | _ <;> rfl

private theorem compactRankForwarded_body_proc {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {q : SourceCall} {host : Host} (route : lift.request q = .inl host)
    {tag : source.κ} (allowed : lift.admits q) (kind : source.kind q = some tag)
    (stored : Option (Σ k, (source.proc k).Z)) (answer : Option B) (s : ℕ × S) :
    let proc := source.proc tag
    let args := source.par ((q, lift.waiting (hostHistory a waiting)), a)
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    let frame (z : proc.Z) := liftFrame (lift.frame (q, some ⟨tag, z⟩))
    let fresh (child : SourceCall) := liftFrame (lift.frame (child, none))
    let asking := liftFrame (lift.frame (q, stored))
    (compactStack).body ((((asking, answer.map wrap), waiting), s), a) =
      (((proc.again args (stored.bind (untag tag)) answer).map
        (fun (localState, child) => (frame localState, fresh child)) wrap), s) := by
  have step := compactRankForwarded_encoded_body_proc e P protocol k cap hcap fallback lift
    a waiting hpar hleaf allowed kind stored answer s
  dsimp only at step
  rw [route] at step
  simp only [compactRankChildFrame_host] at step
  exact step

/-- Execute a forwarded controller on the compact rank with children encoded in
the active request's scope. Numerical controllers can emit compact row leaves. -/
theorem compactRankForwarded_encoded_calls {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {q : SourceCall}
    {tag : source.κ} (allowed : lift.admits q) (kind : source.kind q = some tag)
    {oracle : SourceCall → (ℕ × S) → B × ℕ × S} {s : ℕ × S} {out : B × ℕ × S}
    {Inv : ((source.proc tag).Z × Option B) → (ℕ × S) → Prop}
    {AnswerOk : RoutedReply B k → Prop} {W budget : ℕ} :
    let proc := source.proc tag
    let args := source.par ((q, lift.waiting (hostHistory a waiting)), a)
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    let frame (z : proc.Z) := liftFrame (lift.frame (q, some ⟨tag, z⟩))
    let fresh (child : SourceCall) := liftFrame (lift.frame (child, none))
    let next (child : SourceCall) :=
      compactRankChildFrame e P protocol k cap hcap fallback (lift.request q)
        (lift.frame (child, none))
    proc.RunsTo args oracle (proc.start args, none) s out →
    ((compactStack).encFrame (fresh q)).length ≤ W →
    (∀ z child, proc.Saves args z child → ((compactStack).encFrame (frame z)).length ≤ W) →
    (∀ c s, Inv c s → (encPair encNat es s).length ≤ W) →
    (∀ c z child s, proc.view (args, c) = .inl (z, child) → proc.Saves args z child → Inv c s →
      Inv (z, some (oracle child s).1) (oracle child s).2 ∧
        ∃ remaining, ((compactStack).encFrame (frame z)).length + 1 + remaining ≤ budget ∧
          Calls (compactStack).body (compactStack).encFrame (encPair encNat es) a W
            (frame z :: waiting) ((next child, none), s) remaining
            ((oracle child s).map wrap id) AnswerOk) →
    Inv (proc.start args, none) s → AnswerOk (wrap out.1) →
    Calls (compactStack).body (compactStack).encFrame (encPair encNat es) a W waiting
      ((fresh q, none), s) budget (out.map wrap id) AnswerOk := by
  intro proc args wrap frame fresh next run entry savedRoom stateRoom children live accepted
  let step := compactRankForwarded_encoded_body_proc e P protocol k cap hcap fallback lift
    a waiting hpar hleaf allowed kind
  refine run.calls_of_control_map wrap (body := (compactStack).body) (frame := frame)
    (child := next) (c₀ := (fresh q, none)) ?_ ?_ entry savedRoom stateRoom AnswerOk
    children live accepted
  · intro s _
    have current := step none none s
    dsimp only at current
    rw [Option.bind_none, RawProc.again_eq, Option.elim_none] at current
    exact current
  · rintro ⟨z, reply⟩ s _
    have current := step (some ⟨tag, z⟩) reply s
    dsimp only at current
    rw [Option.bind_some, untag_mk, RawProc.again_eq, Option.elim_some] at current
    exact current

/-- Execute a forwarded walk controller on the compact rank. Its immediate
children use the physical stack and return replies tagged by the rank layer. -/
theorem compactRankForwarded_calls {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    {source : ProcSystem ea esP esQ eb (encPair encNat es)}
    (lift : source.Forwarding P) (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {q : SourceCall} {host : Host} (route : lift.request q = .inl host)
    {tag : source.κ} (allowed : lift.admits q) (kind : source.kind q = some tag)
    {oracle : SourceCall → (ℕ × S) → B × ℕ × S} {s : ℕ × S} {out : B × ℕ × S}
    {Inv : ((source.proc tag).Z × Option B) → (ℕ × S) → Prop}
    {AnswerOk : RoutedReply B k → Prop} {W budget : ℕ} :
    let proc := source.proc tag
    let args := source.par ((q, lift.waiting (hostHistory a waiting)), a)
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    let frame (z : proc.Z) := liftFrame (lift.frame (q, some ⟨tag, z⟩))
    let fresh (child : SourceCall) := liftFrame (lift.frame (child, none))
    proc.RunsTo args oracle (proc.start args, none) s out →
    ((compactStack).encFrame (fresh q)).length ≤ W →
    (∀ z child, proc.Saves args z child → ((compactStack).encFrame (frame z)).length ≤ W) →
    (∀ c s, Inv c s → (encPair encNat es s).length ≤ W) →
    (∀ c z child s, proc.view (args, c) = .inl (z, child) → proc.Saves args z child → Inv c s →
      Inv (z, some (oracle child s).1) (oracle child s).2 ∧
        ∃ remaining, ((compactStack).encFrame (frame z)).length + 1 + remaining ≤ budget ∧
          Calls (compactStack).body (compactStack).encFrame (encPair encNat es) a W
            (frame z :: waiting) ((fresh child, none), s) remaining
            ((oracle child s).map wrap id) AnswerOk) →
    Inv (proc.start args, none) s → AnswerOk (wrap out.1) →
    Calls (compactStack).body (compactStack).encFrame (encPair encNat es) a W waiting
      ((fresh q, none), s) budget (out.map wrap id) AnswerOk := by
  have implemented := compactRankForwarded_encoded_calls e P protocol k cap hcap fallback lift
    a waiting hpar hleaf allowed kind (oracle := oracle) (s := s) (out := out) (Inv := Inv)
    (W := W) (budget := budget) (AnswerOk := AnswerOk)
  dsimp only at implemented
  rw [route] at implemented
  simp only [compactRankChildFrame_host] at implemented
  exact implemented

/-- A one-call redirect runs on the compact rank. The child returns on the rank's
ordinary reply route, and the adapter keeps the child's final state. -/
theorem compactRankForwarded_redirect_ask {SourcePar SourceCall : Type}
    {esP : SourcePar ↪ List Bool} {esQ : SourceCall ↪ List Bool}
    (source : ProcSystem ea esP esQ eb (encPair encNat es))
    {sel : SourceCall → Bool} {target : SourceCall × SourcePar → SourceCall}
    {post : (SourceCall × SourcePar) × B → B} {selSpace targetSpace postSpace}
    (lift : (source.redirect (.ask sel target post selSpace targetSpace postSpace)).Forwarding P)
    (a : α) (waiting : List (compactStack).Frame)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {q : SourceCall} {host : Host} (route : lift.request q = .inl host)
    (selected : sel q = true) (allowed : lift.admits q)
    (s : ℕ × S) (out : B × ℕ × S) (W fuel : ℕ) (AnswerOk : RoutedReply B k → Prop) :
    let history := source.eraseFrames (lift.waiting (hostHistory a waiting))
    let args := (q, source.par ((q, history), a))
    let frame := liftFrame (lift.frame (q, some ⟨.inr (), ()⟩))
    let fresh (child : SourceCall) := liftFrame (lift.frame (child, none))
    let wrap := (Sum.inr ∘ Sum.inr : B → RoutedReply B k)
    ((compactStack).encFrame (fresh q)).length ≤ W →
    ((compactStack).encFrame frame).length ≤ W →
    (encPair encNat es s).length ≤ W → (encPair encNat es out.2).length ≤ W →
    AnswerOk (wrap (post (args, out.1))) →
    Calls (compactStack).body (compactStack).encFrame (encPair encNat es) a W (frame :: waiting)
      ((fresh (target args), none), s) fuel (out.map wrap id) AnswerOk →
    Calls (compactStack).body (compactStack).encFrame (encPair encNat es) a W waiting
      ((fresh q, none), s) (((compactStack).encFrame frame).length + 1 + fuel)
      (wrap (post (args, out.1)), out.2) AnswerOk := by
  intro history args frame fresh wrap entry savedRoom stateRoom finalRoom accepted child
  let D : ProcSystem.Redirect esP esQ eb := .ask sel target post selSpace targetSpace postSpace
  have kind := ProcSystem.kind_redirect_of_sel (T := source) (D := D) (q := q) selected
  let step := compactRankForwarded_body_proc e P protocol k cap hcap fallback lift a waiting
    hpar hleaf route allowed kind
  refine .call ?_ entry stateRoom child (.ret ?_ savedRoom finalRoom accepted) le_rfl le_rfl
  · have enter := step none none s
    dsimp only at enter
    rw [Option.bind_none, RawProc.again_eq, Option.elim_none] at enter
    exact enter
  · have returned := step (some ⟨.inr (), ()⟩) (some out.1) out.2
    dsimp only at returned
    have localState : untag (Z := fun k => ((source.redirect D).proc k).Z)
        (show (source.redirect D).κ from .inr ()) ⟨.inr (), ()⟩ = some () := untag_mk _ _
    rw [Option.bind_some, localState] at returned
    exact returned

end HostController

section CompactArithmetic

local notation "Operand" => e.ScheduledNode ⊕ Option e.RelativeOperandCall

variable {α Par C : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool} (ec : C ↪ List Bool)
  (base : ProcSystem ea ep (encWalkTallyTopCall e K) (encWalkTallyTopReply K) (encPair encNat ec))
  (limit k : ℕ) (roof : α → ℕ)
  (roofSpace : ComputableInSpace roof ea encUnary fun a => (ea a).length.log2)
  (cap : α → ℕ) (capSpace : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
  (owner : List base.Frame × α → Option (NumericEntry e))
  (ownerSpace : ComputableInSpace owner (encPair (encList base.encFrame) ea)
    (encOption (encNumericEntry e))
    fun x => (encList base.encFrame x.1).length + (ea x.2).length.log2)

local notation "wire" => walkPortScheduleProtocol e (K := K)
local notation "schedule" => PortSchedule.system base wire e limit cap capSpace owner ownerSpace
local notation "protocol" =>
  Protocol.liftRequests (walkTallyRankProtocol e K) (NumExpr.ScopedSchedule.encRootedOperand e)
local notation "ranked" => routedSystem protocol (schedule) k roof roofSpace
local notation "compact" => compactPortEvaluator e roof roofSpace (ranked) (Sum.inl zeroDig)
local notation "liftFrame" =>
  compactRankBaseFrame e (schedule) protocol k roof roofSpace (Sum.inl zeroDig)
local notation "emitFrame" =>
  compactRankChildFrame e (schedule) protocol k roof roofSpace (Sum.inl zeroDig)
local notation "history" =>
  compactRankHostHistory e (schedule) protocol k roof roofSpace (Sum.inl zeroDig)
local notation "tag" => PortSchedule.arithmeticKind base wire e limit cap capSpace owner ownerSpace
local notation "answer" =>
  (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)

private theorem emitFrame_leaf (q : Operand) (i : RowOutputInput) (ordinal place : ℕ) :
    emitFrame (.inr q) (.inl ((wire).leaf i (ordinal, place)), none) =
      (.inl (.inr (PortLeafRequest.ofInput i ordinal)), none) := by
  rw [walkPortScheduleProtocol_leaf]
  cases i
  · exact compactRankChildFrame_portLeaf e (schedule) protocol k roof roofSpace (Sum.inl zeroDig)
      q (some 0) ordinal place
  · exact compactRankChildFrame_portLeaf e (schedule) protocol k roof roofSpace (Sum.inl zeroDig)
      q (some 1) ordinal place
  · exact compactRankChildFrame_portLeaf e (schedule) protocol k roof roofSpace (Sum.inl zeroDig)
      q none ordinal place

/-- The lower row calls that supply the input digits for a compact port schedule. -/
def CompactPortLeafCalls (a : α) (s : ℕ × C) (ordinal : ℕ) (read : RowOutputInput → ℕ → Dig)
    (W reserve : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop)
    (Stable : Operand → List (compact).Frame → e.ScheduleContext → Prop)
    (factor coefficient : ℕ) : Prop :=
  ∀ q waiting ctx n i,
    let request : PortCall := .inr q
    let lower : PortCall := .inl ((wire).leaf i (ordinal, ctx.place))
    let args := (schedule).par ((request, history a waiting), a)
    args.2 = some (⟨ctx, ordinal⟩ : RowOutputRegisters e) →
    ctx.Legal ctx.cap (NumExpr.gapBound e) → ctx.node = some n → n.val.leaf? = some i →
    factor * (PortSchedule.arithmeticFuel (eq := encWalkTallyTopCall e K) e request ctx
      coefficient + reserve) ≤ W → Stable q waiting ctx →
    ∀ z, ((schedule).proc (tag n)).Saves args z lower →
      Calls (compact).body (compact).encFrame (encPair encNat ec) a W
        (liftFrame ((request, some ⟨tag n, z⟩) : (schedule).Frame) :: waiting)
        (((.inl (.inr (PortLeafRequest.ofInput i ordinal)), none), none), s)
        (factor * (256 * ctx.spaceClock + reserve))
        (answer ((wire).encodeDigit (read i ctx.place)), s) AnswerOk

/-- Relative numeric recursion on the compact rank. Arithmetic leaves call the
row host with a finite signal and port ordinal, and preserve the live state. -/
theorem compactRankPortSchedule_arithmetic_calls :
    ∃ factor coefficient : ℕ, 0 < factor ∧
      ∀ (a : α) (s : ℕ × C) (ordinal : ℕ) (read : RowOutputInput → ℕ → Dig)
        (W reserve : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop)
        (Stable : Operand → List (compact).Frame → e.ScheduleContext → Prop),
        (encPair encNat ec s).length ≤ W → (∀ d, AnswerOk (answer ((wire).encodeDigit d))) →
        (∀ q waiting ctx n z r,
          let next := ctx.step (ctx.resolveTagged r)
          next.Legal ctx.cap (NumExpr.gapBound e) → Stable q waiting ctx →
          Stable (.inr r) (liftFrame ((.inr q, some ⟨tag n, z⟩) : (schedule).Frame) :: waiting)
            next) →
        CompactPortLeafCalls e ec base limit k roof roofSpace cap capSpace owner ownerSpace
          a s ordinal read W reserve AnswerOk Stable factor coefficient →
        ∀ q waiting ctx n,
          let request : PortCall := .inr q
          let budget := factor * (PortSchedule.arithmeticFuel (eq := encWalkTallyTopCall e K) e
            request ctx coefficient + reserve)
          (schedule).kind request = some (tag n) →
          ((schedule).par ((request, history a waiting), a)).2 =
            some (⟨ctx, ordinal⟩ : RowOutputRegisters e) →
          ctx.Legal ctx.cap (NumExpr.gapBound e) → ctx.node = some n → budget ≤ W →
          Stable q waiting ctx →
          Calls (compact).body (compact).encFrame (encPair encNat ec) a W waiting
            ((liftFrame (request, none), none), s) budget
            (answer ((wire).encodeDigit (ctx.dig read)), s) AnswerOk := by
  let factor := 2 * (2 * Nat.card (ranked).κ + 7)
  have positive : 0 < factor := by dsimp only [factor]; omega
  have step (a : α) (q : Operand) (waiting : List (compact).Frame)
      (z : Option (Σ k, ((schedule).proc k).Z)) (b : Option (WalkTallyTopReply K)) (s : ℕ × C) :
      (compact).body
        ((((liftFrame ((.inr q, z) : (schedule).Frame), b.map answer), waiting), s), a) =
        ((schedule).body (((((.inr q, z), b), history a waiting), s), a)).map
          (Sum.map (Prod.map liftFrame (emitFrame (.inr q))) answer) id := by
    have erase := PortSchedule.erases_waiting base wire e limit cap capSpace owner ownerSpace a
    exact compactRankBase_body e (schedule) protocol k roof roofSpace (Sum.inl zeroDig) a waiting
      (fun r l => (erase r l).1) (fun r l => (erase r l).2) (.inr q) z b s
  have charge (f : (schedule).Frame) : ((compact).encFrame (liftFrame f)).length ≤
      factor * ((schedule).encFrame f).length := by
    have bound := compactRankBaseFrame_charge e (schedule) protocol k roof roofSpace
      (Sum.inl zeroDig) f
    have counted : 0 < ((schedule).encFrame f).length := by
      change 0 < (encPair (encRankPortCall e K) (encOption (schedule).encZ) f).length
      rw [length_encPair]
      omega
    dsimp only [factor]
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact (Nat.le_succ _).trans (bound.trans (Nat.mul_le_mul_left _ (by omega)))
  have push (a : α) (q : Operand) (waiting : List (compact).Frame)
      (z : Option (Σ k, ((schedule).proc k).Z)) :
      history a (liftFrame (.inr q, z) :: waiting) = (.inr q, none) :: history a waiting :=
    compactRankHostHistory_cons e (schedule) protocol k roof roofSpace (Sum.inl zeroDig) a
      (.inr q, z) waiting (Protocol.liftRequests_keep_inr _ _ q)
  have operand (q : Operand) (r : Option e.RelativeOperandCall) :
      emitFrame (.inr q) ((.inr (.inr r), none) : (schedule).Frame) =
        liftFrame (.inr (.inr r), none) := by
    rw [compactRankChildFrame_operand, compactRankBaseFrame_fresh]
  obtain ⟨coefficient, run⟩ := PortSchedule.arithmetic_calls_map base wire e limit cap capSpace
    owner ownerSpace (compact).body liftFrame (fun q => emitFrame (.inr q)) history answer factor
    step charge positive operand (fun a q waiting z => ⟨none, push a q waiting z⟩)
  refine ⟨factor, coefficient, positive, ?_⟩
  intro a s ordinal read W reserve AnswerOk Stable live ok keeps leaf
  refine run a s ordinal read W reserve AnswerOk Stable live ok keeps ?_
  intro q waiting ctx n i request lower args configured legal selected input room stable z saved
  have encoded := emitFrame_leaf e ec base limit k roof roofSpace cap capSpace owner ownerSpace
    q i ordinal ctx.place
  change emitFrame (.inr q) (.inl ((wire).leaf i (ordinal, ctx.place)), none) = _ at encoded
  rw [show lower = .inl ((wire).leaf i (ordinal, ctx.place)) from rfl, encoded]
  exact leaf q waiting ctx n i configured legal selected input room stable z saved

/-- The guarded port reader on the compact stack dispatches the same guard and
finite start as the underlying schedule, with the physical reader frame charged. -/
theorem compactRankPortSchedule_read_calls (a : α) (waiting : List (compact).Frame)
    (s : ℕ × C) (original : NumericEntry e) (digit : Dig) (accepted : Bool)
    (guardReply : WalkTallyTopReply K) (W fuel : ℕ)
    (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let T := schedule
    let reader := PortSchedule.readKind base wire e limit cap capSpace owner ownerSpace
    let request : PortCall := .inl (wire).read
    let args := T.par ((request, history a waiting), a)
    let proc := T.proc reader
    let suspended (z : proc.Z) := liftFrame ((request, some ⟨reader, z⟩) : T.Frame)
    let guard : PortCall := .inl (wire).guard
    let start : PortCall := .inr (.inl (entryNode original))
    let factor := 2 * Nat.card (ranked).κ + 7
    let charge := factor * (2 * (encRankPortCall e K request).length + 2 * Nat.card T.κ + 5)
    let result : Bool ⊕ Dig := if accepted then
      .inr (if original.position.ordinal < limit then digit else zeroDig)
      else .inl false
    owner (NumExpr.ScopedSchedule.hostWaiting base (wire).idle (history a waiting), a) =
      some original →
    original.position.place + e.height * NumExpr.gapBound e ≤ cap a →
    (wire).decodeRead guardReply = some (.inl accepted) →
    charge ≤ W → (encPair encNat ec s).length ≤ W →
    AnswerOk (answer ((wire).encodeRead result)) →
    (∀ z, proc.Saves args z guard →
      Calls (compact).body (compact).encFrame (encPair encNat ec) a W (suspended z :: waiting)
        ((liftFrame (guard, none), none), s) 0 (answer guardReply, s) AnswerOk) →
    (∀ z, proc.Saves args z start → original.position.ordinal < limit →
      Calls (compact).body (compact).encFrame (encPair encNat ec) a W (suspended z :: waiting)
        ((liftFrame (start, none), none), s) fuel (answer ((wire).encodeDigit digit), s) AnswerOk) →
    Calls (compact).body (compact).encFrame (encPair encNat ec) a W waiting
      ((liftFrame (request, none), none), s) (charge + fuel)
      (answer ((wire).encodeRead result), s) AnswerOk := by
  intro T reader request args proc suspended guard start factor charge result found capRoom
    decoded space stateRoom valid guardCalls startCalls
  let oracle : PortCall → (ℕ × C) → WalkTallyTopReply K × ℕ × C :=
    fun q live => (q.elim (fun _ => guardReply) (fun _ => (wire).encodeDigit digit), live)
  obtain ⟨located, run⟩ := PortSchedule.configured_read_runsTo base wire e limit cap capSpace
    owner ownerSpace a (history a waiting) s original digit accepted guardReply found capRoom
    decoded
  have erase := PortSchedule.erases_waiting base wire e limit cap capSpace owner ownerSpace
  let lift := ProcSystem.Forwarding.erasing T (fun a l c s => by
    rcases c with ⟨⟨q, z⟩, b⟩
    obtain ⟨params, leaf⟩ := erase a q l
    cases kind : T.kind q with
    | none => rw [T.body_leaf_of_kind kind, T.body_leaf_of_kind kind, leaf]
    | some chosen => rw [T.body_proc_of_kind kind, T.body_proc_of_kind kind, params])
  have par (q : PortCall) (l : List T.Frame) := (erase a q l).1
  have leaf (q : PortCall) (l : List T.Frame) := (erase a q l).2
  have selected := PortSchedule.read_kind base wire e limit cap capSpace owner ownerSpace
  have bounds := PortSchedule.readFrame_charge base wire e limit cap capSpace owner ownerSpace
    a (history a waiting)
  have fee (f : T.Frame) (h : (T.encFrame f).length + 1 ≤
      2 * (encRankPortCall e K request).length + 2 * Nat.card T.κ + 5) :
      ((compact).encFrame (liftFrame f)).length + 1 ≤ charge :=
    (compactRankBaseFrame_charge e T protocol k roof roofSpace (Sum.inl zeroDig) f).trans
      (Nat.mul_le_mul_left factor h)
  have entry : ((compact).encFrame (liftFrame (request, none))).length ≤ W :=
    (Nat.le_succ _).trans ((fee _ bounds.1).trans space)
  have savedCharge (z : proc.Z) (q : PortCall) (saved : proc.Saves args z q) :
      ((compact).encFrame (suspended z)).length + 1 ≤ charge := fee _ (bounds.2 saved)
  have actual := compactRankForwarded_calls e T protocol k roof roofSpace (Sum.inl zeroDig)
    lift a waiting par leaf (q := request) (host := (wire).read) (W := W) (budget := charge + fuel)
    (oracle := oracle) (s := s) (out := ((wire).encodeRead result, s))
    (Inv := fun _ state => state = s) (AnswerOk := AnswerOk) (by rfl) (by trivial) selected
  dsimp only [lift, ProcSystem.Forwarding.erasing, id_eq] at actual
  rw [par] at actual
  refine actual run entry (fun z q saved => ?_) (fun _ _ same => same ▸ stateRoom)
    ?_ rfl valid
  · exact (Nat.le_succ _).trans (savedCharge z q saved |>.trans space)
  · intro _ z q state _ saved same
    subst state
    refine ⟨rfl, ?_⟩
    have allowance := savedCharge z q saved
    obtain ⟨other, input, address, _⟩ := PortSchedule.read_saves base wire e limit cap capSpace
      owner ownerSpace (history a waiting) a saved
    have same := Option.some.inj (located.symm.trans input)
    subst other
    rcases address with eq | ⟨inRange, eq⟩
    · subst q
      exact ⟨0, Nat.add_zero _ ▸ allowance.trans (Nat.le_add_right _ _), guardCalls z saved⟩
    · subst q
      exact ⟨fuel, Nat.add_le_add_right allowance fuel, startCalls z saved inRange⟩

/-- The finite start above the physical reader frame receives the original
port's relative arithmetic registers. -/
theorem compactRankPortSchedule_start_parameters (a : α) (waiting : List (compact).Frame)
    (original : NumericEntry e) (z : Option (Σ k, ((schedule).proc k).Z))
    (found : owner (NumExpr.ScopedSchedule.hostWaiting base (wire).idle (history a waiting), a) =
      some original) :
    let suspended := liftFrame ((.inl (wire).read, z) : (schedule).Frame)
    ((schedule).par ((.inr (.inl (entryNode original)), history a (suspended :: waiting)), a)).2 =
      some (replayNumeric (cap a) original []) := by
  intro suspended
  have keep : (protocol).keep (.inl (wire).read) = true :=
    (Protocol.liftRequests_keep_inl _ _ _).trans (walkPortScheduleProtocol_keep_read e)
  have visible := compactRankHostHistory_cons e (schedule) protocol k roof roofSpace
    (Sum.inl zeroDig) a (.inl (wire).read, z) waiting keep
  change history a (suspended :: waiting) = (.inl (wire).read, none) :: history a waiting at visible
  rw [visible]
  exact congrArg Prod.snd (PortSchedule.start_parameters base wire e limit cap capSpace
    owner ownerSpace (history a waiting) a none original found)

/-- An ordinary host leaf, including the port reader's guard, executes in the
compact rank with the projected host requests. -/
theorem compactRankPortSchedule_host_leaf_calls (a : α) (waiting : List (compact).Frame)
    (q : Host) (s : ℕ × C) (out : WalkTallyTopReply K × ℕ × C) (W : ℕ)
    (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop)
    (ordinary : q ≠ (wire).read) (selected : base.kind q = none)
    (value : base.leaf (((q, NumExpr.ScopedSchedule.hostWaiting base (wire).idle
      (history a waiting)), s), a) = out)
    (entry : ((compact).encFrame (liftFrame ((.inl q, none) : (schedule).Frame))).length ≤ W)
    (live : (encPair encNat ec s).length ≤ W) (accepted : AnswerOk (answer out.1)) :
    Calls (compact).body (compact).encFrame (encPair encNat ec) a W waiting
      ((liftFrame ((.inl q, none) : (schedule).Frame), none), s)
      0 (out.map answer id) AnswerOk := by
  let lift := PortSchedule.forwarding base wire e limit cap capSpace owner ownerSpace
  have erases := PortSchedule.erases_waiting base wire e limit cap capSpace owner ownerSpace a
  have admits := (PortSchedule.forwarding_admits base wire e limit cap capSpace owner
    ownerSpace q).2 ordinary
  have route : lift.request q = .inl q :=
    (lift.frame_request (q, none)).symm.trans
      (congrArg Prod.fst (PortSchedule.forwarding_fresh base wire e limit cap capSpace
        owner ownerSpace q))
  have result := compactRankForwarded_leaf_calls e (schedule) protocol k roof roofSpace
    (Sum.inl zeroDig) lift a waiting (fun q l => (erases q l).1)
    (fun q l => (erases q l).2) route admits selected s
    (out := out) (AnswerOk := AnswerOk) (W := W)
  dsimp only at result
  rw [PortSchedule.forwarding_waiting, PortSchedule.forwarding_fresh] at result
  exact result value entry live accepted

/-- The guarded reader enters the relative arithmetic over its recovered port.
The row host answers arithmetic leaves and supplies the immediate guard reply. -/
theorem compactRankPortSchedule_configured_calls :
    ∃ factor coefficient : ℕ, 0 < factor ∧
      ∀ (a : α) (waiting : List (compact).Frame) (s : ℕ × C) (original : NumericEntry e)
        (read : RowOutputInput → ℕ → Dig) (accepted : Bool) (guardReply : WalkTallyTopReply K)
        (W reserve : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop)
        (Stable : Operand → List (compact).Frame → e.ScheduleContext → Prop),
        let T := schedule
        let reader := PortSchedule.readKind base wire e limit cap capSpace owner ownerSpace
        let request : PortCall := .inl (wire).read
        let args := T.par ((request, history a waiting), a)
        let proc := T.proc reader
        let suspended (z : proc.Z) := liftFrame ((request, some ⟨reader, z⟩) : T.Frame)
        let root := replayNumeric (cap a) original []
        let start : PortCall := .inr (.inl (entryNode original))
        let charge := (2 * Nat.card (ranked).κ + 7) *
          (2 * (encRankPortCall e K request).length + 2 * Nat.card T.κ + 5)
        let fuel := factor * (PortSchedule.arithmeticFuel (eq := encWalkTallyTopCall e K) e
          start root.numeric coefficient + reserve)
        let result : Bool ⊕ Dig := if accepted then
          .inr (if original.position.ordinal < limit then root.numeric.dig read else zeroDig)
          else .inl false
        owner (NumExpr.ScopedSchedule.hostWaiting base (wire).idle (history a waiting), a) =
          some original →
        original.position.place + e.height * NumExpr.gapBound e ≤ cap a →
        (wire).decodeRead guardReply = some (.inl accepted) →
        charge ≤ W → fuel ≤ W → (encPair encNat ec s).length ≤ W →
        AnswerOk (answer ((wire).encodeRead result)) →
        (∀ d, AnswerOk (answer ((wire).encodeDigit d))) →
        (∀ z, proc.Saves args z (.inl (wire).guard) →
          Calls (compact).body (compact).encFrame (encPair encNat ec) a W (suspended z :: waiting)
            ((liftFrame ((.inl (wire).guard, none) : T.Frame), none), s)
            0 (answer guardReply, s) AnswerOk) →
        (∀ z, proc.Saves args z start →
          Stable (.inl (entryNode original)) (suspended z :: waiting) root.numeric) →
        (∀ q waiting ctx n z r,
          let next := ctx.step (ctx.resolveTagged r)
          next.Legal ctx.cap (NumExpr.gapBound e) → Stable q waiting ctx →
          Stable (.inr r) (liftFrame ((.inr q, some ⟨tag n, z⟩) : T.Frame) :: waiting) next) →
        CompactPortLeafCalls e ec base limit k roof roofSpace cap capSpace owner ownerSpace
          a s original.position.ordinal read W reserve AnswerOk Stable factor coefficient →
        Calls (compact).body (compact).encFrame (encPair encNat ec) a W waiting
          ((liftFrame (request, none), none), s) (charge + fuel)
          (answer ((wire).encodeRead result), s) AnswerOk := by
  obtain ⟨factor, coefficient, positive, arithmetic⟩ :=
    compactRankPortSchedule_arithmetic_calls e ec base limit k roof roofSpace cap capSpace
      owner ownerSpace
  refine ⟨factor, coefficient, positive, ?_⟩
  intro a waiting s original read accepted guardReply W reserve AnswerOk Stable T reader request
    args proc suspended root start charge fuel result found room codec front budget live valid
    digitOk guard stable keeps leaves
  have config := replayNumeric_nil_of_room (cap a) original room
  have legal : root.numeric.Legal root.numeric.cap (NumExpr.gapBound e) := by
    change (replayNumeric (cap a) original []).numeric.Legal
      (replayNumeric (cap a) original []).numeric.cap _
    rw [config]
    exact NumExpr.ScheduleContext.entry_legal (entryNode original) room
  have selected : root.numeric.node = some (entryNode original) := by
    change (replayNumeric (cap a) original []).numeric.node = _
    rw [config]
  have ordinal : root.ordinal = original.position.ordinal := by
    change (replayNumeric (cap a) original []).ordinal = _
    rw [config]
  refine compactRankPortSchedule_read_calls e ec base limit k roof roofSpace cap capSpace owner
    ownerSpace a waiting s original (root.numeric.dig read) accepted guardReply W fuel AnswerOk
    found room codec front live valid guard ?_
  intro z saved _
  have startKind := PortSchedule.start_kind base wire e limit cap capSpace owner ownerSpace
    (entryNode original)
  have parameters := compactRankPortSchedule_start_parameters e ec base limit k roof roofSpace
    cap capSpace owner ownerSpace a waiting original (some ⟨reader, z⟩) found
  have configured : (T.par ((start, history a (suspended z :: waiting)), a)).2 =
      some (⟨root.numeric, original.position.ordinal⟩ : RowOutputRegisters e) := by
    change (T.par ((start, history a (suspended z :: waiting)), a)).2 = _ at parameters
    rw [parameters, ← ordinal]
  exact arithmetic a s original.position.ordinal read W reserve AnswerOk Stable live digitOk
    keeps leaves (.inl (entryNode original)) (suspended z :: waiting) root.numeric
    (entryNode original) startKind configured legal selected budget (stable z saved)

/-- The arithmetic scope begins above the saved port reader and remains valid
as relative operands suspend each other. At a row read it recovers the same
node and binary address as the live arithmetic registers. -/
theorem compactRankPortSchedule_replay_scope (a : α) (waiting : List (compact).Frame)
    (scope : PortScheduleScope e K) (older : List Ranked) (original : NumericEntry e)
    (startNode : entryNode original = scope.root) (position : original.position = scope.position)
    (room : original.position.place + e.height * NumExpr.gapBound e ≤ cap a)
    (origin : replayedPortScorePosition
      (if scope.previous then min scope.rank.place (roof a) - 1 else min scope.rank.place (roof a))
        scope.query = some scope.position)
    (trace : (.inl (.inr (.inl scope.root)) : Ranked) :: .inl (.inl (wire).read) ::
      (waiting.map fun f => (compactPortProtocol e roof roofSpace).representative f.1) =
        scope.requests e [] ++ older) :
    let reader := PortSchedule.readKind base wire e limit cap capSpace owner ownerSpace
    let Stable (q : Operand) (frames : List (compact).Frame) (ctx : e.ScheduleContext) :=
      compactPortArithmeticReplayed e roof roofSpace scope older q (frames.map Prod.fst) ctx
    (∀ z : ((schedule).proc reader).Z,
      Stable (.inl (entryNode original))
        (liftFrame ((.inl (wire).read, some ⟨reader, z⟩) : (schedule).Frame) :: waiting)
        (replayNumeric (cap a) original []).numeric) ∧
    (∀ q frames ctx n (z : ((schedule).proc (tag n)).Z) operand,
      Stable q frames ctx →
      Stable (.inr operand) (liftFrame ((.inr q, some ⟨tag n, z⟩) : (schedule).Frame) :: frames)
        (ctx.step (ctx.resolveTagged operand))) ∧
    ∀ q frames ctx n (z : ((schedule).proc (tag n)).Z), Stable q frames ctx →
      replayWalkPortRegisters e (roof a)
        ((liftFrame ((.inr q, some ⟨tag n, z⟩) : (schedule).Frame) :: frames).map
          fun f => (compactPortProtocol e roof roofSpace).representative f.1) =
        some ⟨{ ctx with cap := 0 }, original.position.ordinal⟩ := by
  intro reader Stable
  refine ⟨?_, ?_, ?_⟩
  · intro z
    unfold Stable compactPortArithmeticReplayed
    rw [List.map_cons, List.map_cons, compactRankBaseFrame_request,
      compactPortProtocol_representative_ordinary, startNode, List.map_map]
    change scope.Replayed e older
      ((.inl (.inr (.inl scope.root)) : Ranked) :: .inl (.inl (wire).read) ::
        (waiting.map fun f => (compactPortProtocol e roof roofSpace).representative f.1)) _
    rw [trace, replayNumeric_nil_of_room _ _ room, position]
    change scope.Replayed e older (scope.requests e [] ++ older)
      ⟨cap a, some (entryNode original), scope.position.place, 0⟩
    rw [startNode]
    exact scope.replayed_start e older (cap a)
  · intro q frames ctx n z operand same
    unfold Stable at same ⊢
    rw [List.map_cons, compactRankBaseFrame_request]
    exact compactPortArithmeticReplayed_operand e roof roofSpace operand same
  · intro q frames ctx n z same
    have replay := compactPortArithmeticReplayed_registers e roof roofSpace a origin same
    change replayWalkPortRegisters e (roof a)
      ((includePortRankRequest e (.inl (.inr q)) :: frames.map Prod.fst).map
        (compactPortProtocol e roof roofSpace).representative) = _ at replay
    rw [List.map_cons, List.map_map] at replay
    rw [List.map_cons, compactRankBaseFrame_request, position]
    exact replay

end CompactArithmetic

section NativeEvaluator

open Cslib.Complexity

variable {α RPar C : Type} {ea : α ↪ List Bool} {encRPar : RPar ↪ List Bool}
  (ec : C ↪ List Bool) {m : ℕ}
  (F : PairedTimeLayerFamily ea)
  (row : ProcSystem ea encRPar (RowOutputStack.encRequest e K)
    (OrdinalStack.encReply K) (encPair encNat ec))
  (replayRow : RPar → Context m)
  (hcontext : ComputableInSpace replayRow encRPar encContext fun x => (encRPar x).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K)
    (ScoreStack.encReply K) m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
  (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision k : ℕ)
  (cap : α → ℕ) (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)

/-- Run both native walk ranks with compact port leaf requests. The row digit place
is reconstructed from the operand and rank history when the leaf is active. -/
@[expose] def withNativeCompactWalkRank (unitScore : Option e.ScheduledNode) (numericCap : α → ℕ)
    (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2) :=
  let ranked := withNativeRelativeWalkRank ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  compactPortEvaluator e cap hcap ranked (.inl zeroDig)


/-- The guarded detector prefix can call both native rank passes with the compact
ordinary port routes. It reuses the same row context and rank-entry protocol. -/
@[expose] def withNativeCompactWalkDetectors (scale : ℕ) (unitScore : Option e.ScheduledNode)
    (numericCap : α → ℕ)
    (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2) :=
  let ranked := withNativeCompactWalkRank e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  let scope := ((walkDetectorScopeRouting e K).liftRequests
    (NumExpr.ScopedSchedule.encRootedOperand e)).liftRequests encPortLeafRequest
  DetectorPrefix.system (m := m) (A := p.A) (walk := p.walk) (scale := scale) (rounds := rounds)
    ec (encWalkTallyTopReply K) scope ranked (.inl (.inl (.inl (walkTallyEntry e))))
    (fun p => nativeRelativeWalkRankParent p.1.1)
    (budget_comp_linear (nativeRelativeWalkRankParent_space _ _) (fst _ _).fst') cap hcap


section NativeRows

variable (unitScore : Option e.ScheduledNode) (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)

local notation "nativeRank" =>
  withNativeRelativeWalkRank ec e F row replayRow hcontext forward p rounds capacity N depth hN
    hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "compactRank" =>
  withNativeCompactWalkRank e ec F row replayRow hcontext forward p rounds capacity N depth hN
    hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "rankRowFrame" =>
  nativeRelativeWalkRank_rowFrame ec e F row replayRow hcontext forward p rounds capacity N depth hN
    hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "rankRowRequest" =>
  nativeRelativeWalkRank_rowFrame_request ec e F row replayRow hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "rankRowFresh" =>
  nativeRelativeWalkRank_rowFrame_fresh ec e F row replayRow hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "rankRowHistory" =>
  nativeRelativeWalkRank_rowHistory ec e F row replayRow hcontext forward p rounds capacity N depth
    hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace

/-- Read the native row controller's waiting requests through the compact rank replay. -/
noncomputable def nativeCompactWalkRank_rowHistory (waiting : List (compactRank).Frame) (a : α) :
    List row.Frame :=
  rankRowHistory ((compactPortHistory e cap a (waiting.map Prod.fst)).map (·, none)) a

private noncomputable def compactRankRowFrame (frame : row.Frame) : (compactRank).Frame :=
  let raw := rankRowFrame frame
  (includePortRankRequest e raw.1, raw.2)

local notation "compactRows" =>
  nativeCompactWalkRank_rowHistory e ec F row replayRow hcontext forward p rounds capacity N depth
    hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "compactFrame" =>
  compactRankRowFrame e ec F row replayRow hcontext forward p rounds capacity N depth hN hdepth
    classify θ b precision k cap hcap unitScore numericCap numericCapSpace

private theorem compactRows_push (a : α) (frame : row.Frame) (waiting : List (compactRank).Frame) :
    compactRows (compactFrame frame :: waiting) a = (frame.1, none) :: compactRows waiting a := by
  let rest := compactPortHistory e cap a (waiting.map Prod.fst)
  change rankRowHistory ((compactPortHistory e cap a
    (includePortRankRequest e (rankRowFrame frame).1 :: waiting.map Prod.fst)).map (·, none)) a =
    _ :: rankRowHistory (rest.map (·, none)) a
  rw [rankRowRequest, compactPortHistory_cons_ordinary, List.map_cons]
  simpa only [rankRowFresh] using nativeRelativeWalkRank_rowHistory_cons ec e F row replayRow
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace a (frame.1, none) (rest.map (·, none))

private theorem compactRowBody (a : α) (word : ℕ) (s : ℕ × C) (waiting : List (compactRank).Frame)
    (frame : row.Frame) (answer : Option (OrdinalStack.Reply K)) :
    (compactRank).body ((((compactFrame frame, answer.map relativeRankRowReply), waiting),
      word, s), a) =
      (row.body ((((frame, answer), compactRows waiting a), s), a)).map
        (Sum.map (Prod.map compactFrame compactFrame) relativeRankRowReply)
        (fun live => (word, live)) := by
  let history : List (nativeRank).Frame :=
    (compactPortHistory e cap a (waiting.map Prod.fst)).map (·, none)
  let active := rankRowFrame frame
  have request : relativeRankRowCall e frame.1 = active.1 := (rankRowRequest frame).symm
  have host := nativeRelativeWalkRank_rowBody ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace a word s history frame answer
  have compact := compactPortEvaluator_host_step e cap hcap nativeRank (.inl zeroDig) a
    (.inl (.inl (.inr (.inr (.inr frame.1))))) waiting active.2
    (answer.map relativeRankRowReply) (word, s)
  dsimp only at compact
  change (compactRank).body
    (((((includePortRankRequest e (relativeRankRowCall e frame.1), active.2),
      answer.map relativeRankRowReply), waiting), word, s), a) =
      ((nativeRank).body
        (((((relativeRankRowCall e frame.1, active.2), answer.map relativeRankRowReply),
          history), word, s), a)).map _ id at compact
  rw [request] at compact
  change (compactRank).body ((((compactFrame frame, answer.map relativeRankRowReply), waiting),
    word, s), a) = _
  refine compact.trans ?_
  change ((nativeRank).body
    ((((active, answer.map relativeRankRowReply), history), word, s), a)).map _ id = _
  rw [host, ← show compactRows waiting a = rankRowHistory history a from rfl]
  rcases run : row.body ((((frame, answer), compactRows waiting a), s), a) with
    ⟨(⟨saved, child⟩ | reply), s'⟩
  · have eq := (row.body_call_frames run).1
    let ask := includePortRankRequest e (relativeRankRowCall e frame.1)
    let tag := (Sum.inl : (compactRank).Frame × (compactRank).Frame →
      (compactRank).Frame × (compactRank).Frame ⊕ RoutedReply (WalkTallyTopReply K) k)
    change (tag ((ask, (rankRowFrame saved).2), compactFrame child), word, s') =
      (tag ((includePortRankRequest e (rankRowFrame saved).1, (rankRowFrame saved).2),
        compactFrame child), word, s')
    rw [rankRowRequest, eq]
  · rfl

private theorem compactFrame_charge (f : row.Frame) :
    ((compactRank).encFrame (compactFrame f)).length + 1 ≤
      (2 * Nat.card (nativeRank).κ + 17) * ((row.encFrame f).length + 1) := by
  let source := rankRowFrame f
  let r := compactPortProtocol (K := K) e cap hcap
  have length := (nativeRank).replayRequests_frame_length r (.inl zeroDig)
    source.1 (includePortRankRequest e source.1) source.2
  have tag : (physical (includePortRankRequest e source.1)).length =
      (encRanked source.1).length + 1 := by
    change (physical (includePortRankRequest e (rankRowFrame f).1)).length = _
    rw [rankRowRequest]
    rfl
  have scale := nativeRelativeWalkRank_rowFrame_charge ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace f
  change ((compactRank).encFrame (compactFrame f)).length + 2 * (encRanked source.1).length =
    ((nativeRank).encFrame source).length +
      2 * (physical (includePortRankRequest e source.1)).length at length
  rw [tag] at length
  change ((nativeRank).encFrame source).length + 1 ≤
    (2 * Nat.card (nativeRank).κ + 15) * ((row.encFrame f).length + 1) at scale
  rw [show 2 * Nat.card (nativeRank).κ + 17 = 2 * Nat.card (nativeRank).κ + 15 + 2 by omega,
    Nat.add_mul]
  omega

/-- An arithmetic run executes on the compact rank with the projected row history
and the same state transitions. Each translated frame pays a fixed overhead. -/
theorem nativeCompactWalkRank_row_calls :
    ∃ B : ℕ, 0 < B ∧ ∀ (a : α) (word : ℕ) {s : ℕ × C}
      (waiting : List (compactRank).Frame) {history : List row.Frame}
      (q : RowOutputStack.Request e K) {W W' n : ℕ} {out : OrdinalStack.Reply K × ℕ × C}
      {RowOk : OrdinalStack.Reply K → Prop} {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop},
      (∀ q l, row.par ((q, l.map fun f => (f.1, none)), a) = row.par ((q, l), a)) →
      (∀ q l s, row.leaf (((q, l.map fun f => (f.1, none)), s), a) = row.leaf (((q, l), s), a)) →
      compactRows waiting a = history.map (fun f => (f.1, none)) →
      B * (W + 1) + 2 * (encNat word).length + 1 ≤ W' →
      (∀ r, RowOk r → AnswerOk (relativeRankRowReply r)) →
      Calls row.body row.encFrame (encPair encNat ec) a W history (((q, none), none), s)
        n out RowOk →
      Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W' waiting
        (((includePortRankRequest e (relativeRankRowCall e q), none), none), word, s)
        (B * n) (out.map relativeRankRowReply (word, ·)) AnswerOk := by
  let B := 2 * Nat.card (nativeRank).κ + 17
  have pos : 0 < B := by dsimp only [B]; omega
  refine ⟨B, pos, ?_⟩
  intro a word s waiting history q W W' n out RowOk AnswerOk par leaf projected room answer run
  let Related (l : List row.Frame) (rest : List (compactRank).Frame) :=
    compactRows rest a = l.map fun f => (f.1, none)
  have width : B * (W + 1) ≤ W' := by omega
  have live (s : ℕ × C) (bound : (encPair encNat ec s).length ≤ W) :
      (encMotionState ec (word, s)).length ≤ W' := by
    change (encPair encNat (encPair encNat ec) (word, s)).length ≤ W'
    rw [length_encPair]
    change 2 * (encNat word).length + 1 + (encPair encNat ec s).length ≤ W'
    have base := Nat.le_mul_of_pos_left (W + 1) pos
    omega
  have step {l waiting} (rel : Related l waiting) (c : row.Frame × Option (OrdinalStack.Reply K))
      (s : ℕ × C) :
      (compactRank).body
          ((((compactFrame c.1, c.2.map relativeRankRowReply), waiting), word, s), a) =
        (row.body (((c, l), s), a)).map
          (Sum.map (Prod.map compactFrame compactFrame) relativeRankRowReply) (word, ·) := by
    have mapped := compactRowBody e ec F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      a word s waiting c.1 c.2
    rw [mapped, rel]
    rcases c with ⟨⟨q, saved⟩, answer⟩
    cases selected : row.kind q with
    | none => rw [row.body_leaf_of_kind selected, row.body_leaf_of_kind selected, leaf]
    | some tag => rw [row.body_proc_of_kind selected, row.body_proc_of_kind selected, par]
  have lifted := run.map compactFrame relativeRankRowReply (word, ·) Related
    (fun {_ _} rel frame => by
      change compactRows (compactFrame frame :: _) a = _
      rw [compactRows_push, rel, List.map_cons]) step
    (compactFrame_charge e ec F row replayRow hcontext forward p rounds capacity N depth hN hdepth
      classify θ b precision k cap hcap unitScore numericCap numericCapSpace)
    width live answer projected
  have fresh : compactFrame (q, none) =
      (includePortRankRequest e (relativeRankRowCall e q), none) := by
    unfold compactRankRowFrame
    rw [rankRowFresh]
    rfl
  change Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W' waiting
    (((compactFrame (q, none)), none), word, s) (B * n) (out.map relativeRankRowReply (word, ·))
    AnswerOk at lifted
  rw [fresh] at lifted
  exact lifted

local notation "nativePortEvaluator" =>
  nativeRelativeWalkRankEvaluator ec e F row replayRow hcontext forward p rounds capacity N depth
    hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "nativePortProtocol" =>
  Protocol.liftRequests (walkTallyRankProtocol e K) (NumExpr.ScopedSchedule.encRootedOperand e)
local notation "nativeSelectorLift" =>
  nativeRelativeWalkRankWalkForwarding ec e F row replayRow hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "nativeSelectorBase" =>
  nativeWalkRankBase ec e F row replayRow hcontext forward p rounds capacity N depth hN hdepth
    classify θ b precision k cap hcap unitScore
local notation "nativeLeafFallback" => (Sum.inl zeroDig : RoutedReply (WalkTallyTopReply K) k)
local notation "nativeSelectorFrame" =>
  compactRankBaseFrame e nativePortEvaluator nativePortProtocol k cap hcap nativeLeafFallback
local notation "nativeSelectorHistory" =>
  compactRankHostHistory e nativePortEvaluator nativePortProtocol k cap hcap nativeLeafFallback

local notation "nativeSelectorKind" => nativeWalkRankSelectorKind ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore

/-- The frame suspended by a native compact walk selector. -/
def nativeCompactWalkRank_selectorFrame (r : WalkRequest K)
    (z : ((nativeSelectorBase).proc (nativeSelectorKind (walkForwardRoute r))).Z) :
    (compactRank).Frame :=
  nativeSelectorFrame ((nativeSelectorLift).frame
    (.inr (.inl r), some ⟨nativeSelectorKind (walkForwardRoute r), z⟩))

/-- The compact selector frame carries its actual movement request for scope replay. -/
theorem nativeCompactWalkRank_selectorFrame_request (r : WalkRequest K)
    (z : ((nativeSelectorBase).proc (nativeSelectorKind (walkForwardRoute r))).Z) :
    (nativeCompactWalkRank_selectorFrame e ec F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace r z).1 =
      includePortRankRequest e (.inl (.inl (.inr (.inl r)))) := by
  have visible := nativeRelativeWalkRankWalkForwarding_movement ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace r
  unfold nativeCompactWalkRank_selectorFrame
  rw [compactRankBaseFrame_request, (nativeSelectorLift).frame_request, visible.2]

/-- The selected walk controller executes on the compact rank above its caller.
Its arithmetic, exposure and product children use the actual physical frames. -/
theorem nativeCompactWalkRank_selector_calls :
    ∃ B : ℕ, ∀
      (r : WalkRequest K)
      (waiting : List (compactRank).Frame) (a : α) (word cursor : ℕ) (memory : C)
      (_selected : walkNeedsSelection r = true)
      (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
      (motion : PairedRowMotion m K)
      (reply : Call (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
        StackReply (WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K) K × ℕ × ℕ × C)
      (oracle : WalkCall (WalkTallyRequest e K) K → (ℕ × ℕ × C) →
        WalkTallyTopReply K × ℕ × ℕ × C),
    let source := nativeSelectorBase
    let lift := nativeSelectorLift
    let history := lift.waiting (nativeSelectorHistory a waiting)
    let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore history a
    let entry : Host := .inr (.inl r)
    let tag := nativeWalkRankSelectorKind ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      (walkForwardRoute r)
    let proc := source.proc tag
    let params := source.par ((entry, history), a)
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    let frame (z : proc.Z) := nativeCompactWalkRank_selectorFrame e ec F row replayRow hcontext
      forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace r z
    let fresh (child : Host) := nativeSelectorFrame (lift.frame (child, none))
    let out := walkGraphReply p rounds N root capacity keep exposed motion F a r cursor
    let ranked := routedSystem nativePortProtocol nativePortEvaluator k cap hcap
    let factor := (2 * Nat.card ranked.κ + 7) * lift.factor
    let entryCredit := factor * (2 * (encWalkTallyTopCall e K entry).length)
    root.ValidGroup →
    (∀ q live, oracle (.inl q) live = (reply q live).map Sum.inl id) →
    (∀ q live, reply (.inr (.inl q)) live =
      sourceStackOracle (Q := WalkTallyRequest e K)
        (B := WalkTallyReply K ⊕ ScoreStack.BucketRank.ScoredReply K)
        (transitionReply (SourceTour.graph p rounds N root motion.left motion.back F a))
        (.inr (.inl q)) live) →
    (∀ s, walkSelectionState r = some s → ∀ lag x,
      WalkLookup p rounds N root capacity keep (walkTallyOrdinalCall e) walkTallyOrdinalReply
        reply s lag word x memory) →
    (∀ s, walkSelectionState r = some s → ∀ x,
      WalkExposure p rounds N root exposed (walkTallyOrdinalCall e) walkTallyOrdinalReply
        (routedRetainedPortExposureProc capacity K classify θ b precision) reply s word x memory) →
    ∀ {Inv : (proc.Z × Option (WalkTallyTopReply K)) → (ℕ × ℕ × C) → Prop}
      {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop} {W budget : ℕ},
      ((compactRank).encFrame (fresh entry)).length ≤ W →
      (∀ z child, proc.Saves params z child → ((compactRank).encFrame (frame z)).length ≤ W) →
      (∀ c s, Inv c s → (encMotionState ec s).length ≤ W) →
      (∀ c z child s, proc.view (params, c) = .inl (z, child) →
        proc.Saves params z child →
        NativeWalkSelectorChild e p rounds capacity N precision root r child entryCredit B
          (((compactRank).encFrame (frame z)).length + 1 + 2 * (physical (fresh child).1).length) →
        Inv c s →
        Inv (z, some (oracle child s).1) (oracle child s).2 ∧
          ∃ remaining, ((compactRank).encFrame (frame z)).length + 1 + remaining ≤ budget ∧
            Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W
              (frame z :: waiting) ((fresh child, none), s) remaining
              ((oracle child s).map wrap id) AnswerOk) →
      Inv (proc.start params, none) (word, cursor, memory) → AnswerOk (wrap (.inr out.1)) →
      Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W waiting
        ((fresh entry, none), word, cursor, memory) budget
        (wrap (.inr out.1), word, out.2, memory) AnswerOk := by
  obtain ⟨C, classifySaved⟩ := nativeWalkRankSelector_saves ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
  let ranked := routedSystem nativePortProtocol nativePortEvaluator k cap hcap
  let factor := (2 * Nat.card ranked.κ + 7) * (nativeSelectorLift).factor
  refine ⟨factor * (C + 2), ?_⟩
  intro r waiting a word cursor memory selected keep exposed motion reply oracle source lift history
    root entry tag proc params wrap frame fresh out ranked credit entryCredit rootValid answers
    moves lookup exposure Inv AnswerOk W budget room savedRoom stateRoom children live accepted
  obtain ⟨kind, run⟩ := nativeWalkRankSelector_runsTo ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    r history a word cursor memory selected keep exposed motion reply oracle
    answers moves lookup exposure
  have admitted := nativeRelativeWalkRankWalkForwarding_movement ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace r
  let erased := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  have valid : ∀ q ∈ (walkSelectionState r).bind (State.selectionQuery p rounds N root),
      q.producingGroup < groups q.budget := by
    intro q found
    obtain ⟨ready, _, chosen⟩ := Option.bind_eq_some_iff.mp (Option.mem_def.mp found)
    exact (ready.selectionQuery_budget p rounds N rootValid chosen).1
  refine compactRankForwarded_calls e nativePortEvaluator nativePortProtocol k cap hcap
    nativeLeafFallback lift a waiting (fun q l => (erased q l).1) (fun q l => (erased q l).2)
    admitted.2 admitted.1 kind run room savedRoom stateRoom ?_ live accepted
  intro c z child s step saves active
  have sourceCase := classifySaved r history a selected valid saves
  have fee := compactRankForwarded_charge e nativePortEvaluator nativePortProtocol k cap hcap
    nativeLeafFallback lift (entry, some ⟨tag, z⟩) child
  dsimp only at sourceCase
  refine children c z child s step saves
    (NativeWalkSelectorChild.translate_charge e p rounds capacity N precision sourceCase ?_) active
  intro slack positive paid
  let baseCharge := 2 * (encWalkTallyTopCall e K entry).length
  let savedCharge := (source.encFrame (entry, some ⟨tag, z⟩)).length + 1 +
    2 * (encWalkTallyTopCall e K child).length
  change savedCharge ≤ baseCharge + C * slack at paid
  have room : savedCharge + 2 ≤ baseCharge + (C + 2) * slack := by
    rw [Nat.add_mul]
    have allowance := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt positive)
    rw [Nat.mul_one] at allowance
    omega
  change _ ≤ credit * baseCharge + credit * (C + 2) * slack
  calc
    _ ≤ credit * (savedCharge + 2) := fee
    _ ≤ credit * (baseCharge + (C + 2) * slack) := Nat.mul_le_mul_left credit room
    _ = _ := by rw [Nat.mul_add, Nat.mul_assoc credit (C + 2) slack]


/-- A moving product on the compact stack invokes the admitted child contour.
The checked child runs above the physical product frame and supplies the reply
that the product controller translates on return. -/
theorem nativeCompactWalkRank_product_calls :
    ∃ D : ℕ, ∀ (undo : Option (Fin K))
      (waiting : List (compactRank).Frame) (a : α)
      (oracle : Host → (ℕ × ℕ × C) → WalkTallyTopReply K × ℕ × ℕ × C)
      (live : ℕ × ℕ × C) (W fuel : ℕ)
      (Inv : ℕ × ℕ × C → Prop) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) ,
    let P := nativeSelectorBase
    let T := compactRank
    let lift := nativeSelectorLift
    let history := lift.waiting (nativeSelectorHistory a waiting)
    let entry : Host := .inl (productCall (undo.elim .left .undo))
    let tag := nativeWalkRankProductKind ec e F row replayRow hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision k cap hcap unitScore undo
    let params := P.par ((entry, history), a)
    let proc := P.proc tag
    let frame (z : proc.Z) := nativeSelectorFrame (lift.frame (entry, some ⟨tag, z⟩))
    let fresh (q : Host) := nativeSelectorFrame (lift.frame (q, none))
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    let checked := productRowInput p rounds N depth (undo.elim .left .undo) params.motionSite
    let answer := checked.elim (.inl (productReply (.inr (.inl false))), live) fun child =>
      (oracle (.inr (.inr (childContourCommand child))) live).map (walkProductReply undo) id
    (T.encFrame (fresh entry)).length ≤ W →
    D ≤ W →
    (∀ s, Inv s → (encMotionState ec s).length ≤ W) →
    Inv live → AnswerOk (wrap answer.1) →
    (∀ child z s, checked = some child → Inv s →
      let next : Host := .inr (.inr (childContourCommand child))
      proc.Saves params z next →
      (T.encFrame (frame z)).length + 1 + 2 * (physical (fresh next).1).length ≤ D →
      Inv (oracle next s).2 ∧
        ∃ remaining, (T.encFrame (frame z)).length + 1 + remaining ≤ fuel ∧
          Calls T.body T.encFrame (encMotionState ec) a W
            (frame z :: waiting) ((fresh next, none), s) remaining
            ((oracle next s).map wrap id) AnswerOk) →
    Calls T.body T.encFrame (encMotionState ec) a W waiting
      ((fresh entry, none), live) fuel (answer.map wrap id) AnswerOk := by
  obtain ⟨B, product⟩ := nativeWalkRankProduct_controller ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
  let ranked := routedSystem nativePortProtocol nativePortEvaluator k cap hcap
  let factor := (2 * Nat.card ranked.κ + 7) * (nativeSelectorLift).factor
  refine ⟨factor * (B + 2), ?_⟩
  intro undo waiting a oracle live W fuel Inv AnswerOk P T lift history entry tag params proc
    frame fresh wrap checked answer room frameRoom stateRoom active accepted children
  have allowed := nativeRelativeWalkRankWalkForwarding_ordinary ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace entry (by rfl) (by
      rw [walkPortScheduleProtocol_read]
      intro h
      dsimp only [entry] at h
      cases h)
  obtain ⟨kind, run, saved⟩ := product undo history a oracle live
  have bill (z : proc.Z) (next : Host) (suspends : proc.Saves params z next) :
      (T.encFrame (frame z)).length + 1 + 2 * (physical (fresh next).1).length ≤
        factor * (B + 2) := by
    obtain ⟨_, _, _, paid⟩ := saved suspends
    exact (compactRankForwarded_charge e nativePortEvaluator nativePortProtocol k cap hcap
      nativeLeafFallback lift (entry, some ⟨tag, z⟩) next).trans
      (Nat.mul_le_mul_left factor (Nat.add_le_add_right paid 2))
  have erased := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  refine compactRankForwarded_calls e nativePortEvaluator nativePortProtocol k cap hcap
    nativeLeafFallback lift a waiting (fun q l => (erased q l).1) (fun q l => (erased q l).2)
    allowed.2 allowed.1 kind (Inv := fun _ s => Inv s) run room ?_
    (fun _ s => stateRoom s) ?_ active accepted
  · intro z next suspends
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
      ((bill z next suspends).trans frameRoom))
  · intro _ z next s _ suspends inv
    obtain ⟨child, chosen, rfl, _⟩ := saved suspends
    exact children child z s chosen inv suspends (bill z _ suspends)

/-- Execute a contour on the compact rank using its checked walk children.
Both ordinary tally and product contours use this controller and preserve the
score word and catalytic memory in their result. -/
theorem nativeCompactWalkRank_contour_calls (cmd : ContourCommand K)
    (waiting : List (compactRank).Frame) (a : α)
    (reply : WalkRequest K → ℕ → Option (ℕ ⊕ WalkState K) × ℕ)
    (oracle : Host → (ℕ × ℕ × C) → WalkTallyTopReply K × ℕ × ℕ × C)
    (word cursor : ℕ) (memory : C) (out : Option (ℕ ⊕ WalkState K) × ℕ) (W fuel : ℕ)
    (Inv : ℕ × ℕ × C → Prop) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let P := nativeSelectorBase
    let T := compactRank
    let lift := nativeSelectorLift
    let history := lift.waiting (nativeSelectorHistory a waiting)
    let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore history a
    let entry : Host := .inr (.inr cmd)
    let tag := nativeWalkRankContourKind ec e F row replayRow hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    let params := P.par ((entry, history), a)
    let proc := P.proc tag
    let frame (z : proc.Z) := nativeSelectorFrame (lift.frame (entry, some ⟨tag, z⟩))
    let fresh (q : Host) := nativeSelectorFrame (lift.frame (q, none))
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    let contour := walkContourProc p rounds N m K capacity F.dIn depth hN hdepth
    let args := params.contour
    let live := (word, cursor, memory)
    (∀ q w x mem, oracle (.inr (.inl q)) (w, x, mem) =
      (reply q x).map Sum.inr (fun y => (w, y, mem))) →
    contour.RunsTo args reply (contour.start args, none) cursor out →
    (T.encFrame (fresh entry)).length ≤ W →
    (∀ z next, proc.Saves params z next → (T.encFrame (frame z)).length ≤ W) →
    (∀ s, Inv s → (encMotionState ec s).length ≤ W) →
    Inv live → AnswerOk (wrap (.inr out.1)) →
    (∀ q f z s,
      let next : Host := .inr (.inl q)
      proc.Saves params z next →
      (walkControl p rounds N root capacity F.dIn).Saves
        (WalkLegal p rounds N root capacity F.dIn) cmd.cap f q →
      Inv s →
      Inv (oracle next s).2 ∧
        ∃ remaining, (T.encFrame (frame z)).length + 1 + remaining ≤ fuel ∧
          Calls T.body T.encFrame (encMotionState ec) a W
            (frame z :: waiting) ((fresh next, none), s) remaining
            ((oracle next s).map wrap id) AnswerOk) →
    Calls T.body T.encFrame (encMotionState ec) a W waiting
      ((fresh entry, none), live) fuel (wrap (.inr out.1), word, out.2, memory) AnswerOk := by
  intro P T lift history root entry tag params proc frame fresh wrap contour args live
    answers raw room savedRoom stateRoom active accepted children
  have allowed := nativeRelativeWalkRankWalkForwarding_ordinary ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace entry (by rfl) (by
      rw [walkPortScheduleProtocol_read]
      intro h
      dsimp only [entry] at h
      cases h)
  obtain ⟨kind, run, saved⟩ := nativeWalkRankContour_controller ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    cmd history a reply oracle word cursor memory out answers raw
  have erased := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  refine compactRankForwarded_calls e nativePortEvaluator nativePortProtocol k cap hcap
    nativeLeafFallback lift a waiting (fun q l => (erased q l).1) (fun q l => (erased q l).2)
    allowed.2 allowed.1 kind (Inv := fun _ s => Inv s) run room savedRoom
    (fun _ s => stateRoom s) ?_ active accepted
  intro _ z next s _ suspends inv
  obtain ⟨q, f, rfl, legal⟩ := saved suspends
  exact children q f z s suspends legal inv

local notation "nativeAdapterLift" =>
  nativeRelativeWalkRankAdapterForwarding ec e F row replayRow hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace

/-- The scored motion adapter's frame on the compact rank. -/
def nativeCompactWalkRank_adapterFrame
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) : (compactRank).Frame :=
  nativeSelectorFrame ((nativeAdapterLift).frame (walkTallyRequest e q, some ⟨.inr (), ()⟩))

/-- The compact adapter preserves the score request used to replay its selector. -/
theorem nativeCompactWalkRank_adapterFrame_request
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) :
    (nativeCompactWalkRank_adapterFrame e ec F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace q).1 =
      includePortRankRequest e (.inl (.inl (walkTallyRequest e q))) := by
  have visible := nativeRelativeWalkRankAdapterForwarding_score ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace q
  unfold nativeCompactWalkRank_adapterFrame
  rw [compactRankBaseFrame_request, (nativeAdapterLift).frame_request, visible.2]

/-- A decoded scored move calls its walk request on the compact rank and returns
the scored answer. The suspended adapter pays for its actual compact frame. -/
theorem nativeCompactWalkRank_scored_move_calls
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K}
    (decoded : scoredWalkQuery q = some r) (waiting : List (compactRank).Frame)
    (a : α) (s t : ℕ × ℕ × C) (out : Option (ℕ ⊕ WalkState K))
    (W fuel : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let T := compactRank
    let frame := nativeCompactWalkRank_adapterFrame e ec F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace q
    let ask := includePortRankRequest e (.inl (.inl (walkTallyRequest e q)))
    let child := includePortRankRequest e (.inl (.inl (.inr (.inl r))))
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    let answer := wrap (.inl (.inl (walkTallyEmbed (scoredWalkAnswer out))))
    (T.encFrame (ask, none)).length ≤ W → (T.encFrame frame).length ≤ W →
    (encMotionState ec s).length ≤ W → (encMotionState ec t).length ≤ W → AnswerOk answer →
    Calls T.body T.encFrame (encMotionState ec) a W (frame :: waiting) (((child, none), none), s)
      fuel (wrap (.inr out), t) AnswerOk →
    Calls T.body T.encFrame (encMotionState ec) a W waiting (((ask, none), none), s)
      ((T.encFrame frame).length + 1 + fuel) (answer, t) AnswerOk := by
  intro T frame ask child wrap answer entry savedRoom width finalRoom accepted run
  let erased := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  let lift := nativeAdapterLift
  let scored : Host := walkTallyRequest e q
  have found : scoredWalkCall walkTallyScored scored = some r := decoded
  have selected : (scoredWalkCall walkTallyScored scored).isSome = true := by rw [found]; rfl
  have routes := nativeRelativeWalkRankAdapterForwarding_score ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace q
  have fresh (q : Host) : nativeSelectorFrame (lift.frame (q, none)) =
      (includePortRankRequest e (.inl (.inl q)), none) := by
    have ordinary := nativeRelativeWalkRankAdapterForwarding_fresh ec e F row replayRow hcontext
      forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace q
    change nativeSelectorFrame ((nativeAdapterLift).frame (q, none)) = _
    rw [ordinary]
    exact compactRankBaseFrame_fresh e nativePortEvaluator nativePortProtocol k cap hcap
      nativeLeafFallback (.inl q)
  have launch := compactRankForwarded_redirect_ask e nativePortEvaluator nativePortProtocol
    k cap hcap nativeLeafFallback nativeSelectorBase lift a waiting
    (fun q l => (erased q l).1) (fun q l => (erased q l).2) routes.2 selected routes.1
    s (.inr out, t) W fuel AnswerOk
  have active : (scoredWalkCall walkTallyScored scored).getD .idle = r := by rw [found]; rfl
  have enter : (T.encFrame (nativeSelectorFrame (lift.frame (scored, none)))).length ≤ W := by
    rw [fresh scored]
    exact entry
  have subcall :
      Calls T.body T.encFrame (encMotionState ec) a W (frame :: waiting)
        ((nativeSelectorFrame (lift.frame (.inr (.inl ((scoredWalkCall walkTallyScored
          scored).getD .idle)), none)), none), s) fuel (wrap (.inr out), t) AnswerOk := by
    rw [active, fresh (.inr (.inl r))]
    exact run
  have executed := launch enter savedRoom width finalRoom accepted subcall
  change Calls T.body T.encFrame (encMotionState ec) a W waiting
    ((nativeSelectorFrame (lift.frame (scored, none)), none), s)
    ((T.encFrame frame).length + 1 + fuel) (answer, t) AnswerOk at executed
  rw [fresh scored] at executed
  exact executed

/-- An elementary walk request that needs no selection is a leaf on the compact
rank. Its transition uses the row replayed from the caller's physical frames. -/
theorem nativeCompactWalkRank_local_walk_calls (r : WalkRequest K)
    (localMove : walkNeedsSelection r = false) (waiting : List (compactRank).Frame)
    (a : α) (word cursor : ℕ) (memory : C)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K) (W : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let T := compactRank
    let history := (nativeSelectorLift).waiting (nativeSelectorHistory a waiting)
    let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore history a
    let move := walkGraphReply p rounds N root capacity keep exposed motion F a r cursor
    let child := includePortRankRequest e (.inl (.inl (.inr (.inl r))))
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    (T.encFrame (child, none)).length ≤ W →
    (encMotionState ec (word, cursor, memory)).length ≤ W →
    AnswerOk (wrap (.inr move.1)) →
    Calls T.body T.encFrame (encMotionState ec) a W waiting
      (((child, none), none), word, cursor, memory) 0
      (wrap (.inr move.1), word, move.2, memory) AnswerOk := by
  intro T history root move child wrap childRoom width walkOk
  let erased := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  let lift := nativeSelectorLift
  have admitted := nativeRelativeWalkRankWalkForwarding_movement ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace r
  obtain ⟨kind, value⟩ := nativeWalkRankBase_local ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    r history a word cursor memory localMove keep exposed motion
  let request : Host := .inr (.inl r)
  have initial : nativeSelectorFrame (lift.frame (request, none)) = (child, none) := by
    have ordinary := nativeRelativeWalkRankWalkForwarding_fresh ec e F row replayRow hcontext
      forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace request
    change nativeSelectorFrame ((nativeSelectorLift).frame (request, none)) = _
    rw [ordinary]
    exact compactRankBaseFrame_fresh e nativePortEvaluator nativePortProtocol k cap hcap
      nativeLeafFallback (.inl request)
  have lower := compactRankForwarded_leaf_calls e nativePortEvaluator nativePortProtocol k cap hcap
    nativeLeafFallback lift a waiting (fun q l => (erased q l).1)
    (fun q l => (erased q l).2) admitted.2 admitted.1 kind (word, cursor, memory)
    (AnswerOk := AnswerOk) (W := W) value
  have childRun := lower (initial.symm ▸ childRoom) width walkOk
  change Calls T.body T.encFrame (encMotionState ec) a W waiting
    ((nativeSelectorFrame (lift.frame (request, none)), none), word, cursor, memory) 0
    (wrap (.inr move.1), word, move.2, memory) AnswerOk at childRun
  rwa [initial] at childRun

/-- The scored adapter and local walk leaf implement the corresponding graph move
on the compact rank. The leaf uses zero nested-call allowance. -/
theorem nativeCompactWalkRank_scored_local_move_calls
    {q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)} {r : WalkRequest K}
    (decoded : scoredWalkQuery q = some r) (localMove : walkNeedsSelection r = false)
    (waiting : List (compactRank).Frame) (a : α) (word cursor : ℕ) (memory : C)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (motion : PairedRowMotion m K) (W : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let T := compactRank
    let frame := nativeCompactWalkRank_adapterFrame e ec F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace q
    let history := (nativeSelectorLift).waiting (nativeSelectorHistory a (frame :: waiting))
    let root := nativeWalkRankSelectorRoot ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore history a
    let move := walkGraphReply p rounds N root capacity keep exposed motion F a r cursor
    let ask := includePortRankRequest e (.inl (.inl (walkTallyRequest e q)))
    let child := includePortRankRequest e (Sum.inl (.inl (.inr (.inl r))))
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    let answer := wrap (.inl (.inl (walkTallyEmbed (scoredWalkAnswer move.1))))
    (T.encFrame (ask, none)).length ≤ W → (T.encFrame frame).length ≤ W →
    (T.encFrame (child, none)).length ≤ W →
    (encMotionState ec (word, cursor, memory)).length ≤ W →
    (encMotionState ec (word, move.2, memory)).length ≤ W →
    AnswerOk (wrap (.inr move.1)) → AnswerOk answer →
    Calls T.body T.encFrame (encMotionState ec) a W waiting
      (((ask, none), none), word, cursor, memory) ((T.encFrame frame).length + 1)
      (answer, word, move.2, memory) AnswerOk := by
  intro T frame history root move ask child wrap answer entry adRoom childRoom width finalRoom
    walkOk accepted
  have childRun := nativeCompactWalkRank_local_walk_calls e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace r localMove (frame :: waiting) a word cursor memory keep exposed
    motion W AnswerOk childRoom width walkOk
  simpa only [Nat.add_zero] using nativeCompactWalkRank_scored_move_calls e ec F row replayRow
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace decoded waiting a (word, cursor, memory)
    (word, move.2, memory) move.1 W 0 AnswerOk entry adRoom width finalRoom accepted childRun

local notation "protocolReplay" => compactPortProtocol (K := K) e cap hcap

/-- The row history beneath an active compact leaf uses the representative
requests, so replay can allocate the recovered address to the active read. -/
noncomputable def nativeCompactWalkRank_leafRowHistory (waiting : List (compactRank).Frame)
    (a : α) : List row.Frame :=
  rankRowHistory (waiting.map fun f => ((protocolReplay).representative f.1, none)) a

private noncomputable def compactPortLeafRowFrame (leaf : PortLeafRequest) (f : row.Frame) :
    (compactRank).Frame :=
  (.inl (.inr leaf), (rankRowFrame f).2)

local notation "leafHistory" =>
  nativeCompactWalkRank_leafRowHistory e ec F row replayRow hcontext forward p rounds capacity N
    depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
local notation "leafFrame" =>
  compactPortLeafRowFrame e ec F row replayRow hcontext forward p rounds capacity N depth hN hdepth
    classify θ b precision k cap hcap unitScore numericCap numericCapSpace

private theorem compactRows_push_leaf (a : α) (waiting : List (compactRank).Frame)
    (leaf : PortLeafRequest) (f : row.Frame) (regs : RowOutputRegisters e)
    (recovered : replayWalkPortRegisters e (cap a)
      (waiting.map fun f => (protocolReplay).representative f.1) = some regs) :
    let q : RowOutputStack.Request e K := .inl (.inr (.inr
      (rowOutputLeafRoute leaf.ordinal leaf.input regs.numeric.place)))
    compactRows (leafFrame leaf f :: waiting) a = (q, none) :: leafHistory waiting a := by
  intro q
  have trace : replayWalkPortRegisters e (cap a)
      ((waiting.map Prod.fst).map (protocolReplay).representative) = some regs := by
    rw [List.map_map]
    exact recovered
  have replay := compactPortHistory_cons_leaf e cap hcap a leaf (waiting.map Prod.fst) regs trace
  have request : portLeafRoute e leaf regs.numeric.place = relativeRankRowCall e q := rfl
  change rankRowHistory ((compactPortHistory e cap a (.inl (.inr leaf) :: waiting.map Prod.fst)).map
    (·, none)) a = _
  rw [replay, request, List.map_cons]
  simp only [List.map_map]
  change rankRowHistory ((relativeRankRowCall e q, none) ::
      waiting.map fun f => ((protocolReplay).representative f.1, none)) a =
    (q, none) :: rankRowHistory (waiting.map fun f => ((protocolReplay).representative f.1, none)) a
  simpa only [rankRowFresh] using nativeRelativeWalkRank_rowHistory_cons ec e F row replayRow
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace a (q, none)
    (waiting.map fun f => ((protocolReplay).representative f.1, none))

private theorem compactRowLeafBody (a : α) (word : ℕ) (s : ℕ × C)
    (waiting : List (compactRank).Frame) (leaf : PortLeafRequest) (frame : row.Frame)
    (answer : Option (OrdinalStack.Reply K)) (regs : RowOutputRegisters e) (n : e.ScheduledNode)
    (recovered : replayWalkPortRegisters e (cap a)
      (waiting.map fun f => (protocolReplay).representative f.1) = some regs)
    (selected : regs.numeric.node = some n) (input : n.val.leaf? = some leaf.input)
    (ordinal : leaf.signal.isSome → leaf.ordinal = regs.ordinal)
    (kind : (nativeRank).kind (portLeafRoute e leaf 0) =
      (nativeRank).kind (portLeafRoute e leaf regs.numeric.place))
    (active : frame.1 = .inl (.inr (.inr
      (rowOutputLeafRoute leaf.ordinal leaf.input regs.numeric.place)))) :
    (compactRank).body ((((leafFrame leaf frame, answer.map relativeRankRowReply), waiting),
      word, s), a) =
      (row.body ((((frame, answer), leafHistory waiting a), s), a)).map
        (Sum.map (Prod.map (leafFrame leaf) compactFrame) relativeRankRowReply)
        (fun live => (word, live)) := by
  let rest : List (nativeRank).Frame :=
    waiting.map fun f => ((protocolReplay).representative f.1, none)
  let original := rankRowFrame frame
  have request : portLeafRoute e leaf regs.numeric.place = original.1 := by
    rw [rankRowRequest, active]
    rfl
  have compact := compactPortEvaluator_leaf_body e cap hcap nativeRank (.inl zeroDig) a leaf
    waiting original.2 (answer.map relativeRankRowReply) (word, s) regs n recovered
    selected input ordinal kind
  dsimp only at compact
  rw [request] at compact
  refine compact.trans ?_
  have host := nativeRelativeWalkRank_rowBody ec e F row replayRow hcontext forward p rounds
    capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace a word s rest frame answer
  change ((nativeRank).body ((((original, answer.map relativeRankRowReply), rest), word, s), a)).map
    _ id = _
  rw [host, ← show leafHistory waiting a = rankRowHistory rest a from rfl]
  rcases row.body ((((frame, answer), leafHistory waiting a), s), a) with
    ⟨(⟨saved, child⟩ | reply), live⟩
  · rfl
  · rfl

/-- The selected row controller runs at the address recovered from the compact
arithmetic scope. Its root keeps its compact request through each suspension,
and its ordinary subcalls reuse the projected row evaluator. -/
theorem nativeCompactWalkRank_portLeaf_calls :
    ∃ B : ℕ, 0 < B ∧ ∀ (a : α) (word : ℕ) {s : ℕ × C}
      (waiting : List (compactRank).Frame) (leaf : PortLeafRequest) (regs : RowOutputRegisters e)
      (node : e.ScheduledNode) {W W' n : ℕ} {out : OrdinalStack.Reply K × ℕ × C}
      {RowOk : OrdinalStack.Reply K → Prop} {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop},
      let q : RowOutputStack.Request e K := .inl (.inr (.inr
        (rowOutputLeafRoute leaf.ordinal leaf.input regs.numeric.place)))
      (∀ q l, row.par ((q, l.map fun f => (f.1, none)), a) = row.par ((q, l), a)) →
      (∀ q l s, row.leaf (((q, l.map fun f => (f.1, none)), s), a) = row.leaf (((q, l), s), a)) →
      replayWalkPortRegisters e (cap a)
        (waiting.map fun f => (protocolReplay).representative f.1) = some regs →
      regs.numeric.node = some node → node.val.leaf? = some leaf.input →
      (leaf.signal.isSome → leaf.ordinal = regs.ordinal) → leaf.ordinal ≤ K →
      (nativeRank).kind (portLeafRoute e leaf 0) =
        (nativeRank).kind (portLeafRoute e leaf regs.numeric.place) →
      B * (W + 1) + 2 * (encNat word).length + 1 ≤ W' →
      (∀ r, RowOk r → AnswerOk (relativeRankRowReply r)) →
      Calls row.body row.encFrame (encPair encNat ec) a W (leafHistory waiting a)
        (((q, none), none), s) n out RowOk →
      Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W' waiting
        ((((.inl (.inr leaf), none), none), word, s)) (B * n)
        (out.map relativeRankRowReply (word, ·)) AnswerOk := by
  obtain ⟨D, _, lower⟩ := nativeCompactWalkRank_row_calls e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  let E := 2 * Nat.card (nativeRank).κ + 15
  let address := 2 * (8 + (encNat K).length)
  let B := D + E + address
  have pos : 0 < B := by dsimp only [B, E]; omega
  refine ⟨B, pos, ?_⟩
  intro a word s waiting leaf regs node W W' n out RowOk AnswerOk q par leafValue recovered
    selected input ordinal inRange sameKind width accepted run
  let root := leafFrame leaf
  let Active (f : row.Frame) := f.1 = q
  have widthFrames : B * (W + 1) ≤ W' := by omega
  have state (s : ℕ × C) (small : (encPair encNat ec s).length ≤ W) :
      (encMotionState ec (word, s)).length ≤ W' := by
    change (encPair encNat (encPair encNat ec) (word, s)).length ≤ W'
    rw [length_encPair]
    change 2 * (encNat word).length + 1 + (encPair encNat ec s).length ≤ W'
    have base := Nat.le_mul_of_pos_left (W + 1) pos
    omega
  have step (c : row.Frame × Option (OrdinalStack.Reply K)) (s : ℕ × C)
      (active : Active c.1) := compactRowLeafBody e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
    numericCapSpace a word s waiting leaf c.1 c.2 regs node recovered selected input ordinal
    sameKind active
  have closer : D ≤ B := by dsimp only [B]; omega
  have lowerWidth : D * (W + 1) + 2 * (encNat word).length + 1 ≤ W' := by
    have bound := Nat.mul_le_mul_right (W + 1) closer
    omega
  have execute {c : row.Frame × Option (OrdinalStack.Reply K)} {s s' : ℕ × C}
      {saved sub : row.Frame} {fuel : ℕ} {out : OrdinalStack.Reply K × ℕ × C}
      (active : Active c.1)
      (call : row.body (((c, leafHistory waiting a), s), a) = (.inl (saved, sub), s'))
      (subrun : Calls row.body row.encFrame (encPair encNat ec) a W
        (saved :: leafHistory waiting a) ((sub, none), s') fuel out RowOk) :
      Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W'
        (root saved :: waiting)
        ((compactFrame sub, none), word, s') (B * fuel)
        (out.map relativeRankRowReply (word, ·)) AnswerOk := by
    have erased := nativeRelativeWalkRank_rowHistory_erase ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace (waiting.map fun f => ((protocolReplay).representative f.1, none)) a
    have request : saved.1 = q := (row.body_call_frames call).1.trans active
    have projected : compactRows (root saved :: waiting) a =
        (saved :: leafHistory waiting a).map (fun f => (f.1, none)) := by
      rw [compactRows_push_leaf e ec F row replayRow hcontext forward p rounds capacity N depth
        hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace a
        waiting leaf saved regs recovered, List.map_cons, request]
      change _ = (q, none) :: _
      exact congrArg ((q, none) :: ·) erased.symm
    obtain ⟨childReq, localState⟩ := sub
    have fresh := (row.body_call_frames call).2.2
    change localState = none at fresh
    subst localState
    have lifted := lower a word (root saved :: waiting) childReq par leafValue projected lowerWidth
      accepted subrun
    have frame : compactFrame (childReq, none) =
        (includePortRankRequest e (relativeRankRowCall e childReq), none) := by
      change (includePortRankRequest e (rankRowFrame (childReq, none)).1,
        (rankRowFrame (childReq, none)).2) = _
      rw [rankRowFresh]
      rfl
    rw [← frame] at lifted
    exact lifted.weaken_budget (Nat.mul_le_mul_right _ closer)
  have charge (f : row.Frame) : ((compactRank).encFrame (root f)).length + 1 ≤
      B * ((row.encFrame f).length + 1) := by
    let original := rankRowFrame f
    have frameLen := (nativeRank).replayRequests_frame_length protocolReplay (.inl zeroDig)
      original.1 (.inl (.inr leaf)) original.2
    change ((compactRank).encFrame (root f)).length + 2 * (encRanked original.1).length =
      ((nativeRank).encFrame original).length + 2 * (physical (.inl (.inr leaf))).length at frameLen
    have tag : (physical (.inl (.inr leaf))).length = (encPortLeafRequest leaf).length + 2 := rfl
    have port := encPortLeafRequest_length_le leaf inRange
    have charge := nativeRelativeWalkRank_rowFrame_charge ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace f
    change ((nativeRank).encFrame original).length + 1 ≤ E * ((row.encFrame f).length + 1) at charge
    have addressBound : 2 * (physical (.inl (.inr leaf))).length ≤ address := by
      rw [tag]
      dsimp only [address]
      omega
    have extra := addressBound.trans (Nat.le_mul_of_pos_right address
      (Nat.succ_pos ((row.encFrame f).length)))
    calc
      _ ≤ ((nativeRank).encFrame original).length + 1 + 2 * (physical (.inl (.inr leaf))).length :=
        by omega
      _ ≤ E * ((row.encFrame f).length + 1) + address * ((row.encFrame f).length + 1) :=
        Nat.add_le_add charge extra
      _ = (E + address) * ((row.encFrame f).length + 1) := (Nat.add_mul ..).symm
      _ ≤ B * ((row.encFrame f).length + 1) :=
        Nat.mul_le_mul_right _ (show E + address ≤ B by dsimp only [B]; omega)
  have mapped := run.map_root_frame root compactFrame relativeRankRowReply (word, ·)
    waiting Active step (fun active step => (row.body_call_frames step).1.trans active)
    (fun active step sub => execute active step sub) (fun f _ => charge f) widthFrames state
    accepted (by rfl)
  have fresh : root (q, none) = (.inl (.inr leaf), none) := by
    change (Sum.inl (Sum.inr leaf), (rankRowFrame (q, none)).2) = _
    rw [rankRowFresh]
    rfl
  dsimp only at mapped
  rw [fresh] at mapped
  exact mapped

section CompactTally

local notation "relative" => nativeRelativeWalkRankEvaluator ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace
local notation "rankProtocol" =>
  Protocol.liftRequests (walkTallyRankProtocol e K) (NumExpr.ScopedSchedule.encRootedOperand e)
local notation "tallyLift" => nativeRelativeWalkRankForwarding ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
  unitScore numericCap numericCapSpace
local notation "compactBase" =>
  compactRankBaseFrame e relative rankProtocol k cap hcap (Sum.inl zeroDig)
local notation "compactHistory" =>
  compactRankHostHistory e relative rankProtocol k cap hcap (Sum.inl zeroDig)
local notation "rawTally" => nativeWalkRankTally m p rounds N capacity K depth F.dIn k hN hdepth
local notation "nativeFrame" => nativeWalkRankFrame ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "tallyParams" => nativeWalkRankParams ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore

/-- The immediate score children of the native tally on the physical compact rank. -/
noncomputable abbrev NativeCompactWalkTallyChildren (waiting : List (compactRank).Frame)
    (a : α) (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
    (W fuel : ℕ) (Inv : ℕ × ℕ × C → Prop) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :=
  let params := tallyParams ((tallyLift).waiting (compactHistory a waiting)) a
  let owner := replayRoot rounds depth params.owner
  let walk := walkGraph p rounds N owner capacity keep exposed moves F a
  let move := walkGraphReply p rounds N owner capacity keep exposed moves F a
  let reply := walkTallyReply (C := C) walk params.place read move
  WalkTallyChildCalls (ec := ec) (raw := rawTally) compactRank
    (includePortRankRequest e (.inl (.inl (walkTallyEntry e))), none)
    (fun q => (includePortRankRequest e (.inl (.inl (walkTallyRequest e q))), none))
    params (compactBase ∘ (tallyLift).frame ∘ nativeFrame)
    reply waiting a W fuel Inv (Sum.inr ∘ Sum.inr) AnswerOk

/-- The native compact rank's tally computes the saturated walk bucket count
with its score children certified above the physical saved tally frames. -/
theorem nativeCompactWalkTally_entry_calls (waiting : List (compactRank).Frame) (a : α)
    (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
    (moves : PairedRowMotion m K) (read : WalkState K → ℕ → ℕ → Dig)
    (word cursor : ℕ) (memory : C) (W fuel : ℕ) (Inv : ℕ × ℕ × C → Prop)
    (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let params := tallyParams ((tallyLift).waiting (compactHistory a waiting)) a
    let owner := replayRoot rounds depth params.owner
    let count := nativeWalkBucketCount F a p rounds N owner capacity keep exposed moves read
      cursor params.place word
    let entry : (compactRank).Frame :=
      (includePortRankRequest e (.inl (.inl (walkTallyEntry e))), none)
    let reply : RoutedReply (WalkTallyTopReply K) k :=
      .inr (.inr (walkTallyLift (some (.inl (min k count)))))
    NativeCompactWalkTallyChildren e ec F row replayRow hcontext forward p rounds capacity N
      depth hN hdepth classify θ b precision k cap hcap unitScore numericCap numericCapSpace
      waiting a keep exposed moves read W fuel Inv AnswerOk →
    Inv (word, cursor, memory) → AnswerOk reply →
    Calls (compactRank).body (compactRank).encFrame (encMotionState ec) a W waiting
      ((entry, none), word, cursor, memory) fuel (reply, word, cursor, memory) AnswerOk := by
  intro params owner count entry reply children active accepted
  obtain ⟨selected, run, saves⟩ := nativeWalkRankTally_controller ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    ((tallyLift).waiting (compactHistory a waiting)) a keep exposed moves read word cursor memory
  have erases := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  have fresh := nativeRelativeWalkRankForwarding_fresh ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  have entrance := nativeRelativeWalkRankForwarding_entry ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  have actual := compactRankForwarded_calls e relative rankProtocol k cap hcap (.inl zeroDig)
    tallyLift a waiting (fun q l => (erases q l).1) (fun q l => (erases q l).2)
    (q := walkTallyEntry e) (host := walkTallyEntry e) (W := W) (budget := fuel)
    (Inv := fun _ state => Inv state) (AnswerOk := AnswerOk) entrance.2 entrance.1 selected run
  simp only [fresh, compactRankBaseFrame_fresh] at actual
  refine actual children.entryRoom ?_ (fun _ _ h => children.stateRoom _ h) ?_ active accepted
  · intro z r saved
    obtain ⟨localState, q, hq, rfl, frame⟩ := saves saved
    rw [frame]
    exact children.frameRoom localState q hq
  · intro _ z r live _ saved same
    obtain ⟨localState, q, hq, rfl, frame⟩ := saves saved
    rw [frame]
    exact children.calls localState q live hq same

local notation "scoreSource" => nativeWalkRankEvaluator ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "probeFrame" => nativeWalkRankProbeFrame ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "probeKind" => nativeWalkRankTallyKind ec e F row replayRow hcontext forward
  p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore true

private theorem nativeCompactWalkRank_score_history (a : α) (f : (scoreSource).Frame)
    (waiting : List (compactRank).Frame) (kept : (walkTallyRankProtocol e K).keep f.1) :
    (tallyLift).waiting (compactHistory a (compactBase ((tallyLift).frame f) :: waiting)) =
      (f.1, none) :: (tallyLift).waiting (compactHistory a waiting) := by
  let L := tallyLift
  have tag : (L.frame f).1 = .inl f.1 := by
    have fresh := nativeRelativeWalkRankForwarding_fresh ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace f.1
    exact (L.frame_request f).trans ((L.frame_request (f.1, none)).symm.trans
      (congrArg Prod.fst fresh))
  have keep : (rankProtocol).keep (L.request f.1) = true := by
    rw [← L.frame_request f, tag, Protocol.liftRequests_keep_inl]
    exact kept
  exact compactRankForwarded_history_cons e relative rankProtocol k cap hcap (.inl zeroDig)
    L a f waiting keep

/-- The guarded score's two suspended frames insert only their requests into the
parameters of the next port arithmetic call. -/
theorem nativeCompactWalkRank_probe_history (a : α) (waiting : List (compactRank).Frame)
    (z : (rawTally).Z) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (phase : Bool) :
    let lift := tallyLift
    let physicalFrame := compactBase ∘ lift.frame
    let callers := physicalFrame (probeFrame q phase) :: physicalFrame (nativeFrame z) :: waiting
    lift.waiting (compactHistory a callers) =
      (walkTallyRequest e q, none) :: (walkTallyEntry e, none) ::
        lift.waiting (compactHistory a waiting) := by
  intro lift physicalFrame callers
  have entry := nativeWalkRankFrame_request ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore z
  have score := nativeWalkRankProbeFrame_request ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore q phase
  have keptEntry : (walkTallyRankProtocol e K).keep (nativeFrame z).1 = true := by
    rw [entry]
    exact walkTallyRankProtocol_keep_entry e
  have keptScore : (walkTallyRankProtocol e K).keep (probeFrame q phase).1 = true := by
    rw [score]
    exact walkTallyRankProtocol_keep_score e q
  let bodyWaiting := physicalFrame (nativeFrame z) :: waiting
  have push := nativeCompactWalkRank_score_history e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  have afterEntry := push (nativeFrame z) waiting keptEntry
  change lift.waiting (compactHistory a bodyWaiting) =
    ((nativeFrame z).1, none) :: lift.waiting (compactHistory a waiting) at afterEntry
  have afterProbe := push (probeFrame q phase) bodyWaiting keptScore
  change lift.waiting (compactHistory a callers) =
    ((probeFrame q phase).1, none) :: lift.waiting (compactHistory a bodyWaiting) at afterProbe
  rwa [afterEntry, entry, score] at afterProbe

local notation "scoreNumericEntry" => nativeWalkRankNumericEntry ec e F row replayRow hcontext
  forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "scoreNumericSpace" => nativeWalkRankNumericEntry_space ec e F row replayRow
  hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
local notation "scoreLimit" => NormalizedMoments.compatibleCapacity capacity 1 0

open ScoreTerminalTour in
/-- The numeric reader on the physical compact probe uses the selected score
port and the digit offset reconstructed at the tally's capped precision. -/
theorem nativeCompactWalkRank_probe_numeric_entry (a : α) (waiting : List (compactRank).Frame)
    (z : (rawTally).Z) (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (port : Fin K) (word offset : ℕ) {visit : KeptVisitInput} :
    let lift := tallyLift
    let physicalFrame := compactBase ∘ lift.frame
    let older := lift.waiting (compactHistory a waiting)
    let params := tallyParams older a
    let node := if ScoreStack.scoreOwner params.owner then unitScore else none
    let callers := physicalFrame (probeFrame q true) :: physicalFrame (nativeFrame z) :: waiting
    params.owner.query = some visit →
    digitOffset params.place q word = some (.node (.select (.start port)), offset) →
    scoreNumericEntry (NumExpr.ScopedSchedule.hostWaiting (scoreSource) (walkTallyEntry e)
      (compactHistory a callers), a) = some ⟨node, ⟨port.val, params.place + 4 - offset⟩⟩ := by
  intro lift physicalFrame older params node callers owner found
  have projection := nativeRelativeWalkRankForwarding_waiting ec e F row replayRow hcontext
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace (compactHistory a callers)
  have seen := nativeCompactWalkRank_probe_history e ec F row replayRow hcontext forward p
    rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a waiting z q true
  change lift.waiting (compactHistory a callers) = _ at seen
  have address := nativeWalkRankProbe_digit_entry ec e F row replayRow hcontext forward p
    rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    older a q port word offset owner found
  rw [← projection, seen]
  exact address

open ScoreTerminalTour in
/-- A local score request is answered directly above the physical tally frame. -/
theorem nativeCompactWalkRank_local_score_calls {M R : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (waiting : List (compactRank).Frame) (z : (rawTally).Z) (a : α)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
    (noProbe : usesProbe q = false) (noMotion : scoredWalkQuery q = none)
    (W : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let T := compactRank
    let lift := tallyLift
    let physicalFrame := compactBase ∘ lift.frame
    let ask := walkTallyRequest e q
    let params := tallyParams (lift.waiting (compactHistory a waiting)) a
    let out := ScoreTerminalTour.reply motion params.place read move q s
    (T.encFrame (physicalFrame (ask, none))).length ≤ W →
    (encMotionState ec s).length ≤ W → AnswerOk (.inr (.inr (walkTallyLift out.1))) →
    Calls T.body T.encFrame (encMotionState ec) a W
      (physicalFrame (nativeFrame z) :: waiting) ((physicalFrame (ask, none), none), s)
      0 (.inr (.inr (walkTallyLift out.1)), out.2) AnswerOk := by
  intro T lift physicalFrame ask params out room live accepted
  let bodyWaiting := physicalFrame (nativeFrame z) :: waiting
  let erased := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  obtain ⟨allowed, route⟩ := nativeRelativeWalkRankForwarding_ordinary ec e F row replayRow
    hcontext forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace ask
    (by simp [ask, walkTallyRequest, walkPortScheduleProtocol_read])
  obtain ⟨kind, value⟩ := nativeWalkRankScore_leaf ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    motion marks read move (lift.waiting (compactHistory a waiting)) a q s noProbe noMotion
  have entry := nativeWalkRankFrame_request ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore z
  have keep : (walkTallyRankProtocol e K).keep (nativeFrame z).1 = true := by
    rw [entry]
    exact walkTallyRankProtocol_keep_entry e
  have replay := nativeCompactWalkRank_score_history e ec F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a (nativeFrame z) waiting keep
  change lift.waiting (compactHistory a bodyWaiting) =
    ((nativeFrame z).1, none) :: lift.waiting (compactHistory a waiting) at replay
  have leaf := compactRankForwarded_leaf_calls e relative rankProtocol k cap hcap (.inl zeroDig)
    lift a bodyWaiting (fun q l => (erased q l).1) (fun q l => (erased q l).2)
    route allowed kind s (AnswerOk := AnswerOk) (W := W)
    (out := (walkTallyLift out.1, out.2))
  dsimp only at leaf
  rw [replay, entry] at leaf
  exact leaf value room live accepted

open ScoreTerminalTour in
/-- The guarded score probe executes above the physical tally frame. Its guard is
a real leaf, and an admitted digit request uses the compact probe's saved phase. -/
theorem nativeCompactWalkRank_probe_calls {M R : Type}
    (motion : Tour (ℕ × C) (WalkState K) (WalkIndex K) M R) (marks : motion.mark = walkMark)
    (read : WalkState K → (ℕ × C) → ℕ → Dig) (move : M → (ℕ × C) → R × ℕ × C)
    (waiting : List (compactRank).Frame) (z : (rawTally).Z) (a : α)
    (q : ScoreTerminalTour.Request (WalkState K) (WalkIndex K)) (s : ℕ × ℕ × C)
    (W fuel : ℕ) (used : usesProbe q) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop) :
    let T := compactRank
    let P := scoreSource
    let lift := tallyLift
    let params := tallyParams (lift.waiting (compactHistory a waiting)) a
    let ask := walkTallyRequest e q
    let guard : Host := .inl (.inl (.inl (.inr (.inr .guard))))
    let digit : Host := .inl (.inl (.inl (.inr (.inr .digit))))
    let physicalFrame := compactBase ∘ lift.frame
    let fresh (child : Host) := physicalFrame (child, none)
    let saved (phase : Bool) := physicalFrame (probeFrame q phase)
    let bodyWaiting := physicalFrame (nativeFrame z) :: waiting
    let guardHistory : List P.Frame :=
      (ask, none) :: (walkTallyEntry e, none) :: lift.waiting (compactHistory a waiting)
    let guardOut := P.leaf (((guard, guardHistory), s), a)
    let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
    let out := ScoreTerminalTour.reply motion params.place read move q s
    (T.encFrame (fresh ask)).length ≤ W → (T.encFrame (fresh guard)).length ≤ W →
    (∀ phase, (T.encFrame (saved phase)).length ≤ W) →
    (encMotionState ec s).length ≤ W → (encMotionState ec out.2).length ≤ W →
    (T.encFrame (saved false)).length + 1 ≤ fuel →
    AnswerOk (wrap guardOut.1) → AnswerOk (wrap (walkTallyLift out.1)) →
    (∀ origin offset, digitOffset params.place q s.1 = some (origin, offset) →
      ∃ remaining, (T.encFrame (saved true)).length + 1 + remaining ≤ fuel ∧
        Calls T.body T.encFrame (encMotionState ec) a W
          (saved true :: bodyWaiting) ((fresh digit, none), s) remaining
          (wrap (.inl (.inl (.inl (.inr (.inr (read origin s.2 (params.place + 4 - offset))))))),
            s) AnswerOk) →
    Calls T.body T.encFrame (encMotionState ec) a W bodyWaiting ((fresh ask, none), s)
      fuel (wrap (walkTallyLift out.1), out.2) AnswerOk := by
  intro T P lift params ask guard digit physicalFrame fresh saved bodyWaiting guardHistory guardOut
    wrap out entryRoom guardRoom savedRoom stateRoom outRoom guardCost guardAccepted accepted digits
  let erased := nativeRelativeWalkRank_erases_waiting ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a
  let route := nativeRelativeWalkRankForwarding_ordinary ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  have passAsk := route ask (by simp [ask, walkTallyRequest, walkPortScheduleProtocol_read])
  have passGuard := route guard (by simp [guard, walkPortScheduleProtocol_read])
  have frameRequest := nativeWalkRankFrame_request ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore z
  have projected : lift.waiting (compactHistory a bodyWaiting) =
      (walkTallyEntry e, none) :: lift.waiting (compactHistory a waiting) := by
    have keep : (walkTallyRankProtocol e K).keep (nativeFrame z).1 = true := by
      rw [frameRequest]
      exact walkTallyRankProtocol_keep_entry e
    have replay := nativeCompactWalkRank_score_history e ec F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace a (nativeFrame z) waiting keep
    change lift.waiting (compactHistory a bodyWaiting) =
      ((nativeFrame z).1, none) :: lift.waiting (compactHistory a waiting) at replay
    rwa [frameRequest] at replay
  have guardProjected : lift.waiting (compactHistory a (saved false :: bodyWaiting)) =
      guardHistory :=
    nativeCompactWalkRank_probe_history e ec F row replayRow hcontext forward p rounds
      capacity N depth hN hdepth classify θ b precision k cap hcap unitScore numericCap
      numericCapSpace a waiting z q false
  let ChildOk (f : P.Frame) (child : Host) (live : ℕ × ℕ × C)
      (answer : WalkTallyTopReply K × ℕ × ℕ × C) :=
    ∃ remaining, (T.encFrame (physicalFrame f)).length + 1 + remaining ≤ fuel ∧
      Calls T.body T.encFrame (encMotionState ec) a W
        (physicalFrame f :: bodyWaiting) ((fresh child, none), live) remaining
        (answer.map wrap id) AnswerOk
  have guardCall (answer : WalkTallyTopReply K × ℕ × ℕ × C)
      (leaf : P.kind guard = none)
      (value : P.leaf (((guard, guardHistory), s), a) = answer) :
      ChildOk (probeFrame q false) guard s answer := by
    have reply := compactRankForwarded_leaf_calls e relative rankProtocol k cap hcap
      (.inl zeroDig) lift a (saved false :: bodyWaiting) (fun q l => (erased q l).1)
      (fun q l => (erased q l).2) passGuard.2 passGuard.1 leaf s (out := answer)
      (AnswerOk := AnswerOk) (W := W)
    dsimp only at reply
    rw [guardProjected] at reply
    refine ⟨0, Nat.add_le_add_right guardCost 0, reply value guardRoom stateRoom ?_⟩
    rw [← value]
    exact guardAccepted
  obtain ⟨oracle, Ready, kind, run, start, fits, advance⟩ :=
    nativeWalkRankProbe_control ec e F row replayRow hcontext forward p rounds capacity N depth
      hN hdepth classify θ b precision k cap hcap unitScore motion marks read move
      (lift.waiting (compactHistory a waiting)) z a q s used
      (fun live => (encMotionState ec live).length ≤ W) ChildOk stateRoom outRoom guardCall digits
  let args := P.par ((ask, lift.waiting (compactHistory a bodyWaiting)), a)
  have replay : args = P.par ((ask,
      (walkTallyEntry e, none) :: lift.waiting (compactHistory a waiting)), a) := by
    unfold args
    rw [projected]
  rw [← replay] at run start advance
  refine compactRankForwarded_calls e relative rankProtocol k cap hcap (.inl zeroDig)
    lift a bodyWaiting (fun q l => (erased q l).1) (fun q l => (erased q l).2)
    passAsk.2 passAsk.1 kind (Inv := Ready) run entryRoom ?_ fits ?_ start accepted
  · intro phase _ _
    obtain ⟨flag, same⟩ := nativeWalkRankProbeFrame_cases ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore q phase
    change (T.encFrame (physicalFrame (walkTallyRequest e q, some ⟨probeKind, phase⟩))).length ≤ W
    rw [same]
    exact savedRoom flag
  · intro c phase child live step _ ready
    exact advance c phase child live step ready

local notation "scoreWire" => walkPortScheduleProtocol e (K := K)
local notation "scoreSchedule" => PortSchedule.system (scoreSource) scoreWire e scoreLimit
  numericCap numericCapSpace scoreNumericEntry scoreNumericSpace
local notation "scoreRanked" => routedSystem rankProtocol (scoreSchedule) k cap hcap
local notation "scoreFrame" => compactRankBaseFrame e (scoreSchedule) rankProtocol k cap hcap
  (Sum.inl zeroDig)
local notation "scoreHistory" => compactRankHostHistory e (scoreSchedule) rankProtocol k cap hcap
  (Sum.inl zeroDig)
/-- An admitted native digit runs the actual live-word guard and the relative
arithmetic. Each arithmetic child retains the scope recovered from the compact
rank trace. Only the arithmetic leaves still require row call certificates. -/
theorem nativeCompactWalkRank_port_digit_calls :
    let T := compactRank
    ∃ factor coefficient : ℕ, 0 < factor ∧
      ∀ (a : α) (waiting : List T.Frame) (s : ℕ × ℕ × C) (original : NumericEntry e)
        (scope : PortScheduleScope e K) (older : List Ranked) (read : RowOutputInput → ℕ → Dig)
        (W reserve : ℕ) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop),
        let request : PortCall := .inl (scoreWire).read
        let numeric := (replayNumeric (numericCap a) original []).numeric
        let u := min scope.rank.place (cap a)
        let start : PortCall := .inr (.inl (entryNode original))
        let charge := (2 * Nat.card (scoreRanked).κ + 7) *
          (2 * (encRankPortCall e K request).length + 2 * Nat.card (scoreSchedule).κ + 5)
        let fuel := factor * (PortSchedule.arithmeticFuel (eq := encWalkTallyTopCall e K) e
          start numeric coefficient + reserve)
        let result := if original.position.ordinal < scoreLimit then numeric.dig read else zeroDig
        let guardFrame := scoreFrame ((.inl (scoreWire).guard, none) : (scoreSchedule).Frame)
        let guardReply : WalkTallyTopReply K := .inl (.inl (.inr (.inl (.inr (.inl true)))))
        let wrap := (Sum.inr ∘ Sum.inr : WalkTallyTopReply K → RoutedReply (WalkTallyTopReply K) k)
        let Stable (q : e.ScheduledNode ⊕ Option e.RelativeOperandCall)
            (frames : List T.Frame) (ctx : e.ScheduleContext) :=
          compactPortArithmeticReplayed e cap hcap scope older q (frames.map Prod.fst) ctx
        scoreNumericEntry (NumExpr.ScopedSchedule.hostWaiting (scoreSource) (walkTallyEntry e)
          (scoreHistory a waiting), a) = some original →
        original.position.place + e.height * NumExpr.gapBound e ≤ numericCap a →
        entryNode original = scope.root → original.position = scope.position →
        replayedPortScorePosition (if scope.previous then u - 1 else u)
          scope.query = some scope.position →
        ((.inl (.inr (.inl scope.root))) : Ranked) :: .inl (.inl (scoreWire).read) ::
          (waiting.map fun f => (compactPortProtocol e cap hcap).representative f.1) =
            scope.requests e [] ++ older →
        s.1 = 0 →
        charge ≤ W → fuel ≤ W → (encMotionState ec s).length ≤ W →
        (T.encFrame guardFrame).length ≤ W →
        AnswerOk (wrap guardReply) → AnswerOk (wrap ((scoreWire).encodeRead (.inr result))) →
        (∀ d, AnswerOk (wrap ((scoreWire).encodeDigit d))) →
        CompactPortLeafCalls e (encPair encNat ec) (scoreSource) scoreLimit k cap hcap numericCap
          numericCapSpace scoreNumericEntry scoreNumericSpace a s original.position.ordinal read
          W reserve AnswerOk Stable factor coefficient →
        Calls T.body T.encFrame (encMotionState ec) a W waiting
          ((scoreFrame ((request, none) : (scoreSchedule).Frame), none), s)
          (charge + fuel) (wrap ((scoreWire).encodeRead (.inr result)), s) AnswerOk := by
  intro T
  obtain ⟨factor, coefficient, positive, drive⟩ := compactRankPortSchedule_configured_calls
    e (encPair encNat ec) (scoreSource) scoreLimit k cap hcap numericCap numericCapSpace
    scoreNumericEntry scoreNumericSpace
  refine ⟨factor, coefficient, positive, ?_⟩
  intro a waiting s original scope older read W reserve AnswerOk request numeric u start charge
    fuel result guardFrame guardReply wrap Stable found room root position origin trace clear
    front budget live guardRoom guardOk readOk digitOk leaves
  obtain ⟨stable, keeps, _⟩ := compactRankPortSchedule_replay_scope e (encPair encNat ec)
    (scoreSource) scoreLimit k cap hcap numericCap numericCapSpace scoreNumericEntry
    scoreNumericSpace a waiting scope older original root position room origin trace
  have codec : (scoreWire).decodeRead guardReply = some (.inl true) :=
    walkPortScheduleProtocol_decode_word_guard e true
  have run := drive a waiting s original read true guardReply W reserve AnswerOk Stable found
    room codec front budget live readOk digitOk ?_ (fun z _ => stable z)
    (fun q frames ctx n z r _ same => keeps q frames ctx n z r same) leaves
  · exact run
  · intro z _
    let tag := PortSchedule.readKind (scoreSource) scoreWire e scoreLimit numericCap
      numericCapSpace scoreNumericEntry scoreNumericSpace
    let suspended : T.Frame := scoreFrame ((request, some ⟨tag, z⟩) : (scoreSchedule).Frame)
    let above := suspended :: waiting
    obtain ⟨selected, reply⟩ := nativeWalkRank_word_guard_leaf ec e F row replayRow hcontext
      forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      (NumExpr.ScopedSchedule.hostWaiting (scoreSource) (walkTallyEntry e)
        (scoreHistory a above)) a s
    have valueMatches : (scoreSource).leaf ((((scoreWire).guard,
        NumExpr.ScopedSchedule.hostWaiting (scoreSource) (walkTallyEntry e)
          (scoreHistory a above)), s), a) = (guardReply, s) := by
      rw [reply, clear]
      rfl
    have ordinary : (scoreWire).guard ≠ (scoreWire).read := by
      rw [walkPortScheduleProtocol_read, walkPortScheduleProtocol_guard]
      intro different
      cases different
    exact compactRankPortSchedule_host_leaf_calls e (encPair encNat ec) (scoreSource)
      scoreLimit k cap hcap numericCap numericCapSpace scoreNumericEntry scoreNumericSpace a above
      (scoreWire).guard s
      (guardReply, s) W AnswerOk ordinary selected valueMatches guardRoom live guardOk

end CompactTally

end NativeRows

/-- A change to a reconstructed port leaf's precision preserves the native
rank controller whenever the underlying row retains its kind. -/
theorem nativeRelativeWalkRank_kind_portLeaf (unitScore : Option e.ScheduledNode)
    (numericCap : α → ℕ)
    (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)
    (leaf : PortLeafRequest) (first second : ℕ)
    (aligned : row.kind (.inl (.inr (.inr (rowOutputLeafRoute leaf.ordinal leaf.input first)))) =
      row.kind (.inl (.inr (.inr (rowOutputLeafRoute leaf.ordinal leaf.input second))))) :
    let ranked := withNativeRelativeWalkRank ec e F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    ranked.kind (portLeafRoute e leaf first) = ranked.kind (portLeafRoute e leaf second) :=
  nativeRelativeWalkRank_kind_ordinal_congr ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace _ _ aligned


/-- An empty ordinal probe on the compact rank stack restores the shared word and
row state. The ordinary row supplies the neutral ordinal reply. -/
theorem nativeCompactWalkRank_idleOrdinal_calls (unitScore : Option e.ScheduledNode)
    (numericCap : α → ℕ)
    (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)
    (a : α) (word cursor : ℕ) (memory : C) (W : ℕ)
    (rowKind : row.kind (.inl (.inr (.inl none))) = none)
    (rowLeaf : ∀ l, row.leaf ((((.inl (.inr (.inl none)), l), cursor, memory), a)) =
      (.inr (.inl none), cursor, memory)) :
    let T := withNativeCompactWalkRank e ec F row replayRow hcontext forward
      p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace
    let ask := includePortRankRequest e (relativeRankOrdinalCall e (K := K) (.inr (.inl none)))
    let reply : RoutedReply (WalkTallyTopReply K) k :=
      .inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl none)))))))
    let state := (word, cursor, memory)
    ∀ (waiting : List T.Frame) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop),
      (T.encFrame (ask, none)).length ≤ W → (encMotionState ec state).length ≤ W →
      AnswerOk reply →
      Calls T.body T.encFrame (encMotionState ec) a W waiting (((ask, none), none), state)
        0 (reply, state) AnswerOk := by
  intro T ask reply state waiting AnswerOk entry live accepted
  let ranked := withNativeRelativeWalkRank ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  have idle := nativeRelativeWalkRank_idleOrdinal ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace a word cursor memory rowKind rowLeaf
  obtain ⟨selected, returned⟩ := compactPortEvaluator_ordinary_leaf e cap hcap ranked (.inl zeroDig)
    a (relativeRankOrdinalCall e (.inr (.inl none))) state (reply, state) idle.1 idle.2
  exact .ret ((T.body_leaf_of_kind selected none none waiting state a).trans
    (congrArg (Prod.map Sum.inr id) (returned waiting))) entry live accepted

end NativeEvaluator


section SharedOrdinal

open Cslib.Catalytic Cslib.Complexity

variable {α Par : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {m : ℕ} (F : PairedTimeLayerFamily ea)
  (arithmetic : ProcSystem ea ep (ContributionStack.encRoute K) (ForwardTerminal.encReply K)
    ContributionStack.encState)
  (context : Par → Context m)
  (contextSpace : ComputableInSpace context ep encContext fun x => (ep x).length)
  (init : α → Bool ⊕ TerminalFrame × Context m)
  (initSpace : ComputableInSpace init ea (encChildOrdinalCheck m) fun a => (ea a).length.log2)
  (forward : ProductRowProc (ScoreStack.encRequest e K) (ScoreStack.encReply K) m K)
  (p : EstimatorParams) (rounds capacity N depth : ℕ) (hN : 0 < N)
  (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision k : ℕ)
  (cap : α → ℕ) (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
  (unitScore : Option e.ScheduledNode) (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)

local notation "ordinalStack" =>
  OrdinalStack.sharedSystem m p.walk capacity K N init initSpace arithmetic context contextSpace
local notation "rowStack" =>
  RowOutputStack.system (e := e) ordinalStack numericCap numericCapSpace
local notation "rowContext" => (context ∘ Prod.snd ∘ Prod.snd)
local notation "rowContextSpace" => rowOrdinalContext_space e (context ∘ Prod.snd)
  (sharedOrdinalContext_space context contextSpace)
local notation "compactRank" =>
  withNativeCompactWalkRank e encVertexMemory F rowStack rowContext rowContextSpace forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace

/-- The arithmetic and ordinal calls visible to the shared ordinal scan on the
compact rank stack. -/
noncomputable def nativeCompactWalkRank_sharedOrdinalHistory (waiting : List (compactRank).Frame)
    (a : α) : List (ordinalStack).Frame :=
  let rows := nativeCompactWalkRank_rowHistory e encVertexMemory F rowStack rowContext
    rowContextSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace waiting a
  RowOutputStack.baseWaiting (e := e) ordinalStack numericCap numericCapSpace rows

local notation "ordinalHistory" =>
  nativeCompactWalkRank_sharedOrdinalHistory e F arithmetic context contextSpace init initSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace

local notation "sharedRows" =>
  nativeCompactWalkRank_rowHistory e encVertexMemory F rowStack rowContext rowContextSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace

/-- The selected walk scopes determine the arithmetic owner visible from a compact
selector's ordinal child. The older compact port leaves are replayed in the parent. -/
theorem nativeCompactWalkRank_shared_selector_owner (a : α) (request : WalkRequest K)
    (ready : State K) (score : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (selector adapter : (compactRank).Frame) (waiting : List (compactRank).Frame)
    (tag : selector.1 = includePortRankRequest e (.inl (.inl (.inr (.inl request)))))
    (adapted : adapter.1 = includePortRankRequest e (.inl (.inl (walkTallyRequest e score))))
    (selected : walkSelectionState request = some ready)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => context (arithmetic.par ((.inl (.inl (.row .enter)), waiting), a)))
      (fun r => (.inl (.inl r), none)))
    {owner : Context m} :
    let idle := (.inr (.inl none) : OrdinalStack.Request K)
    let parent := context ((ordinalStack).par ((idle, ordinalHistory (adapter :: waiting) a), a)).2
    let history := ordinalHistory (selector :: adapter :: waiting) a
    TerminalFrame.replay p rounds N parent (ready.records.map SourceRecord.terminal) = some owner →
      context (arithmetic.par ((.inl (.inl (.row .enter)),
        OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
          context contextSpace history), a)) = owner := by
  intro idle parent history recovered
  let records := ready.records.map SourceRecord.terminal
  let scopes := TerminalFrame.scopeRequests K m records
  let toRow (r : ForwardTerminal.Request K) : (rowStack).Frame :=
    (.inl (.inr (.inr (.inl (.inl r)))), none)
  have rows : sharedRows (selector :: adapter :: waiting) a =
      scopes.map toRow ++ sharedRows (adapter :: waiting) a := by
    unfold nativeCompactWalkRank_rowHistory
    rw [List.map_cons, tag, compactPortHistory_cons_ordinary, List.map_cons,
      List.map_cons, adapted, compactPortHistory_cons_ordinary, List.map_cons]
    exact nativeRelativeWalkRank_rowHistory_selector encVertexMemory e F rowStack rowContext
      rowContextSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
      unitScore numericCap numericCapSpace a request ready score
      ((compactPortHistory e cap a (waiting.map Prod.fst)).map (·, none)) selected
  have ordinalReplay := OrdinalStack.sharedSystem_scopeReplay m p.walk capacity K N init initSpace
    arithmetic context contextSpace p rounds replay
  have rowReplay := RowOutputStack.system_scopeReplay (e := e) ordinalStack numericCap
    numericCapSpace p rounds N (context ∘ Prod.snd) ordinalReplay
  let read (w : List (rowStack).Frame) := rowContext ((rowStack).par ((.inl idle, w), a))
  have base (w : List (compactRank).Frame) :
      read (sharedRows w a) = context ((ordinalStack).par ((idle, ordinalHistory w a), a)).2 := by
    exact congrArg (context ∘ Prod.snd)
      (RowOutputStack.system_base_context (e := e) ordinalStack numericCap numericCapSpace
        idle (sharedRows w a) a)
  have result : read (sharedRows (selector :: adapter :: waiting) a) = owner := by
    rw [rows]
    change (context ∘ Prod.snd) ((rowStack).par
      ((.inl idle, scopes.map toRow ++ sharedRows (adapter :: waiting) a), a)).2 = owner
    rw [rowReplay.prepend a scopes (sharedRows (adapter :: waiting) a)]
    change scopes.foldr (fun q c => c.step p rounds N q)
      (read (sharedRows (adapter :: waiting) a)) = _
    rw [base]
    exact TerminalFrame.scopeRequests_replay K p rounds N parent recovered
  have lookup := (base (selector :: adapter :: waiting)).symm.trans result
  rwa [OrdinalStack.sharedSystem_idle_parameters m p.walk capacity K N init initSpace
    arithmetic context contextSpace a history] at lookup

/-- The selected ordinal controller sees its candidate group in the walk selector's
replayed owner. Here `ordinalGroup` is the arithmetic controller's group route. -/
theorem nativeCompactWalkRank_shared_selector_group (a : α) (request : WalkRequest K)
    (ready : State K) (score : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
    (selector adapter : (compactRank).Frame) (waiting : List (compactRank).Frame)
    (address : TerminalFrame.OrdinalRequest)
    (tag : selector.1 = includePortRankRequest e (.inl (.inl (.inr (.inl request)))))
    (adapted : adapter.1 = includePortRankRequest e (.inl (.inl (walkTallyRequest e score))))
    (selected : walkSelectionState request = some ready)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => context (arithmetic.par ((.inl (.inl (.row .enter)), waiting), a)))
      (fun r => (.inl (.inl r), none)))
    (activeGroup : ∀ l, context (arithmetic.par ((.inl (.inl (.ordinalGroup address)), l), a)) =
      address.groupContext (context (arithmetic.par ((.inl (.inl (.row .enter)), l), a))))
    {owner : Context m} {row : Row m} (found : owner.row = some row)
    (lag : address.lag ≤ row.query.producingGroup) :
    let idle := (.inr (.inl none) : OrdinalStack.Request K)
    let parent := context ((ordinalStack).par ((idle, ordinalHistory (adapter :: waiting) a), a)).2
    let history := ordinalHistory (selector :: adapter :: waiting) a
    let route : OrdinalStack.Request K := .inr (.inl (some address))
    TerminalFrame.replay p rounds N parent (ready.records.map SourceRecord.terminal) = some owner →
      ((ordinalStack).par ((route, history), a)).1.2 = some (address.replay row.query) := by
  intro idle parent history route recovered
  have visible := nativeCompactWalkRank_shared_selector_owner e F arithmetic context contextSpace
    init initSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace a request ready score selector adapter waiting
    tag adapted selected replay recovered
  refine (OrdinalStack.sharedSystem_group_query m p.walk capacity K N init initSpace arithmetic
    context contextSpace a address history).trans ?_
  rw [activeGroup, visible]
  exact Context.query_of_row (TerminalFrame.OrdinalRequest.groupContext_row found lag)

/-- Execute a certified shared ordinal scan through the compact rank's replayed
arithmetic scope. The native ordinal and row controllers keep their original result. -/
theorem nativeCompactWalkRank_shared_ordinal_calls :
    ∃ B : ℕ, 0 < B ∧ ∀ (a : α) (word : ℕ) {state : ℕ × VertexMemory}
      (waiting : List (compactRank).Frame) (q : OrdinalStack.Request K)
      {W W' n : ℕ} {out : OrdinalStack.Reply K × ℕ × VertexMemory}
      {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop},
      let history := ordinalHistory waiting a
      B * (W + 1) + 2 * (encNat word).length + 1 ≤ W' →
      Calls (ordinalStack).body (ordinalStack).encFrame ContributionStack.encState a W history
        (((q, none), none), state) n out (fun r => AnswerOk (relativeRankRowReply r)) →
      Calls (compactRank).body (compactRank).encFrame (encMotionState encVertexMemory) a W' waiting
        (((includePortRankRequest e (relativeRankOrdinalCall e q), none), none), word, state)
        (B * n) (out.map relativeRankRowReply (word, ·)) AnswerOk := by
  obtain ⟨B, pos, lift⟩ := nativeCompactWalkRank_row_calls e encVertexMemory F rowStack rowContext
    rowContextSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace
  let R := 2 * Nat.card (rowStack).κ + 3
  refine ⟨B * (R + 1), Nat.mul_pos pos (Nat.succ_pos R), ?_⟩
  intro a word state waiting q W W' n out AnswerOk history room run
  let rows := nativeCompactWalkRank_rowHistory e encVertexMemory F rowStack rowContext
    rowContextSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace waiting a
  have payment : B * (R * (W + 1) + 1) + 2 * (encNat word).length + 1 ≤ W' := by
    have hl : R * (W + 1) + 1 ≤ (R + 1) * (W + 1) := by
      rw [Nat.add_mul R 1, Nat.one_mul]
      omega
    rw [Nat.mul_assoc] at room
    exact (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left B hl) (2 * (encNat word).length)) 1).trans room
  have base := RowOutputStack.system_base_calls (e := e) ordinalStack numericCap
    numericCapSpace a
    (fun q waiting => OrdinalStack.sharedSystem_par_erase m p.walk capacity K N init initSpace
      arithmetic context contextSpace q waiting a)
    (fun q waiting s => OrdinalStack.sharedSystem_leaf_erase m p.walk capacity K N init initSpace
      arithmetic context contextSpace q waiting s a)
    q rows (RowOutputStack.baseWaiting_erase ordinalStack numericCap numericCapSpace rows).symm
    (W' := R * (W + 1)) le_rfl run
  have projected : rows = rows.map (fun f => (f.1, none)) :=
    (nativeRelativeWalkRank_rowHistory_erase encVertexMemory e F rowStack rowContext rowContextSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace _ a).symm
  have ran := lift a word waiting (.inl q)
    (fun q l => RowOutputStack.system_par_erase ordinalStack numericCap numericCapSpace q l a)
    (fun q l s => RowOutputStack.system_leaf_erase ordinalStack numericCap numericCapSpace q l a s)
    projected payment (fun _ ok => ok) base
  have budget : B * (R * n) ≤ B * (R + 1) * n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left B (Nat.mul_le_mul_right n (Nat.le_succ R))
  exact ran.weaken_budget budget

/-- A direct arithmetic request runs on the compact stack's shared arithmetic
history. The ordinal and rank wrappers preserve both its result and the score word. -/
theorem nativeCompactWalkRank_shared_arithmetic_calls :
    ∃ B D : ℕ, 0 < B ∧ 0 < D ∧ ∀ (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ tag, X.kind r = some tag → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc tag).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc tag).start r, none) s t) →
      ∀ {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (relativeRankRowReply (.inr (.inr (X.value r s).1)))) →
      ∀ (route : Route K) (waiting : List (compactRank).Frame) (state : ℕ × VertexMemory)
        (word W : ℕ),
      let request : OrdinalStack.Request K := .inr (.inr route)
      let history := OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace
        arithmetic context contextSpace (ordinalHistory waiting a)
      let i := arithmetic.par ((route, history), a)
      let ask := includePortRankRequest e (relativeRankOrdinalCall e request)
      X.Legal i → X.Inv state →
      B * (D * (X.W + 1) + 1) + 2 * (encNat word).length + 1 ≤ W →
      Calls (compactRank).body (compactRank).encFrame (encMotionState encVertexMemory) a W waiting
        (((ask, none), none), word, state) (B * (D * X.need i))
        ((X.value i state).map (fun r => relativeRankRowReply (.inr (.inr r))) (word, ·))
        AnswerOk := by
  obtain ⟨B, bpos, lift⟩ := nativeCompactWalkRank_shared_ordinal_calls e F arithmetic context
    contextSpace init initSpace forward p rounds capacity N depth hN hdepth classify θ b precision k
    cap hcap unitScore numericCap numericCapSpace
  obtain ⟨D, dpos, base⟩ := OrdinalStack.sharedSystem_calls_of_base m p.walk capacity K N init
    initSpace arithmetic context contextSpace
  refine ⟨B, D, bpos, dpos, ?_⟩
  intro a X runs AnswerOk admit route waiting state word W request history i ask legal live room
  have ordinal := base a X runs (AnswerOk := fun r => AnswerOk (relativeRankRowReply r))
    admit route (ordinalHistory waiting a) state legal live
  have run := lift a word waiting request room ordinal
  exact run

/-- The selected-group scan executes on the compact rank using its replayed row.
The arithmetic meaning supplies the retention calls at the candidate ordinals. -/
theorem nativeCompactWalkRank_shared_group_calls :
    ∃ G D B : ℕ, 0 < D ∧ 0 < B ∧ ∀ (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ tag, X.kind r = some tag → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc tag).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc tag).start r, none) s t) →
      ∀ {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (relativeRankRowReply (.inr (.inr (X.value r s).1)))) →
      ∀ (request : TerminalFrame.OrdinalRequest) (group : KeptVisitInput)
        (waiting : List (compactRank).Frame) (keep : ℕ → Bool)
        (state : ℕ × VertexMemory) (word budget W : ℕ),
      let route : OrdinalStack.Request K := .inr (.inl (some request))
      let history := ordinalHistory waiting a
      let projected := (.inl (.inl (.ordinalGroup request)), none) ::
        OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
          context contextSpace history
      let charge := 2 * (OrdinalStack.encRequest K route).length + G * group.slack + D * budget
      let width := D * (X.W + 1)
      let result : OrdinalStack.Reply K := .inr (.inl (if group.validCandidate m p.walk capacity N
        then Proc.trueOrdinal keep group.ordinal else none))
      let ask := includePortRankRequest e (relativeRankOrdinalCall e route)
      (let ((_, input), _) := (ordinalStack).par ((route, history), a); input = some group) →
      charge + 1 ≤ width → B * (width + 1) + 2 * (encNat word).length + 1 ≤ W →
      X.Inv state → AnswerOk (relativeRankRowReply result) →
      (∀ i : Option ℕ, (i.elim True fun i =>
          i < descriptorCandidateCount m p.walk capacity N (groups group.budget)
            group.producingGroup) →
        let par := arithmetic.par ((keepProbe i, projected), a)
        X.Legal par ∧ X.need par ≤ budget ∧
          X.value par state = (.inl (.inr (.inr (i.elim false keep))), state)) →
      Calls (compactRank).body (compactRank).encFrame (encMotionState encVertexMemory) a W waiting
        (((ask, none), none), word, state) (B * charge)
        (relativeRankRowReply result, word, state) AnswerOk := by
  obtain ⟨G, D, dpos, scan⟩ := OrdinalStack.sharedSystem_group_calls m p.walk capacity K N
    init initSpace arithmetic context contextSpace
  obtain ⟨B, bpos, lift⟩ := nativeCompactWalkRank_shared_ordinal_calls e F arithmetic context
    contextSpace init initSpace forward p rounds capacity N depth hN hdepth classify θ b precision k
    cap hcap unitScore numericCap numericCapSpace
  refine ⟨G, D, B, dpos, bpos, ?_⟩
  intro a X runs AnswerOk admit request group waiting keep state word budget W route history
    projected charge width result ask recovered fits room live accepted children
  let Ok : OrdinalStack.Reply K → Prop := fun r => AnswerOk (relativeRankRowReply r)
  have run := scan a X runs (AnswerOk := Ok) admit request group history keep state budget
    recovered fits live accepted children
  exact lift a word waiting route room run

/-- A nonempty ordinal request of a compact walk selector scans the retained
candidates in the producing group selected by its walk trail. The arithmetic
meaning supplies the candidate probes on the selector's projected history. -/
theorem nativeCompactWalkRank_shared_selector_ordinal_calls :
    ∃ G D B : ℕ, 0 < D ∧ 0 < B ∧ ∀ (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ tag, X.kind r = some tag → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc tag).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc tag).start r, none) s t) →
      ∀ {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (relativeRankRowReply (.inr (.inr (X.value r s).1)))) →
      (∀ address : TerminalFrame.OrdinalRequest, ∀ frames : List arithmetic.Frame,
        context (arithmetic.par ((.inl (.inl (.ordinalGroup address)), frames), a)) =
          address.groupContext
            (context (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))) →
      Context.ScopeReplay p rounds N
        (fun frames a => context (arithmetic.par ((.inl (.inl (.row .enter)), frames), a)))
        (fun r => (.inl (.inl r), none)) →
      ∀ (request : WalkRequest K) (ready : State K)
        (score : ScoreTerminalTour.Request (WalkState K) (WalkIndex K))
        (selector adapter : (compactRank).Frame) (waiting : List (compactRank).Frame)
        (address : TerminalFrame.OrdinalRequest) {owner : Context m} {row : KeptVisitInput}
        (keep : ℕ → ℕ → Bool) (state : ℕ × VertexMemory) (word budget W : ℕ),
      let idle : OrdinalStack.Request K := .inr (.inl none)
      let older := selector :: adapter :: waiting
      let parentHistory := ordinalHistory (adapter :: waiting) a
      let parent := context ((ordinalStack).par ((idle, parentHistory), a)).2
      let history := ordinalHistory older a
      let probeHistory := (.inl (.inl (.ordinalGroup address)), none) ::
        OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic
          context contextSpace history
      let route : OrdinalStack.Request K := .inr (.inl (some address))
      let group := address.replay row
      let charge := 2 * (OrdinalStack.encRequest K route).length + G * group.slack + D * budget
      let width := D * (X.W + 1)
      let answer := TerminalFrame.ordinalRetentionReply m p.walk capacity N row
        (fun req i live => (i.elim false (keep (row.producingGroup - req.lag)), live))
        (some address) state
      let result : OrdinalStack.Reply K := .inr (.inl answer.1)
      let ask := includePortRankRequest e (relativeRankOrdinalCall e route)
      selector.1 = includePortRankRequest e (.inl (.inl (.inr (.inl request)))) →
      adapter.1 = includePortRankRequest e (.inl (.inl (walkTallyRequest e score))) →
      walkSelectionState request = some ready →
      TerminalFrame.replay p rounds N parent (ready.records.map SourceRecord.terminal) =
        some owner →
      (ready.selectionContext owner).query = some row → address.lag ≤ row.producingGroup →
      charge + 1 ≤ width → B * (width + 1) + 2 * (encNat word).length + 1 ≤ W →
      X.Inv state → AnswerOk (relativeRankRowReply result) →
      (∀ i : Option ℕ, (i.elim True fun i =>
          i < descriptorCandidateCount m p.walk capacity N (groups group.budget)
            group.producingGroup) →
        let par := arithmetic.par ((keepProbe i, probeHistory), a)
        X.Legal par ∧ X.need par ≤ budget ∧
          X.value par state = (.inl (.inr (.inr (i.elim false (keep group.producingGroup)))),
            state)) →
      Calls (compactRank).body (compactRank).encFrame (encMotionState encVertexMemory) a W older
        (((ask, none), none), word, state) (B * charge)
        (relativeRankRowReply result, word, state) AnswerOk := by
  obtain ⟨G, D, B, dpos, bpos, run⟩ := nativeCompactWalkRank_shared_group_calls e F arithmetic
    context contextSpace init initSpace forward p rounds capacity N depth hN hdepth classify θ b
    precision k cap hcap unitScore numericCap numericCapSpace
  refine ⟨G, D, B, dpos, bpos, ?_⟩
  intro a X runs AnswerOk admit activeGroup replay request ready score selector adapter waiting
    address owner row keep state word budget W idle older parentHistory parent history probeHistory
    route group
    charge width answer result ask tagged adapted selected recovered query lag fits room live good
    children
  obtain ⟨actual, found, clockEq, groupEq⟩ := ready.selectionContext_query query
  have input := nativeCompactWalkRank_shared_selector_group e F arithmetic context contextSpace
    init initSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace a request ready score selector adapter waiting address
    tagged adapted selected replay (activeGroup address) found (groupEq ▸ lag) recovered
  have sameGroup := TerminalFrame.OrdinalRequest.replay_congr address clockEq groupEq
  have inputEq : ((ordinalStack).par ((route, history), a)).1.2 = some group := by
    change ((ordinalStack).par ((route, history), a)).1.2 =
      some (address.replay actual.query) at input
    rw [← sameGroup] at input
    exact input
  have answerEq : answer = (if group.validCandidate m p.walk capacity N then
      Proc.trueOrdinal (keep group.producingGroup) group.ordinal else none, state) :=
    TerminalFrame.run_ordinalRetentionReply_some m p.walk capacity N row address state keep
      (fun r i live => (i.elim false (keep (row.producingGroup - r.lag)), live)) rfl
      (fun _ _ => rfl)
  unfold result at good ⊢
  rw [answerEq] at good ⊢
  exact run a X runs admit address group older (keep group.producingGroup) state word budget W
    inputEq fits room live good children

/-- A saved port-exposure request executes an ordinary shared arithmetic route
at the compact caller's row. The arithmetic meaning determines the digit and
the restoring run at that route. -/
theorem nativeCompactWalkRank_shared_exposure_operand_calls :
    ∃ B D : ℕ, 0 < B ∧ 0 < D ∧ ∀ (a : α) (X : arithmetic.Meaning a),
      (∀ r, X.Occurs r → ∀ tag, X.kind r = some tag → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc tag).RunsTo r (fun q => X.value (X.step r q))
          ((arithmetic.proc tag).start r, none) s t) →
      ∀ {AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop},
      (∀ r, X.Occurs r → ∀ s, X.Inv s →
        AnswerOk (relativeRankRowReply (.inr (.inr (X.value r s).1)))) →
      ∀ (source : RetainedScoreRequest) (waiting : List (compactRank).Frame)
        (state : ℕ × VertexMemory) (word W fuel ordinal bound charge : ℕ) (digit : Dig),
      let request : OrdinalStack.Request K := exposureRequest (retainedScoreRoute source)
      let history := OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace
        arithmetic context contextSpace (ordinalHistory waiting a)
      let ask := includePortRankRequest e (relativeRankOrdinalCall e request)
      RetainedPortBound capacity precision false ordinal bound charge source →
      X.Inv state → B * (D * (X.W + 1) + 1) + 2 * (encNat word).length + 1 ≤ W →
      (∀ r, request = .inr (.inr r) →
        let i := arithmetic.par ((r, history), a)
        X.Legal i ∧ B * (D * X.need i) ≤ fuel ∧ X.value i state = (.inr digit, state)) →
      Calls (compactRank).body (compactRank).encFrame (encMotionState encVertexMemory) a W waiting
        (((ask, none), none), word, state) fuel
        (relativeRankRowReply (.inr (.inr (.inr digit))), word, state) AnswerOk := by
  obtain ⟨B, D, bpos, dpos, run⟩ := nativeCompactWalkRank_shared_arithmetic_calls e F arithmetic
    context contextSpace init initSpace forward p rounds capacity N depth hN hdepth classify θ b
    precision k cap hcap unitScore numericCap numericCapSpace
  refine ⟨B, D, bpos, dpos, ?_⟩
  intro a X runs AnswerOk admit source waiting state word W fuel ordinal bound charge digit
    request history ask checked live width operands
  have branch : ∃ r : Route K, request = .inr (.inr r) := by
    cases source with
    | idle => exact ⟨.inl (.inr none), rfl⟩
    | retention _ => exact checked.elim
    | digit _ => exact checked.elim
    | exposure i r => exact ⟨exposureRoute i r, rfl⟩
  obtain ⟨r, chosen⟩ := branch
  obtain ⟨legal, budget, value⟩ := operands r chosen
  have read := run a X runs admit r waiting state word W legal live width
  rw [value] at read
  unfold ask
  rw [chosen]
  exact read.weaken_budget budget

/-- The neutral ordinal child of the native compact walk rank returns an absent
ordinal and preserves the word, cursor and catalyst. It makes no arithmetic call. -/
theorem nativeCompactWalkRank_shared_idleOrdinal_calls (a : α) (word cursor : ℕ)
    (memory : VertexMemory) (W : ℕ) :
    let T := compactRank
    let ask := includePortRankRequest e (relativeRankOrdinalCall e (K := K) (.inr (.inl none)))
    let reply : RoutedReply (WalkTallyTopReply K) k :=
      .inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl none)))))))
    let state := (word, cursor, memory)
    ∀ (waiting : List T.Frame) (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop),
      (T.encFrame (ask, none)).length ≤ W → (encMotionState encVertexMemory state).length ≤ W →
      AnswerOk reply →
      Calls T.body T.encFrame (encMotionState encVertexMemory) a W waiting
        (((ask, none), none), state) 0 (reply, state) AnswerOk := by
  intro T ask reply state waiting AnswerOk entry live accepted
  let ordinal : OrdinalStack.Request K := .inr (.inl none)
  have neutral (l : List (ordinalStack).Frame) :=
    OrdinalStack.sharedSystem_idle_leaf m p.walk capacity K N init initSpace arithmetic
      context contextSpace a l (cursor, memory)
  have baseLeaf (l : List (rowStack).Frame) :=
    RowOutputStack.system_base_leaf (e := e) ordinalStack numericCap numericCapSpace a ordinal l
      (cursor, memory) (neutral []).1
  refine nativeCompactWalkRank_idleOrdinal_calls e encVertexMemory F rowStack rowContext
    rowContextSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
    unitScore numericCap numericCapSpace a word cursor memory W (baseLeaf []).1 ?_
    waiting AnswerOk entry live accepted
  intro l
  exact (baseLeaf l).2.trans (neutral _).2

local notation "sharedLeafRows" =>
  nativeCompactWalkRank_leafRowHistory e encVertexMemory F rowStack rowContext rowContextSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace

/-- The arithmetic requests visible to a row controller entered through a compact port leaf. -/
noncomputable def nativeCompactWalkRank_sharedLeafHistory (waiting : List (compactRank).Frame)
    (a : α) : List arithmetic.Frame :=
  let ordinals := RowOutputStack.baseWaiting (e := e) ordinalStack numericCap numericCapSpace
    (sharedLeafRows waiting a)
  OrdinalStack.sharedWaiting m p.walk capacity K N init initSpace arithmetic context contextSpace
    ordinals

local notation "arithmeticHistory" =>
  nativeCompactWalkRank_sharedLeafHistory e F arithmetic context contextSpace init initSpace
    forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace

/-- Evaluate a compact port leaf with the shared ordinal and arithmetic controllers.
The row meaning gives its result at the address recovered from the compact stack. -/
theorem nativeCompactWalkRank_shared_portLeaf_calls :
    ∃ B : ℕ, 0 < B ∧ ∀ (a : α) (word : ℕ) {state : ℕ × VertexMemory}
      (waiting : List (compactRank).Frame) (leaf : PortLeafRequest) (regs : RowOutputRegisters e)
      (node : e.ScheduledNode) (X : arithmetic.Meaning a) (W : ℕ)
      (AnswerOk : RoutedReply (WalkTallyTopReply K) k → Prop),
      let route : Route K := rowOutputLeafRoute leaf.ordinal leaf.input regs.numeric.place
      let i := arithmetic.par ((route, arithmeticHistory waiting a), a)
      (∀ j, X.Occurs j → ∀ tag, X.kind j = some tag → ∀ s, X.Inv s → ∃ t,
        (arithmetic.proc tag).RunsTo j (fun q => X.value (X.step j q))
          ((arithmetic.proc tag).start j, none) s t) →
      (∀ j, X.Occurs j → ∀ s, X.Inv s →
        AnswerOk (relativeRankRowReply (.inr (.inr (X.value j s).1)))) →
      replayWalkPortRegisters e (cap a)
        (waiting.map fun f => (compactPortProtocol e cap hcap).representative f.1) = some regs →
      regs.numeric.node = some node → node.val.leaf? = some leaf.input →
      (leaf.signal.isSome → leaf.ordinal = regs.ordinal) → leaf.ordinal ≤ K →
      arithmetic.kind (rowOutputLeafRoute leaf.ordinal leaf.input 0) = arithmetic.kind route →
      X.Legal i → X.Inv state → B * (X.W + 1) + 2 * (encNat word).length + 1 ≤ W →
      Calls (compactRank).body (compactRank).encFrame (encMotionState encVertexMemory) a W waiting
        (((.inl (.inr leaf), none), none), word, state) (B * X.need i)
        ((X.value i state).map (fun r => relativeRankRowReply (.inr (.inr r))) (word, ·))
        AnswerOk := by
  obtain ⟨H, positive, lift⟩ := nativeCompactWalkRank_portLeaf_calls e encVertexMemory F rowStack
    rowContext rowContextSpace forward p rounds capacity N depth hN hdepth classify θ b precision k
    cap hcap unitScore numericCap numericCapSpace
  obtain ⟨D, read⟩ := RowOutputStack.system_baseArithmetic_calls (e := e) (m := m)
    (walk := p.walk) (capacity := capacity) (K := K) (N := N) init initSpace
    arithmetic context contextSpace numericCap numericCapSpace
  let R := 2 * Nat.card (rowStack).κ + 3
  let B := H * (R * (D + 1) + 1)
  refine ⟨B, Nat.mul_pos positive (Nat.succ_pos _), ?_⟩
  intro a word state waiting leaf regs node X W AnswerOk route i runs valid recovered selected
    leafInput ordinal inRange stableKind legal live width
  let inner := R * (D * (X.W + 1) + 1)
  have arithRoom : D * (X.W + 1) + 1 ≤ (D + 1) * (X.W + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have work : inner + 1 ≤ (R * (D + 1) + 1) * (X.W + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left R arithRoom) (Nat.succ_pos X.W)
  have room : H * (inner + 1) + 2 * (encNat word).length + 1 ≤ W := by
    have bound := Nat.mul_le_mul_left H work
    rw [← Nat.mul_assoc] at bound
    exact (Nat.add_le_add_right (Nat.add_le_add_right bound _) 1).trans width
  have actual := read a X runs (AnswerOk := fun r => AnswerOk (relativeRankRowReply r)) valid
    route (sharedLeafRows waiting a) state inner legal live le_rfl
  have kind : (withNativeRelativeWalkRank encVertexMemory e F rowStack rowContext rowContextSpace
      forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
      numericCap numericCapSpace).kind (portLeafRoute e leaf 0) =
      (withNativeRelativeWalkRank encVertexMemory e F rowStack rowContext rowContextSpace
        forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
        numericCap numericCapSpace).kind (portLeafRoute e leaf regs.numeric.place) := by
    apply nativeRelativeWalkRank_kind_portLeaf e encVertexMemory F rowStack rowContext
      rowContextSpace forward p rounds capacity N depth hN hdepth classify θ b precision k cap hcap
      unitScore numericCap numericCapSpace leaf 0 regs.numeric.place
    exact RowOutputStack.system_shared_kind_retention_congr (e := e) (m := m)
      (walk := p.walk) (capacity := capacity) (K := K) (N := N) init initSpace
      arithmetic context contextSpace numericCap numericCapSpace _ _ stableKind
  have lifted := lift a word waiting leaf regs node
    (fun q l => RowOutputStack.system_par_erase ordinalStack numericCap numericCapSpace q l a)
    (fun q l s => RowOutputStack.system_leaf_erase ordinalStack numericCap numericCapSpace q l a s)
    recovered selected leafInput ordinal inRange kind room (fun _ ok => ok) actual
  have budget : H * (R * (D * X.need i)) ≤ B * X.need i := by
    have h : R * D ≤ R * (D + 1) + 1 :=
      (Nat.mul_le_mul_left R (Nat.le_succ D)).trans (Nat.le_succ _)
    dsimp only [B]
    rw [← Nat.mul_assoc R, ← Nat.mul_assoc H]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left H h)
  exact lifted.weaken_budget budget

end SharedOrdinal

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
