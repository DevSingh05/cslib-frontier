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
  · by_cases h : n = 0 <;> simp [portLeafRoute, relativeRankOrdinalCall, walkTallyOrdinalCall,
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
  | .inr (.inl r) => .inr (.inl ⟨r.place, r.scope.map map⟩)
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

private theorem compactPortProtocol_emit_ordinal (ordinal : OrdinalStack.Request K)
    (child : Ranked) :
    (compactPortProtocol e roof roofSpace).emit
      (includePortRankRequest e (relativeRankOrdinalCall e ordinal), child) =
      includePortRankRequest e child := by
  change packEvent e (encodePortChild e
    (unpackEvent e (includePortRankRequest e (relativeRankOrdinalCall e ordinal)), child)) = _
  rw [unpackEvent_ordinary]
  rfl

/-- The arithmetic descendants of an ordinal scan begin with their ordinary request
on the compact rank stack. The suspended ordinal controller retains its local state. -/
theorem compactPortEvaluator_ordinal_step {Par Reply State : Type} {ep : Par ↪ List Bool}
    {eb : Reply ↪ List Bool} {es : State ↪ List Bool}
    (P : ProcSystem ea ep encRanked eb es) (fallback : Reply) (a : α)
    (ordinal : OrdinalStack.Request K)
    (waiting : List (compactPortEvaluator e roof roofSpace P fallback).Frame)
    (saved : Option (Σ k, (P.proc k).Z)) (answer : Option Reply) (state : State) :
    let T := compactPortEvaluator e roof roofSpace P fallback
    let q := relativeRankOrdinalCall e ordinal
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
  exact Prod.ext (compactPortProtocol_emit_ordinal e roof roofSpace ordinal f.1) rfl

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
def withNativeCompactWalkRank (unitScore : Option e.ScheduledNode) (numericCap : α → ℕ)
    (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2) :=
  let ranked := withNativeRelativeWalkRank ec e F row replayRow hcontext forward
    p rounds capacity N depth hN hdepth classify θ b precision k cap hcap unitScore
    numericCap numericCapSpace
  compactPortEvaluator e cap hcap ranked (.inl zeroDig)


/-- The guarded detector prefix can call both native rank passes with the compact
ordinary port routes. It reuses the same row context and rank-entry protocol. -/
def withNativeCompactWalkDetectors (scale : ℕ) (unitScore : Option e.ScheduledNode)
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

end SharedOrdinal

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

end
