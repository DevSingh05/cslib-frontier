/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.IdealScoredContour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Redirect

/-!
# The leaf readers of the scored trace stack

The scored trace stack of `IdealScoredContour` is built from two leaf readers: the lookup of the
forward terminal machine and the operand-digit reader of the contribution stack. Every layer above
them takes its kinds, controllers and parameters from the layer below unchanged, so replacing the
readers replaces only the leaves of the composed system: `scoredTraceWith_leafVariant` states that
the stack over any readers is a `ProcSystem.LeafVariant` of the stack over any other readers,
that is, the latter with its leaves replaced (`ProcSystem.withLeaf`). The layer lemmas are
`ForwardTerminal.system_leafVariant`, `ContributionStack.systemWithNativeOperands_leafVariant`,
`OrdinalStack.sharedSystem_leafVariant`, `RowOutputStack.system_leafVariant`,
`ScoreStack.system_leafVariant`, `withScoredTerminalEvaluator_leafVariant` and
`ProcSystem.LeafVariant.withRequestTrace`.

This is the form in which `ProcSystem.redirect_body_withLeaf` applies: the stack over the ideal
readers, whose leaves are not computable in small space, and the stack over readers that answer
selected requests by a self-call have the same controllers and frames.
-/

public section

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix Cslib.Probability Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
  Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal Matrix.FourthRootHierarchyParams
  Cslib.SignedDigitStream Cslib.StreamArithmetic NormalizedMoments Cslib.RowCompression
  SourceTour SourceTour.GuardedMotion.Stack SourceTour.GuardedMotion.Stack.ActiveTrail
  ContributionStack Turing.MultiTapeTM Cslib.Catalytic Cslib.Encoding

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

/-- The scored trace stack of `IdealScoredContour` with the given forward lookup and operand-digit
reader. -/
noncomputable abbrev scoredTraceWith {Spaced : Prop}
    (lookup : (Invocation concreteParams.m q.K × ℕ × VertexMemory) × α →
      Reply q.K × ℕ × VertexMemory)
    (hlookup : Spaced → ComputableInSpace lookup
      (encPair (encReadRegisters concreteParams.m q.K) enc)
      (encPair (encReply q.K) ContributionStack.encState)
      fun x => (encReadRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length)
    (readValue : (Parameters concreteParams.m q.K × ℕ × VertexMemory) × α →
      Dig × ℕ × VertexMemory)
    (hvalue : Spaced → ComputableInSpace readValue
      (encPair (encOperandRegisters concreteParams.m q.K) enc)
      (encPair encDig ContributionStack.encState)
      fun x => (encOperandRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length) :=
  ProcSystem.withRequestTrace
    (withScoredOrdinalEvaluator encVertexMemory e F tally
      (OrdinalStack.sharedSystem concreteParams.m p.walk
        concreteParams.K q.K q.N start startSpace
        (ContributionStack.systemWithNativeOperands
          (ForwardTerminal.system concreteParams.m p.walk concreteParams.K q.K q.N
            (q.c + 4 + q.margin) s.ηBits rounds p enc F widths hw hwidth init hinit depth hN hdepth
            henv hgroup hkind lookup hlookup)
          F p.walk concreteParams.K q.N rate p.walk s.ζBits
          q.margin q.c (q.c + 4 + q.margin) s.ηBits limit hlimit hlimitSize readValue hvalue)
        ContributionStack.Parameters.context
        (ContributionStack.Parameters.context_inSpace concreteParams.m q.K))
      (ContributionStack.Parameters.context ∘ Prod.snd)
      (sharedOrdinalContext_space ContributionStack.Parameters.context
        (ContributionStack.Parameters.context_inSpace concreteParams.m q.K))
      numericCap numericCapSpace place placeSpace forward p rounds concreteParams.K q.N depth hN
        hdepth classify θ bound q.precision)

local notation "traceOf" =>
  scoredTraceWith F (s := s) e p rounds widths hw hwidth init hinit depth hN hdepth henv
    hgroup hkind rate tally start startSpace numericCap numericCapSpace place placeSpace forward
    classify θ bound hlimit hlimitSize

/-- **Changing the leaf readers changes only the leaf.** The stack over any readers `lookup₁`
and `readValue₁` is the stack over the readers `lookup₀` and `readValue₀` with its leaves replaced
(`ProcSystem.LeafVariant`): the kinds, controllers and parameters of the two stacks agree. -/
theorem scoredTraceWith_leafVariant {Spaced₀ Spaced₁ : Prop}
    (lookup₀ lookup₁ : (Invocation concreteParams.m q.K × ℕ × VertexMemory) × α →
      Reply q.K × ℕ × VertexMemory)
    (hlookup₀ : Spaced₀ → ComputableInSpace lookup₀
      (encPair (encReadRegisters concreteParams.m q.K) enc)
      (encPair (encReply q.K) ContributionStack.encState)
      fun x => (encReadRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length)
    (hlookup₁ : Spaced₁ → ComputableInSpace lookup₁
      (encPair (encReadRegisters concreteParams.m q.K) enc)
      (encPair (encReply q.K) ContributionStack.encState)
      fun x => (encReadRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length)
    (readValue₀ readValue₁ : (Parameters concreteParams.m q.K × ℕ × VertexMemory) × α →
      Dig × ℕ × VertexMemory)
    (hvalue₀ : Spaced₀ → ComputableInSpace readValue₀
      (encPair (encOperandRegisters concreteParams.m q.K) enc)
      (encPair encDig ContributionStack.encState)
      fun x => (encOperandRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length)
    (hvalue₁ : Spaced₁ → ComputableInSpace readValue₁
      (encPair (encOperandRegisters concreteParams.m q.K) enc)
      (encPair encDig ContributionStack.encState)
      fun x => (encOperandRegisters concreteParams.m q.K x.1).length +
        Nat.log2 (enc x.2).length) :
    (traceOf lookup₁ hlookup₁ readValue₁ hvalue₁).LeafVariant
      (traceOf lookup₀ hlookup₀ readValue₀ hvalue₀) := by
  apply ProcSystem.LeafVariant.withRequestTrace
  apply withScoredTerminalEvaluator_leafVariant
  apply ScoreStack.system_leafVariant (htally := .refl _)
  apply RowOutputStack.system_leafVariant
  apply OrdinalStack.sharedSystem_leafVariant
  apply ContributionStack.systemWithNativeOperands_leafVariant
  apply ForwardTerminal.system_leafVariant

end Cslib.Complexity.PairedTimeLayerFamily
