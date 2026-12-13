/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.ListCapacity

/-!
# Uncapped reads at rows of non-correction kind

A delegated read into a row of non-correction kind returns the final candidate position
`Y.pos (compatibleCapacity K (groups M)) (groups M) port` of the candidate row `Y` that the
forward stack generates from its reads (`system_enterVisit_clamped_value`). The capped positions
`cappedPos` cut the same final positions at the source mask and at the capacity
`compatibleCapacity K 1 0` (`cappedPos_of_not_isCorrection`). Neither cut changes anything:

* past the capacity, the final list has no positions, because the retention tests keep fewer
  candidates than the capacity of the last group, which has slack one;
* off the source mask, no descriptor has an endpoint, since a descriptor's word must fit the
  source.

Both need the reads below the row's budget to agree with a port system that covers them.

## Main results

* `candidateRow_pos_eq_cappedPos`: at a row of non-correction kind, the uncapped final position
  is the capped position.
* `candidateRow_position_eq_cappedPositionRead`: the same on the stored call and natural-number
  cursor, as the forward stack reads it; at clock zero both are absent.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Matrix.FourthRootHierarchyParams

noncomputable section

variable {α : Type} {enc : α ↪ List Bool} {P N : ℕ} [Fact P.Prime] [NeZero N]
  {F : PairedTimeLayerFamily enc} {a : α} {E : ℕ → Estimates P concreteParams}

/-- The final positions of the generated candidate row are those of the port system's candidate
row `descriptorCandidateRow` with the retention bits `digitStreamKeep` of the row. -/
private theorem candidateRow_pos_eq_descriptor
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) {ζBits ηBits c margin : ℕ} {τ : RowTask P concreteParams} {M : ℕ}
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (σ : Environment P 3) (x : ZMod P) :
    let X := encodedCandidateRow F a N p τ M σ x read.position fun _ _ => false
    let Y := ClampedRowDigits.candidateRow X concreteParams.K (c + 4 + margin) ηBits M
      (read.incrementDigits F a p τ N M ζBits c margin σ x)
    let owner : Context concreteParams.m :=
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩
    let n := compatibleCapacity concreteParams.K (groups M)
    Y.pos n (groups M) = (descriptorCandidateRow Q p τ M hcover σ x
      (digitStreamKeep Q p read ζBits ηBits c margin owner x.val)).pos n (groups M) := by
  intro X Y owner n
  have agree (j : ℕ) (hj : j < groups M) := (hread j hj).position
  have hkeep : Y.keep = encodedKeep F a N P p read ζBits ηBits c margin owner x.val :=
    (encodedKeep_ofTask F a N P p read ζBits ηBits c margin P p.roof τ σ
      (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩).query x).symm
  have hY : Y = encodedCandidateRow F a N p τ M σ x read.position Y.keep :=
    ClampedRowDigits.candidateRow_eq X _ _ _ M _
  have hdigit : digitStreamKeep Q p read ζBits ηBits c margin owner x.val =
      encodedKeep F a N P p read ζBits ηBits c margin owner x.val :=
    digitStreamKeep_eq_encodedKeep Q hP hbase p read ζBits ηBits c margin owner x.val
      (fun _ hr => by cases hr; exact fun _ hk => hcover hk) (fun _ hr => by cases hr; exact agree)
  rw [hY, hkeep, ← hdigit]
  exact congrFun (descriptorCandidateRow_pos_eq_encoded Q hP hbase p τ hcover σ x read.position
    _ agree n).symm (groups M)

/-- **At a row of non-correction kind, the uncapped final position is the capped position.**
Let `Y` be the candidate row that the forward stack generates from the reads at budget `M`:
the encoded candidates with the generated retention bits. If the reads below `M` agree with a
port system covering below `M`, then its final position at every port is `cappedPos`. -/
theorem candidateRow_pos_eq_cappedPos (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) {ζBits ηBits c margin : ℕ} (precision K : ℕ)
    {τ : RowTask P concreteParams} (hcorr : τ.kind.isCorrection = false) {M : ℕ}
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (σ : Environment P 3) (x : ZMod P) (port : Fin N) :
    let X := encodedCandidateRow F a N p τ M σ x read.position fun _ _ => false
    let Y := ClampedRowDigits.candidateRow X concreteParams.K (c + 4 + margin) ηBits M
      (read.incrementDigits F a p τ N M ζBits c margin σ x)
    Y.pos (compatibleCapacity concreteParams.K (groups M)) (groups M) port.val =
      cappedPos F a N p ζBits ηBits c margin precision K read τ M σ x port := by
  intro X Y
  let n := compatibleCapacity concreteParams.K (groups M)
  let owner : Context concreteParams.m :=
    ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩
  have hkeep : Y.keep = encodedKeep F a N P p read ζBits ηBits c margin owner x.val :=
    (encodedKeep_ofTask F a N P p read ζBits ηBits c margin P p.roof τ σ
      (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩).query x).symm
  have hY : Y = encodedCandidateRow F a N p τ M σ x read.position Y.keep :=
    ClampedRowDigits.candidateRow_eq X _ _ _ M _
  -- The final positions are those of the port system's candidate row with the same bits.
  let D := descriptorCandidateRow Q p τ M hcover σ x
    (digitStreamKeep Q p read ζBits ηBits c margin owner x.val)
  have hD : Y.pos n (groups M) = D.pos n (groups M) :=
    candidateRow_pos_eq_descriptor Q hP hbase p hcover read hread σ x
  have hencoded : Y.pos n (groups M) =
      encodedPos F a N p ζBits ηBits c margin read τ M σ x := by
    rw [hY, hkeep]
    rfl
  rw [cappedPos_of_not_isCorrection hcorr, ← hencoded]
  split_ifs with hcut
  · rfl
  rw [hD]
  by_cases hx : τ.frame.X (copyBase P concreteParams) σ x
  · -- Port cut: the final list has no position from the capacity of the last group on.
    have hport : compatibleCapacity concreteParams.K 1 0 ≤ port.val := by
      by_contra hlt
      exact hcut ⟨hx, Nat.lt_of_not_le hlt⟩
    have htests := descriptorCandidateRow_digitStreamKeep_tests Q hP hbase p τ P p.roof 0 σ x
      hcover hc hline hb hζ hη hE read hread
    have hlast : groups M - 1 + 1 = groups M := Nat.sub_add_cancel (Nat.succ_pos _)
    have hcap : n (groups M - 1) = compatibleCapacity concreteParams.K 1 0 := by
      change compatibleCapacity concreteParams.K (Nat.log 2 M + 1) (Nat.log 2 M + 1 - 1) =
        compatibleCapacity concreteParams.K 1 0
      rw [Nat.add_sub_cancel, compatibleCapacity, compatibleCapacity, dyadicSlack_last,
        dyadicSlack_last]
    rw [← hlast]
    exact D.pos_succ_eq_none_of_le n
      (fun j => by change 0 < (concreteParams.K + 1) * 2 ^ _; positivity)
      (fun j => by unfold clampRange; positivity)
      (fun i hi => htests i (Nat.lt_of_le_of_lt hi (Nat.sub_lt (Nat.succ_pos _) one_pos)))
      (hcap.trans_le hport)
  · -- Source cut: no descriptor word fits a source outside the mask.
    refine D.pos_eq_none_of_term n (fun j e => ?_) _ _
    change (Desc.ofNat concreteParams.m N _ e).pos Q p τ M _ σ x = none
    unfold Desc.pos
    exact ite_eq_right fun h => hx h.2.1

/-- **The forward stack's uncapped read at a row of non-correction kind is the capped read.**
The final position that the forward stack returns for a stored canonical call, as a natural
number, is `cappedPositionRead` of the reads, when the reads below the clock agree with a port
system covering below it. At clock zero both are absent: the forward stack returns none, and no
descriptor is admissible, since it would call a table at a smaller clock. -/
theorem candidateRow_position_eq_cappedPositionRead
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) {ζBits ηBits c margin : ℕ} (precision K : ℕ)
    {τ : RowTask P concreteParams} (hcorr : τ.kind.isCorrection = false) {M : ℕ}
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (σ : Environment P 3) (x : ZMod P) (port : Fin N) :
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port.val⟩
    let X := encodedCandidateRow F a N p τ M σ x read.position fun _ _ => false
    let Y := ClampedRowDigits.candidateRow X concreteParams.K (c + 4 + margin) ηBits M
      (read.incrementDigits F a p τ N M ζBits c margin σ x)
    (if call.clock = 0 then none else
        Y.pos (compatibleCapacity concreteParams.K (groups call.clock)) (groups call.clock)
          call.port).map ZMod.val =
      cappedPositionRead (P := P) F a N p ζBits ηBits c margin precision K read call x.val := by
  intro call X Y
  have hagree := candidateRow_pos_eq_cappedPos Q hP hbase p precision K hcorr hcover hc hline hb
    hζ hη hE read hread σ x port
  rw [cappedPositionRead_ofTask, ← hagree]
  change (if M = 0 then none else _).map ZMod.val = _
  split_ifs with hM
  · subst hM
    rw [candidateRow_pos_eq_descriptor Q hP hbase p hcover read hread σ x,
      CandidateRow.pos_eq_none_of_term _ _ (fun j e => ?_)]
    change (Desc.ofNat concreteParams.m N _ e).pos Q p τ 0 _ σ x = none
    unfold Desc.pos
    exact ite_eq_right fun h => absurd h.1.budget_add_slack_le
      (Nat.not_le_of_lt (Nat.lt_add_left _ (dyadicSlack_pos _ _)))
  · rfl

end

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
