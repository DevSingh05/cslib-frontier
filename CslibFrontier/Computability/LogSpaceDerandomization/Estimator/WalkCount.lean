/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedMotion
-- Reads the private `clampedStreams` of the retained score rows.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedHistory
-- Unfolds the marks of `walkGraph` to its root port selections.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkContour
-- Identifies the kept lookup `keptResolve` with the select of a retained lookup.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkReach

/-!
# Score buckets on the walk contour

The rank pass counts the sources of a score bucket on the walk contour. A mark of the contour is
a root port selection at a cursor, and the walk from it completes exactly when the port is
exposed at the cursor and the descriptor descent selected at that port reaches the target
(`walkGraph_reach_iff_resolvesOrigin`). So the scored walk tour counts sources by their start
ports, with no record guard.

## Main results

* `nativeWalkBucketCount_eq_card_of_ports`: if exposure at a port certifies a source, the lookup
  at an exposed port is the endpoint of its descent, the start port reads the source's digits,
  and every source of the bucket has exactly one exposed port reaching the target, the walk
  count is the bucket size.
* `nativeWalkRetainedBucketCount_eq_card`: with the finite exposure test
  `retainedPortExposure` at each port, the walk count of a retained row is the number of sources
  in a positive bucket.
* `nativeWalkDetectorBucketCount_eq_card`: the same for a detector's score row, whose start
  ports read the port score digits `scorePortDigit`.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
namespace ActiveTrail

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Turing.MultiTapeTM Matrix.FourthRootHierarchyParams ContributionStack
open Cslib.SignedDigitStream Cslib.StreamArithmetic Finset

/-- The number of scored marks of the walk contour at the sink of `cursor` whose start reads
the rounded word `word` at place `place`. -/
@[expose] def nativeWalkBucketCount {α : Type} {ea : α ↪ List Bool} {m K : ℕ}
    (F : PairedTimeLayerFamily ea) (a : α) (p : EstimatorParams) (rounds N : ℕ)
    (root : Context m) (capacity : ℕ) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (exposed : ℕ → Fin K → Bool) (motion : PairedRowMotion m K)
    (read : WalkState K → ℕ → ℕ → Dig) (cursor place word : ℕ) : ℕ :=
  let g := walkGraph p rounds N root capacity keep exposed motion F a
  let height := walkSinkHeight p rounds N root + (2 * (place + 5) + 2)
  ((ScoreTerminalTour.tour g place read).marks true height
    ((word, cursor), .motion (.node (.complete [])))).length

/-- The score digit of an exposed port: zero off the finite exposure test or at a hole, and
otherwise the scheduled digit of the row output at the port's ordinal. -/
@[expose] def scorePortDigit {ι : Type} (e : NumExpr RowOutputInput) (capacity : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision i place : ℕ) (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι) (numericNode : Option e.ScheduledNode := none) : Dig :=
  if retainedPortExposure capacity i c θ b precision x pos then
    (pos i).elim zeroDig fun _ => RowOutputStack.numericEntryDigit x pos capacity
      (compatibleCapacity capacity 1 0) ⟨numericNode, ⟨i, place⟩⟩
  else zeroDig

/-- At an exposed detector port with an endpoint, the port score digit is the canonical
unit-score digit of that endpoint. -/
theorem scorePortDigit_eq_unitScoreDigit {ι : Type} {m : ℕ} (τ : RowTaskData m) {detector : ℕ}
    (hscore : τ.kind = .score detector) (capacity b c ζBits rounds precision i : ℕ)
    (x : RetentionInputDigits ι) {pos : ℕ → Option ι} {y : ι}
    (pass : retainedPortExposure capacity i .score concreteParams.θ b precision x pos = true)
    (endpoint : pos i = some y) (place : ℕ) :
    let expr := τ.outputExpr (b + 3) c ζBits rounds
    let node := τ.unitScoreNode (b + 3) c ζBits rounds detector hscore
    scorePortDigit expr capacity .score concreteParams.θ b precision i place x pos (some node) =
      x.rowOutputDigits (unitRowExpr (b + 3) .score) pos capacity
        (compatibleCapacity capacity 1 0) (some y) place := by
  intro expr node
  simp only [scorePortDigit, pass, ite_true, endpoint, Option.elim_some,
    RowOutputStack.numericEntryDigit, RowOutputStack.entryNode, Option.getD_some, node,
    RowTaskData.unitScoreNode_val, RetentionInputDigits.rowOutputDigits]

section Ports

variable {m K : ℕ} (p : EstimatorParams) (rounds N : ℕ) (root : Context m) (capacity : ℕ)
  (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : ℕ → Fin K → Bool)
  (motion : PairedRowMotion m K) {α : Type} {e : α ↪ List Bool} (F : PairedTimeLayerFamily e)
  (input : α)

/-- The legal marked states of the walk contour that reach a sink are its root port selections
that reach it. -/
theorem walkGraph_marked_reach_iff (s y : ℕ) (k : WalkState K) :
    WalkLegal p rounds N root capacity F.dIn k ∧ True ∧
        (walkGraph p rounds N root capacity keep exposed motion F input).mark k = true ∧
        (walkGraph p rounds N root capacity keep exposed motion F input).Reach (s, k)
          (y, .node (.complete [])) ↔
      ∃ i, k = .node (.select (.start i)) ∧
        (walkGraph p rounds N root capacity keep exposed motion F input).Reach (s, k)
          (y, .node (.complete [])) := by
  constructor
  · rintro ⟨-, -, hmark, reaches⟩
    rcases k with ⟨_, _, _⟩ | ⟨i | _⟩ | _ | _ | _
    · cases hmark
    · exact ⟨i, rfl, reaches⟩
    all_goals cases hmark
  · rintro ⟨i, rfl, reaches⟩
    exact ⟨walkLegal_start p rounds N root capacity F.dIn i, trivial, rfl, reaches⟩

open Classical in
/-- **The walk contour counts a bucket by start ports.** Suppose that an exposed port certifies
a source, that at an exposed port the lookup `lookup` returns the target exactly when the
descent selected at that port reaches it, that an exposed port whose lookup returns the target
reads the digits of its source, and that every source of the bucket has exactly one exposed
port whose lookup returns the target. Then the scored walk tour counts the sources of the
bucket. -/
theorem nativeWalkBucketCount_eq_card_of_ports {I : Type}
    (read : WalkState K → ℕ → ℕ → Dig) (place word y : ℕ) (sources : Finset I)
    (cursor : I ↪ ℕ) (digits : I → ℕ → Dig) (lookup : ℕ → Fin K → Option ℕ) :
    (∀ x i, exposed x i = true → ∃ j ∈ sources, x = cursor j) →
    (∀ x i, exposed x i = true → (lookup x i = some y ↔
      ∃ o u v token,
        ResolvesOrigin F input p rounds N motion.left (keptResolve p N capacity keep)
          (root.withOrdinal i.val) x o u v token ∧
        TerminalFrame.completionEndpoint p rounds N (root.withOrdinal i.val) o.stack v =
          some y)) →
    (∀ j ∈ sources, ∀ i, exposed (cursor j) i = true → lookup (cursor j) i = some y →
      scoreWord (read (.node (.select (.start i))) (cursor j)) place =
        scoreWord (digits j) place) →
    (∀ j ∈ sources, scoreWord (digits j) place = word →
      ∃! i, exposed (cursor j) i = true ∧ lookup (cursor j) i = some y) →
    nativeWalkBucketCount F input p rounds N root capacity keep exposed motion read y place
        word =
      (sources.filter fun j => scoreWord (digits j) place = word).card := by
  intro hsource hlookup hread hunique
  let g := walkGraph p rounds N root capacity keep exposed motion F input
  have reach (x : ℕ) (i : Fin K) :
      g.Reach (x, .node (.select (.start i))) (y, .node (.complete [])) ↔
        exposed x i = true ∧ lookup x i = some y := by
    rw [walkGraph_reach_iff_resolvesOrigin]
    exact ⟨fun ⟨h, descent⟩ => ⟨h, (hlookup x i h).mpr descent⟩,
      fun ⟨h, found⟩ => ⟨h, (hlookup x i h).mp found⟩⟩
  let accepts (j : I) (k : WalkState K) :=
    ∃ i, k = .node (.select (.start i)) ∧ exposed (cursor j) i = true ∧
      lookup (cursor j) i = some y
  refine ScoreTerminalTour.marks_sourceBucket_length_of_starts g place read
    (walkGraph_sound p rounds N root capacity keep exposed motion F input)
    (walkLegal_complete_nil p rounds N root capacity F.dIn) trivial
    (walkGraph_sink_below p rounds N root capacity keep exposed motion F input y)
    sources accepts cursor digits (fun _ _ => True) ?_ (fun _ _ _ => trivial) ?_ ?_ true
  · intro s k
    rw [and_true, walkGraph_marked_reach_iff]
    constructor
    · rintro ⟨i, rfl, reaches⟩
      obtain ⟨h, found⟩ := (reach s i).mp reaches
      obtain ⟨j, member, rfl⟩ := hsource s i h
      exact ⟨j, member, rfl, i, rfl, h, found⟩
    · rintro ⟨j, -, rfl, i, rfl, h, found⟩
      exact ⟨i, rfl, (reach _ i).mpr ⟨h, found⟩⟩
  · rintro j k member ⟨i, rfl, h, found⟩
    exact hread j member i h found
  · intro j member hw
    obtain ⟨i, hi, unique⟩ := hunique j member hw
    refine ⟨_, ⟨i, rfl, hi⟩, ?_⟩
    rintro k ⟨i', rfl, hi'⟩
    rw [unique i' hi']

end Ports

end ActiveTrail
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Turing.MultiTapeTM Matrix.FourthRootHierarchyParams ContributionStack
open Cslib.SignedDigitStream Cslib.StreamArithmetic Finset
open SourceTour.GuardedMotion.Stack.ActiveTrail

variable {α : Type} {enc : α ↪ List Bool} {P N K : ℕ} [Fact P.Prime] [NeZero N]
  {F : PairedTimeLayerFamily enc} {a : α} {E : ℕ → Estimates P concreteParams}

section WalkLookup

variable (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
  (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
  (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
  (p : EstimatorParams) (b bound : ℕ) (hcover : ∀ m < bound, Q.CoversRowsAt m)
  (keep : Context concreteParams.m → ℕ → ℕ → ℕ → Bool)
  (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
  (motion : PairedRowMotion concreteParams.m K)
  (hleft : ∀ row x, (motion.left row x).map Prod.snd = lookup row x)
  (depth : ℕ∞) (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
  (hlookup : ∀ M ≤ bound, ∀ j < groups M,
    Q.PositionReadAgrees M (dyadicSlack (groups M) j) depth lookup)
  (hrows : ∀ (τ : RowTask P concreteParams) (σ : Environment P 3) (M port x y : ℕ)
    (hM : M ≤ bound), (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth →
    lookup ⟨.ofTask τ, M, ofEnv σ, port⟩ x = some y →
      ∃ z w : ZMod P, x = z.val ∧ y = w.val ∧
        let owner : Context concreteParams.m :=
          ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
        let X := descriptorCandidateRow Q p τ M (fun {k} hk => hcover k (hk.trans_le hM)) σ z
          (keep owner z.val)
        let n := compatibleCapacity concreteParams.K (groups M)
        (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
          (dyadicFloor p.η (groups M)) (clampRange b M) j) ∧
        X.pos n (groups M) port = some w)

include Q hP hbase b hcover hleft hroom hlookup hrows

open Classical in
/-- **The walk contour counts the sources in a positive bucket of a retained row.** The walk
tour of the row `τ` at budget `M` starts from the root ports, and the walk from a port tests
the finite exposure test `retainedPortExposure` of the access class `classify` at that port.
If every source with a nonzero score `read x` at the target `y` passes that test, and every
exposed start port with endpoint `y` reads the digits of its source's score, the tour finds
each source of a positive bucket exactly once. Reads through `T + 4` determine every bucket
through precision `T`. The ports of the walk must cover the capacity `cap`. -/
theorem nativeWalkRetainedBucketCount_eq_card
    (τ : RowTask P concreteParams) (M : ℕ) (hM : M ≤ bound)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth) (σ : Environment P 3)
    (y : ZMod P) (streams : ZMod P → RetentionInputDigits (ZMod P)) (precision T : ℕ)
    (classify : RowAccessClass) (read : ZMod P → ℕ → Dig)
    (readPort : WalkState K → ℕ → ℕ → Dig) (exposed : ℕ → Fin K → Bool)
    (hcapK : compatibleCapacity concreteParams.K 1 0 ≤ K) :
    let call (i : ℕ) : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, i⟩
    let owner (i : ℕ) : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall (call i))⟩
    let root := owner 0
    let n := compatibleCapacity concreteParams.K (groups M)
    let cap := compatibleCapacity concreteParams.K 1 0
    let X (x : ZMod P) := descriptorCandidateRow Q p τ M
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val)
    let pos (x : ZMod P) := (X x).pos n (groups M)
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    let terminals : Finset (ZMod P) := {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z}
    let U : ℝ := 2 ^ (b + 3)
    let state (x : ZMod P) := taskClampedState p (F.hierarchyBase concreteParams a) E M b τ σ x
    (∀ x ∈ sources, ∀ j < groups M, (X x).Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    (∀ x ∈ sources, ∀ i : Fin cap, lookup (call i.val) x.val = (pos x i.val).map ZMod.val) →
    (∀ read : ℕ → Dig,
      |U * streamVal (fun j => (read j).val) -
        U * streamPrefix (fun j => (read j).val) precision| ≤ concreteParams.θ / 10000) →
    (∀ x ∈ sources, ∀ z ν, U * streamVal (fun j => ((streams x).entry z ν j).val) =
      (state x).row z ν) →
    (∀ x ∈ sources, U * streamVal (fun j => ((streams x).oldDefault j).val) =
      (state x).defaultValue) →
    (∀ (s : ℕ) (i : Fin K), exposed s i = SourceTour.retainedPortExposure concreteParams.K
      i.val classify concreteParams.θ b precision (streams (s : ZMod P)) (pos (s : ZMod P))) →
    (∀ x ∈ sources, streamVal (fun j => (read x j).val) ≠ 0 → ∀ v r : ℝ,
      |(state x).row y 0 - v| ≤ concreteParams.θ / 10000 →
      |firstRank terminals concreteParams.K (state x).defaultValue (state x).row - r| ≤
        concreteParams.θ / 10000 →
      classify.Admits concreteParams.θ v r) →
    (∀ x ∈ sources, ∀ i : Fin K, exposed x.val i = true → pos x i.val = some y →
      ∀ j ≤ T + 4, readPort (.node (.select (.start i))) x.val j = read x j) →
    ∀ t ≤ T, ∀ word, 0 < word →
      nativeWalkBucketCount F a p concreteParams.k N root concreteParams.K keep exposed motion
          readPort y.val t word =
        (sources.filter fun x => scoreWord (read x) t = word).card := by
  intro call owner root n cap X pos sources terminals U state htests hpositions hprecision
    hrow hdefault hexposed hadmits hdigit
  let entry (x z : ZMod P) := U * streamPrefix (fun j => ((streams x).entry z 0 j).val) precision
  let rank (x : ZMod P) := U * streamPrefix
    (fun j => ((streams x).finalRankDigits (pos x) concreteParams.K cap j).val) precision
  have entryNear (x : ZMod P) (hx : x ∈ sources) :
      |(state x).row y 0 - entry x y| ≤ concreteParams.θ / 10000 := by
    rw [← hrow x hx y 0]
    exact hprecision _
  have rankNear (x : ZMod P) (hx : x ∈ sources) :
      |firstRank terminals concreteParams.K (state x).defaultValue (state x).row - rank x|
        ≤ concreteParams.θ / 10000 := by
    obtain ⟨listed, dz, normEntry, normDefault⟩ := clampedStreams Q p τ M b
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val) (streams x)
      (htests x hx) (hrow x hx) (hdefault x hx)
    have rankValue := ((streams x).finalRankDigits_spec (K := concreteParams.K)
      listed (NormalizedRow.rank_pos concreteParams) (by positivity) dz normEntry (hrow x hx)
      normDefault (hdefault x hx)).2
    rw [← rankValue]
    exact hprecision _
  have admits (x : ZMod P) (hx : x ∈ sources)
      (nonzero : streamVal (fun j => (read x j).val) ≠ 0) :
      classify.Admits concreteParams.θ (entry x y) (rank x) :=
    hadmits x hx nonzero _ _ (entryNear x hx) (rankNear x hx)
  intro t ht word hword
  let g := walkGraph p concreteParams.k N root concreteParams.K keep exposed motion F a
  let sink : WalkState K := .node (.complete [])
  -- The exposure test at a port is the finite test at that port.
  have exposure (x : ZMod P) (i : Fin K) :
      exposed x.val i = true ↔ i.val < cap ∧ ∃ w, pos x i.val = some w ∧
        classify.Admits concreteParams.θ (entry x w) (rank x) := by
    rw [hexposed, ZMod.natCast_zmod_val]
    exact SourceTour.retainedPortExposure_eq_true_iff concreteParams.K i.val classify
      concreteParams.θ_pos.le b precision _ _
  have ownerAt (i : ℕ) : root.withOrdinal i = owner i :=
    Context.withOrdinal_ofCall P p.roof (call 0) i
  -- A successful lookup at a port is the endpoint of the descent selected at that port.
  have descent {x : ℕ} {i : ℕ} {w : ℕ} (found : lookup (call i) x = some w) :
      ∃ o u v token, ResolvesOrigin F a p concreteParams.k N motion.left
          (keptResolve p N concreteParams.K keep) (root.withOrdinal i) x o u v token ∧
        TerminalFrame.completionEndpoint p concreteParams.k N (root.withOrdinal i) o.stack v =
          some w := by
    rw [ownerAt]
    exact exists_resolvesOrigin_of_retainedLookup Q hP hbase p b bound hcover keep lookup
      motion.left hleft depth hroom hlookup hrows τ σ M i hM hkind found
  have port (x : ZMod P) (hx : x ∈ sources) (i : Fin cap) {w : ZMod P}
      (hi : pos x i.val = some w) : lookup (call i.val) x.val = some w.val := by
    rw [hpositions x hx i, hi, Option.map_some]
  let cursor : ZMod P ↪ ℕ := ⟨ZMod.val, ZMod.val_injective P⟩
  let start (x : ZMod P) (i : Fin cap) (k : WalkState K) :=
    k = .node (.select (.start (Fin.castLE hcapK i)))
  refine marks_taskClamped_scoreBucket Q p τ (fun {m} hm => hcover m (hm.trans_le hM)) σ y
    (fun x => keep root x.val) b (fun x hx => htests x (mem_filter.mpr ⟨mem_univ _, hx⟩))
    g (walkGraph_sound p concreteParams.k N root concreteParams.K keep exposed motion F a)
    cursor start sink (walkLegal_complete_nil p concreteParams.k N root concreteParams.K F.dIn)
    trivial (walkGraph_sink_below p concreteParams.k N root concreteParams.K keep exposed motion
      F a y.val) read readPort t hword classify entry rank entryNear rankNear admits ?_ ?_ ?_
  · intro s k
    rw [walkGraph_marked_reach_iff]
    constructor
    · rintro ⟨i, rfl, reaches⟩
      obtain ⟨exposedAt, o, u, v, token, origin, endpoint⟩ :=
        (walkGraph_reach_iff_resolvesOrigin p concreteParams.k N root concreteParams.K keep
          exposed motion F a s y.val i).mp reaches
      have ⟨range, source⟩ := source_of_resolvesOrigin hP p concreteParams.k N motion.left
        (keptResolve p N concreteParams.K keep) τ M i.val σ p.roof (ownerAt i.val ▸ origin)
      let x : ZMod P := s
      have hx : x ∈ sources := mem_filter.mpr ⟨mem_univ _, source⟩
      have cursorEq : x.val = s := ZMod.val_natCast_of_lt range
      rw [← cursorEq] at exposedAt origin
      obtain ⟨inRange, w, hw, admitted⟩ := (exposure x i).mp exposedAt
      -- The descent of the retained lookup at the same port ends at the retained position.
      obtain ⟨o', u', v', token', origin', endpoint'⟩ :=
        descent (port x hx ⟨i.val, inRange⟩ hw)
      obtain ⟨rfl, -, rfl, -⟩ := ResolvesOrigin.unique F a p concreteParams.k N motion.left
        _ origin origin'
      obtain rfl : y = w := ZMod.val_injective P (Option.some.inj (endpoint.symm.trans endpoint'))
      exact ⟨x, hx, cursorEq.symm, ⟨i.val, inRange⟩,
        RowAccessClass.position_eq_some_iff.mpr ⟨hw, admitted⟩, rfl⟩
    · rintro ⟨x, hx, rfl, i, hi, rfl⟩
      obtain ⟨hpos, admitted⟩ := RowAccessClass.position_eq_some_iff.mp hi
      refine ⟨_, rfl, (walkGraph_reach_iff_resolvesOrigin p concreteParams.k N root
        concreteParams.K keep exposed motion F a x.val y.val _).mpr
          ⟨(exposure x _).mpr ⟨i.isLt, y, hpos, admitted⟩, ?_⟩⟩
      exact descent (port x hx i hpos)
  · intro x i _ _
    exact ⟨_, rfl, fun _ h => h⟩
  · rintro x i k hx hi rfl
    obtain ⟨hpos, admitted⟩ := RowAccessClass.position_eq_some_iff.mp hi
    have exposedAt := (exposure x (Fin.castLE hcapK i)).mpr ⟨i.isLt, y, hpos, admitted⟩
    exact scoreWord_congr fun j hj =>
      hdigit x hx _ exposedAt hpos j (hj.trans (Nat.add_le_add_right ht 4))

open Classical in
/-- **The walk contour counts the sources in a positive bucket of a detector's score row**, as
`nativeWalkRetainedBucketCount_eq_card` with the score test. The source stream is the detector
score of the final clamped row, and it represents the row estimate. An exposed start port reads
the port score digits `scorePortDigit` of its ordinal. -/
theorem nativeWalkDetectorBucketCount_eq_card
    (v : VecTask P) (detector M : ℕ) (hM : M ≤ bound)
    (hkind : ((10 + 6 * detector : ℕ) : ℕ∞) ≤ depth) (σ : Environment P 3) (y : ZMod P)
    (hopen : Open p.A M (v.score (HP := concreteParams) detector).rank
      v.scoreFrame.a v.scoreFrame.u)
    (hb : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ b) (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ j, (E j).Shaped)
    (streams : ZMod P → RetentionInputDigits (ZMod P)) (precision c ζBits T : ℕ)
    (readPort : WalkState K → ℕ → ℕ → Dig) (exposed : ℕ → Fin K → Bool)
    (hcapK : compatibleCapacity concreteParams.K 1 0 ≤ K) :
    let τ := v.score (HP := concreteParams) detector
    let task := RowTaskData.ofTask τ
    let expr := task.outputExpr (b + 3) c ζBits concreteParams.k
    let unit := task.unitScoreNode (b + 3) c ζBits concreteParams.k detector rfl
    let call (i : ℕ) : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, i⟩
    let owner (i : ℕ) : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall (call i))⟩
    let root := owner 0
    let n := compatibleCapacity concreteParams.K (groups M)
    let cap := compatibleCapacity concreteParams.K 1 0
    let X (x : ZMod P) := descriptorCandidateRow Q p τ M
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val)
    let pos (x : ZMod P) := (X x).pos n (groups M)
    let read (x : ZMod P) := (streams x).rowOutputDigits (unitRowExpr (b + 3) .score)
      (pos x) concreteParams.K cap (some y)
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    let U : ℝ := 2 ^ (b + 3)
    let state (x : ZMod P) := taskClampedState p (F.hierarchyBase concreteParams a) E M b τ σ x
    (∀ x ∈ sources, ∀ j < groups M, (X x).Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    (∀ x ∈ sources, ∀ i : Fin cap, lookup (call i.val) x.val = (pos x i.val).map ZMod.val) →
    (∀ read : ℕ → Dig,
      |U * streamVal (fun j => (read j).val) -
        U * streamPrefix (fun j => (read j).val) precision| ≤ concreteParams.θ / 10000) →
    (∀ x ∈ sources, ∀ z ν, U * streamVal (fun j => ((streams x).entry z ν j).val) =
      (state x).row z ν) →
    (∀ x ∈ sources, U * streamVal (fun j => ((streams x).oldDefault j).val) =
      (state x).defaultValue) →
    (∀ (s : ℕ) (i : Fin K), exposed s i = SourceTour.retainedPortExposure concreteParams.K
      i.val .score concreteParams.θ b precision (streams (s : ZMod P)) (pos (s : ZMod P))) →
    (∀ x ∈ sources, ∀ i : Fin K, exposed x.val i = true → ∀ j ≤ T + 4,
      readPort (.node (.select (.start i))) x.val j = scorePortDigit expr concreteParams.K
        .score concreteParams.θ b precision i.val j (streams x) (pos x) (some unit)) →
    (∀ x ∈ sources, streamVal (fun j => (read x j).val) =
      rowEst p (F.hierarchyBase concreteParams a) E M τ σ x y) ∧
    ∀ t ≤ T, ∀ word, 0 < word →
      nativeWalkBucketCount F a p concreteParams.k N root concreteParams.K keep exposed motion
          readPort y.val t word =
        (sources.filter fun x => scoreWord (read x) t = word).card := by
  intro τ task expr unit call owner root n cap X pos read sources U state htests hpositions
    hprecision hrow hdefault hexposed hdigit
  have readValue (x : ZMod P) (hx : x ∈ sources) :
      streamVal (fun j => (read x j).val) =
        rowEst p (F.hierarchyBase concreteParams a) E M τ σ x y := by
    obtain ⟨listed, dz, normEntry, normDefault⟩ := clampedStreams Q p τ M b
      (fun {j} hj => hcover j (hj.trans_le hM)) σ x (keep root x.val) (streams x)
      (htests x hx) (hrow x hx) (hdefault x hx)
    rw [rowEst_score_eq_clamped p _ E M b detector v σ x y hopen hb hζ0 hζ1 hE]
    exact (streams x).unitRowDigits_value b .score listed
      (NormalizedRow.rank_pos concreteParams) dz normEntry (hrow x hx)
      normDefault (hdefault x hx) y
  refine ⟨readValue, nativeWalkRetainedBucketCount_eq_card Q hP hbase p b bound hcover keep
    lookup motion hleft depth hroom hlookup hrows τ M hM hkind σ y streams precision T .score
    read readPort exposed hcapK htests hpositions hprecision hrow hdefault hexposed ?_ ?_⟩
  · intro x hx nonzero entry rank he hr
    exact detectorScore_admits _ p E M detector b v σ x y entry rank hb hζ0 hζ1 hE he hr
      (readValue x hx ▸ nonzero)
  · intro x hx i isExposed endpoint j hj
    have pass : SourceTour.retainedPortExposure concreteParams.K i.val .score concreteParams.θ b
        precision (streams x) (pos x) = true := by
      rw [hexposed, ZMod.natCast_zmod_val] at isExposed
      exact isExposed
    rw [hdigit x hx i isExposed j hj]
    exact scorePortDigit_eq_unitScoreDigit task rfl concreteParams.K b c ζBits concreteParams.k
      precision i.val (streams x) pass endpoint j

end WalkLookup

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
