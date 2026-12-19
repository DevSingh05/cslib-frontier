/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHidingPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Transport
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Commitment-Hiding Reduction for Commit-and-Prove IHAT Unlinkability

Certifies `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkHideDist`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`) by
reusing `MultiHidingPolyTime.lean`:

* `ihatWordKeyGen`, `ihatWordCommit`, `isPPTOn_ihatWordCommit`:
  `MultiHidingPolyTime`-compatible word commitment sampler for `cfg.com.toCommitmentScheme`.
* `ihatUnlinkHideHandlerWord`, `ihatUnlinkHideProgWord`, `isOraclePPT_ihatUnlinkHideProgWord`,
  `isQueryBounded_ihatUnlinkHideProgWord`: adaptive `WordMultiCommitAdversary`.
* `ihatUnlinkHideDistWord`, `isPPT_ihatUnlinkHideDistWord`: single-slot hiding reduction reusing
  `Commitment.slotHidingReductionWord` and `Commitment.isPPT_slotHidingReductionWord`.
* `eval_multiCommitWordGame_ihatUnlinkHideProgWord_eq`,
  `eval_hidingExperiment_ihatUnlinkHideDist_eq_typed`, and
  `advantage_hidingGame_ihatUnlinkHideDistWord_eq`: exact law and dyadic-scaled advantage
  equalities against `ihatUnlinkHideProg` and `ihatUnlinkHideDist`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section HideReduction

/-- Setup key sampler for `Com.toCommitmentScheme`, pairing unary `n` with `ck ← Com.keyGen n`. -/
def ihatWordKeyGen (Com : Unlinkability.WordOpeningCommitment) (n : ℕ) :
    ProbComp (ℕ × List Bool) :=
  (n, ·) <$> Com.keyGen n

/-- `ihatWordKeyGen` evaluates to `Com.keyDist`. -/
@[simp]
theorem eval_ihatWordKeyGen (Com : Unlinkability.WordOpeningCommitment) (n : ℕ) :
    ProbComp.eval (ihatWordKeyGen Com n) = Com.keyDist n :=
  ProbComp.eval_map _ _

/-- Word-level commitment sampler for `Com.toCommitmentScheme`, decoding `ckWord` as `(k₁, k₂)`
and running `Com.openSample k₁` + `Com.eval k₁ k₂ m r`. -/
def ihatWordCommit (Com : Unlinkability.WordOpeningCommitment) (_ : ℕ)
    (ckWord m : List Bool) : ProbComp (List Bool × List Bool) :=
  let k := (Decoder.pair Decoder.unary Decoder.bits).decode ckWord
  (fun r => (Com.eval k.1 k.2 m r, r)) <$> Com.openSample k.1

/-- `ihatWordCommit` matches `Com.toCommitmentScheme.commitDist` on every encoded key. -/
private theorem eval_ihatWordCommit_eq (Com : Unlinkability.WordOpeningCommitment)
    (n : ℕ) (k : ℕ × List Bool) (m : List Bool) :
    ProbComp.eval (ihatWordCommit Com n (Com.toCommitmentScheme.encodeKey k) m) =
      Com.toCommitmentScheme.commitDist n k m := by
  simp only [ihatWordCommit, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc, ProbComp.eval_map]

/-- Uniform strict-PPT certificate for `ihatWordCommit`. -/
@[program_certificate]
theorem isPPTOn_ihatWordCommit (Com : Unlinkability.WordOpeningCommitment) :
    IsPPTOn Commitment.encWordCommitInput (encProd encBits encBits)
      (fun p => ihatWordCommit Com p.1 p.2.1 p.2.2) := by
  have hk : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (Decoder.pair Decoder.unary Decoder.bits).decode p.2.1)
      Commitment.encWordCommitInput (encProd encUnary encBits) := by realize_ppt
  have hopen : IsPPTOn Commitment.encWordCommitInput encBits
      (fun p => Com.openSample ((Decoder.pair Decoder.unary Decoder.bits).decode p.2.1).1) :=
    Com.openSample_ppt.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp hk)
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        let k := (Decoder.pair Decoder.unary Decoder.bits).decode p.1.2.1
        (Com.eval k.1 k.2 p.1.2.2 p.2, p.2))
      (encProd Commitment.encWordCommitInput encBits) (encProd encBits encBits) := by realize_ppt
  exact hopen.map_with (right := encProd encBits encBits) hpost

/-- Per-query word-level handler for `ihatUnlinkHideProgWord`. Each `.issueStart` forwards
`(encIhatComMsg m, encIhatComMsg (dummyMsg n))` to the multi-commitment oracle and truncates the
returned commitment digest to `comBound n (ck.length + max m₀.length m₁.length)`. -/
def ihatUnlinkHideHandlerWord (cfg : WordIhatConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (n : ℕ) (ck : List Bool) (b : Bool) :
    Unit × List Bool → IhatUnlinkSimState wordIhatCarriers →
      FunctionOracleComp Unit (List Bool × IhatUnlinkSimState wordIhatCarriers) :=
  ihatUnlinkSimStepWord cfg n ck b
    (ProbOracleComp.sample (cfg.nfKeyGen n))
    (fun m =>
      let m0 := encIhatComMsg m
      let m1 := encIhatComMsg (dummyMsg n)
      let cap := comBound n (ck.length + max m0.length m1.length)
      (0, ·) <$> (List.take cap <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))))
    (fun _ s => ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))
    (fun _ k arg => pure (cfg.deriveNf n k arg.ctxRed arg.showIndex))
    (fun _ s _ => some <$>
      ProbOracleComp.sample (cfg.redeemSys.simulate n ck (encIhatRedeemStmt s)))

/-- Adaptive word-level multi-commitment adversary certifying `ihatUnlinkHideProg`. -/
noncomputable def ihatUnlinkHideProgWord (cfg : WordIhatConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (A : WordIhatUnlinkAdversary) : Commitment.WordMultiCommitAdversary := fun n ckWord => do
  let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode ckWord).2
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let res ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ihatUnlinkHideHandlerWord cfg comBound dummyMsg n ck b))
      (A n ck)).run ⟨[], [], [], []⟩
  return decide (res.1 = b)

/-- Single-slot word-level commitment-hiding reduction certifying `ihatUnlinkHideDist`,
instantiated directly from `Commitment.slotHidingReductionWord`. -/
noncomputable def ihatUnlinkHideDistWord (cfg : WordIhatConfig) (Q : ℕ → ℕ)
    (k : ℕ) (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    Encryption.WordAdversary :=
  Commitment.slotHidingReductionWord (ihatWordCommit cfg.com) Q k Control machine c d

/-- Uniform strict-PPT certificate for `ihatUnlinkHideDistWord`. -/
theorem isPPT_ihatUnlinkHideDistWord (cfg : WordIhatConfig)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    (k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    (ihatUnlinkHideDistWord cfg Q k Control machine c d).IsPPT :=
  Commitment.isPPT_slotHidingReductionWord (isPPTOn_ihatWordCommit cfg.com) hQ k Control
    machine c d

/-- `ihatUnlinkHideProgWord` preserves any query budget `Q` on `A n key.2`. -/
theorem isQueryBounded_ihatUnlinkHideProgWord (cfg : WordIhatConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    {n Q : ℕ} {key : ℕ × List Bool} (hQ : (A n key.2).IsQueryBounded Q) :
    (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
      (cfg.com.toCommitmentScheme.encodeKey key)).IsQueryBounded Q := by
  simp only [ihatUnlinkHideProgWord, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc]
  rw [← Nat.zero_add Q]
  refine (ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform Bool)).bind fun b => ?_
  have hstep : ∀ req st,
      (ihatUnlinkHideHandlerWord cfg comBound dummyMsg n key.2 b req st).IsQueryBounded 1 :=
    fun req st => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (IhatUnlink.ihatUnlinkSimStep_isQueryBounded (cfg.toTyped n key.2) b
        (k₁ := 0) (k₂ := 1) (k₃ := 0) (k₄ := 0) (k₅ := 0)
        (ProbOracleComp.IsQueryBounded.sample _)
        (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)))
        (fun _ _ => ProbOracleComp.IsQueryBounded.sample _)
        (fun _ _ _ => OracleComp.IsCostBounded.pure _ 0)
        (fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.sample _)) (by omega) (by omega) _ st)
  exact ((ProbOracleComp.IsCostBounded.run_interpret hstep hQ ⟨[], [], [], []⟩).bind
    (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkHideProgWord`. -/
theorem isOraclePPT_ihatUnlinkHideProgWord (cfg : WordIhatConfig)
    {comBound : ℕ → ℕ → ℕ}
    (hcom : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hcomMono : ∀ n L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkHideProgWord cfg comBound dummyMsg A) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := cfg.nfKeyGen_ppt.length_le
  let encC := encProd (encProd encUnary encBits) encBool
  let encIn := encProd encC encIhatComMsg
  let nfCap (c : (ℕ × List Bool) × Bool) (_ : List Bool) : ℕ := cnf * (c.1.1 + 1) ^ dnf
  let comCap (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    comBound c.1.1 (c.1.2.length + max
      (2 * nfCap c w + 1 + (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode w)).length)
      (encIhatComMsg (dummyMsg c.1.1)).length)
  have hm0 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => encIhatComMsg p.2)
      encIn encBits := (ComputableInPolyTime.snd encC encIhatComMsg).encoding_comp
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.1)
      encIn encUnary := by realize_ppt
  have hm1 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
        encIhatComMsg (dummyMsg p.1.1.1)) encIn encBits := (hdummy.comp hn).encoding_comp
  have hdoCommit : IsOraclePPTOn encIn (encProd encNat encBits)
      (fun p =>
        let m0 := encIhatComMsg p.2
        let m1 := encIhatComMsg (dummyMsg p.1.1.1)
        let cap := comBound p.1.1.1 (p.1.1.2.length + max m0.length m1.length)
        (0, ·) <$>
          (List.take cap <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1)))) := by
    have hckL : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.2.length)
        encIn encUnary := by realize_ppt
    have hcap := hcom.comp (hn.prod
      (hckL.unary_add' ((ComputableInPolyTime.length_bits_comp hm0).unary_max'
        (ComputableInPolyTime.length_bits_comp hm1))))
    exact (IsOraclePPTOn.query_take () (hm0.prod hm1).encoding_comp hcap).map
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.id' (encIn := encBits)))
  have hcomCap : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List Bool => comCap p.1 p.2)
      (encProd encC encBits) encUnary := by
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × List Bool => p.1.1.1)
        (encProd encC encBits) encUnary := by realize_ppt
    have hckL : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × List Bool => p.1.1.2.length)
        (encProd encC encBits) encUnary := by realize_ppt
    have hdmL := ComputableInPolyTime.length_bits_comp (hdummy.comp hn).encoding_comp
    have hleft : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × List Bool =>
          2 * nfCap p.1 p.2 + 1 + (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode p.2)).length)
        (encProd encC encBits) encUnary := by dsimp only [nfCap]; fun_prop
    exact hcom.comp (hn.prod (hckL.unary_add' (hleft.unary_max' hdmL)))
  have hloop := isOraclePPTOn_ihatUnlinkGameLoopWord cfg
    (sampleKey := fun c => ProbOracleComp.sample (cfg.nfKeyGen c.1.1))
    (doCommit := fun c m =>
      let m0 := encIhatComMsg m
      let m1 := encIhatComMsg (dummyMsg c.1.1)
      let cap := comBound c.1.1 (c.1.2.length + max m0.length m1.length)
      (0, ·) <$>
        (List.take cap <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))))
    (doIssueProve := fun c _ s =>
      ProbOracleComp.sample (cfg.issueSys.simulate c.1.1 c.1.2 (encIhatIssueStmt s)))
    (doDerive := fun c _ k arg => pure (cfg.deriveNf c.1.1 k arg.ctxRed arg.showIndex))
    (doRedeemProve := fun c _ s _ =>
      some <$> ProbOracleComp.sample (cfg.redeemSys.simulate c.1.1 c.1.2 (encIhatRedeemStmt s)))
    (nfCap := nfCap) (cidCap := fun _ _ => 0) (comCap := comCap)
    (by realize_ppt : IsPPTOn encC encBits (fun c => cfg.nfKeyGen c.1.1)).isOraclePPTOn
    hdoCommit
    (by realize_ppt : IsPPTOn (encProd encC (encProd encNat encIhatIssueStmt)) encBits
      (fun p => cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))).isOraclePPTOn
    (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
        cfg.deriveNf p.1.1.1 p.2.2.1 p.2.2.2.ctxRed p.2.2.2.showIndex)
      (encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))) encBits).isOraclePPTOn
    (((by realize_ppt : IsPPTOn
        (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux))) encBits
        (fun p => cfg.redeemSys.simulate p.1.1.1 p.1.1.2
          (encIhatRedeemStmt p.2.2.1))).isOraclePPTOn).map
      (ComputableInPolyTime.optionSome encBits))
    (by dsimp only [nfCap]; fun_prop) (by fun_prop) hcomCap
    (fun c _ nfKey hnf => by
      rw [ProbOracleComp.support_sample] at hnf
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using
        hnfLen c.1.1 nfKey hnf)
    (fun c w m hm cidc hcidc => by
      simp only [OracleComp.mem_supportWith_map_iff] at hcidc
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hcidc
      refine ⟨by simp [encNat], (List.length_take_le _ _).trans ?_⟩
      exact hcomMono c.1.1 _ _
        (Nat.add_le_add_left (max_le_max_right (encIhatComMsg (dummyMsg c.1.1)).length hm) _))
    hA
  refine (hloop.preprocess (by realize_ppt : ComputableInPolyTime
    (fun p : ℕ × List Bool => (p.1, ((Decoder.pair Decoder.unary Decoder.bits).decode p.2).2))
    (encProd encUnary encBits) (encProd encUnary encBits))).of_eq fun _ => rfl

/-- Unified `sel`-indexed hybrid simulation bridging `ihatUnlinkHideProgWord` and
`ihatUnlinkHideProg` at fixed `(n, ck)` for any slot selector `sel : ℕ → Bool`. -/
private theorem eval_ihatUnlinkHideProgWord_sel_eq
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (sel : ℕ → Bool)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck
              (if sel i then Cslib.Encoding.dropDelimited req.2
               else Cslib.Encoding.undelimit req.2) r, i + 1))
        (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
          (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0).map Prod.fst =
      (ProbOracleComp.runWith
        (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck (encIhatComMsg (if sel i then p.msg₁ else p.msg₀)) r, i + 1))
        (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst := by
  simp only [ihatUnlinkHideProgWord, ihatUnlinkHideProg,
    Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc]
  refine runWith_ihatUnlinkSimStepWord_eq_fixedNf cfg nfLen A n ck _ _ _ _ _ _ _ _ _ _ _ _ 0
    (fun ctxIss idx => ?_) (fun _ _ nfKey _ params showIndex _ idx _ => ?_)
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem, encProd_apply,
      encBits_apply, Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append, pmf_norm, Prod.map_apply, id_eq]
    refine congrArg (PMF.bind _) (funext fun nfKey =>
      Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_)
    have hselMsg :
        (if sel idx then encIhatComMsg (dummyMsg n) else encIhatComMsg ⟨nfKey, ctxIss⟩) =
        encIhatComMsg (if sel idx then dummyMsg n else ⟨nfKey, ctxIss⟩) := by
      cases sel idx <;> rfl
    have hmax : (if sel idx then encIhatComMsg (dummyMsg n)
          else encIhatComMsg ⟨nfKey, ctxIss⟩).length ≤
        max (encIhatComMsg ⟨nfKey, ctxIss⟩).length (encIhatComMsg (dummyMsg n)).length := by
      cases sel idx
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    have htake : List.take (comBound n (ck.length +
          max (encIhatComMsg ⟨nfKey, ctxIss⟩).length (encIhatComMsg (dummyMsg n)).length))
        (cfg.com.eval n ck
          (if sel idx then encIhatComMsg (dummyMsg n) else encIhatComMsg ⟨nfKey, ctxIss⟩) r) =
        cfg.com.eval n ck
          (if sel idx then encIhatComMsg (dummyMsg n) else encIhatComMsg ⟨nfKey, ctxIss⟩) r :=
      List.take_of_length_le ((hcomB _ r hr).trans
        (hcomMono _ _ (Nat.add_le_add_left hmax ck.length)))
    rw [htake, hselMsg]
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, IhatConfig.deriveEval,
      WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem,
      IhatRedeemStmt.ofParams, pmf_norm, BitString.ofFn_ofList (hlen nfKey params.ctxRed showIndex)]

private theorem eval_run_eq_runWith_nat {Query α : Type} {spec : Query → Type}
    (O : (q : Query) → ProbComp (spec q)) (prog : ProbOracleComp spec α) :
    ∀ idx : ℕ, ProbComp.eval (prog.run O) =
      (ProbOracleComp.runWith (fun q i => (ProbComp.eval (O q)).map (·, i + 1)) prog idx).map
        Prod.fst := by
  induction prog with
  | pure a => intro idx; exact (PMF.pure_map Prod.fst (a, idx)).symm
  | liftBind q cont ih =>
    intro idx
    cases q with
    | inl m =>
      simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM, ProbComp.eval_bind,
        ProbOracleComp.runWith_liftBind_inl, PMF.map_bind]
      exact congrArg _ (funext fun x => ih x idx)
    | inr q =>
      simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM, ProbComp.eval_bind,
        ProbOracleComp.runWith_liftBind_inr, PMF.bind_map, PMF.map_bind, Function.comp_def]
      exact congrArg _ (funext fun r => ih r (idx + 1))

/-- Exact `PMF Bool` equality between `Commitment.multiCommitWordGame` on `ihatUnlinkHideProgWord`
and the `ck`-averaged `Commitment.multiCommitExperiment` on `ihatUnlinkHideProg`. -/
theorem eval_multiCommitWordGame_ihatUnlinkHideProgWord_eq
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (b : Bool) (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
        (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com)
        (ihatUnlinkHideProgWord cfg comBound dummyMsg A) b n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (Commitment.multiCommitExperiment
          (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme
          (fun _ => ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
            (A.toFixedNfTyped nfLen n ck)) b) := by
  simp only [Commitment.multiCommitWordGame, Commitment.multiCommitExperiment, ihatWordKeyGen,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ck => ?_)
  have hsel := eval_ihatUnlinkHideProgWord_sel_eq cfg nfLen comBound dummyMsg A n ck
    (fun _ => b) hlen hcomMono (hcomB ck)
  have hL :
      ProbComp.eval ((ihatUnlinkHideProgWord cfg comBound dummyMsg A n
        (cfg.com.toCommitmentScheme.encodeKey (n, ck))).run fun req =>
          Prod.fst <$> ihatWordCommit cfg.com n (cfg.com.toCommitmentScheme.encodeKey (n, ck))
            (if b then Cslib.Encoding.dropDelimited req.2 else Cslib.Encoding.undelimit req.2)) =
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck
              (if b then Cslib.Encoding.dropDelimited req.2 else Cslib.Encoding.undelimit req.2) r,
              i + 1))
        (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
          (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0).map Prod.fst := by
    have hrun := eval_run_eq_runWith_nat
      (fun (req : Unit × List Bool) =>
        Prod.fst <$> ihatWordCommit cfg.com n (cfg.com.toCommitmentScheme.encodeKey (n, ck))
          (if b then Cslib.Encoding.dropDelimited req.2 else Cslib.Encoding.undelimit req.2))
      (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
        (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0
    refine hrun.trans (congrArg (PMF.map Prod.fst) (congrArg (fun o => ProbOracleComp.runWith o _ 0)
      (funext fun req => funext fun i => ?_)))
    simp only [ihatWordCommit, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
      (Decoder.pair Decoder.unary Decoder.bits).decode_enc, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
  have hR :
      ProbComp.eval ((ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
        (A.toFixedNfTyped nfLen n ck)).run fun p =>
          (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.commitment () (p.select b)) =
      (ProbOracleComp.runWith
        (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck (encIhatComMsg (if b then p.msg₁ else p.msg₀)) r, i + 1))
        (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst := by
    have hrun := eval_run_eq_runWith_nat
      (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) =>
        (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.commitment () (p.select b))
      (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
        (A.toFixedNfTyped nfLen n ck)) 0
    have hselB : ∀ p : MessagePair (IhatComMsg (List Bool) (List Bool)),
        p.select b = if b then p.msg₁ else p.msg₀ := fun p => by cases b <;> rfl
    refine hrun.trans (congrArg (PMF.map Prod.fst) (congrArg (fun o => ProbOracleComp.runWith o _ 0)
      (funext fun p => funext fun i => ?_)))
    simp only [WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord, blindComOfWord,
      BlindCom.toCommitmentScheme, Commitment.Scheme.commitment, hselB, ProbComp.eval_map,
      PMF.map_comp, Function.comp_def]
  have hkg : (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.keyGen = pure () := rfl
  rw [hkg, ProbComp.eval_pure, PMF.pure_bind]
  exact (hL.trans hsel).trans hR.symm

/-- Exact `PMF Bool` equality equating the `ck`-averaged single-slot hiding experiment of
`ihatUnlinkHideDist` with `Commitment.slotHidingReduction` applied to
`(ihatUnlinkHideProgWord ...).toTyped` under `Commitment.typedCommitmentScheme`. -/
theorem eval_hidingExperiment_ihatUnlinkHideDist_eq_typed
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (Q : ℕ → ℕ)
    (A : WordIhatUnlinkAdversary) (b : Bool) (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) b)) =
      ProbComp.eval ((Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
          (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com) n).hidingExperiment
        (Commitment.slotHidingReduction
          (Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
            (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com) n) [] (Q n)
          ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
            cfg.com.toCommitmentScheme n)) b) := by
  cases Q n with
  | zero =>
    simp only [ihatUnlinkHideDist, Commitment.Scheme.hidingExperiment, lrExperiment,
      Commitment.slotHidingReduction_choose_zero, Commitment.slotHidingReduction_guess_done,
      ↓reduceIte, pmf_norm, PMF.bind_const]
  | succ q =>
    rw [Commitment.eval_hidingExperiment_slotHidingReduction_succ]
    simp only [Commitment.typedCommitmentScheme, ihatWordKeyGen, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ck => ?_)
    simp only [ihatUnlinkHideDist]
    rw [Commitment.eval_hidingExperiment_slotHidingReduction_succ]
    have hkg : (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.keyGen = pure () := rfl
    rw [hkg, ProbComp.eval_pure, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun slot => ?_)
    have hsel := (eval_ihatUnlinkHideProgWord_sel_eq cfg nfLen comBound dummyMsg A n ck
      (fun i => decide (i < if b then slot.val + 1 else slot.val)) hlen hcomMono (hcomB ck)).symm
    have hL :
        (ProbOracleComp.runWith
          (fun p i => (ProbComp.eval
            ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.commitment ()
              (if i < (if b then slot.val + 1 else slot.val) then p.msg₁ else p.msg₀))).map
            (·, i + 1))
          (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
            (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst =
        (ProbOracleComp.runWith
          (fun p i => (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck (encIhatComMsg
              (if decide (i < if b then slot.val + 1 else slot.val) then p.msg₁ else p.msg₀)) r,
              i + 1))
          (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
            (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst := by
      simp only [WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord, blindComOfWord,
        BlindCom.toCommitmentScheme, Commitment.Scheme.commitment, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def, decide_eq_true_eq]
    have hR :
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) (i : ℕ) =>
            (ProbComp.eval (cfg.com.openSample n)).map fun r =>
              (cfg.com.eval n ck
                (if decide (i < if b then slot.val + 1 else slot.val) then
                    Cslib.Encoding.dropDelimited req.2
                 else Cslib.Encoding.undelimit req.2) r, i + 1))
          (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
            (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0).map Prod.fst =
        (ProbOracleComp.runWith
          (fun p i => (ProbComp.eval
            (Prod.fst <$> ihatWordCommit cfg.com n
              (cfg.com.toCommitmentScheme.encodeKey (n, ck))
              (if i < (if b then slot.val + 1 else slot.val) then p.msg₁ else p.msg₀))).map
            (·, i + 1))
          ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
            cfg.com.toCommitmentScheme n (n, ck)) 0).map Prod.fst := by
      simp only [Commitment.WordMultiCommitAdversary.toTyped, ProbOracleComp.runWith_simulate]
      refine congrArg (PMF.map Prod.fst) (congrArg (fun o => ProbOracleComp.runWith o _ 0)
        (funext fun req => funext fun i => ?_))
      simp only [ProbOracleComp.runWith_query, ihatWordCommit,
        Unlinkability.WordOpeningCommitment.toCommitmentScheme,
        (Decoder.pair Decoder.unary Decoder.bits).decode_enc, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def, decide_eq_true_eq]
    exact (hL.trans hsel).trans hR

/-- Exact dyadic-scaled commitment-hiding advantage equality between the `ck`-averaged
`ihatUnlinkHideDist` experiment and `cfg.com.toCommitmentScheme.hidingGame` on
`ihatUnlinkHideDistWord`, whenever `(machine, c, d)` is a saved-coin realization of
`ihatUnlinkHideProgWord`. -/
theorem advantage_hidingGame_ihatUnlinkHideDistWord_eq
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (Q : ℕ → ℕ)
    (A : WordIhatUnlinkAdversary)
    (k : ℕ) (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (m : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> ihatUnlinkHideProgWord cfg comBound dummyMsg A m ckWord) s =
      (BitString.uniformList (c * ((encProd encUnary encBits (m, ckWord)).length + 1) ^ d)).bind
        fun coins => ProbOracleComp.runWith oracle
          (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
            (encProd encUnary encBits (m, ckWord))) s)
    (n : ℕ)
    (hlen : ∀ k' ctx idx, (cfg.deriveNf n k' ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    ((Q n : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval
              ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.hidingExperiment
              (ihatUnlinkHideDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval
              ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.hidingExperiment
              (ihatUnlinkHideDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatUnlinkHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
  rw [eval_hidingExperiment_ihatUnlinkHideDist_eq_typed cfg nfLen comBound dummyMsg Q A false n
      hlen hcomMono hcomB,
    eval_hidingExperiment_ihatUnlinkHideDist_eq_typed cfg nfLen comBound dummyMsg Q A true n
      hlen hcomMono hcomB]
  have hslot := Commitment.advantage_hidingGame_slotHidingReductionWord_eq
    cfg.com.toCommitmentScheme (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com)
    (eval_ihatWordCommit_eq cfg.com) (fun _ _ => trivial) [] Q
    (ihatUnlinkHideProgWord cfg comBound dummyMsg A) k Control machine c d hreal n
  simpa only [ihatUnlinkHideDistWord, Experiment.advantage, eval_ihatWordKeyGen] using hslot

end HideReduction

end Cslib.Crypto.AnonymousToken.MintPresent
