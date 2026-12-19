/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Transport
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Secret-Opening ZK Reduction for Commit-and-Prove IHAT Unlinkability

Certifies `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkZKDist`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`)
against the word-level secret-opening ZK game `ihatSecretOpeningZKWordGame`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/PolyTimeEncoding.lean`):

* `ihatUnlinkZKHandlerWord`, `ihatUnlinkZKDistWord`: uniform word-level `OracleDistinguisher`
  certifying `ihatUnlinkZKDist`.
* `isOraclePPT_ihatUnlinkZKDistWord`: uniform strict oracle-PPT certificate.
* `eval_ihatSecretOpeningZKWordGame_ihatUnlinkZKDistWord_eq`: exact `PMF Bool` law equality with
  `ck`-averaged `secretOpeningZKExperiment ... (ihatUnlinkZKDist ...)`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

private lemma ihatRedeemRel_toFixedNf_iff (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (n : ℕ)
    (ck : List Bool) (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (params : IHAT.RedeemParams wordIhatTypes) (nf : List Bool) (hnf : nf.length = nfLen n)
    (wit : IhatRedeemWit (List Bool) (List Bool) (List Bool)) :
    (cfg.toFixedNfTyped nfLen n ck).redeemSys.rel
        (IhatRedeemStmt.ofParams
          (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
            IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
          (BitString.ofList (nfLen n) nf)) wit ↔
      (cfg.toTyped n ck).redeemSys.rel (IhatRedeemStmt.ofParams params nf) wit := by
  simp only [WordIhatConfig.toFixedNfTyped, WordIhatConfig.toTyped,
    WordPresentationSystem.toPresentationSystem, IhatRedeemStmt.ofParams]
  constructor <;> intro h
  · refine ⟨h.validAnchors, h.maxShows_cap, h.maxAnchors_cap, h.anchorIdx_lt, h.showIndex_lt,
      ?_, h.sig_valid⟩
    have hEq := congrArg List.ofFn h.nf_eq
    simpa only [BitString.ofFn_ofList (hlen _ _ _), BitString.ofFn_ofList hnf] using hEq
  · refine ⟨h.validAnchors, h.maxShows_cap, h.maxAnchors_cap, h.anchorIdx_lt, h.showIndex_lt,
      congrArg (BitString.ofList (nfLen n)) h.nf_eq, h.sig_valid⟩

section ZKReduction

private lemma eval_ihatSecretOpeningZKWordOracle_enc (cfg : WordIhatConfig) (n : ℕ)
    (ck : List Bool) (useSim : Bool) (q : WordIhatZKQuery)
    (zkSt : List (IhatComMsg (List Bool) (List Bool) × List Bool)) :
    ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck ((), encIhatZKQuery q) zkSt) =
      (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
        (ihatCombinedSys (cfg.toTyped n ck)) ihatMkWit useSim q zkSt)).map
        (Prod.map (encIhatZKReplyFor q) id) := by
  have h1 : ihatSecretOpeningZKWordOracle cfg useSim n ck ((), encIhatZKQuery q) =
      encIhatZKReplyFor q <$>
        secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
          ihatMkWit useSim q := by
    unfold ihatSecretOpeningZKWordOracle
    dsimp only
    rw [ihatZKQueryDecoder.decode_enc]
  rw [h1]
  change ProbComp.eval
    ((secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
      ihatMkWit useSim q zkSt) >>= fun p => pure (encIhatZKReplyFor q p.1, p.2)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Prod.map, id_eq, Function.comp_def]

private abbrev ihatZKCommitHook (Q : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (m : IhatComMsg (List Bool) (List Bool)) : FunctionOracleComp Unit (ℕ × List Bool) :=
  let qWord := encIhatZKQuery (.commit m)
  (Decoder.pair Decoder.nat Decoder.bits).decode <$>
    (List.take (2 * Q n + 1 + zkBound n (ck.length + qWord.length)) <$>
      ProbOracleComp.query ((), qWord))

private abbrev ihatZKIssueHook (cfg : WordIhatConfig) (zkBound : ℕ → ℕ → ℕ) (n : ℕ)
    (ck : List Bool) (cid : ℕ) (s : IhatIssueStmt (List Bool) (List Bool)) :
    FunctionOracleComp Unit (List Bool) := do
  let qWord := encIhatZKQuery (.prove [cid] (.inl s) (.inl ()))
  let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
    (List.take (zkBound n (ck.length + qWord.length)) <$> ProbOracleComp.query ((), qWord))
  Option.elim ans
    (ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))
    (Sum.elim pure fun _ =>
      ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))

private abbrev ihatZKRedeemHook (zkBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool) (cid : ℕ)
    (s : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (aux : IhatRedeemAux wordIhatCarriers) : FunctionOracleComp Unit (Option (List Bool)) := do
  let qWord := encIhatZKQuery (.prove [cid] (.inr s) (.inr aux))
  let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
    (List.take (zkBound n (ck.length + qWord.length)) <$> ProbOracleComp.query ((), qWord))
  pure (Option.elim ans none (Sum.elim (fun _ => none) some))

/-- Per-query word-level handler for `ihatUnlinkZKDistWord`, truncating every secret-opening ZK
oracle reply at `2 * Q n + 1 + zkBound n (ck.length + qWord.length)` (for `.commit`) or
`zkBound n (ck.length + qWord.length)` (for `.prove`). -/
def ihatUnlinkZKHandlerWord (cfg : WordIhatConfig) (Q : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (b : Bool) :
    Unit × List Bool → IhatUnlinkSimState wordIhatCarriers →
      FunctionOracleComp Unit (List Bool × IhatUnlinkSimState wordIhatCarriers) :=
  ihatUnlinkSimStepWord cfg n ck b (ProbOracleComp.sample (cfg.nfKeyGen n))
    (fun m =>
      let qWord := encIhatZKQuery (.commit m)
      (Decoder.pair Decoder.nat Decoder.bits).decode <$>
        (List.take (2 * Q n + 1 + zkBound n (ck.length + qWord.length)) <$>
          ProbOracleComp.query ((), qWord)))
    (fun cid s => do
      let qWord := encIhatZKQuery (.prove [cid] (.inl s) (.inl ()))
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take (zkBound n (ck.length + qWord.length)) <$> ProbOracleComp.query ((), qWord))
      Option.elim ans
        (ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))
        (Sum.elim pure fun _ =>
          ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s))))
    (fun _ k arg => pure (cfg.deriveNf n k arg.ctxRed arg.showIndex))
    (fun cid s aux => do
      let qWord := encIhatZKQuery (.prove [cid] (.inr s) (.inr aux))
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take (zkBound n (ck.length + qWord.length)) <$> ProbOracleComp.query ((), qWord))
      pure (Option.elim ans none (Sum.elim (fun _ => none) some)))

/-- Word-level `SecretOpeningZK` distinguisher certifying `ihatUnlinkZKDist`. -/
noncomputable def ihatUnlinkZKDistWord (cfg : WordIhatConfig) (Q : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (A : WordIhatUnlinkAdversary) : ℕ → List Bool → FunctionOracleComp Unit Bool := fun n ck => do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let res ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ihatUnlinkZKHandlerWord cfg Q zkBound n ck b))
      (A n ck)).run ⟨[], [], [], []⟩
  return decide (res.1 = b)

private theorem isOraclePPTOn_zkProveQuery {γ : Type} {encIn : γ ↪ List Bool}
    {zkBound : ℕ → ℕ → ℕ}
    (hzk : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {n : γ → ℕ} {ck : γ → List Bool} {q : γ → WordIhatZKQuery}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hq : ComputableInPolyTime q encIn encIhatZKQuery) :
    IsOraclePPTOn encIn (encSilentOption encIhatZKProof)
      (fun p => (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take (zkBound (n p) ((ck p).length + (encIhatZKQuery (q p)).length)) <$>
          ProbOracleComp.query ((), encIhatZKQuery (q p)))) := by
  have hqW : ComputableInPolyTime (fun p => encIhatZKQuery (q p)) encIn encBits := hq.encoding_comp
  have harg : ComputableInPolyTime
      (fun p => (n p, (ck p).length + (encIhatZKQuery (q p)).length))
      encIn (encProd encUnary encUnary) := by realize_ppt
  exact (IsOraclePPTOn.query_take () hqW (hzk.comp harg)).map
    (Decoder.option ihatZKProofDecoder).computableInPolyTime

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkZKDistWord`. -/
theorem isOraclePPT_ihatUnlinkZKDistWord (cfg : WordIhatConfig)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    {zkBound : ℕ → ℕ → ℕ}
    (hzk : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hzkMono : ∀ n L₁ L₂, L₁ ≤ L₂ → zkBound n L₁ ≤ zkBound n L₂)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkZKDistWord cfg Q zkBound A) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := cfg.nfKeyGen_ppt.length_le
  obtain ⟨cd, dd, hdecLen⟩ :=
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  let encC := encProd (encProd encUnary encBits) encBool
  let nfCap (c : (ℕ × List Bool) × Bool) (_ : List Bool) : ℕ := cnf * (c.1.1 + 1) ^ dnf
  let commitCap (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    2 * Q c.1.1 + 1 + zkBound c.1.1 (c.1.2.length + (2 * nfCap c w + 1 +
      (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode w)).length) + 1)
  let decCap (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ := cd * (commitCap c w + 1) ^ dd
  have hdoCommit : IsOraclePPTOn (encProd encC encIhatComMsg) (encProd encNat encBits)
      (fun p => ihatZKCommitHook Q zkBound p.1.1.1 p.1.1.2 p.2) := by
    let encIn := encProd encC encIhatComMsg
    have hq := (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
        (SecretOpeningZKQuery.commit p.2 : WordIhatZKQuery)) encIn encIhatZKQuery).encoding_comp
    have hQ' := hQ.comp (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.1)
      encIn encUnary)
    have hzk' := hzk.comp (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
        (p.1.1.1, p.1.1.2.length + (encIhatZKQuery (.commit p.2)).length))
      encIn (encProd encUnary encUnary))
    exact (IsOraclePPTOn.query_take () hq (by fun_prop)).map
      (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime
  have hdoIssue : IsOraclePPTOn (encProd encC (encProd encNat encIhatIssueStmt)) encBits
      (fun p => ihatZKIssueHook cfg zkBound p.1.1.1 p.1.1.2 p.2.1 p.2.2) := by
    let encIn := encProd encC (encProd encNat encIhatIssueStmt)
    exact IsOraclePPTOn.bind_with (middle := encSilentOption encIhatZKProof)
      (isOraclePPTOn_zkProveQuery (encIn := encIn) hzk (n := fun p => p.1.1.1)
        (ck := fun p => p.1.1.2) (q := fun p => .prove [p.2.1] (.inl p.2.2) (.inl ()))
        (by realize_ppt) (by realize_ppt) (by realize_ppt)) <|
      IsOraclePPTOn.optionElim (ComputableInPolyTime.snd encIn _)
        (by realize_ppt : IsPPTOn (encProd encIn (encSilentOption encIhatZKProof)) encBits
          (fun p => cfg.issueSys.simulate p.1.1.1.1 p.1.1.1.2
            (encIhatIssueStmt p.1.2.2))).isOraclePPTOn
        ((IsOraclePPTOn.sumElimSnd (ComputableInPolyTime.snd encIn encBits).isOraclePPTOn
          (by realize_ppt : IsPPTOn (encProd encIn encBits) encBits
            (fun p => cfg.issueSys.simulate p.1.1.1.1 p.1.1.1.2
              (encIhatIssueStmt p.1.2.2))).isOraclePPTOn).preprocess
          (by realize_ppt : ComputableInPolyTime (fun p => (p.1.1, p.2))
            (encProd (encProd encIn (encSilentOption encIhatZKProof)) encIhatZKProof)
            (encProd encIn encIhatZKProof)))
  have hdoRedeem :
      IsOraclePPTOn (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
        (encSilentOption encBits)
        (fun p => ihatZKRedeemHook zkBound p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
    let encIn := encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux))
    exact ((isOraclePPTOn_zkProveQuery (encIn := encIn) hzk (n := fun p => p.1.1.1)
        (ck := fun p => p.1.1.2) (q := fun p => .prove [p.2.1] (.inr p.2.2.1) (.inr p.2.2.2))
        (by realize_ppt) (by realize_ppt) (by realize_ppt)).map
      (by realize_ppt : ComputableInPolyTime
        (fun ans : Option (IhatZKProof wordIhatCarriers) =>
          Option.elim ans (none : Option (List Bool)) (Sum.elim (fun _ => none) some))
        (encSilentOption encIhatZKProof) (encSilentOption encBits))).congr fun _ _ _ _ => by
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, Prod.map, id_eq,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, Function.comp_def]
  have hdecPoly : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List Bool => decCap p.1 p.2)
      (encProd encC encBits) encUnary := by
    have hn : ComputableInPolyTime (fun p : ((ℕ × List Bool) × Bool) × List Bool => p.1.1.1)
        (encProd encC encBits) encUnary := by realize_ppt
    have hQ' := hQ.comp hn
    have hzk' := hzk.comp (hn.prod (by dsimp only [nfCap]; fun_prop : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List Bool => p.1.1.2.length + (2 * nfCap p.1 p.2 + 1 +
        (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode p.2)).length) + 1) _ encUnary))
    dsimp only [decCap, commitCap]
    fun_prop
  refine (isOraclePPTOn_ihatUnlinkGameLoopWord cfg
    (sampleKey := fun c => ProbOracleComp.sample (cfg.nfKeyGen c.1.1))
    (doCommit := fun c => ihatZKCommitHook Q zkBound c.1.1 c.1.2)
    (doIssueProve := fun c => ihatZKIssueHook cfg zkBound c.1.1 c.1.2)
    (doDerive := fun c _ k arg => pure (cfg.deriveNf c.1.1 k arg.ctxRed arg.showIndex))
    (doRedeemProve := fun c => ihatZKRedeemHook zkBound c.1.1 c.1.2)
    (nfCap := nfCap) (cidCap := decCap) (comCap := decCap)
    (by realize_ppt : IsPPTOn encC encBits (fun c => cfg.nfKeyGen c.1.1)).isOraclePPTOn
    hdoCommit hdoIssue (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
        cfg.deriveNf p.1.1.1 p.2.2.1 p.2.2.2.ctxRed p.2.2.2.showIndex) _ encBits).isOraclePPTOn
    hdoRedeem (by dsimp only [nfCap]; fun_prop) hdecPoly hdecPoly
    (fun c _ nfKey hnf => by
      simpa only [ProbOracleComp.support_sample, encUnary_apply, List.length_replicate,
        encBits_apply] using hnfLen c.1.1 nfKey (ProbOracleComp.support_sample .. ▸ hnf))
    (fun c w m hm cidc hcidc => by
      simp only [OracleComp.mem_supportWith_map_iff] at hcidc
      obtain ⟨_, ⟨raw, _, rfl⟩, rfl⟩ := hcidc
      have hq : (encIhatZKQuery (.commit m)).length = (encIhatComMsg m).length + 1 :=
        List.length_cons
      have hmon := hzkMono c.1.1 (c.1.2.length + (encIhatZKQuery (.commit m)).length)
        (c.1.2.length + (2 * nfCap c w + 1 +
          (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode w)).length) + 1) (by omega)
      let cap := 2 * Q c.1.1 + 1 +
        zkBound c.1.1 (c.1.2.length + (encIhatZKQuery (.commit m)).length)
      have htakeLe : (List.take cap raw).length ≤ commitCap c w :=
        (List.length_take_le _ _).trans (by dsimp only [cap, commitCap]; omega)
      have hpairLe := (hdecLen (List.take cap raw)).trans
        (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (Nat.add_le_add_right htakeLe 1) dd))
      dsimp only [decCap, cap] at hpairLe ⊢
      constructor <;> enc_len at hpairLe) hA).of_eq fun _ => rfl

private lemma list_mapM_singleton_option {α β : Type} (f : α → Option β) (a : α) :
    [a].mapM f = (f a).map (· :: []) := by
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Bind.bind, Option.bind]
  cases f a <;> rfl

private lemma eval_take_decode_zkCommit (cid Q : ℕ) (c : List Bool) (cap : ℕ)
    (hcid : cid < Q) (hc : c.length ≤ cap) :
    (Decoder.pair Decoder.nat Decoder.bits).decode
      ((encProd encNat encBits (cid, c)).take (2 * Q + 1 + cap)) = (cid, c) := by
  have hnat : (encNat cid).length ≤ Q :=
    length_encNat_le_of_lt_two_pow (Nat.lt_of_lt_of_le hcid (Nat.le_of_lt Nat.lt_two_pow_self))
  have hlen : (encProd encNat encBits (cid, c)).length ≤ 2 * Q + 1 + cap := by enc_len
  rw [List.take_of_length_le hlen, (Decoder.pair Decoder.nat Decoder.bits).decode_enc]

private lemma eval_take_decode_zkProve_none (cap : ℕ) :
    (Decoder.option ihatZKProofDecoder).decode
      ((encSilentOption encIhatZKProof none).take cap) = none := by
  simp only [encSilentOption_none, List.take_nil]
  exact (Decoder.option ihatZKProofDecoder).decode_enc none

private lemma eval_take_decode_zkProve_inl (pf : List Bool) (cap : ℕ) (hpf : pf.length + 2 ≤ cap) :
    (Decoder.option ihatZKProofDecoder).decode
      ((encSilentOption encIhatZKProof (some (.inl pf))).take cap) = some (.inl pf) := by
  have hlen : (encSilentOption encIhatZKProof (some (.inl pf))).length ≤ cap := by
    enc_len [encSilentOption_some, encIhatZKProof]
  rw [List.take_of_length_le hlen, (Decoder.option ihatZKProofDecoder).decode_enc]

private lemma eval_take_decode_zkProve_inr (pf : List Bool) (cap : ℕ) (hpf : pf.length + 2 ≤ cap) :
    (Decoder.option ihatZKProofDecoder).decode
      ((encSilentOption encIhatZKProof (some (.inr pf))).take cap) = some (.inr pf) := by
  have hlen : (encSilentOption encIhatZKProof (some (.inr pf))).length ≤ cap := by
    enc_len [encSilentOption_some, encIhatZKProof]
  rw [List.take_of_length_le hlen, (Decoder.option ihatZKProofDecoder).decode_enc]

private lemma zkIss_step_eq_and_supp (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (useSim : Bool) (n : ℕ) (ck : List Bool) (cid : ℕ)
    (stmt : IhatIssueStmt (List Bool) (List Bool))
    (z : List (IhatComMsg (List Bool) (List Bool) × List Bool))
    (hz : ∀ e ∈ z, e.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
      e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support)
    (hzkIssP : ∀ nfKey r pf,
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
        (encIhatIssueWit ⟨nfKey, r⟩))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hzkIssS : ∀ pf,
      pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (kT : Option (IhatZKProof (wordIhatCarriersOf (BitString (nfLen n)))) →
      ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n)))) (List Bool))
    (hkT : ∀ pf?, kT pf? = match pf? with
      | some (.inl pf) => pure pf
      | _ => ProbOracleComp.sample
          ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve stmt)) :
    let progW : FunctionOracleComp Unit (List Bool) := do
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take (zkBound n (ck.length +
          (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length)) <$>
          ProbOracleComp.query ((), encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))))
      Option.elim ans (ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt)))
        (Sum.elim pure fun _ =>
          ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt)))
    let progT : ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
        (List Bool) :=
      ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inl stmt) (.inl ())) >>= kT
    ProbOracleComp.runWith
        (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
        progW z =
      ProbOracleComp.runWith
        (fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
          (cfg.toFixedNfTyped nfLen n ck).mint.com
          (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt))
        progT z ∧
      ∀ pf z', (pf, z') ∈ (ProbOracleComp.runWith
        (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
        progW z).support → z' = z := by
  dsimp only
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    eval_ihatSecretOpeningZKWordOracle_enc, secretOpeningZKOracle, PMF.bind_map, Function.comp_def,
    hkT]
  cases hzget : z[cid]? with
  | none =>
    simp only [list_mapM_singleton_option, hzget, Option.map_none, Option.bind_none,
      ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq, encIhatZKReplyFor,
      eval_take_decode_zkProve_none, Option.elim_none, ProbOracleComp.runWith_sample,
      WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem]
    exact ⟨trivial, fun _ _ hm => by supp_cases hm; rfl⟩
  | some entry =>
    obtain ⟨hnfE, hrE⟩ := hz entry (List.mem_of_getElem? hzget)
    simp only [list_mapM_singleton_option, hzget, Option.map_some, Option.bind_some, ihatMkWit]
    have hrelIff : (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)).rel (.inl stmt)
        (.inl ⟨entry.1.nfKey, entry.2⟩) ↔
      (ihatCombinedSys (cfg.toTyped n ck)).rel (.inl stmt) (.inl ⟨entry.1.nfKey, entry.2⟩) :=
      Iff.rfl
    by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel (.inl stmt)
        (.inl ⟨entry.1.nfKey, entry.2⟩)
    · have hrelF := hrelIff.mpr hrel
      simp only [hrel, hrelF, ↓reduceIte]
      simp only [ihatCombinedSys, PresentationSystem.sum, WordIhatConfig.toTyped,
        WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem]
      cases useSim with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, PMF.map_comp, PMF.bind_map,
          Prod.map_apply, id_eq, Function.comp_def, encIhatZKReplyFor]
        refine ⟨PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_, fun _ _ hm => ?_⟩
        · rw [eval_take_decode_zkProve_inl pf _ (hzkIssP entry.1.nfKey entry.2 pf hnfE hrE hpf)]
          simp only [Option.elim_some, Sum.elim_inl, ProbOracleComp.runWith_pure]
        · supp_cases hm with ⟨pf, hpf, hm⟩
          rw [eval_take_decode_zkProve_inl pf _ (hzkIssP entry.1.nfKey entry.2 pf hnfE hrE hpf)]
            at hm
          simp only [Option.elim_some, Sum.elim_inl, ProbOracleComp.runWith_pure] at hm
          supp_cases hm
          rfl
      | true =>
        simp only [↓reduceIte, ProbComp.eval_map, PMF.map_comp, PMF.bind_map, Prod.map_apply,
          id_eq, Function.comp_def, encIhatZKReplyFor]
        refine ⟨PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_, fun _ _ hm => ?_⟩
        · rw [eval_take_decode_zkProve_inl pf _ (hzkIssS pf hpf)]
          simp only [Option.elim_some, Sum.elim_inl, ProbOracleComp.runWith_pure]
        · supp_cases hm with ⟨pf, hpf, hm⟩
          rw [eval_take_decode_zkProve_inl pf _ (hzkIssS pf hpf)] at hm
          simp only [Option.elim_some, Sum.elim_inl, ProbOracleComp.runWith_pure] at hm
          supp_cases hm
          rfl
    · have hrelF : ¬ (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)).rel (.inl stmt)
          (.inl ⟨entry.1.nfKey, entry.2⟩) := fun h => hrel (hrelIff.mp h)
      simp only [hrel, hrelF, ↓reduceIte]
      simp only [ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq, encIhatZKReplyFor,
        eval_take_decode_zkProve_none, Option.elim_none, ProbOracleComp.runWith_sample,
        WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem]
      exact ⟨trivial, fun _ _ hm => by supp_cases hm; rfl⟩

private lemma zkRed_step_eq_and_supp (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (useSim : Bool) (n : ℕ) (ck : List Bool)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (cid : ℕ) (params : IHAT.RedeemParams wordIhatTypes) (nf : List Bool)
    (hnf : nf.length = nfLen n)
    (aux : IhatRedeemAux wordIhatCarriers)
    (z : List (IhatComMsg (List Bool) (List Bool) × List Bool))
    (hz : ∀ e ∈ z, e.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
      e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support)
    (hzkRedP : ∀ nfKey r pf,
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck
        (encIhatRedeemStmt (IhatRedeemStmt.ofParams params nf))
        (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support →
      pf.length + 2 ≤ zkBound n (ck.length +
        (encIhatZKQuery
          (.prove [cid] (.inr (IhatRedeemStmt.ofParams params nf)) (.inr aux))).length))
    (hzkRedS : ∀ pf,
      pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck
        (encIhatRedeemStmt (IhatRedeemStmt.ofParams params nf)))).support →
      pf.length + 2 ≤ zkBound n (ck.length +
        (encIhatZKQuery
          (.prove [cid] (.inr (IhatRedeemStmt.ofParams params nf)) (.inr aux))).length))
    (kT : Option (IhatZKProof (wordIhatCarriersOf (BitString (nfLen n)))) →
      ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
        (Option (List Bool)))
    (hkT : ∀ pf?, kT pf? = match pf? with
      | some (.inr pf) => pure (some pf)
      | _ => pure none) :
    let progW : FunctionOracleComp Unit (Option (List Bool)) := do
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take (zkBound n (ck.length +
          (encIhatZKQuery (.prove [cid] (.inr (IhatRedeemStmt.ofParams params nf))
            (.inr aux))).length)) <$>
          ProbOracleComp.query ((), encIhatZKQuery (.prove [cid]
            (.inr (IhatRedeemStmt.ofParams params nf)) (.inr aux))))
      pure (Option.elim ans none (Sum.elim (fun _ => none) some))
    let progT : ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
        (Option (List Bool)) :=
      ProbOracleComp.query (SecretOpeningZKQuery.prove [cid]
        (.inr (IhatRedeemStmt.ofParams
          (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
            IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
          (BitString.ofList (nfLen n) nf)))
        (.inr ⟨aux.anchorIdx, aux.showIndex, aux.sig⟩)) >>= kT
    ProbOracleComp.runWith
        (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
        progW z =
      ProbOracleComp.runWith
        (fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
          (cfg.toFixedNfTyped nfLen n ck).mint.com
          (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt))
        progT z ∧
      ∀ pf? z', (pf?, z') ∈ (ProbOracleComp.runWith
        (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
        progW z).support → z' = z := by
  dsimp only
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    eval_ihatSecretOpeningZKWordOracle_enc, secretOpeningZKOracle, PMF.bind_map, Function.comp_def,
    hkT]
  cases hzget : z[cid]? with
  | none =>
    simp only [list_mapM_singleton_option, hzget, Option.map_none, Option.bind_none,
      ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq, encIhatZKReplyFor,
      eval_take_decode_zkProve_none, Option.elim_none, ProbOracleComp.runWith_pure]
    exact ⟨trivial, fun _ _ hm => by supp_cases hm; rfl⟩
  | some entry =>
    obtain ⟨hnfE, hrE⟩ := hz entry (List.mem_of_getElem? hzget)
    simp only [list_mapM_singleton_option, hzget, Option.map_some, Option.bind_some, ihatMkWit]
    have hrelIff := ihatRedeemRel_toFixedNf_iff cfg nfLen n ck hlen params nf hnf
      ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩
    have hstmtEq :
        encIhatRedeemStmt ⟨params.anchors, params.ctxIss, params.ctxRed, params.chal,
          params.maxShows, List.ofFn (BitString.ofList (nfLen n) nf)⟩ =
        encIhatRedeemStmt (IhatRedeemStmt.ofParams params nf) := by
      rw [BitString.ofFn_ofList hnf]
      rfl
    by_cases hrel : (cfg.toTyped n ck).redeemSys.rel
        (IhatRedeemStmt.ofParams params nf)
        ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩
    · have hrelF := hrelIff.mpr hrel
      simp only [ihatCombinedSys, PresentationSystem.sum]
      simp only [hrel, hrelF, ↓reduceIte]
      simp only [WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
        WordPresentationSystem.toPresentationSystem, IhatRedeemStmt.ofParams, hstmtEq]
      simp only [IhatRedeemStmt.ofParams] at hzkRedP hzkRedS
      cases useSim with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, PMF.map_comp, PMF.bind_map,
          Prod.map_apply, id_eq, Function.comp_def, encIhatZKReplyFor]
        refine ⟨PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_, fun _ _ hm => ?_⟩
        · rw [eval_take_decode_zkProve_inr pf _ (hzkRedP entry.1.nfKey entry.2 pf hnfE hrE hpf)]
          simp only [Option.elim_some, Sum.elim_inr, ProbOracleComp.runWith_pure]
        · supp_cases hm with ⟨pf, hpf, hm⟩
          rw [eval_take_decode_zkProve_inr pf _ (hzkRedP entry.1.nfKey entry.2 pf hnfE hrE hpf)]
            at hm
          simp only [Option.elim_some, Sum.elim_inr, ProbOracleComp.runWith_pure] at hm
          supp_cases hm
          rfl
      | true =>
        simp only [↓reduceIte, ProbComp.eval_map, PMF.map_comp, PMF.bind_map, Prod.map_apply,
          id_eq, Function.comp_def, encIhatZKReplyFor]
        refine ⟨PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_, fun _ _ hm => ?_⟩
        · rw [eval_take_decode_zkProve_inr pf _ (hzkRedS pf hpf)]
          simp only [Option.elim_some, Sum.elim_inr, ProbOracleComp.runWith_pure]
        · supp_cases hm with ⟨pf, hpf, hm⟩
          rw [eval_take_decode_zkProve_inr pf _ (hzkRedS pf hpf)] at hm
          simp only [Option.elim_some, Sum.elim_inr, ProbOracleComp.runWith_pure] at hm
          supp_cases hm
          rfl
    · have hrelF : ¬ (cfg.toFixedNfTyped nfLen n ck).redeemSys.rel
          (IhatRedeemStmt.ofParams
            (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
              IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
            (BitString.ofList (nfLen n) nf))
          ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩ :=
        fun h => hrel (hrelIff.mp h)
      simp only [ihatCombinedSys, PresentationSystem.sum]
      simp only [hrel, hrelF, ↓reduceIte]
      simp only [ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq, encIhatZKReplyFor,
        eval_take_decode_zkProve_none, Option.elim_none, ProbOracleComp.runWith_pure]
      exact ⟨trivial, fun _ _ hm => by supp_cases hm; rfl⟩

/-- Exact `PMF Bool` law equality between `ihatSecretOpeningZKWordGame` on `ihatUnlinkZKDistWord`
and the `ck`-averaged `secretOpeningZKExperiment` on `ihatUnlinkZKDist` at `cfg.toFixedNfTyped`
and `A.toFixedNfTyped`, for both `useSim = false` and `useSim = true`. -/
theorem eval_ihatSecretOpeningZKWordGame_ihatUnlinkZKDistWord_eq
    (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (A : WordIhatUnlinkAdversary) (useSim : Bool) (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, (A n ck).IsQueryBounded (Q n))
    (hzkCom : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck (encIhatComMsg m) r).length ≤
        zkBound n (ck.length + (encIhatZKQuery (.commit m)).length))
    (hzkIssP : ∀ ck cid stmt nfKey r pf,
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
        (encIhatIssueWit ⟨nfKey, r⟩))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hzkIssS : ∀ ck cid stmt pf,
      pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hzkRedP : ∀ ck cid stmt aux nfKey r pf,
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
        (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length))
    (hzkRedS : ∀ ck cid stmt aux pf,
      pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length)) :
    ProbComp.eval (ihatSecretOpeningZKWordGame cfg
        (ihatUnlinkZKDistWord cfg Q zkBound A) useSim n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (secretOpeningZKExperiment
          (cfg.toFixedNfTyped nfLen n ck).mint.com
          (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit
          (ihatUnlinkZKDist (cfg.toFixedNfTyped nfLen n ck)
            (A.toFixedNfTyped nfLen n ck)) useSim) := by
  simp only [ihatSecretOpeningZKWordGame, secretOpeningZKExperiment,
    ihatUnlinkZKDist, ProbComp.eval_bind, ProbComp.eval_map, ProbOracleComp.eval_runState]
  refine PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  let inv (rem : ℕ) (z : List (IhatComMsg (List Bool) (List Bool) × List Bool)) : Prop :=
    z.length + rem ≤ Q n ∧
      ∀ e ∈ z, e.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
        e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support
  refine runWith_ihatUnlinkSimStepWord_eq_fixedNf_of_queryBounded cfg nfLen A n (Q n) ck
    (hQ ck hck)
    (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
    (fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
      (cfg.toFixedNfTyped nfLen n ck).mint.com
      (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt))
    _ _ _ _ _ _ _ _ _ _ [] inv (fun _ _ ⟨h1, h2⟩ => ⟨by omega, h2⟩)
    ⟨by simp only [List.length_nil, Nat.zero_add, le_refl], fun _ h => nomatch h⟩
    (fun rem ctxIss z ⟨hzLen, hzSupp⟩ => ?_)
    (fun rem _ cid nfKey sig params showIndex idx z ⟨hzLen, hzSupp⟩ _ => ?_)
  · have hcomL (nfKey : List Bool) :
        ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck
          ((), encIhatZKQuery (.commit ⟨nfKey, ctxIss⟩)) z) =
        (ProbComp.eval (cfg.com.openSample n)).map fun r =>
          (encProd encNat encBits (z.length, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r),
            z ++ [(⟨nfKey, ctxIss⟩, r)]) := by
      rw [eval_ihatSecretOpeningZKWordOracle_enc]
      simp only [secretOpeningZKOracle, WordIhatConfig.toTyped, ihatBlindComOfWord, blindComOfWord,
        ProbComp.eval_map, pmf_norm, Prod.map_apply, id_eq, encIhatZKReplyFor]
    have hnfSupp {nfKey r} (hnf : nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support)
        (hr : r ∈ (ProbComp.eval (cfg.com.openSample n)).support) :
        ∀ e ∈ z ++ [(⟨nfKey, ctxIss⟩, r)], e.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
          e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support := fun e he =>
      (List.mem_append.mp he).elim (hzSupp e) fun h => (List.mem_singleton.mp h) ▸ ⟨hnf, hr⟩
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def]
    constructor
    · refine PMF.bind_congr_on_support _ _ _ fun nfKey hnf => ?_
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_query,
        hcomL]
      simp only [secretOpeningZKOracle, WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord,
        blindComOfWord, ProbComp.eval_map, PMF.map_comp, PMF.bind_map, Function.comp_def,
        Prod.map_apply, id_eq]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      rw [eval_take_decode_zkCommit z.length (Q n) _ _ (by omega) (hzkCom ck ⟨nfKey, ctxIss⟩ r hr)]
      conv_lhs => rw [ProbOracleComp.runWith_bind]
      conv_rhs => rw [ProbOracleComp.runWith_bind]
      simp only [ProbOracleComp.runWith_pure]
      refine congrArg (PMF.bind · _) ?_
      refine (zkIss_step_eq_and_supp cfg nfLen zkBound useSim n ck z.length
        ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r⟩ (z ++ [(⟨nfKey, ctxIss⟩, r)])
        (hnfSupp hnf hr) (hzkIssP ck z.length _) (hzkIssS ck z.length _) _ ?_).1
      rintro (_ | _ | _) <;> rfl
    · intro x z' hm
      supp_cases hm with ⟨nfKey, hnf, hm⟩
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, hcomL] at hm
      simp only [PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq] at hm
      supp_cases hm with ⟨r, hr, hm⟩
      rw [eval_take_decode_zkCommit z.length (Q n) _ _ (by omega)
        (hzkCom ck ⟨nfKey, ctxIss⟩ r hr), ProbOracleComp.runWith_bind] at hm
      supp_cases hm with ⟨⟨pf, z₂⟩, hpf, hm⟩
      simp only [ProbOracleComp.runWith_pure] at hm
      supp_cases hm
      rw [(zkIss_step_eq_and_supp cfg nfLen zkBound useSim n ck z.length
        ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r⟩ (z ++ [(⟨nfKey, ctxIss⟩, r)])
        (hnfSupp hnf hr) (hzkIssP ck z.length _) (hzkIssS ck z.length _)
        (fun pf? => match pf? with
          | some (.inl p) => pure p
          | _ => ProbOracleComp.sample ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve _))
        (fun _ => rfl)).2 pf z' hpf]
      exact ⟨by simp only [List.length_append, List.length_singleton]; omega, hnfSupp hnf hr⟩
  · have hnfL := hlen nfKey params.ctxRed showIndex
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_bind,
      show (cfg.toFixedNfTyped nfLen n ck).deriveEval nfKey ⟨params.ctxRed, showIndex⟩ =
        BitString.ofList (nfLen n) (cfg.deriveNf n nfKey params.ctxRed showIndex) from rfl,
      BitString.ofFn_ofList hnfL]
    constructor
    · conv_lhs => rw [ProbOracleComp.runWith_bind]
      conv_rhs => rw [ProbOracleComp.runWith_bind]
      simp only [ProbOracleComp.runWith_pure]
      refine congrArg (PMF.bind · _) ?_
      refine (zkRed_step_eq_and_supp cfg nfLen zkBound useSim n ck hlen cid params
        (cfg.deriveNf n nfKey params.ctxRed showIndex) hnfL ⟨idx, showIndex, sig⟩ z hzSupp
        (hzkRedP ck cid _ _) (hzkRedS ck cid _ _) _ ?_).1
      rintro (_ | _ | _) <;> rfl
    · intro x z' hm
      rw [ProbOracleComp.runWith_bind] at hm
      supp_cases hm with ⟨⟨pf?, z₂⟩, hpf, hm⟩
      simp only [ProbOracleComp.runWith_pure] at hm
      supp_cases hm
      rw [(zkRed_step_eq_and_supp cfg nfLen zkBound useSim n ck hlen cid params
        (cfg.deriveNf n nfKey params.ctxRed showIndex) hnfL ⟨idx, showIndex, sig⟩ z hzSupp
        (hzkRedP ck cid _ _) (hzkRedS ck cid _ _)
        (fun pf? => match pf? with | some (.inr p) => pure (some p) | _ => pure none)
        (fun _ => rfl)).2 pf? z' hpf]
      exact ⟨by omega, hzSupp⟩

end ZKReduction

end Cslib.Crypto.AnonymousToken.MintPresent
