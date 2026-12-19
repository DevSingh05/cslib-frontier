/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.PolyTimeEncoding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Unlinkability.Hops
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Word-Level Unlinkability Helpers for Commit-and-Prove IHAT

Provides the shared word-level infrastructure for certifying all three `IHAT-UNLINK` reductions
(`ihatUnlinkZKDist`, `ihatUnlinkHideDist`, and `ihatUnlinkPrfDist`) in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`:

* **Fixed-nullifier adapter (`ihatUnlinkQueryToFixedNf`, `encIhatUnlinkFixedNfReplyFor`,
  `WordIhatUnlinkAdversary.toFixedNfTyped`)**: bridges `WordIhatUnlinkAdversary` to
  `IHAT.UnlinkAdversary (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))` (where
  `Nullifier := BitString (nfLen n)` supplies `[Fintype]` and `[Nonempty]` for lazy-PRF
  reductions), together with `eval_ihatUnlinkWordGame_eq_fixedNf`.
* **Weighted state encoding (`encIhatUnlinkSimPending`, `encIhatUnlinkSimState`)**: places
  `pending` in the `2×`-weighted leading slot and `tokens` in the `1×`-weighted trailing slot so
  consuming `st.pending[pid]` and appending a finalized token in `.issueFinish` yields purely
  request-bounded additive state growth via `length_encList_set_eq`, without any state invariant.
* **Shared word-level step (`ihatUnlinkSimStepWord`)**: uniform `IsOraclePPTOn` certificate and
  additive encoded-state growth bound shared across the ZK, commitment-hiding, and PRF handlers.
* **Polynomial-time length and query bounds**: `exists_ihatComLengthBound`,
  `exists_ihatZKReplyBound`, and `exists_ihatUnlinkQueryBound`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkQueryToFixedNf`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encIhatUnlinkFixedNfReplyFor`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatUnlinkAdversary.toFixedNfTyped`: fixed-width
  nullifier query/reply bridge and typed adversary adapter.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkWordGame`: word-level malicious-Anchor
  `IHAT-UNLINK` experiment averaged over `ck ← cfg.com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.encIhatUnlinkSimPending`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encIhatUnlinkSimState`: framed encodings of
  `IhatUnlinkSimPending wordIhatCarriers` and `IhatUnlinkSimState wordIhatCarriers`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkSimStepWord`: word-level open stateful
  wrapper around `ihatUnlinkSimStep`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.eval_ihatUnlinkWordGame_eq_fixedNf`: exact `PMF` law
  transfer from `ihatUnlinkWordGame` to `cfg.toFixedNfTyped` and `A.toFixedNfTyped`.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_ihatUnlinkSimStepWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_ihatUnlinkGameLoopWord`: shared strict
  oracle-PPT step and game-loop certificates for all three `IHAT-UNLINK` word handlers.
* `Cslib.Crypto.AnonymousToken.MintPresent.exists_ihatComLengthBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.exists_ihatZKReplyBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.exists_ihatUnlinkQueryBound`: uniform polynomial-time
  commitment, ZK-reply, and adversary query bounds.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Fixed-nullifier adversary adapter and `ihatUnlinkWordGame` -/

section FixedNfAdapter

/-- Transport an `IHAT.UnlinkQuery` from `wordIhatTypes` (`Nullifier := List Bool`) to fixed-width
`BitString nfWidth` nullifiers (no query constructor mentions `Nullifier`). -/
def ihatUnlinkQueryToFixedNf (nfWidth : ℕ) :
    IHAT.UnlinkQuery wordIhatTypes →
      IHAT.UnlinkQuery (ihatTypes (wordIhatCarriersOf (BitString nfWidth)))
  | .issueStart pk ctxIss => .issueStart pk ctxIss
  | .issueFinish pid resp => .issueFinish pid resp
  | .redeem tid anchors ctxRed chal showIndex maxShows =>
      .redeem tid anchors ctxRed chal showIndex maxShows
  | .challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
      .challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows

/-- Encode a dependent `IHAT.unlinkReply` for fixed-width `BitString nfWidth` nullifiers as a bit
string, serializing each `BitString nfWidth` nullifier via `List.ofFn`. -/
def encIhatUnlinkFixedNfReplyFor (nfWidth : ℕ) :
    (q : IHAT.UnlinkQuery (ihatTypes (wordIhatCarriersOf (BitString nfWidth)))) →
      IHAT.unlinkReply (ihatTypes (wordIhatCarriersOf (BitString nfWidth))) q → List Bool
  | .issueStart _ _, r => encProd encNat encIhatIssueRequest r
  | .issueFinish _ _, r => encSilentOption encNat r
  | .redeem _ _ _ _ _ _, r =>
      encSilentOption encIhatRedeemRequest (r.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩)
  | .challenge _ _ _ _ _ _ _ _, r =>
      encSilentOption encIhatRedeemRequest (r.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩)

/-- Adapt a `WordIhatUnlinkAdversary` to a typed `IHAT.UnlinkAdversary` over fixed-width
`BitString (nfLen n)` nullifiers at `(n, ck)`. -/
def WordIhatUnlinkAdversary.toFixedNfTyped (A : WordIhatUnlinkAdversary) (nfLen : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) :
    IHAT.UnlinkAdversary (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))) :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
      encIhatUnlinkFixedNfReplyFor (nfLen n) q <$> ProbOracleComp.query q)
    (A n ck)

/-- `WordIhatUnlinkAdversary.toFixedNfTyped` preserves any query budget `Q`. -/
theorem WordIhatUnlinkAdversary.toFixedNfTyped_isQueryBounded (A : WordIhatUnlinkAdversary)
    (nfLen : ℕ → ℕ) {n Q : ℕ} {ck : List Bool} (hQ : (A n ck).IsQueryBounded Q) :
    (A.toFixedNfTyped nfLen n ck).IsQueryBounded Q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun req : Unit × List Bool =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query
          (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2))))
    hQ

/-- Word-level malicious-Anchor `IHAT-UNLINK` experiment at security parameter `n`: sample
`ck ← cfg.com.keyGen n` and run `IHAT.unlinkExperiment` for `commitProveIHAT (cfg.toTyped n ck)`
against `A.toTyped n ck`. -/
def ihatUnlinkWordGame (cfg : WordIhatConfig) (A : WordIhatUnlinkAdversary) (b : Bool) (n : ℕ) :
    ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  IHAT.unlinkExperiment (commitProveIHAT (cfg.toTyped n ck)) (A.toTyped n ck) b

/-- Transport `IhatUnlinkSimState` from `wordIhatCarriers` (`Nullifier := List Bool`) to
`wordIhatCarriersOf (BitString nfWidth)` (none of the state fields mention `Nullifier`). -/
def ihatSimStateToFixedNf (nfWidth : ℕ) (st : IhatUnlinkSimState wordIhatCarriers) :
    IhatUnlinkSimState (wordIhatCarriersOf (BitString nfWidth)) where
  pending := st.pending.map fun o => o.map fun p => ⟨p.cid, p.pk, p.ctxIss, p.nfKey, p.c⟩
  tokens := st.tokens.map fun t => ⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩
  normQueries := st.normQueries.map fun r => ⟨r.tid, r.ctxRed, r.showIndex⟩
  chalQueries := st.chalQueries.map fun r =>
    ⟨r.tid0, r.tid1, r.ctxRed, r.showIndex0, r.showIndex1⟩

/-- Challenge-collision check is preserved by `ihatSimStateToFixedNf`. -/
theorem ihatSimStateToFixedNf_collides (nfWidth : ℕ)
    (qs : List (IHAT.UnlinkChalRecord wordIhatTypes)) (tid : ℕ) (ctxRed : List Bool)
    (showIndex : ℕ) :
    IHAT.collidesWithChallenge
      (T := ihatTypes (wordIhatCarriersOf (BitString nfWidth)))
      (qs.map fun r => ⟨r.tid0, r.tid1, r.ctxRed, r.showIndex0, r.showIndex1⟩)
      tid ctxRed showIndex =
    IHAT.collidesWithChallenge qs tid ctxRed showIndex := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, IHAT.collidesWithChallenge, List.any_cons]
    exact congrArg (_ || ·) ih

/-- Challenge-pattern preservation check is invariant under `ihatSimStateToFixedNf`. -/
theorem ihatSimStateToFixedNf_pattern (nfWidth : ℕ)
    (qs : List (IHAT.UnlinkChalRecord wordIhatTypes)) (tid0 tid1 : ℕ) (ctxRed : List Bool)
    (showIndex0 showIndex1 : ℕ) :
    IHAT.preservesChallengePattern
      (T := ihatTypes (wordIhatCarriersOf (BitString nfWidth)))
      (qs.map fun r => ⟨r.tid0, r.tid1, r.ctxRed, r.showIndex0, r.showIndex1⟩)
      tid0 tid1 ctxRed showIndex0 showIndex1 =
    IHAT.preservesChallengePattern qs tid0 tid1 ctxRed showIndex0 showIndex1 := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, IHAT.preservesChallengePattern, List.all_cons]
    exact congrArg (_ && ·) ih

/-- Normal-redemption log membership is invariant under `ihatSimStateToFixedNf`. -/
theorem ihatSimStateToFixedNf_mem_norm (nfWidth : ℕ)
    (qs : List (IHAT.UnlinkNormRecord wordIhatTypes)) (tid : ℕ) (ctxRed : List Bool)
    (showIndex : ℕ) :
    (⟨tid, ctxRed, showIndex⟩ :
        IHAT.UnlinkNormRecord (ihatTypes (wordIhatCarriersOf (BitString nfWidth)))) ∈
      (qs.map fun r => ⟨r.tid, r.ctxRed, r.showIndex⟩) ↔
    (⟨tid, ctxRed, showIndex⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∈ qs := by
  constructor
  · intro h
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp h
    cases r
    cases heq
    exact hr
  · intro h
    exact List.mem_map.mpr ⟨⟨tid, ctxRed, showIndex⟩, h, rfl⟩

/-- Challenge admissibility predicate `IhatUnlink.chalAdmBool` is invariant under
`ihatSimStateToFixedNf`. -/
theorem ihatSimStateToFixedNf_chalAdmBool (nfWidth : ℕ) (s : IhatUnlinkSimState wordIhatCarriers)
    (ht0 ht1 : IhatSimToken wordIhatCarriers) (tid0 tid1 : ℕ) (anchors : List (List Bool))
    (ctxRed : List Bool) (show0 show1 maxShows : ℕ) :
    IhatUnlink.chalAdmBool (ihatSimStateToFixedNf nfWidth s)
      ⟨ht0.cid, ht0.pk, ht0.ctxIss, ht0.nfKey, ht0.c, ht0.sig⟩
      ⟨ht1.cid, ht1.pk, ht1.ctxIss, ht1.nfKey, ht1.c, ht1.sig⟩
      tid0 tid1 anchors ctxRed show0 show1 maxShows =
    IhatUnlink.chalAdmBool s ht0 ht1 tid0 tid1 anchors ctxRed show0 show1 maxShows := by
  simp only [IhatUnlink.chalAdmBool, ihatSimStateToFixedNf, ihatSimStateToFixedNf_pattern,
    ihatSimStateToFixedNf_mem_norm]

/-- Lift a word-level `IHAT.UnlinkState` to the fixed-nullifier carrier (none of the state fields
mention `Nullifier`). -/
private def unlinkStateToFixedNf (nfWidth : ℕ) (st : IHAT.UnlinkState wordIhatTypes) :
    IHAT.UnlinkState (ihatTypes (wordIhatCarriersOf (BitString nfWidth))) where
  pending := st.pending.map fun o => o.map fun p => ⟨p.pk, p.ctxIss, p.pending⟩
  tokens := st.tokens.map fun t => ⟨t.pk, t.ctxIss, t.token⟩
  normQueries := st.normQueries.map fun r => ⟨r.tid, r.ctxRed, r.showIndex⟩
  chalQueries := st.chalQueries.map fun r =>
    ⟨r.tid0, r.tid1, r.ctxRed, r.showIndex0, r.showIndex1⟩

private lemma unlinkOracle_nfKey_inv (cfg : WordIhatConfig) (b : Bool) (n : ℕ) (ck : List Bool)
    (req : Unit × List Bool) (st : IHAT.UnlinkState wordIhatTypes)
    (hpInv : ∀ p, some p ∈ st.pending → p.pending.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support)
    (htInv : ∀ ht ∈ st.tokens, ht.token.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support)
    (a : List Bool) (st' : IHAT.UnlinkState wordIhatTypes)
    (hmem : (a, st') ∈
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (IHAT.unlinkOracle (commitProveIHAT (cfg.toTyped n ck)) b q s))
        (encIhatUnlinkReplyFor (ihatUnlinkQueryDecoder.decode req.2) <$>
          ProbOracleComp.query (ihatUnlinkQueryDecoder.decode req.2)) st).support) :
    (∀ p, some p ∈ st'.pending → p.pending.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support) ∧
      (∀ ht ∈ st'.tokens, ht.token.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support) := by
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.mem_support_map_iff] at hmem
  cases hq : ihatUnlinkQueryDecoder.decode req.2 with
  | issueStart pk ctxIss =>
    rw [hq] at hmem
    obtain ⟨⟨_, _⟩, hstep, _, rfl⟩ := hmem
    simp only [IHAT.unlinkOracle, commitProveIHAT, WordIhatConfig.toTyped, pmf_norm] at hstep
    supp_cases hstep with ⟨k, hk, _, _, _, _, _, rfl⟩
    refine ⟨fun p hp => ?_, htInv⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact hpInv p hp
    · simp only [List.mem_singleton, Option.some.injEq] at hp
      exact hp ▸ hk
  | issueFinish pid resp =>
    rw [hq] at hmem
    obtain ⟨⟨_, _⟩, hstep, _, rfl⟩ := hmem
    simp only [IHAT.unlinkOracle] at hstep
    cases hget : st.pending[pid]? with
    | none =>
      simp only [hget, pmf_norm] at hstep
      supp_cases hstep
      exact ⟨hpInv, htInv⟩
    | some o => cases o with
      | none =>
        simp only [hget, pmf_norm] at hstep
        supp_cases hstep
        exact ⟨hpInv, htInv⟩
      | some p =>
        have hsetInv : ∀ q, some q ∈ st.pending.set pid none →
            q.pending.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support := by
          intro q hqMem
          obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.mp hqMem
          by_cases hip : i = pid
          · subst hip
            rw [List.getElem_set_self] at hiq
            exact nomatch hiq
          · rw [List.getElem_set_ne (Ne.symm hip)] at hiq
            exact hpInv q (hiq ▸ List.getElem_mem _)
        simp only [hget, commitProveIHAT, WordIhatConfig.toTyped, pmf_norm] at hstep
        cases hv : (cfg.sig.toScheme n).verify p.pk (cfg.tag n ck p.pending.c p.ctxIss) resp
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, pmf_norm] at hstep
          supp_cases hstep
          exact ⟨hsetInv, htInv⟩
        · simp only [hv, ↓reduceIte, pmf_norm] at hstep
          supp_cases hstep
          refine ⟨hsetInv, fun ht hht => ?_⟩
          rcases List.mem_append.mp hht with hht | hht
          · exact htInv ht hht
          · simp only [List.mem_singleton] at hht
            exact hht ▸ hpInv p (List.mem_of_getElem? hget)
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    rw [hq] at hmem
    obtain ⟨⟨_, _⟩, hstep, _, rfl⟩ := hmem
    simp only [IHAT.unlinkOracle] at hstep
    cases htok : st.tokens[tid]? with
    | none =>
      simp only [htok, pmf_norm] at hstep
      supp_cases hstep
      exact ⟨hpInv, htInv⟩
    | some ht =>
      simp only [htok] at hstep
      split at hstep
      · simp only [pmf_norm] at hstep
        supp_cases hstep
        exact ⟨hpInv, htInv⟩
      · simp only [pmf_norm] at hstep
        supp_cases hstep with ⟨rreq?, _, hpost⟩
        cases rreq? with
        | none =>
          simp only [pmf_norm] at hpost
          supp_cases hpost
          exact ⟨hpInv, htInv⟩
        | some _ =>
          simp only [pmf_norm] at hpost
          supp_cases hpost
          exact ⟨hpInv, htInv⟩
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    rw [hq] at hmem
    obtain ⟨⟨_, _⟩, hstep, _, rfl⟩ := hmem
    simp only [IHAT.unlinkOracle] at hstep
    cases h0 : st.tokens[tid0]? with
    | none =>
      simp only [h0, pmf_norm] at hstep
      supp_cases hstep
      exact ⟨hpInv, htInv⟩
    | some ht0 => cases h1 : st.tokens[tid1]? with
      | none =>
        simp only [h0, h1, pmf_norm] at hstep
        supp_cases hstep
        exact ⟨hpInv, htInv⟩
      | some ht1 =>
        simp only [h0, h1] at hstep
        split at hstep
        · simp only [pmf_norm] at hstep
          supp_cases hstep
          exact ⟨hpInv, htInv⟩
        · simp only [pmf_norm] at hstep
          supp_cases hstep with ⟨_, _, _, rfl⟩
          exact ⟨hpInv, htInv⟩

private lemma commitProveIHAT_redeemReq_fixedNf_map (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (tok : IhatToken (List Bool) (List Bool) (List Bool))
    (params : IHAT.RedeemParams wordIhatTypes) (showIndex : ℕ)
    (hlen : ∀ ctxRed idx, belowCap (cfg.maxShowsCap n) idx →
      (cfg.deriveNf n tok.nfKey ctxRed idx).length = nfLen n) :
    (ProbComp.eval ((commitProveIHAT (cfg.toFixedNfTyped nfLen n ck)).redeemReq tok
        ⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩
        showIndex)).map (fun r => r.map fun rr =>
          (⟨List.ofFn rr.nf, rr.proof⟩ : IhatRedeemRequest (List Bool) (List Bool))) =
      ProbComp.eval ((commitProveIHAT (cfg.toTyped n ck)).redeemReq tok params showIndex) := by
  simp only [commitProveIHAT, WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
    IhatConfig.withinCaps, WordPresentationSystem.toPresentationSystem, pmf_norm]
  by_cases hguard : (IHAT.validAnchorSet params.anchors &&
      (withinCap (cfg.maxShowsCap n) params.maxShows &&
        withinCap (cfg.maxAnchorsCap n) params.anchors.length) &&
      decide (showIndex < params.maxShows)) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcap : withinCap (cfg.maxShowsCap n) params.maxShows = true ∧
        showIndex < params.maxShows := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      exact ⟨hguard.1.2.1, hguard.2⟩
    have hnfLen :=
      hlen params.ctxRed showIndex (IhatUnlink.belowCap_of_lt_of_withinCap hcap.1 hcap.2)
    cases List.findLastMatchIdx? _ params.anchors with
    | none => simp only [pmf_norm, Option.map_none]
    | some idx =>
      simp only [IhatRedeemStmt.ofParams, BitString.ofFn_ofList hnfLen, pmf_norm, Option.map_some]
  · simp only [Bool.not_eq_true] at hguard
    simp only [hguard, Bool.not_false, ↓reduceIte, pmf_norm, Option.map_none]

/-- Exact `PMF` law equality bridging `ihatUnlinkWordGame` (`cfg.toTyped`, `A.toTyped`) to the
fixed-width nullifier slice (`cfg.toFixedNfTyped nfLen`, `A.toFixedNfTyped nfLen`) whenever every
supported key and in-cap show index yields an `nfLen n`-bit nullifier. -/
theorem eval_ihatUnlinkWordGame_eq_fixedNf (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (A : WordIhatUnlinkAdversary) (b : Bool) (n : ℕ)
    (hlen : ∀ k ∈ (ProbComp.eval (cfg.nfKeyGen n)).support, ∀ ctxRed idx,
      belowCap (cfg.maxShowsCap n) idx → (cfg.deriveNf n k ctxRed idx).length = nfLen n) :
    ProbComp.eval (ihatUnlinkWordGame cfg A b n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (IHAT.unlinkExperiment
          (commitProveIHAT (cfg.toFixedNfTyped nfLen n ck))
          (A.toFixedNfTyped nfLen n ck) b) := by
  simp only [ihatUnlinkWordGame, IHAT.unlinkExperiment, WordIhatUnlinkAdversary.toTyped,
    WordIhatUnlinkAdversary.toFixedNfTyped, ProbComp.eval_bind, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  refine congrArg (PMF.bind _) (funext fun ck => ?_)
  let inv (st : IHAT.UnlinkState wordIhatTypes) : Prop :=
    (∀ p, some p ∈ st.pending → p.pending.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support) ∧
    (∀ ht ∈ st.tokens, ht.token.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support)
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ (unlinkStateToFixedNf (nfLen n)) inv
    (fun req st ⟨hp, ht⟩ a st' hm => unlinkOracle_nfKey_inv cfg b n ck req st hp ht a st' hm)
    ?_ (A n ck) ⟨[], [], [], []⟩ ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  intro req st ⟨_, htInv⟩
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  cases hq : ihatUnlinkQueryDecoder.decode req.2 with
  | issueStart pk ctxIss =>
    simp only [ihatUnlinkQueryToFixedNf, encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor,
      IHAT.unlinkOracle, commitProveIHAT, WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
      WordPresentationSystem.toPresentationSystem, unlinkStateToFixedNf, List.length_map,
      List.map_append, List.map_singleton, Option.map_some, pmf_norm, Prod.map_apply, id_eq]
  | issueFinish pid resp =>
    simp only [ihatUnlinkQueryToFixedNf, IHAT.unlinkOracle, unlinkStateToFixedNf,
      List.getElem?_map, pmf_norm]
    rcases st.pending[pid]? with _ | _ | p <;>
      simp only [Option.map_none, Option.map_some, pmf_norm, Prod.map_apply, id_eq,
        encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor]
    simp only [commitProveIHAT, WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped]
    by_cases hv :
        (cfg.sig.toScheme n).verify p.pk (cfg.tag n ck p.pending.c p.ctxIss) resp = true <;>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, pmf_norm, Prod.map_apply, id_eq,
        encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, List.map_set, Option.map_none,
        List.length_map, List.map_append, List.map_singleton]
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    simp only [ihatUnlinkQueryToFixedNf, IHAT.unlinkOracle, unlinkStateToFixedNf,
      List.getElem?_map, ihatSimStateToFixedNf_collides, pmf_norm]
    cases htok : st.tokens[tid]? with
    | none =>
      simp only [Option.map_none, pmf_norm, Prod.map_apply, id_eq, encIhatUnlinkReplyFor,
        encIhatUnlinkFixedNfReplyFor]
    | some ht =>
      simp only [Option.map_some]
      split
      · simp only [pmf_norm, Prod.map_apply, id_eq, encIhatUnlinkReplyFor,
          encIhatUnlinkFixedNfReplyFor, Option.map_none]
      · simp only [pmf_norm]
        rw [← commitProveIHAT_redeemReq_fixedNf_map cfg nfLen n ck ht.token
          ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ showIndex
          (hlen _ (htInv ht (List.mem_of_getElem? htok)))]
        simp only [pmf_norm]
        refine congrArg (PMF.bind _) (funext fun rreq? => ?_)
        cases rreq? <;>
          simp only [Option.map_none, Option.map_some, pmf_norm, Prod.map_apply, id_eq,
            encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, List.map_cons]
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    simp only [ihatUnlinkQueryToFixedNf, IHAT.unlinkOracle, pmf_norm]
    rw [show (unlinkStateToFixedNf (nfLen n) st).tokens[tid0]? =
        st.tokens[tid0]?.map fun t => ⟨t.pk, t.ctxIss, t.token⟩ by
      simp only [unlinkStateToFixedNf, List.getElem?_map]]
    cases h0 : st.tokens[tid0]? with
    | none =>
      simp only [Option.map_none, pmf_norm, Prod.map_apply, id_eq, encIhatUnlinkReplyFor,
        encIhatUnlinkFixedNfReplyFor]
    | some ht0 =>
      rw [show (unlinkStateToFixedNf (nfLen n) st).tokens[tid1]? =
          st.tokens[tid1]?.map fun t => ⟨t.pk, t.ctxIss, t.token⟩ by
        simp only [unlinkStateToFixedNf, List.getElem?_map]]
      cases h1 : st.tokens[tid1]? with
      | none =>
        simp only [Option.map_some, Option.map_none, pmf_norm, Prod.map_apply, id_eq,
          encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor]
      | some ht1 =>
        have hadmEq : IHAT.challengeAdmissible (unlinkStateToFixedNf (nfLen n) st)
              ⟨ht0.pk, ht0.ctxIss, ht0.token⟩ ⟨ht1.pk, ht1.ctxIss, ht1.token⟩
              tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows =
            IHAT.challengeAdmissible st ht0 ht1
              tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows := by
          simp only [IHAT.challengeAdmissible, unlinkStateToFixedNf,
            ihatSimStateToFixedNf_pattern, ihatSimStateToFixedNf_mem_norm]
        simp only [Option.map_some, hadmEq]
        cases IHAT.challengeAdmissible st ht0 ht1
            tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, pmf_norm, Prod.map_apply, id_eq,
            encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, Option.map_none]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← commitProveIHAT_redeemReq_fixedNf_map cfg nfLen n ck ht0.token
              ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ showIndex0
              (hlen _ (htInv ht0 (List.mem_of_getElem? h0)))]
            simp only [unlinkStateToFixedNf, pmf_norm, Prod.map_apply, id_eq,
              encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, List.map_cons]
          · simp only [↓reduceIte]
            rw [← commitProveIHAT_redeemReq_fixedNf_map cfg nfLen n ck ht1.token
              ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ showIndex1
              (hlen _ (htInv ht1 (List.mem_of_getElem? h1)))]
            simp only [unlinkStateToFixedNf, pmf_norm, Prod.map_apply, id_eq,
              encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, List.map_cons]

end FixedNfAdapter

/-! ### 2. Weighted state encodings and polynomial-time unlinkability helpers -/

section StateEncodings

/-- Framed word encoding for `IhatUnlinkSimPending wordIhatCarriers`. -/
enc_structure encIhatUnlinkSimPending : IhatUnlinkSimPending wordIhatCarriers where
  cid : encNat, pk : encBits, ctxIss : encBits, nfKey : encBits, c : encBits

attribute [fun_prop] encIhatUnlinkSimPending_cid_polyTime encIhatUnlinkSimPending_pk_polyTime
  encIhatUnlinkSimPending_ctxIss_polyTime encIhatUnlinkSimPending_nfKey_polyTime
  encIhatUnlinkSimPending_c_polyTime encIhatUnlinkSimPending_mk_polyTime

/-- Equivalence ordering `IhatUnlinkSimState wordIhatCarriers` with `pending` first (`2×`-weighted)
and `tokens` last (`1×`-weighted) so moving a pending record into `tokens` in `.issueFinish`
automatically pays for all pending fields out of the deleted `pending` slot. -/
def ihatUnlinkSimStateEquiv :
    IhatUnlinkSimState wordIhatCarriers ≃
      List (Option (IhatUnlinkSimPending wordIhatCarriers)) ×
        List (IHAT.UnlinkNormRecord wordIhatTypes) ×
        List (IHAT.UnlinkChalRecord wordIhatTypes) ×
        List (IhatSimToken wordIhatCarriers) where
  toFun st := (st.pending, st.normQueries, st.chalQueries, st.tokens)
  invFun := fun (pending, normQueries, chalQueries, tokens) =>
    ⟨pending, tokens, normQueries, chalQueries⟩
  left_inv st := by cases st; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

/-- Framed word encoding for `IhatUnlinkSimState wordIhatCarriers` with `pending` in the
`2×`-weighted leading slot and `tokens` in the `1×`-weighted trailing slot. -/
abbrev encIhatUnlinkSimState : IhatUnlinkSimState wordIhatCarriers ↪ List Bool :=
  encOfEquiv ihatUnlinkSimStateEquiv
    (encProd (encList (encSilentOption encIhatUnlinkSimPending))
      (encProd (encList encIhatUnlinkNormRecord)
        (encProd (encList encIhatUnlinkChalRecord) (encList encIhatSimToken))))

@[local fun_prop]
private theorem encIhatUnlinkSimState_toTuple_polyTime :
    ComputableInPolyTime ihatUnlinkSimStateEquiv encIhatUnlinkSimState
      (encProd (encList (encSilentOption encIhatUnlinkSimPending))
        (encProd (encList encIhatUnlinkNormRecord)
          (encProd (encList encIhatUnlinkChalRecord) (encList encIhatSimToken)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Polynomial-time projection `IhatUnlinkSimState.pending`. -/
@[fun_prop]
theorem encIhatUnlinkSimState_pending_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IhatUnlinkSimState wordIhatCarriers}
    (hf : ComputableInPolyTime f encIn encIhatUnlinkSimState) :
    ComputableInPolyTime (fun x => (f x).pending) encIn
      (encList (encSilentOption encIhatUnlinkSimPending)) := by
  have : ComputableInPolyTime (fun x => (ihatUnlinkSimStateEquiv (f x)).1) encIn
      (encList (encSilentOption encIhatUnlinkSimPending)) := by realize_ppt
  exact this

/-- Polynomial-time projection `IhatUnlinkSimState.normQueries`. -/
@[fun_prop]
theorem encIhatUnlinkSimState_normQueries_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IhatUnlinkSimState wordIhatCarriers}
    (hf : ComputableInPolyTime f encIn encIhatUnlinkSimState) :
    ComputableInPolyTime (fun x => (f x).normQueries) encIn (encList encIhatUnlinkNormRecord) := by
  have : ComputableInPolyTime (fun x => (ihatUnlinkSimStateEquiv (f x)).2.1) encIn
      (encList encIhatUnlinkNormRecord) := by realize_ppt
  exact this

/-- Polynomial-time projection `IhatUnlinkSimState.chalQueries`. -/
@[fun_prop]
theorem encIhatUnlinkSimState_chalQueries_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IhatUnlinkSimState wordIhatCarriers}
    (hf : ComputableInPolyTime f encIn encIhatUnlinkSimState) :
    ComputableInPolyTime (fun x => (f x).chalQueries) encIn (encList encIhatUnlinkChalRecord) := by
  have : ComputableInPolyTime (fun x => (ihatUnlinkSimStateEquiv (f x)).2.2.1) encIn
      (encList encIhatUnlinkChalRecord) := by realize_ppt
  exact this

/-- Polynomial-time projection `IhatUnlinkSimState.tokens`. -/
@[fun_prop]
theorem encIhatUnlinkSimState_tokens_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IhatUnlinkSimState wordIhatCarriers}
    (hf : ComputableInPolyTime f encIn encIhatUnlinkSimState) :
    ComputableInPolyTime (fun x => (f x).tokens) encIn (encList encIhatSimToken) := by
  have : ComputableInPolyTime (fun x => (ihatUnlinkSimStateEquiv (f x)).2.2.2) encIn
      (encList encIhatSimToken) := by realize_ppt
  exact this

/-- Polynomial-time constructor `IhatUnlinkSimState.mk`. -/
@[fun_prop]
theorem encIhatUnlinkSimState_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {pending : γ → List (Option (IhatUnlinkSimPending wordIhatCarriers))}
    {tokens : γ → List (IhatSimToken wordIhatCarriers)}
    {normQueries : γ → List (IHAT.UnlinkNormRecord wordIhatTypes)}
    {chalQueries : γ → List (IHAT.UnlinkChalRecord wordIhatTypes)}
    (hp : ComputableInPolyTime pending encIn (encList (encSilentOption encIhatUnlinkSimPending)))
    (ht : ComputableInPolyTime tokens encIn (encList encIhatSimToken))
    (hn : ComputableInPolyTime normQueries encIn (encList encIhatUnlinkNormRecord))
    (hc : ComputableInPolyTime chalQueries encIn (encList encIhatUnlinkChalRecord)) :
    ComputableInPolyTime (fun x => (⟨pending x, tokens x, normQueries x, chalQueries x⟩ :
        IhatUnlinkSimState wordIhatCarriers)) encIn encIhatUnlinkSimState := by
  have htup : ComputableInPolyTime (fun x => (pending x, normQueries x, chalQueries x, tokens x))
      encIn (encProd (encList (encSilentOption encIhatUnlinkSimPending))
        (encProd (encList encIhatUnlinkNormRecord)
          (encProd (encList encIhatUnlinkChalRecord) (encList encIhatSimToken)))) := by realize_ppt
  exact (ComputableInPolyTime.of_eq (f := ihatUnlinkSimStateEquiv.symm)
    (encOut := encIhatUnlinkSimState) fun t => by rcases t with ⟨_, _, _, _⟩; rfl).comp htup

/-- Exact encoded-length bound when `.issueFinish` consumes `st.pending[pid]? = some (some pend)`
and appends the finalized token with signature `resp` to `st.tokens`: all `pend` fields cancel. -/
private theorem length_encIhatUnlinkSimState_issueFinish_le
    (st : IhatUnlinkSimState wordIhatCarriers) (pid : ℕ)
    (pend : IhatUnlinkSimPending wordIhatCarriers) (resp : List Bool)
    (hget : st.pending[pid]? = some (some pend)) :
    (encIhatUnlinkSimState
        { st with
          pending := st.pending.set pid none
          tokens := st.tokens ++ [⟨pend.cid, pend.pk, pend.ctxIss, pend.nfKey, pend.c, resp⟩] }
      ).length ≤
      (encIhatUnlinkSimState st).length + 2 * resp.length := by
  have hset := length_encList_set_eq (encSilentOption encIhatUnlinkSimPending) st.pending pid
    (some pend) none hget
  have happ :
      (encList encIhatSimToken
        (st.tokens ++ [⟨pend.cid, pend.pk, pend.ctxIss, pend.nfKey, pend.c, resp⟩])).length =
      (encList encIhatSimToken st.tokens).length +
        (2 * (encIhatSimToken ⟨pend.cid, pend.pk, pend.ctxIss, pend.nfKey, pend.c, resp⟩).length +
          1) := by
    simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.length_append, List.length_singleton]
    omega
  simp only [encSilentOption_some, encSilentOption_none, List.length_cons, List.length_nil] at hset
  enc_len [encIhatUnlinkSimState, encOfEquiv_apply, ihatUnlinkSimStateEquiv, Equiv.coe_fn_mk,
    encIhatUnlinkSimPending_apply, encIhatSimToken_apply] at hset happ ⊢

/-- Consuming `st.pending[pid]? = some (some pend)` without appending a token never increases the
encoded state size. -/
private theorem length_encIhatUnlinkSimState_issueFinish_reject_le
    (st : IhatUnlinkSimState wordIhatCarriers) (pid : ℕ)
    (pend : IhatUnlinkSimPending wordIhatCarriers)
    (hget : st.pending[pid]? = some (some pend)) :
    (encIhatUnlinkSimState { st with pending := st.pending.set pid none }).length ≤
      (encIhatUnlinkSimState st).length := by
  have hset := length_encList_set_eq (encSilentOption encIhatUnlinkSimPending) st.pending pid
    (some pend) none hget
  simp only [encSilentOption_some, encSilentOption_none, List.length_cons, List.length_nil] at hset
  enc_len [encIhatUnlinkSimState, encOfEquiv_apply, ihatUnlinkSimStateEquiv,
    Equiv.coe_fn_mk] at hset ⊢

/-- `IHAT.collidesWithChallenge` is computable in plain polynomial time on `wordIhatTypes`. -/
@[fun_prop]
theorem computableInPolyTime_collidesWithChallenge {γ : Type} {encIn : γ ↪ List Bool}
    {qs : γ → List (IHAT.UnlinkChalRecord wordIhatTypes)}
    {tid : γ → ℕ} {ctxRed : γ → List Bool} {showIndex : γ → ℕ}
    (hqs : ComputableInPolyTime qs encIn (encList encIhatUnlinkChalRecord))
    (htid : ComputableInPolyTime tid encIn encNat)
    (hctx : ComputableInPolyTime ctxRed encIn encBits)
    (hshow : ComputableInPolyTime showIndex encIn encNat) :
    ComputableInPolyTime (fun x =>
        IHAT.collidesWithChallenge (qs x) (tid x) (ctxRed x) (showIndex x))
      encIn encBool := by
  realize_ppt [IHAT.collidesWithChallenge]

/-- `IHAT.preservesChallengePattern` is computable in plain polynomial time on `wordIhatTypes`. -/
@[fun_prop]
theorem computableInPolyTime_preservesChallengePattern {γ : Type} {encIn : γ ↪ List Bool}
    {qs : γ → List (IHAT.UnlinkChalRecord wordIhatTypes)}
    {tid0 tid1 : γ → ℕ} {ctxRed : γ → List Bool} {show0 show1 : γ → ℕ}
    (hqs : ComputableInPolyTime qs encIn (encList encIhatUnlinkChalRecord))
    (htid0 : ComputableInPolyTime tid0 encIn encNat)
    (htid1 : ComputableInPolyTime tid1 encIn encNat)
    (hctx : ComputableInPolyTime ctxRed encIn encBits)
    (hshow0 : ComputableInPolyTime show0 encIn encNat)
    (hshow1 : ComputableInPolyTime show1 encIn encNat) :
    ComputableInPolyTime (fun x =>
        IHAT.preservesChallengePattern (qs x) (tid0 x) (tid1 x) (ctxRed x) (show0 x) (show1 x))
      encIn encBool := by
  have hcheck : ComputableInPolyTime (fun x =>
      (qs x).all fun r =>
        (decide (tid0 x = r.tid0) && decide (ctxRed x = r.ctxRed) &&
            decide (show0 x = r.showIndex0)) ==
          (decide (tid1 x = r.tid1) && decide (ctxRed x = r.ctxRed) &&
            decide (show1 x = r.showIndex1))) encIn encBool := by
    realize_ppt
  refine hcheck.of_enc_eq fun x => congrArg encBool ?_
  dsimp only [IHAT.preservesChallengePattern]
  refine congrArg (List.all (qs x)) (funext fun r => ?_)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `IhatConfig.withinCaps` at `cfg.toTyped n ck` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_withinCaps (cfg : WordIhatConfig) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ck : γ → List Bool} {params : γ → IHAT.RedeemParams wordIhatTypes}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hparams : ComputableInPolyTime params encIn encIhatRedeemParams) :
    ComputableInPolyTime (fun x => (cfg.toTyped (n x) (ck x)).withinCaps (params x))
      encIn encBool := by
  have hlenBin : ComputableInPolyTime (fun x => (params x).anchors.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encBits).comp
        (encIhatRedeemParams_anchors_polyTime hparams))
  have hcheck : ComputableInPolyTime (fun x =>
      withinCap (cfg.maxShowsCap (n x)) (params x).maxShows &&
        withinCap (cfg.maxAnchorsCap (n x)) (params x).anchors.length) encIn encBool := by
    realize_ppt
  exact hcheck.of_enc_eq fun x => rfl

/-- `IhatUnlink.chalAdmBool` on `wordIhatCarriers` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_chalAdmBool {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → IhatUnlinkSimState wordIhatCarriers}
    {ht0 ht1 : γ → IhatSimToken wordIhatCarriers}
    {tid0 tid1 : γ → ℕ} {anchors : γ → List (List Bool)} {ctxRed : γ → List Bool}
    {show0 show1 maxShows : γ → ℕ}
    (hst : ComputableInPolyTime st encIn encIhatUnlinkSimState)
    (hht0 : ComputableInPolyTime ht0 encIn encIhatSimToken)
    (hht1 : ComputableInPolyTime ht1 encIn encIhatSimToken)
    (htid0 : ComputableInPolyTime tid0 encIn encNat)
    (htid1 : ComputableInPolyTime tid1 encIn encNat)
    (hanchors : ComputableInPolyTime anchors encIn (encList encBits))
    (hctx : ComputableInPolyTime ctxRed encIn encBits)
    (hshow0 : ComputableInPolyTime show0 encIn encNat)
    (hshow1 : ComputableInPolyTime show1 encIn encNat)
    (hmax : ComputableInPolyTime maxShows encIn encNat) :
    ComputableInPolyTime (fun x =>
        IhatUnlink.chalAdmBool (st x) (ht0 x) (ht1 x) (tid0 x) (tid1 x) (anchors x)
          (ctxRed x) (show0 x) (show1 x) (maxShows x))
      encIn encBool := by
  have hmem0 : ComputableInPolyTime (fun x => decide ((ht0 x).pk ∈ anchors x)) encIn encBool :=
    ComputableInPolyTime.decide_mem (encA := encBits) hanchors (by fun_prop)
  have hmem1 : ComputableInPolyTime (fun x => decide ((ht1 x).pk ∈ anchors x)) encIn encBool :=
    ComputableInPolyTime.decide_mem (encA := encBits) hanchors (by fun_prop)
  have hnorm0 : ComputableInPolyTime
      (fun x => decide ((⟨tid0 x, ctxRed x, show0 x⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∈
        (st x).normQueries)) encIn encBool :=
    ComputableInPolyTime.decide_mem (encA := encIhatUnlinkNormRecord) (by fun_prop) (by fun_prop)
  have hnorm1 : ComputableInPolyTime
      (fun x => decide ((⟨tid1 x, ctxRed x, show1 x⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∈
        (st x).normQueries)) encIn encBool :=
    ComputableInPolyTime.decide_mem (encA := encIhatUnlinkNormRecord) (by fun_prop) (by fun_prop)
  have hcheck : ComputableInPolyTime (fun x =>
      decide ((ht0 x).ctxIss = (ht1 x).ctxIss) &&
        IHAT.validAnchorSet (anchors x) &&
        (decide ((ht0 x).pk ∈ anchors x) && decide ((ht1 x).pk ∈ anchors x)) &&
        decide (show0 x < maxShows x) &&
        decide (show1 x < maxShows x) &&
        !decide ((⟨tid0 x, ctxRed x, show0 x⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∈
          (st x).normQueries) &&
        !decide ((⟨tid1 x, ctxRed x, show1 x⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∈
          (st x).normQueries) &&
        IHAT.preservesChallengePattern (st x).chalQueries (tid0 x) (tid1 x) (ctxRed x)
          (show0 x) (show1 x)) encIn encBool := by
    realize_ppt
  refine hcheck.of_enc_eq fun x => congrArg encBool ?_
  simp only [IhatUnlink.chalAdmBool, Bool.decide_and, decide_not]

end StateEncodings

/-! ### 3. Shared word-level `ihatUnlinkSimStepWord`, PPT certificate, and state growth -/

section SharedSimStep

/-- Word-level open stateful wrapper around `ihatUnlinkSimStep` at `cfg.toTyped n ck`: decodes
the `Unit × List Bool` query word with `ihatUnlinkQueryDecoder`, executes `ihatUnlinkSimStep`, and
encodes the dependent reply with `encIhatUnlinkReplyFor`. -/
def ihatUnlinkSimStepWord (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool) (b : Bool)
    (sampleKey : FunctionOracleComp Unit (List Bool))
    (doCommit : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool))
    (doIssueProve : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool))
    (doDerive : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool))
    (doRedeemProve : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (req : Unit × List Bool) (st : IhatUnlinkSimState wordIhatCarriers) :
    FunctionOracleComp Unit (List Bool × IhatUnlinkSimState wordIhatCarriers) :=
  let q := ihatUnlinkQueryDecoder.decode req.2
  (fun p => (encIhatUnlinkReplyFor q p.1, p.2)) <$>
    ihatUnlinkSimStep (cfg.toTyped n ck) b sampleKey doCommit doIssueProve doDerive
      doRedeemProve q st

private theorem computableInPolyTime_encSilentOption_encNat {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option ℕ} (hf : ComputableInPolyTime f encIn (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => encSilentOption encNat (f x)) encIn encBits :=
  (ComputableInPolyTime.of_eq (encIn := encSilentOption encNat) (encOut := encBits)
    (f := fun o => encSilentOption encNat o) fun _ => rfl).comp hf

private theorem computableInPolyTime_encSilentOption_redeemReq {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option (IhatRedeemRequest (List Bool) (List Bool))}
    (hf : ComputableInPolyTime f encIn (encSilentOption encIhatRedeemRequest)) :
    ComputableInPolyTime (fun x => encSilentOption encIhatRedeemRequest (f x)) encIn encBits :=
  (ComputableInPolyTime.of_eq (encIn := encSilentOption encIhatRedeemRequest) (encOut := encBits)
    (f := fun o => encSilentOption encIhatRedeemRequest o) fun _ => rfl).comp hf

private theorem computableInPolyTime_encProd_issueReply {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ℕ × IhatIssueRequest (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn (encProd encNat encIhatIssueRequest)) :
    ComputableInPolyTime (fun x => encProd encNat encIhatIssueRequest (f x)) encIn encBits :=
  (ComputableInPolyTime.of_eq (encIn := encProd encNat encIhatIssueRequest) (encOut := encBits)
    (f := fun p => encProd encNat encIhatIssueRequest p) fun _ => rfl).comp hf

private abbrev encUnlinkCall {Caller : Type} (callerEnc : Caller ↪ List Bool) :=
  encHandlerCall callerEnc (encFinEnum Unit) encIhatUnlinkSimState

private abbrev encUnlinkOut := encProd encBits encIhatUnlinkSimState
private abbrev encUnlinkIS := encProd encBits encBits
private abbrev encUnlinkIF := encProd encNat encBits
private abbrev encUnlinkRed :=
  encProd encNat (encProd (encList encBits)
    (encProd encBits (encProd encBits (encProd encNat encNat))))
private abbrev encUnlinkChal :=
  encProd encNat (encProd encNat (encProd (encList encBits)
    (encProd encBits (encProd encBits (encProd encNat (encProd encNat encNat))))))

private theorem isOraclePPTOn_ihatUnlinkSimStep_issueStart {Caller : Type}
    {callerEnc : Caller ↪ List Bool}
    {sampleKey : Caller → FunctionOracleComp Unit (List Bool)}
    {doCommit : Caller → IhatComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : Caller → ℕ → IhatIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    (hsk : IsOraclePPTOn callerEnc encBits sampleKey)
    (hdc : IsOraclePPTOn (encProd callerEnc encIhatComMsg) (encProd encNat encBits)
      (fun p => doCommit p.1 p.2))
    (hdi : IsOraclePPTOn (encProd callerEnc (encProd encNat encIhatIssueStmt)) encBits
      (fun p => doIssueProve p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd (encUnlinkCall callerEnc) encUnlinkIS) encUnlinkOut
      (fun p => do
        let nfKey ← sampleKey p.1.1
        let cidc ← doCommit p.1.1 ⟨nfKey, p.2.2⟩
        let pf ← doIssueProve p.1.1 cidc.1 ⟨p.2.2, cidc.2⟩
        let pid := p.1.2.2.pending.length
        return (encProd encNat encIhatIssueRequest (pid, ⟨cidc.2, pf⟩),
          { p.1.2.2 with
            pending := p.1.2.2.pending ++ [some ⟨cidc.1, p.2.1, p.2.2, nfKey, cidc.2⟩] })) := by
  dsimp only [encUnlinkOut, encUnlinkCall, encHandlerCall, encUnlinkIS]
  let e0 := encProd (encProd callerEnc (encProd (encProd (encFinEnum Unit) encBits)
    encIhatUnlinkSimState)) (encProd encBits encBits)
  refine IsOraclePPTOn.bind_with (middle := encBits) (hsk.preprocess (by realize_ppt)) ?_
  refine IsOraclePPTOn.bind_with (middle := encProd encNat encBits)
    (hdc.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : ((Caller × (Unit × List Bool) × IhatUnlinkSimState wordIhatCarriers) ×
          List Bool × List Bool) × List Bool => (p.1.1.1, (⟨p.2, p.1.2.2⟩ :
            IhatComMsg (List Bool) (List Bool))))
      (encProd e0 encBits) (encProd callerEnc encIhatComMsg))) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits)
    (hdi.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : (((Caller × (Unit × List Bool) × IhatUnlinkSimState wordIhatCarriers) ×
          List Bool × List Bool) × List Bool) × (ℕ × List Bool) =>
        (p.1.1.1.1, p.2.1, (⟨p.1.1.2.2, p.2.2⟩ : IhatIssueStmt (List Bool) (List Bool))))
      (encProd (encProd e0 encBits) (encProd encNat encBits))
      (encProd callerEnc (encProd encNat encIhatIssueStmt)))) ?_
  refine ComputableInPolyTime.isOraclePPTOn ?_
  let e3 := encProd (encProd (encProd e0 encBits) (encProd encNat encBits)) encBits
  have hpid : ComputableInPolyTime
      (fun x : ((((Caller × (Unit × List Bool) × IhatUnlinkSimState wordIhatCarriers) ×
          List Bool × List Bool) × List Bool) × (ℕ × List Bool)) × List Bool =>
        x.1.1.1.1.2.2.pending.length) e3 encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list _).comp (by realize_ppt : ComputableInPolyTime _ e3 _))
  have hrep : ComputableInPolyTime
      (fun x : ((((Caller × (Unit × List Bool) × IhatUnlinkSimState wordIhatCarriers) ×
          List Bool × List Bool) × List Bool) × (ℕ × List Bool)) × List Bool =>
        encProd encNat encIhatIssueRequest (x.1.1.1.1.2.2.pending.length, ⟨x.1.2.2, x.2⟩))
      e3 encBits :=
    computableInPolyTime_encProd_issueReply (hpid.prod (by realize_ppt))
  realize_ppt

private theorem isOraclePPTOn_ihatUnlinkSimStep_issueFinish {Caller : Type}
    {callerEnc : Caller ↪ List Bool} (cfg : WordIhatConfig)
    {n : Caller → ℕ} {ck : Caller → List Bool}
    (hn : ComputableInPolyTime n callerEnc encUnary)
    (hck : ComputableInPolyTime ck callerEnc encBits) :
    IsOraclePPTOn (Operation := Unit) (encProd (encUnlinkCall callerEnc) encUnlinkIF) encUnlinkOut
      (fun p =>
        (p.1.2.2.pending[p.2.1]?).elim
          (pure (encSilentOption encNat none, p.1.2.2))
          fun o => o.elim
            (pure (encSilentOption encNat none, p.1.2.2))
            fun pend =>
              let pending' := p.1.2.2.pending.set p.2.1 none
              if cfg.sig.verify pend.pk (cfg.tag (n p.1.1) (ck p.1.1) pend.c pend.ctxIss)
                  p.2.2 then
                let tid := p.1.2.2.tokens.length
                pure (encSilentOption encNat (some tid),
                  { p.1.2.2 with
                    pending := pending'
                    tokens := p.1.2.2.tokens ++
                      [⟨pend.cid, pend.pk, pend.ctxIss, pend.nfKey, pend.c, p.2.2⟩] })
              else pure (encSilentOption encNat none, { p.1.2.2 with pending := pending' })) := by
  dsimp only [encUnlinkOut, encUnlinkCall, encHandlerCall, encUnlinkIF]
  refine IsOraclePPTOn.optionElim (payload := encSilentOption encIhatUnlinkSimPending)
    (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.optionElim (payload := encIhatUnlinkSimPending)
    (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.cond (by realize_ppt) ?_ (by realize_ppt)
  refine ComputableInPolyTime.isOraclePPTOn ?_
  let eFin := encProd (encProd (encProd
      (encProd callerEnc (encProd (encProd (encFinEnum Unit) encBits) encIhatUnlinkSimState))
      (encProd encNat encBits)) (encSilentOption encIhatUnlinkSimPending)) encIhatUnlinkSimPending
  have htid : ComputableInPolyTime
      (fun x : (((Caller × (Unit × List Bool) × IhatUnlinkSimState wordIhatCarriers) ×
          ℕ × List Bool) × Option (IhatUnlinkSimPending wordIhatCarriers)) ×
          IhatUnlinkSimPending wordIhatCarriers =>
        encSilentOption encNat (some x.1.1.1.2.2.tokens.length)) eFin encBits :=
    computableInPolyTime_encSilentOption_encNat
      ((ComputableInPolyTime.optionSome encNat).comp
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list _).comp
            (by realize_ppt : ComputableInPolyTime _ eFin _))))
  realize_ppt

private theorem isOraclePPTOn_ihatUnlinkSimStep_proveRedeem {γ Caller : Type}
    {encIn : γ ↪ List Bool} {callerEnc : Caller ↪ List Bool} (cfg : WordIhatConfig)
    {caller : γ → Caller} {n : Caller → ℕ} {ck : Caller → List Bool}
    {tid showIdx : γ → ℕ} {ht : γ → IhatSimToken wordIhatCarriers}
    {params : γ → IHAT.RedeemParams wordIhatTypes}
    {stFail stSucc : γ → IhatUnlinkSimState wordIhatCarriers}
    {doDerive : Caller → ℕ → List Bool → IhatDeriveArg (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    {doRedeemProve : Caller → ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hcaller : ComputableInPolyTime caller encIn callerEnc)
    (hn : ComputableInPolyTime n callerEnc encUnary)
    (hck : ComputableInPolyTime ck callerEnc encBits)
    (htid : ComputableInPolyTime tid encIn encNat)
    (hshow : ComputableInPolyTime showIdx encIn encNat)
    (hht : ComputableInPolyTime ht encIn encIhatSimToken)
    (hparams : ComputableInPolyTime params encIn encIhatRedeemParams)
    (hstFail : ComputableInPolyTime stFail encIn encIhatUnlinkSimState)
    (hstSucc : ComputableInPolyTime stSucc encIn encIhatUnlinkSimState)
    (hdd : IsOraclePPTOn (encProd callerEnc (encProd encNat (encProd encBits encIhatDeriveArg)))
      encBits (fun p => doDerive p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hdr : IsOraclePPTOn
      (encProd callerEnc (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
      (encSilentOption encBits) (fun p => doRedeemProve p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    IsOraclePPTOn encIn encUnlinkOut
      (fun x =>
        let tgt := cfg.tag (n (caller x)) (ck (caller x)) (ht x).c (ht x).ctxIss
        (List.findLastMatchIdx? (fun pk => cfg.sig.verify pk tgt (ht x).sig)
            (params x).anchors).elim
          (pure (encSilentOption encIhatRedeemRequest none, stFail x))
          fun idx => do
            let nf ← doDerive (caller x) (tid x) (ht x).nfKey ⟨(params x).ctxRed, showIdx x⟩
            let pf? ← doRedeemProve (caller x) (ht x).cid
              (IhatRedeemStmt.ofParams (params x) nf) ⟨idx, showIdx x, (ht x).sig⟩
            pure (pf?.elim
              (encSilentOption encIhatRedeemRequest none, stFail x)
              fun pf => (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩), stSucc x))) := by
  dsimp only [encUnlinkOut]
  have hn' : ComputableInPolyTime (fun x => n (caller x)) encIn encUnary := hn.comp hcaller
  have hck' : ComputableInPolyTime (fun x => ck (caller x)) encIn encBits := hck.comp hcaller
  have hfind : ComputableInPolyTime
      (fun x => List.findLastMatchIdx?
        (fun pk => cfg.sig.verify pk (cfg.tag (n (caller x)) (ck (caller x)) (ht x).c
          (ht x).ctxIss) (ht x).sig) (params x).anchors)
      encIn (encSilentOption encUnary) :=
    computableInPolyTime_findLastMatchIdxWithInput (by realize_ppt) (by realize_ppt)
  refine IsOraclePPTOn.optionElim hfind (by realize_ppt) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits)
    (hdd.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : γ × ℕ => (caller p.1, tid p.1, (ht p.1).nfKey,
        (⟨(params p.1).ctxRed, showIdx p.1⟩ : IhatDeriveArg (List Bool))))
      (encProd encIn encUnary)
      (encProd callerEnc (encProd encNat (encProd encBits encIhatDeriveArg))))) ?_
  have hidxBin : ComputableInPolyTime (fun x : (γ × ℕ) × List Bool => x.1.2)
      (encProd (encProd encIn encUnary) encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  refine IsOraclePPTOn.bind_with (middle := encSilentOption encBits)
    (hdr.preprocess (by realize_ppt : ComputableInPolyTime
      (fun x : (γ × ℕ) × List Bool => (caller x.1.1, (ht x.1.1).cid,
        IhatRedeemStmt.ofParams (params x.1.1) x.2,
        (⟨x.1.2, showIdx x.1.1, (ht x.1.1).sig⟩ : IhatRedeemAux wordIhatCarriers)))
      (encProd (encProd encIn encUnary) encBits)
      (encProd callerEnc (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux))))) ?_
  refine ComputableInPolyTime.isOraclePPTOn ?_
  refine ComputableInPolyTime.optionElimWithInput (encB := encBits) (by realize_ppt)
    (by realize_ppt) ?_
  refine ComputableInPolyTime.prod ?_ (by realize_ppt)
  exact computableInPolyTime_encSilentOption_redeemReq
    ((ComputableInPolyTime.optionSome encIhatRedeemRequest).comp (by realize_ppt))

private theorem isOraclePPTOn_ihatUnlinkSimStep_redeem {Caller : Type}
    {callerEnc : Caller ↪ List Bool} (cfg : WordIhatConfig)
    {n : Caller → ℕ} {ck : Caller → List Bool}
    {doDerive : Caller → ℕ → List Bool → IhatDeriveArg (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    {doRedeemProve : Caller → ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hn : ComputableInPolyTime n callerEnc encUnary)
    (hck : ComputableInPolyTime ck callerEnc encBits)
    (hdd : IsOraclePPTOn (encProd callerEnc (encProd encNat (encProd encBits encIhatDeriveArg)))
      encBits (fun p => doDerive p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hdr : IsOraclePPTOn
      (encProd callerEnc (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
      (encSilentOption encBits) (fun p => doRedeemProve p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    IsOraclePPTOn (encProd (encUnlinkCall callerEnc) encUnlinkRed) encUnlinkOut
      (fun p =>
        (p.1.2.2.tokens[p.2.1]?).elim
          (pure (encSilentOption encIhatRedeemRequest none, p.1.2.2))
          fun ht =>
            if IHAT.collidesWithChallenge p.1.2.2.chalQueries p.2.1 p.2.2.2.1
                p.2.2.2.2.2.1 then
              pure (encSilentOption encIhatRedeemRequest none, p.1.2.2)
            else
              let params : IHAT.RedeemParams wordIhatTypes :=
                ⟨p.2.2.1, ht.ctxIss, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2⟩
              if !(IHAT.validAnchorSet p.2.2.1 &&
                  (cfg.toTyped (n p.1.1) (ck p.1.1)).withinCaps params &&
                  decide (p.2.2.2.2.2.1 < p.2.2.2.2.2.2)) then
                pure (encSilentOption encIhatRedeemRequest none, p.1.2.2)
              else
                let tgt := cfg.tag (n p.1.1) (ck p.1.1) ht.c ht.ctxIss
                (List.findLastMatchIdx? (fun pk => cfg.sig.verify pk tgt ht.sig) p.2.2.1).elim
                  (pure (encSilentOption encIhatRedeemRequest none, p.1.2.2))
                  fun idx => do
                    let nf ← doDerive p.1.1 p.2.1 ht.nfKey ⟨p.2.2.2.1, p.2.2.2.2.2.1⟩
                    let pf? ← doRedeemProve p.1.1 ht.cid (IhatRedeemStmt.ofParams params nf)
                      ⟨idx, p.2.2.2.2.2.1, ht.sig⟩
                    pure (pf?.elim
                      (encSilentOption encIhatRedeemRequest none, p.1.2.2)
                      fun pf => (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                        { p.1.2.2 with
                          normQueries := ⟨p.2.1, p.2.2.2.1, p.2.2.2.2.2.1⟩ ::
                            p.1.2.2.normQueries }))) := by
  dsimp only [encUnlinkOut, encUnlinkCall, encHandlerCall, encUnlinkRed]
  refine IsOraclePPTOn.optionElim (payload := encIhatSimToken) (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  exact isOraclePPTOn_ihatUnlinkSimStep_proveRedeem cfg
    (encIn := encProd (encProd (encUnlinkCall callerEnc) encUnlinkRed) encIhatSimToken)
    (caller := fun x => x.1.1.1) (tid := fun x => x.1.2.1) (showIdx := fun x => x.1.2.2.2.2.2.1)
    (ht := Prod.snd)
    (params := fun x => ⟨x.1.2.2.1, x.2.ctxIss, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.2⟩)
    (stFail := fun x => x.1.1.2.2)
    (stSucc := fun x => { x.1.1.2.2 with
      normQueries := ⟨x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2.2.1⟩ :: x.1.1.2.2.normQueries })
    (by realize_ppt) hn hck (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hdd hdr

private theorem isOraclePPTOn_ihatUnlinkSimStep_challenge {Caller : Type}
    {callerEnc : Caller ↪ List Bool} (cfg : WordIhatConfig)
    {n : Caller → ℕ} {ck : Caller → List Bool} {b : Caller → Bool}
    {doDerive : Caller → ℕ → List Bool → IhatDeriveArg (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    {doRedeemProve : Caller → ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hn : ComputableInPolyTime n callerEnc encUnary)
    (hck : ComputableInPolyTime ck callerEnc encBits)
    (hb : ComputableInPolyTime b callerEnc encBool)
    (hdd : IsOraclePPTOn (encProd callerEnc (encProd encNat (encProd encBits encIhatDeriveArg)))
      encBits (fun p => doDerive p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hdr : IsOraclePPTOn
      (encProd callerEnc (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
      (encSilentOption encBits) (fun p => doRedeemProve p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    IsOraclePPTOn (encProd (encUnlinkCall callerEnc) encUnlinkChal) encUnlinkOut
      (fun p =>
        (p.1.2.2.tokens[p.2.1]?).elim
          (pure (encSilentOption encIhatRedeemRequest none, p.1.2.2))
          fun ht0 =>
            (p.1.2.2.tokens[p.2.2.1]?).elim
              (pure (encSilentOption encIhatRedeemRequest none, p.1.2.2))
              fun ht1 =>
                if !IhatUnlink.chalAdmBool p.1.2.2 ht0 ht1 p.2.1 p.2.2.1 p.2.2.2.1
                    p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 then
                  pure (encSilentOption encIhatRedeemRequest none, p.1.2.2)
                else
                  let st' := { p.1.2.2 with
                    chalQueries := ⟨p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.1,
                      p.2.2.2.2.2.2.2.1⟩ :: p.1.2.2.chalQueries }
                  let params : IHAT.RedeemParams wordIhatTypes :=
                    ⟨p.2.2.2.1, ht0.ctxIss, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩
                  if !(cfg.toTyped (n p.1.1) (ck p.1.1)).withinCaps params then
                    pure (encSilentOption encIhatRedeemRequest none, st')
                  else
                    let tid := if b p.1.1 then p.2.2.1 else p.2.1
                    let ht := if b p.1.1 then ht1 else ht0
                    let showIdx :=
                      if b p.1.1 then p.2.2.2.2.2.2.2.1 else p.2.2.2.2.2.2.1
                    let tgt := cfg.tag (n p.1.1) (ck p.1.1) ht.c ht.ctxIss
                    (List.findLastMatchIdx? (fun pk => cfg.sig.verify pk tgt ht.sig)
                        p.2.2.2.1).elim
                      (pure (encSilentOption encIhatRedeemRequest none, st'))
                      fun idx => do
                        let nf ← doDerive p.1.1 tid ht.nfKey ⟨p.2.2.2.2.1, showIdx⟩
                        let pf? ← doRedeemProve p.1.1 ht.cid (IhatRedeemStmt.ofParams params nf)
                          ⟨idx, showIdx, ht.sig⟩
                        pure (pf?.elim
                          (encSilentOption encIhatRedeemRequest none, st')
                          fun pf => (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩),
                            st'))) := by
  dsimp only [encUnlinkOut, encUnlinkCall, encHandlerCall, encUnlinkChal]
  refine IsOraclePPTOn.optionElim (payload := encIhatSimToken) (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.optionElim (payload := encIhatSimToken) (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  exact isOraclePPTOn_ihatUnlinkSimStep_proveRedeem cfg
    (encIn := encProd (encProd (encProd (encUnlinkCall callerEnc) encUnlinkChal) encIhatSimToken)
      encIhatSimToken)
    (caller := fun x => x.1.1.1.1)
    (tid := fun x => if b x.1.1.1.1 then x.1.1.2.2.1 else x.1.1.2.1)
    (showIdx := fun x =>
      if b x.1.1.1.1 then x.1.1.2.2.2.2.2.2.2.1 else x.1.1.2.2.2.2.2.2.1)
    (ht := fun x => if b x.1.1.1.1 then x.2 else x.1.2)
    (params := fun x =>
      ⟨x.1.1.2.2.2.1, x.1.2.ctxIss, x.1.1.2.2.2.2.1, x.1.1.2.2.2.2.2.1, x.1.1.2.2.2.2.2.2.2.2⟩)
    (stFail := fun x => { x.1.1.1.2.2 with
      chalQueries := ⟨x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.2.1, x.1.1.2.2.2.2.2.2.1,
        x.1.1.2.2.2.2.2.2.2.1⟩ :: x.1.1.1.2.2.chalQueries })
    (stSucc := fun x => { x.1.1.1.2.2 with
      chalQueries := ⟨x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.2.1, x.1.1.2.2.2.2.2.2.1,
        x.1.1.2.2.2.2.2.2.2.1⟩ :: x.1.1.1.2.2.chalQueries })
    (by realize_ppt) hn hck (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hdd hdr

/-- Shared uniform strict oracle-PPT certificate for `ihatUnlinkSimStepWord` parameterized by any
caller encoding `callerEnc` and five strict oracle-PPT hook families (`sampleKey`, `doCommit`,
`doIssueProve`, `doDerive`, `doRedeemProve`). -/
theorem isOraclePPTOn_ihatUnlinkSimStepWord {Caller : Type} {callerEnc : Caller ↪ List Bool}
    (cfg : WordIhatConfig)
    {n : Caller → ℕ} {ck : Caller → List Bool} {b : Caller → Bool}
    {sampleKey : Caller → FunctionOracleComp Unit (List Bool)}
    {doCommit : Caller → IhatComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : Caller → ℕ → IhatIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    {doDerive : Caller → ℕ → List Bool → IhatDeriveArg (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    {doRedeemProve : Caller → ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hn : ComputableInPolyTime n callerEnc encUnary)
    (hck : ComputableInPolyTime ck callerEnc encBits)
    (hb : ComputableInPolyTime b callerEnc encBool)
    (hsk : IsOraclePPTOn callerEnc encBits sampleKey)
    (hdc : IsOraclePPTOn (encProd callerEnc encIhatComMsg) (encProd encNat encBits)
      (fun p => doCommit p.1 p.2))
    (hdi : IsOraclePPTOn (encProd callerEnc (encProd encNat encIhatIssueStmt)) encBits
      (fun p => doIssueProve p.1 p.2.1 p.2.2))
    (hdd : IsOraclePPTOn (encProd callerEnc (encProd encNat (encProd encBits encIhatDeriveArg)))
      encBits (fun p => doDerive p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hdr : IsOraclePPTOn
      (encProd callerEnc (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
      (encSilentOption encBits) (fun p => doRedeemProve p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    IsOraclePPTOn (encHandlerCall callerEnc (encFinEnum Unit) encIhatUnlinkSimState)
      (encProd encBits encIhatUnlinkSimState)
      (fun p => ihatUnlinkSimStepWord cfg (n p.1) (ck p.1) (b p.1)
        (sampleKey p.1) (doCommit p.1) (doIssueProve p.1) (doDerive p.1) (doRedeemProve p.1)
        p.2.1 p.2.2) := by
  let encSumQ := encSum encUnlinkIS (encSum encUnlinkIF (encSum encUnlinkRed encUnlinkChal))
  have hqDec : ComputableInPolyTime
      (fun p : Caller × (Unit × List Bool) × IhatUnlinkSimState wordIhatCarriers =>
        ihatUnlinkQueryDecoder.decode p.2.1.2)
      (encUnlinkCall callerEnc) encIhatUnlinkQuery := by realize_ppt
  have hqSum : ComputableInPolyTime
      (fun p : Caller × (Unit × List Bool) × IhatUnlinkSimState wordIhatCarriers =>
        ihatUnlinkQueryEquivSum (ihatUnlinkQueryDecoder.decode p.2.1.2))
      (encUnlinkCall callerEnc) encSumQ :=
    (ComputableInPolyTime.of_eq (f := ihatUnlinkQueryEquivSum)
      (encIn := encIhatUnlinkQuery) (encOut := encSumQ) fun _ => rfl).comp hqDec
  have hcomb := IsOraclePPTOn.sumElim hqSum
    (isOraclePPTOn_ihatUnlinkSimStep_issueStart hsk hdc hdi)
    (IsOraclePPTOn.sumElimSnd (isOraclePPTOn_ihatUnlinkSimStep_issueFinish cfg hn hck)
      (IsOraclePPTOn.sumElimSnd (isOraclePPTOn_ihatUnlinkSimStep_redeem cfg hn hck hdd hdr)
        (isOraclePPTOn_ihatUnlinkSimStep_challenge cfg hn hck hb hdd hdr)))
  refine hcomb.of_eq fun p => ?_
  dsimp only [ihatUnlinkSimStepWord]
  cases ihatUnlinkQueryDecoder.decode p.2.1.2 with
  | issueStart pk ctxIss =>
    simp only [ihatUnlinkQueryEquivSum, Equiv.coe_fn_mk, Sum.elim_inl,
      ihatUnlinkSimStep, encIhatUnlinkReplyFor, map_bind]
    rfl
  | issueFinish pid resp =>
    simp only [ihatUnlinkQueryEquivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
      ihatUnlinkSimStep, encIhatUnlinkReplyFor, WordIhatConfig.toTyped,
      WordSignatureScheme.toScheme]
    cases p.2.2.pending[pid]? with
    | none => simp only [Option.elim_none, map_pure]
    | some o => cases o with
      | none => simp only [Option.elim_some, Option.elim_none, map_pure]
      | some pend =>
        simp only [Option.elim_some]
        by_cases hv : cfg.sig.verify pend.pk (cfg.tag (n p.1) (ck p.1) pend.c pend.ctxIss) resp =
            true
        · simp only [hv, ↓reduceIte, map_pure]
        · simp only [Bool.not_eq_true] at hv
          simp only [hv, Bool.false_eq_true, ↓reduceIte, map_pure]
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    simp only [ihatUnlinkQueryEquivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
      ihatUnlinkSimStep, encIhatUnlinkReplyFor, IhatConfig.withinCaps, WordIhatConfig.toTyped,
      WordSignatureScheme.toScheme]
    cases p.2.2.tokens[tid]? with
    | none => simp only [Option.elim_none, map_pure]
    | some ht =>
      simp only [Option.elim_some]
      by_cases hcol : IHAT.collidesWithChallenge p.2.2.chalQueries tid ctxRed showIndex = true
      · simp only [hcol, ↓reduceIte, map_pure]
      · simp only [Bool.not_eq_true] at hcol
        simp only [hcol, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : (IHAT.validAnchorSet anchors &&
            (withinCap (cfg.maxShowsCap (n p.1)) maxShows &&
              withinCap (cfg.maxAnchorsCap (n p.1)) anchors.length) &&
            decide (showIndex < maxShows)) = true
        · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases List.findLastMatchIdx? (fun pk =>
              cfg.sig.verify pk (cfg.tag (n p.1) (ck p.1) ht.c ht.ctxIss) ht.sig) anchors with
          | none => simp only [Option.elim_none, map_pure]
          | some idx =>
            simp only [Option.elim_some, map_bind]
            exact congrArg _ (funext fun _ => congrArg _ (funext fun pf? => by
              cases pf? <;> simp only [Option.elim_none, Option.elim_some, map_pure]))
        · simp only [Bool.not_eq_true] at hok
          simp only [hok, Bool.not_false, ↓reduceIte, map_pure]
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    simp only [ihatUnlinkQueryEquivSum, Equiv.coe_fn_mk, Sum.elim_inr, ihatUnlinkSimStep,
      encIhatUnlinkReplyFor, IhatConfig.withinCaps, WordIhatConfig.toTyped,
      WordSignatureScheme.toScheme]
    cases p.2.2.tokens[tid0]? with
    | none => simp only [Option.elim_none, map_pure]
    | some ht0 => cases p.2.2.tokens[tid1]? with
      | none => simp only [Option.elim_some, Option.elim_none, map_pure]
      | some ht1 =>
        simp only [Option.elim_some]
        rw [IhatUnlink.chalAdmBool_eq (C := wordIhatCarriers)]
        by_cases hadm : IhatUnlink.chalAdmBool p.2.2 ht0 ht1 tid0 tid1 anchors ctxRed
            showIndex0 showIndex1 maxShows = true
        · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hcaps : (withinCap (cfg.maxShowsCap (n p.1)) maxShows &&
              withinCap (cfg.maxAnchorsCap (n p.1)) anchors.length) = true
          · simp only [hcaps, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases List.findLastMatchIdx? (fun pk =>
                cfg.sig.verify pk (cfg.tag (n p.1) (ck p.1) (if b p.1 then ht1 else ht0).c
                  (if b p.1 then ht1 else ht0).ctxIss) (if b p.1 then ht1 else ht0).sig)
                anchors with
            | none => simp only [Option.elim_none, map_pure]
            | some idx =>
              simp only [Option.elim_some, map_bind]
              exact congrArg _ (funext fun _ => congrArg _ (funext fun pf? => by
                cases pf? <;> simp only [Option.elim_none, Option.elim_some, map_pure]))
          · simp only [Bool.not_eq_true] at hcaps
            simp only [hcaps, Bool.not_false, ↓reduceIte, map_pure]
        · simp only [Bool.not_eq_true] at hadm
          simp only [hadm, Bool.not_false, ↓reduceIte, map_pure]

/-- Decoding a raw `IHAT.UnlinkQuery` word and measuring its re-encoded length is polynomial-time
computable in unary. -/
@[fun_prop]
theorem computableInPolyTime_ihatUnlinkQuery_decode_length {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime
      (fun x => (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode (f x))).length)
      encIn encUnary :=
  ComputableInPolyTime.length_bits_comp
    (ihatUnlinkQueryDecoder.computableInPolyTime.comp hf).encoding_comp

/-- Shared additive encoded-state growth bound for `ihatUnlinkSimStepWord`, requiring only upper
bounds on the `nfKey`, `cid`, and `c` values emitted during `.issueStart`. -/
private theorem ihatUnlinkSimStepWord_state_growth (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool)
    (b : Bool)
    {sampleKey : FunctionOracleComp Unit (List Bool)}
    {doCommit : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool)}
    {doDerive : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool)}
    {doRedeemProve : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (req : Unit × List Bool) (st : IhatUnlinkSimState wordIhatCarriers)
    {nfCap cidCap comCap qCap : ℕ}
    (hqCap : (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode req.2)).length ≤ qCap)
    (hsk : ∀ nfKey ∈ sampleKey.support, nfKey.length ≤ nfCap)
    (hdc : ∀ m, ∀ cidc ∈ (doCommit m).support,
      (encNat cidc.1).length ≤ cidCap ∧ cidc.2.length ≤ comCap)
    {res : List Bool × IhatUnlinkSimState wordIhatCarriers}
    (hres : res ∈ (ihatUnlinkSimStepWord cfg n ck b sampleKey doCommit doIssueProve
      doDerive doRedeemProve req st).support) :
    (encIhatUnlinkSimState res.2).length ≤
      (encIhatUnlinkSimState st).length + 8 * qCap + 8 * nfCap + 8 * cidCap + 4 * comCap + 48 := by
  rw [ihatUnlinkSimStepWord] at hres
  have hpure_le : ∀ {α} {r a : α} {st' : IhatUnlinkSimState wordIhatCarriers},
      (r, st') ∈ (pure (a, st) : FunctionOracleComp Unit _).support →
      (encIhatUnlinkSimState st').length ≤
        (encIhatUnlinkSimState st).length + 8 * qCap + 8 * nfCap + 8 * cidCap + 4 * comCap +
          48 := fun {_ _ _ _} hm => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hm)
    omega
  cases hq : ihatUnlinkQueryDecoder.decode req.2 with
  | issueStart pk ctxIss =>
    rw [hq] at hres hqCap
    simp only [ihatUnlinkSimStep] at hres
    supp_cases hres with ⟨⟨_, _⟩, ⟨nfKey, hnf, ⟨cid, c⟩, hcidc, _, _, hpure⟩, rfl⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj hpure
    have hnfL := hsk nfKey hnf
    obtain ⟨hcidL, hcL⟩ := hdc ⟨nfKey, ctxIss⟩ (cid, c) hcidc
    have happ :
        (encList (encSilentOption encIhatUnlinkSimPending)
          (st.pending ++ [some ⟨cid, pk, ctxIss, nfKey, c⟩])).length =
        (encList (encSilentOption encIhatUnlinkSimPending) st.pending).length +
          (2 * (encSilentOption encIhatUnlinkSimPending (some ⟨cid, pk, ctxIss, nfKey, c⟩)).length
            + 1) := by
      simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, List.length_append, List.length_singleton]
      omega
    dsimp only at hcidL hcL ⊢
    enc_len [encIhatUnlinkQuery, encOfEquiv_apply, ihatUnlinkQueryEquivSum, Equiv.coe_fn_mk,
      encIhatUnlinkSimState, ihatUnlinkSimStateEquiv, encIhatUnlinkSimPending_apply,
      encSilentOption_some] at hqCap happ ⊢
  | issueFinish pid resp =>
    rw [hq] at hres hqCap
    supp_cases hres with ⟨⟨r, st'⟩, hstep, rfl⟩
    simp only [ihatUnlinkSimStep] at hstep
    rcases hget : st.pending[pid]? with _ | _ | pend <;> simp only [hget] at hstep
    · exact hpure_le hstep
    · exact hpure_le hstep
    · split at hstep
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hstep)
        have hfin := length_encIhatUnlinkSimState_issueFinish_le st pid pend resp hget
        have hresp : resp.length ≤ qCap := by
          enc_len [encIhatUnlinkQuery, encOfEquiv_apply, ihatUnlinkQueryEquivSum,
            Equiv.coe_fn_mk] at hqCap
        dsimp only
        omega
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hstep)
        exact (length_encIhatUnlinkSimState_issueFinish_reject_le st pid pend hget).trans (by omega)
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    rw [hq] at hres hqCap
    supp_cases hres with ⟨⟨r, st'⟩, hstep, rfl⟩
    simp only [ihatUnlinkSimStep] at hstep
    rcases htok : st.tokens[tid]? with _ | ht <;> simp only [htok] at hstep
    · exact hpure_le hstep
    · split at hstep
      · exact hpure_le hstep
      · split at hstep
        · exact hpure_le hstep
        · rcases hidx : List.findLastMatchIdx? _ anchors with _ | idx <;> rw [hidx] at hstep
          · exact hpure_le hstep
          · supp_cases hstep with ⟨_, _, pf?, _, hpost⟩
            rcases pf? with _ | pf
            · exact hpure_le hpost
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hpost)
              dsimp only
              enc_len [encIhatUnlinkQuery, encOfEquiv_apply, ihatUnlinkQueryEquivSum,
                Equiv.coe_fn_mk, encIhatUnlinkSimState, ihatUnlinkSimStateEquiv,
                encIhatUnlinkNormRecord_apply] at hqCap ⊢
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    rw [hq] at hres hqCap
    supp_cases hres with ⟨⟨r, st'⟩, hstep, rfl⟩
    simp only [ihatUnlinkSimStep] at hstep
    rcases h0 : st.tokens[tid0]? with _ | ht0 <;> simp only [h0] at hstep
    · exact hpure_le hstep
    · rcases h1 : st.tokens[tid1]? with _ | ht1 <;> simp only [h1] at hstep
      · exact hpure_le hstep
      · let stC := { st with chalQueries :=
          ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: st.chalQueries }
        have hchalPure : ∀ {α} {r a : α} {st' : IhatUnlinkSimState wordIhatCarriers},
            (r, st') ∈ (pure (a, stC) : FunctionOracleComp Unit _).support →
            (encIhatUnlinkSimState st').length ≤
              (encIhatUnlinkSimState st).length + 8 * qCap + 8 * nfCap + 8 * cidCap + 4 * comCap +
                48 := fun {_ _ _ _} hm => by
          obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hm)
          enc_len [stC, encIhatUnlinkQuery, encOfEquiv_apply, ihatUnlinkQueryEquivSum,
            Equiv.coe_fn_mk, encIhatUnlinkSimState, ihatUnlinkSimStateEquiv,
            encIhatUnlinkChalRecord_apply] at hqCap ⊢
        split at hstep
        · exact hpure_le hstep
        · split at hstep
          · exact hchalPure hstep
          · rcases hidx : List.findLastMatchIdx? _ anchors with _ | idx <;> rw [hidx] at hstep
            · exact hchalPure hstep
            · supp_cases hstep with ⟨_, _, pf?, _, hpost⟩
              cases pf? <;> exact hchalPure hpost

/-- Wrapper around `ihatUnlinkSimStepWord_state_growth` when `hdc` only needs to hold for
commitment messages bounded by `2 * nfCap + 1 + qCap`. -/
private theorem ihatUnlinkSimStepWord_state_growth_of_bounded_commit (cfg : WordIhatConfig) (n : ℕ)
    (ck : List Bool) (b : Bool)
    {sampleKey : FunctionOracleComp Unit (List Bool)}
    {doCommit : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool)}
    {doDerive : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool)}
    {doRedeemProve : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (req : Unit × List Bool) (st : IhatUnlinkSimState wordIhatCarriers)
    {nfCap cidCap comCap qCap : ℕ}
    (hqCap : (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode req.2)).length ≤ qCap)
    (hsk : ∀ nfKey ∈ sampleKey.support, nfKey.length ≤ nfCap)
    (hdc : ∀ m, (encIhatComMsg m).length ≤ 2 * nfCap + 1 + qCap →
      ∀ cidc ∈ (doCommit m).support, (encNat cidc.1).length ≤ cidCap ∧ cidc.2.length ≤ comCap)
    {res : List Bool × IhatUnlinkSimState wordIhatCarriers}
    (hres : res ∈ (ihatUnlinkSimStepWord cfg n ck b sampleKey doCommit doIssueProve
      doDerive doRedeemProve req st).support) :
    (encIhatUnlinkSimState res.2).length ≤
      (encIhatUnlinkSimState st).length + 8 * qCap + 8 * nfCap + 8 * cidCap + 4 * comCap + 48 := by
  let M := 2 * nfCap + 1 + qCap
  let doCommit' (m : IhatComMsg (List Bool) (List Bool)) :
      FunctionOracleComp Unit (ℕ × List Bool) :=
    if (encIhatComMsg m).length ≤ M then doCommit m else pure (0, [])
  have hdc' : ∀ m, ∀ cidc ∈ (doCommit' m).support,
      (encNat cidc.1).length ≤ cidCap ∧ cidc.2.length ≤ comCap := by
    intro m cidc hcidc
    by_cases hm : (encIhatComMsg m).length ≤ M
    · simp only [doCommit', hm, ↓reduceIte] at hcidc
      exact hdc m hm cidc hcidc
    · simp only [doCommit', hm, ↓reduceIte] at hcidc
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hcidc
      exact ⟨by simp [encNat], Nat.zero_le _⟩
  have hres' : res ∈ (ihatUnlinkSimStepWord cfg n ck b sampleKey doCommit' doIssueProve
      doDerive doRedeemProve req st).support := by
    rw [ihatUnlinkSimStepWord] at hres ⊢
    cases hq : ihatUnlinkQueryDecoder.decode req.2 with
    | issueStart pk ctxIss =>
      rw [hq] at hres hqCap
      simp only [ihatUnlinkSimStep] at hres ⊢
      supp_cases hres with ⟨p, ⟨nfKey, hnf, cidc, hcidc, pf, hpf, hpure⟩, rfl⟩
      have hnfL := hsk nfKey hnf
      have hctxL : ctxIss.length ≤ qCap := by
        enc_len [encIhatUnlinkQuery, encOfEquiv_apply, ihatUnlinkQueryEquivSum,
          Equiv.coe_fn_mk] at hqCap
      have hmLen : (encIhatComMsg ⟨nfKey, ctxIss⟩).length ≤ M := by
        enc_len [encIhatComMsg_apply, M]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨p, ?_, rfl⟩
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨nfKey, hnf,
        OracleComp.mem_supportWith_bind_iff.mpr ⟨cidc,
          by simpa only [doCommit', hmLen, ↓reduceIte] using hcidc,
          OracleComp.mem_supportWith_bind_iff.mpr ⟨pf, hpf, hpure⟩⟩⟩
    | issueFinish pid resp => rw [hq] at hres; exact hres
    | redeem tid anchors ctxRed chal showIndex maxShows => rw [hq] at hres; exact hres
    | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
      rw [hq] at hres; exact hres
  exact ihatUnlinkSimStepWord_state_growth cfg n ck b req st hqCap hsk hdc' hres'

/-- Shared uniform strict oracle-PPT certificate for an `IHAT-UNLINK` word game loop: sample a
random bit `b ← ProbComp.uniform Bool`, interpret `A n ck` under `ihatUnlinkSimStepWord`, and
return `decide (res.1 = b)`. -/
theorem isOraclePPTOn_ihatUnlinkGameLoopWord (cfg : WordIhatConfig)
    {sampleKey : (ℕ × List Bool) × Bool → FunctionOracleComp Unit (List Bool)}
    {doCommit : (ℕ × List Bool) × Bool → IhatComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : (ℕ × List Bool) × Bool → ℕ → IhatIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    {doDerive : (ℕ × List Bool) × Bool → ℕ → List Bool → IhatDeriveArg (List Bool) →
      FunctionOracleComp Unit (List Bool)}
    {doRedeemProve : (ℕ × List Bool) × Bool → ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hskPpt : IsOraclePPTOn (encProd (encProd encUnary encBits) encBool) encBits sampleKey)
    (hdcPpt : IsOraclePPTOn (encProd (encProd (encProd encUnary encBits) encBool) encIhatComMsg)
      (encProd encNat encBits) (fun p => doCommit p.1 p.2))
    (hdiPpt : IsOraclePPTOn
      (encProd (encProd (encProd encUnary encBits) encBool) (encProd encNat encIhatIssueStmt))
      encBits (fun p => doIssueProve p.1 p.2.1 p.2.2))
    (hddPpt : IsOraclePPTOn
      (encProd (encProd (encProd encUnary encBits) encBool)
        (encProd encNat (encProd encBits encIhatDeriveArg)))
      encBits (fun p => doDerive p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hdrPpt : IsOraclePPTOn
      (encProd (encProd (encProd encUnary encBits) encBool)
        (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
      (encSilentOption encBits) (fun p => doRedeemProve p.1 p.2.1 p.2.2.1 p.2.2.2))
    {nfCap cidCap comCap : ((ℕ × List Bool) × Bool) → List Bool → ℕ}
    (hnfPoly : ComputableInPolyTime (fun p : ((ℕ × List Bool) × Bool) × List Bool => nfCap p.1 p.2)
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encUnary)
    (hcidPoly : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List Bool => cidCap p.1 p.2)
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encUnary)
    (hcomPoly : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List Bool => comCap p.1 p.2)
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encUnary)
    (hsk : ∀ c w, ∀ nfKey ∈ (sampleKey c).support, nfKey.length ≤ nfCap c w)
    (hdc : ∀ c w m,
      (encIhatComMsg m).length ≤
        2 * nfCap c w + 1 + (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode w)).length →
      ∀ cidc ∈ (doCommit c m).support,
        (encNat cidc.1).length ≤ cidCap c w ∧ cidc.2.length ≤ comCap c w)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBool
      (fun p => do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let res ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (ihatUnlinkSimStepWord cfg p.1 p.2 b
                (sampleKey (p, b)) (doCommit (p, b)) (doIssueProve (p, b))
                (doDerive (p, b)) (doRedeemProve (p, b))))
            (A p.1 p.2)).run ⟨[], [], [], []⟩
        return decide (res.1 = b)) := by
  let encP := encProd encUnary encBits
  let encC := encProd encP encBool
  have hhand := isOraclePPTOn_ihatUnlinkSimStepWord cfg
    (callerEnc := encC) (n := fun c => c.1.1) (ck := fun c => c.1.2) (b := fun c => c.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hskPpt hdcPpt hdiPpt hddPpt hdrPpt
  let growth (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    8 * (encIhatUnlinkQuery (ihatUnlinkQueryDecoder.decode w)).length +
      8 * nfCap c w + 8 * cidCap c w + 4 * comCap c w + 48
  have hgrowthPoly : PolyBounded
      (fun pair : ((ℕ × List Bool) × Bool) × List Bool => (encProd encC encBits pair).length)
      (fun ⟨a, w⟩ => growth a w) :=
    (by dsimp only [growth]; fun_prop : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × Bool) × List Bool => growth pair.1 pair.2)
      (encProd encC encBits) encUnary).polyBounded
  have hsim : IsOraclePPTOn encC (encProd encBool encIhatUnlinkSimState)
      (fun c => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ihatUnlinkSimStepWord cfg c.1.1 c.1.2 c.2
            (sampleKey c) (doCommit c) (doIssueProve c) (doDerive c) (doRedeemProve c)))
        (A c.1.1 c.1.2)).run ⟨[], [], [], []⟩) := by
    refine hA.on.run_interpret_preprocess_open_of_bounded_growth
      (input := encC) (prepare := Prod.fst) (growth := growth) (by realize_ppt)
      (hhand.of_eq fun ⟨_, _, _⟩ => rfl)
      (ComputableInPolyTime.const (⟨[], [], [], []⟩ : IhatUnlinkSimState wordIhatCarriers))
      (fun _ _ => True) (fun _ => trivial) hgrowthPoly ?_
    intro c req st _ res hres
    refine ⟨trivial, le_trans
      (ihatUnlinkSimStepWord_state_growth_of_bounded_commit cfg c.1.1 c.1.2 c.2 req st
        (le_refl _) (hsk c req.2) (hdc c req.2) hres)
      (by dsimp only [growth]; omega)⟩
  have hcont : IsOraclePPTOn (Operation := Unit) encC encBool
      (fun c => do
        let res ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (ihatUnlinkSimStepWord cfg c.1.1 c.1.2 c.2
                (sampleKey c) (doCommit c) (doIssueProve c) (doDerive c) (doRedeemProve c)))
            (A c.1.1 c.1.2)).run ⟨[], [], [], []⟩
        return decide (res.1 = c.2)) :=
    IsOraclePPTOn.bind_with (middle := encProd encBool encIhatUnlinkSimState) hsim
      (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × Bool × IhatUnlinkSimState wordIhatCarriers =>
          decide (p.2.1 = p.1.2))
        (encProd encC (encProd encBool encIhatUnlinkSimState)) encBool).isOraclePPTOn
  exact IsOraclePPTOn.bind_with (middle := encBool)
    (isPPTOn_uniform_bool encP).isOraclePPTOn hcont

end SharedSimStep

/-! ### 4. Uniform polynomial-time commitment, ZK-reply, and query bounds -/

section LengthBounds

/-- Derive a monotone unary polynomial-time length bound `comBound n L` covering every commitment
digest `Com.eval n ck m r` with `r ∈ (Com.openSample n).eval.support` and
`ck.length + m.length ≤ L`. -/
theorem exists_ihatComLengthBound (Com : Unlinkability.WordOpeningCommitment) :
    ∃ comBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      (∀ n L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂) ∧
      (∀ n ck m r, r ∈ (ProbComp.eval (Com.openSample n)).support →
        (Com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) := by
  obtain ⟨co, do_, hopen⟩ := Com.openSample_ppt.length_le
  obtain ⟨ce, de, heval⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  let comBound (n L : ℕ) : ℕ :=
    ce * (2 * n + 2 * L + co * (n + 1) ^ do_ + 6) ^ de
  have hpoly : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    dsimp only [comBound]; fun_prop
  refine ⟨comBound, hpoly, fun n L₁ L₂ hL => ?_, fun n ck m r hr => ?_⟩
  · exact Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de)
  · have hrL := hopen n r hr
    simp only [encUnary_apply, List.length_replicate, encBits_apply] at hrL
    have he := heval (n, ck, m, r)
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encProd] at he
    exact he.trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de))

/-- Derive a monotone unary polynomial-time bound `zkBound n L` covering:
1. every commitment digest `cfg.com.eval n ck (encIhatComMsg m) r`,
2. every encoded issuance proof (`pf.length + 2`) from `cfg.issueSys.prove` or `.simulate`,
3. every encoded redemption proof (`pf.length + 2`) from `cfg.redeemSys.prove` or `.simulate`,
whenever `m.nfKey ∈ (cfg.nfKeyGen n).eval.support`, `r ∈ (cfg.com.openSample n).eval.support`, and
`L` bounds `ck.length` plus the encoded `WordIhatZKQuery` length. -/
theorem exists_ihatZKReplyBound (cfg : WordIhatConfig) :
    ∃ zkBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2) (encProd encUnary encUnary) encUnary ∧
      (∀ n L₁ L₂, L₁ ≤ L₂ → zkBound n L₁ ≤ zkBound n L₂) ∧
      (∀ n ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (cfg.com.eval n ck (encIhatComMsg m) r).length ≤
          zkBound n (ck.length + (encIhatZKQuery (.commit m)).length)) ∧
      (∀ n ck cid stmt nfKey r pf,
        nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
          (encIhatIssueWit ⟨nfKey, r⟩))).support →
        pf.length + 2 ≤
          zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length)) ∧
      (∀ n ck cid stmt pf,
        pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support →
        pf.length + 2 ≤
          zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length)) ∧
      (∀ n ck cid stmt aux nfKey r pf,
        nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
          (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support →
        pf.length + 2 ≤
          zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length)) ∧
      (∀ n ck cid stmt aux pf,
        pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support →
        pf.length + 2 ≤
          zkBound n
            (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length)) := by
  obtain ⟨comB, hcomPoly, hcomMono, hcomB⟩ := exists_ihatComLengthBound cfg.com
  obtain ⟨issB, hissPoly, hissMono, hissP, hissS⟩ :=
    cfg.issueSys.toWordProverSystem.exists_proof_length_bound
  obtain ⟨redB, hredPoly, hredMono, hredP, hredS⟩ :=
    cfg.redeemSys.toWordProverSystem.exists_proof_length_bound
  obtain ⟨cnf, dnf, hnfLen⟩ := cfg.nfKeyGen_ppt.length_le
  obtain ⟨co, do_, hopenLen⟩ := cfg.com.openSample_ppt.length_le
  let witPad (n : ℕ) : ℕ := 2 * (cnf * (n + 1) ^ dnf) + 2 * (co * (n + 1) ^ do_) + 8
  let zkBound (n L : ℕ) : ℕ :=
    comB n L + (issB n (L + witPad n) + 2) + (redB n (2 * L + witPad n) + 2)
  refine ⟨zkBound, by dsimp only [zkBound, witPad]; fun_prop, fun n L₁ L₂ hL => ?_,
    fun n ck m r hr => ?_, fun n ck cid stmt nfKey r pf hnf hr hpf => ?_,
    fun n ck cid stmt pf hpf => ?_, fun n ck cid stmt aux nfKey r pf hnf hr hpf => ?_,
    fun n ck cid stmt aux pf hpf => ?_⟩
  · have := hcomMono n L₁ L₂ hL
    have := hissMono n (L₁ + witPad n) (L₂ + witPad n) (by omega)
    have := hredMono n (2 * L₁ + witPad n) (2 * L₂ + witPad n) (by omega)
    dsimp only [zkBound]
    omega
  · have hq : ck.length + (encIhatComMsg m).length ≤
        ck.length + (encIhatZKQuery (.commit m)).length := by
      enc_len [encIhatZKQuery, encOfEquiv_apply, ihatZKQueryEquivSum, Equiv.coe_fn_mk]
    have := (hcomB n ck (encIhatComMsg m) r hr).trans (hcomMono n _ _ hq)
    dsimp only [zkBound]
    omega
  · have hnfL := hnfLen n nfKey hnf
    have hrL := hopenLen n r hr
    simp only [encUnary_apply, List.length_replicate, encBits_apply] at hnfL hrL
    have harg : ck.length + (encIhatIssueStmt stmt).length + (encIhatIssueWit ⟨nfKey, r⟩).length ≤
        ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length + witPad n := by
      enc_len [encIhatZKQuery, encOfEquiv_apply, ihatZKQueryEquivSum, Equiv.coe_fn_mk,
        encIhatZKStmt, encIhatIssueWit_apply, witPad]
    have := (hissP n ck (encIhatIssueStmt stmt) (encIhatIssueWit ⟨nfKey, r⟩) pf hpf).trans
      (hissMono n _ _ harg)
    dsimp only [zkBound]
    omega
  · have harg : ck.length + (encIhatIssueStmt stmt).length ≤
        ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length + witPad n := by
      enc_len [encIhatZKQuery, encOfEquiv_apply, ihatZKQueryEquivSum, Equiv.coe_fn_mk,
        encIhatZKStmt]
    have := (hissS n ck (encIhatIssueStmt stmt) pf hpf).trans (hissMono n _ _ harg)
    dsimp only [zkBound]
    omega
  · have hnfL := hnfLen n nfKey hnf
    have hrL := hopenLen n r hr
    simp only [encUnary_apply, List.length_replicate, encBits_apply] at hnfL hrL
    have harg : ck.length + (encIhatRedeemStmt stmt).length +
          (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩).length ≤
        2 * (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length) +
          witPad n := by
      enc_len [encIhatZKQuery, encOfEquiv_apply, ihatZKQueryEquivSum, Equiv.coe_fn_mk,
        encIhatZKStmt, encIhatZKAux, encIhatRedeemWit_apply, encIhatRedeemAux_apply, witPad]
    have := (hredP n ck (encIhatRedeemStmt stmt)
      (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩) pf hpf).trans
      (hredMono n _ _ harg)
    dsimp only [zkBound]
    omega
  · have harg : ck.length + (encIhatRedeemStmt stmt).length ≤
        2 * (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length) +
          witPad n := by
      enc_len [encIhatZKQuery, encOfEquiv_apply, ihatZKQueryEquivSum, Equiv.coe_fn_mk,
        encIhatZKStmt]
    have := (hredS n ck (encIhatRedeemStmt stmt) pf hpf).trans (hredMono n _ _ harg)
    dsimp only [zkBound]
    omega

/-- Derive a unary polynomial-time query bound `Q n` covering `(A n ck).IsQueryBounded (Q n)` for
every supported commitment key `ck ∈ (cfg.com.keyGen n).eval.support` from `hA : IsOraclePPT`. -/
theorem exists_ihatUnlinkQueryBound (cfg : WordIhatConfig) {A : WordIhatUnlinkAdversary}
    (hA : IsOraclePPT encBool A) :
    ∃ Q : ℕ → ℕ,
      ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, (A n ck).IsQueryBounded (Q n) := by
  obtain ⟨cA, dA, hqb⟩ := hA.on.query_bounds
  obtain ⟨cK, dK, hkLen⟩ := cfg.com.keyGen_ppt.length_le
  let Q (n : ℕ) : ℕ := cA * (2 * n + cK * (n + 1) ^ dK + 2) ^ dA
  have hpoly : ComputableInPolyTime Q encUnary encUnary := by dsimp only [Q]; fun_prop
  refine ⟨Q, hpoly, fun n ck hck => ?_⟩
  have hckL := hkLen n ck hck
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hckL
  have hq := (hqb (n, ck)).1
  have hle : cA * ((encProd encUnary encBits (n, ck)).length + 1) ^ dA ≤ Q n := by
    refine Nat.mul_le_mul_left cA (Nat.pow_le_pow_left ?_ dA)
    enc_len
  exact hq.mono hle

end LengthBounds

/-! ### 8. Negative witness for `ihatUnlinkWordGame` -/

private example :
    let cfg : WordIhatConfig :=
      { sig :=
          { keyGen := fun _ => pure ([], [])
            sign := fun _ _ => pure []
            verify := fun _ _ _ => true
            keyGen_ppt := by realize_ppt
            sign_ppt := by realize_ppt
            verify_polyTime := by realize_ppt
            verify_sign := fun _ _ _ _ _ _ _ => rfl }
        com :=
          { keyGen := fun _ => pure []
            openSample := fun _ => pure []
            eval := fun _ _ _ _ => []
            keyGen_ppt := by realize_ppt
            openSample_ppt := by realize_ppt
            eval_polyTime := by realize_ppt }
        nfKeyGen := fun _ => pure []
        deriveNf := fun _ _ _ idx => [decide (idx = 0)]
        tag := fun _ _ _ _ => []
        proofFreeIssue := false
        issueSys :=
          { prove := fun _ _ _ _ => pure []
            simulate := fun _ _ _ => pure []
            verify := fun _ _ _ _ => true
            prove_ppt := by realize_ppt
            simulate_ppt := by realize_ppt
            verify_polyTime := by realize_ppt }
        redeemSys :=
          { prove := fun _ _ _ _ => pure []
            simulate := fun _ _ _ => pure []
            verify := fun _ _ _ _ => true
            prove_ppt := by realize_ppt
            simulate_ppt := by realize_ppt
            verify_polyTime := by realize_ppt }
        nfKeyGen_ppt := by realize_ppt
        deriveNf_polyTime := by realize_ppt
        tag_polyTime := by realize_ppt
        maxShowsCap_polyTime := by realize_ppt
        maxAnchorsCap_polyTime := by realize_ppt }
    let q0 : IHAT.UnlinkQuery wordIhatTypes := .issueStart [] []
    let q1 : IHAT.UnlinkQuery wordIhatTypes := .issueFinish 0 []
    let q2 : IHAT.UnlinkQuery wordIhatTypes := .challenge 0 0 [[]] [] [] 0 1 2
    let A : WordIhatUnlinkAdversary := fun _ _ => do
      let _ ← ProbOracleComp.query ((), encIhatUnlinkQuery q0)
      let _ ← ProbOracleComp.query ((), encIhatUnlinkQuery q1)
      let rep ← ProbOracleComp.query ((), encIhatUnlinkQuery q2)
      return decide (rep = encIhatUnlinkReplyFor q2 (some ⟨[true], []⟩))
    Game.advantage (ProbComp.eval (ihatUnlinkWordGame cfg A false 0))
      (ProbComp.eval (ihatUnlinkWordGame cfg A true 0)) = 1 := by
  intro cfg q0 q1 q2 A
  have hne : encSilentOption encIhatRedeemRequest (some ⟨[false], []⟩) ≠
      encSilentOption encIhatRedeemRequest (some ⟨[true], []⟩) := by
    intro h
    have h1 := Option.some.inj ((encSilentOption encIhatRedeemRequest).injective h)
    have h2 := congrArg (fun r => r.nf) h1
    simp only [List.cons.injEq, Bool.false_eq_true, false_and] at h2
  have hdec (q : IHAT.UnlinkQuery wordIhatTypes) :
      (let q' := ihatUnlinkQueryDecoder.decode (encIhatUnlinkQuery q)
       encIhatUnlinkReplyFor q' <$> ProbOracleComp.query q') =
        encIhatUnlinkReplyFor q <$> ProbOracleComp.query q := by
    dsimp only
    rw [ihatUnlinkQueryDecoder.decode_enc]
  have heval (b : Bool) :
      ProbComp.eval (ihatUnlinkWordGame cfg A b 0) = PMF.pure (!b) := by
    simp only [ihatUnlinkWordGame, IHAT.unlinkExperiment, WordIhatUnlinkAdversary.toTyped, A,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      hdec, ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_map,
      StateT.run_pure, cfg, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
      PMF.pure_bind]
    cases b <;>
      simp only [StateT.run, q0, q1, q2, commitProveIHAT, WordIhatConfig.toTyped,
        WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme,
        ihatBlindComOfWord, blindComOfWord, IHAT.unlinkOracle, IHAT.challengeAdmissible,
        IHAT.validAnchorSet, IHAT.preservesChallengePattern, IhatConfig.withinCaps, withinCap,
        List.findLastMatchIdx?, List.length_nil, List.nil_append,
        List.getElem?_cons_zero, List.set_cons_zero, List.isEmpty_cons, List.nodup_cons,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, List.mem_singleton, List.all_nil,
        List.foldl_cons, List.foldl_nil, and_self, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.and_self, Bool.and_true, decide_true, ↓reduceIte,
        show decide (0 < 2) = true from rfl, show decide (1 < 2) = true from rfl,
        show ¬ ((1 : ℕ) = 0) by decide, decide_false, encIhatUnlinkReplyFor,
        hne, pmf_norm]
  simp only [heval false, heval true, Bool.not_false, Bool.not_true, Game.advantage_pure_false,
    Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

end Cslib.Crypto.AnonymousToken.MintPresent
