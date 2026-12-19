/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.SuppCases

/-!
# Parametric Fixed-Nullifier Simulation Bridge for `ihatUnlinkSimStepWord`

Factors the four-constructor (`issueStart`, `issueFinish`, `redeem`, `challenge`) step-by-step
simulation between word-level `ihatUnlinkSimStepWord` handlers and fixed-width nullifier
`ihatUnlinkSimStep` handlers over `wordIhatCarriersOf (BitString (nfLen n))`, shared by the
commitment-hiding (`Hide.lean`), PRF (`PRF.lean`), and secret-opening ZK (`ZK.lean`) reductions.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.runWith_ihatUnlinkSimStepWord_eq_fixedNf`:
  invariant-free simulation bridge used by `Hide.lean` and `PRF.lean`.
* `Cslib.Crypto.AnonymousToken.MintPresent.runWith_ihatUnlinkSimStepWord_eq_fixedNf_of_queryBounded`
  : step-indexed invariant simulation bridge used by `ZK.lean`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

private theorem runWith_ihatUnlinkCoinFlip_toFixedNf {QExt S : Type} {specExt : QExt → Type}
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (A : WordIhatUnlinkAdversary)
    (n : ℕ) (ck : List Bool)
    (sk : ProbOracleComp specExt (List Bool))
    (dc : IhatComMsg (List Bool) (List Bool) → ProbOracleComp specExt (ℕ × List Bool))
    (di : ℕ → IhatIssueStmt (List Bool) (List Bool) → ProbOracleComp specExt (List Bool))
    (dd : ℕ → List Bool → IhatDeriveArg (List Bool) → ProbOracleComp specExt (BitString (nfLen n)))
    (dr : ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
      ProbOracleComp specExt (Option (List Bool)))
    (oExt : (q : QExt) → StateT S PMF (specExt q)) (s₀ : S) :
    (ProbOracleComp.runWith oExt
      (do
        let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
        let b := decide (coin.val = 1)
        let out ← (ProbOracleComp.simulateState
          (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b sk dc di dd dr)
          (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩
        return (out.1 == b)) s₀).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool)
              (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × S) =>
            let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
            (ProbOracleComp.runWith oExt
              (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b sk dc di dd dr q st.1)
              st.2).map fun ⟨⟨r, s'⟩, e'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', e')))
          (A n ck) (⟨[], [], [], []⟩, s₀)).map fun x => decide (x.1 = b) := by
  let oStep (b : Bool) := fun (req : Unit × List Bool)
      (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × S) =>
    let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
    (ProbOracleComp.runWith oExt
      (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b sk dc di dd dr q st.1) st.2).map
      fun ⟨⟨r, s'⟩, e'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', e'))
  have hInner (b : Bool) :
      (ProbOracleComp.runWith oExt
        ((ProbOracleComp.simulateState
          (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b sk dc di dd dr)
          (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩) s₀).map (fun x => x.1.1) =
      (ProbOracleComp.runWith (oStep b) (A n ck) (⟨[], [], [], []⟩, s₀)).map Prod.fst := by
    rw [ProbOracleComp.simulateState, ProbOracleComp.runWith_run_interpret,
      WordIhatUnlinkAdversary.toFixedNfTyped, ProbOracleComp.runWith_simulate]
    have hO :
        (fun req : Unit × List Bool =>
          ProbOracleComp.runWith
            (fun q state =>
              (ProbOracleComp.runWith oExt
                (StateT.run (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b sk dc di dd dr q)
                  state.1) state.2).map fun x => (x.1.1, x.1.2, x.2))
            (encIhatUnlinkFixedNfReplyFor (nfLen n)
              (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)) <$>
              ProbOracleComp.query
                (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)))) =
        oStep b := by
      funext req st
      simp only [oStep, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, StateT.run,
        PMF.map_comp, Prod.map_apply, id_eq, Function.comp_def]
    rw [hO, PMF.map_comp]
    rfl
  have hdec (a b : Bool) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
  have hcf := IhatUnlink.eval_coinFlip_eq_bitGame fun b =>
    (ProbOracleComp.runWith (oStep b) (A n ck) (⟨[], [], [], []⟩, s₀)).map Prod.fst
  refine Eq.trans ?_ (hcf.trans (by
    simp only [IhatUnlink.bitGame, hdec, oStep, PMF.map_comp, Function.comp_def]))
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
  refine congrArg _ (funext fun coin => ?_)
  have hI := congrArg (PMF.map fun guess => decide (guess = decide (coin.val = 1)))
    (hInner (decide (coin.val = 1)))
  simpa only [hdec, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hI

private theorem ihatUnlinkSimStepWord_step_redeemAux {QExt S : Type} {specExt : QExt → Type}
    (nfLen : ℕ → ℕ) (n : ℕ)
    (oW : Unit × List Bool → StateT S PMF (List Bool))
    (oT : (q : QExt) → StateT S PMF (specExt q))
    (ddW : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool))
    (drW : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (ddT : ℕ → List Bool → IhatDeriveArg (List Bool) → ProbOracleComp specExt (BitString (nfLen n)))
    (drT : ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
      ProbOracleComp specExt (Option (List Bool)))
    (P_post : S → Prop) (e : S)
    (tid : ℕ) (ht : IhatSimToken wordIhatCarriers)
    (params : IHAT.RedeemParams wordIhatTypes) (showIndex idx : ℕ)
    (stFail stSucc : IhatUnlinkSimState wordIhatCarriers)
    (kW : List Bool → Option (List Bool) →
      FunctionOracleComp Unit
        (Option (IhatRedeemRequest (List Bool) (List Bool)) ×
          IhatUnlinkSimState wordIhatCarriers))
    (kT : BitString (nfLen n) → Option (List Bool) →
      ProbOracleComp specExt
        (Option (IhatRedeemRequest (BitString (nfLen n)) (List Bool)) ×
          IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n)))))
    (hkW : ∀ nf pf?, kW nf pf? = match pf? with
      | some pf => pure (some ⟨nf, pf⟩, stSucc)
      | none => pure (none, stFail))
    (hkT : ∀ nf pf?, kT nf pf? = match pf? with
      | some pf => pure (some ⟨nf, pf⟩, ihatSimStateToFixedNf (nfLen n) stSucc)
      | none => pure (none, ihatSimStateToFixedNf (nfLen n) stFail))
    (hRedeem :
      ProbOracleComp.runWith oW (do
          let nf ← ddW tid ht.nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW ht.cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, ht.sig⟩
          return (nf, pf?)) e =
        ProbOracleComp.runWith oT (do
          let nf ← ddT tid ht.nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drT ht.cid
            (IhatRedeemStmt.ofParams
              (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) nf)
            ⟨idx, showIndex, ht.sig⟩
          return (List.ofFn nf, pf?)) e ∧
      ∀ x e', (x, e') ∈ (ProbOracleComp.runWith oW (do
          let nf ← ddW tid ht.nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW ht.cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, ht.sig⟩
          return (nf, pf?)) e).support → P_post e') :
    let progW : FunctionOracleComp Unit
        (Option (IhatRedeemRequest (List Bool) (List Bool)) ×
          IhatUnlinkSimState wordIhatCarriers) := do
      let nf ← ddW tid ht.nfKey ⟨params.ctxRed, showIndex⟩
      let pf? ← drW ht.cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, ht.sig⟩
      kW nf pf?
    let progT : ProbOracleComp specExt
        (Option (IhatRedeemRequest (BitString (nfLen n)) (List Bool)) ×
          IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n)))) := do
      let nf ← ddT tid ht.nfKey ⟨params.ctxRed, showIndex⟩
      let pf? ← drT ht.cid
        (IhatRedeemStmt.ofParams
          (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
            IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) nf)
        ⟨idx, showIndex, ht.sig⟩
      kT nf pf?
    let stepW :=
      (ProbOracleComp.runWith oW ((fun p =>
        (encSilentOption encIhatRedeemRequest p.1, p.2)) <$> progW) e).map
        fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e'))
    let stepT :=
      (ProbOracleComp.runWith oT progT e).map fun ⟨⟨r, s'⟩, e'⟩ =>
        (encSilentOption encIhatRedeemRequest (r.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩),
          (s', e'))
    stepW.map (fun (a, p) => (a, (ihatSimStateToFixedNf (nfLen n) p.1, p.2))) = stepT ∧
      ∀ ans st', (ans, st') ∈ stepW.support → P_post st'.2 := by
  dsimp only
  obtain ⟨hEq, hSupp⟩ := hRedeem
  let postW : List Bool × Option (List Bool) →
      List Bool × IhatUnlinkSimState wordIhatCarriers := fun ⟨nf, pf?⟩ =>
    match pf? with
    | none => (encSilentOption encIhatRedeemRequest none, stFail)
    | some pf => (encSilentOption encIhatRedeemRequest (some ⟨nf, pf⟩), stSucc)
  have hL :
      (ProbOracleComp.runWith oW ((fun p =>
        (encSilentOption encIhatRedeemRequest p.1, p.2)) <$> (do
          let nf ← ddW tid ht.nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW ht.cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, ht.sig⟩
          kW nf pf?)) e).map (fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e'))) =
      (ProbOracleComp.runWith oW (do
          let nf ← ddW tid ht.nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW ht.cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, ht.sig⟩
          return (nf, pf?)) e).map (fun ⟨x, e'⟩ => ((postW x).1, ((postW x).2, e'))) := by
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨nf, e₁⟩ =>
      congrArg (PMF.bind _) (funext fun ⟨pf?, e₂⟩ => ?_))
    rw [hkW nf pf?]
    cases pf? <;> simp only [ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm, postW]
  have hR :
      (ProbOracleComp.runWith oT (do
          let nf ← ddT tid ht.nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drT ht.cid
            (IhatRedeemStmt.ofParams
              (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) nf)
            ⟨idx, showIndex, ht.sig⟩
          kT nf pf?) e).map
        (fun ⟨⟨r, s'⟩, e'⟩ =>
          (encSilentOption encIhatRedeemRequest (r.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩),
            (s', e'))) =
      (ProbOracleComp.runWith oT (do
          let nf ← ddT tid ht.nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drT ht.cid
            (IhatRedeemStmt.ofParams
              (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) nf)
            ⟨idx, showIndex, ht.sig⟩
          return (List.ofFn nf, pf?)) e).map (fun ⟨x, e'⟩ =>
        ((postW x).1, (ihatSimStateToFixedNf (nfLen n) (postW x).2, e'))) := by
    simp only [ProbOracleComp.runWith_bind, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨nf, e₁⟩ =>
      congrArg (PMF.bind _) (funext fun ⟨pf?, e₂⟩ => ?_))
    rw [hkT nf pf?]
    cases pf? <;> simp only [ProbOracleComp.runWith_pure, Option.map_none, Option.map_some,
      pmf_norm, postW]
  rw [hL, hR]
  refine ⟨by rw [hEq, PMF.map_comp]; rfl, fun ans st' hm => ?_⟩
  supp_cases hm with ⟨⟨x, e'⟩, hx, _, hstEq⟩
  cases hstEq
  exact hSupp x e' hx

private lemma ihatSimStateToFixedNf_pending (k : ℕ) (s : IhatUnlinkSimState wordIhatCarriers)
    (pid : ℕ) : (ihatSimStateToFixedNf k s).pending[pid]? =
    s.pending[pid]?.map (Option.map fun p => ⟨p.cid, p.pk, p.ctxIss, p.nfKey, p.c⟩) := by
  simp only [ihatSimStateToFixedNf, List.getElem?_map]

private lemma ihatSimStateToFixedNf_tokens (k : ℕ) (s : IhatUnlinkSimState wordIhatCarriers)
    (tid : ℕ) : (ihatSimStateToFixedNf k s).tokens[tid]? =
    s.tokens[tid]?.map fun t => ⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩ := by
  simp only [ihatSimStateToFixedNf, List.getElem?_map]

private lemma ihatSimStateToFixedNf_chal (k : ℕ) (s : IhatUnlinkSimState wordIhatCarriers) :
    (ihatSimStateToFixedNf k s).chalQueries =
    s.chalQueries.map fun r => ⟨r.tid0, r.tid1, r.ctxRed, r.showIndex0, r.showIndex1⟩ := rfl

private lemma ihatSimStateToFixedNf_norm (k : ℕ) (s : IhatUnlinkSimState wordIhatCarriers) :
    (ihatSimStateToFixedNf k s).normQueries =
    s.normQueries.map fun r => ⟨r.tid, r.ctxRed, r.showIndex⟩ := rfl

private lemma ihatUnlinkSimStepWord_step_pure {QExt S α β : Type} {specExt : QExt → Type}
    {nfLen : ℕ → ℕ} {n : ℕ} {oW : Unit × List Bool → StateT S PMF (List Bool)}
    {oT : (q : QExt) → StateT S PMF (specExt q)} {P_post : S → Prop} {e : S}
    (hpost_self : P_post e) {fW : α → List Bool} {fT : β → List Bool} {a : α} {b' : β}
    {s' : IhatUnlinkSimState wordIhatCarriers}
    {sT : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n)))}
    (hfg : fW a = fT b') (hs' : ihatSimStateToFixedNf (nfLen n) s' = sT) :
    (((ProbOracleComp.runWith oW ((fun p => (fW p.1, p.2)) <$> pure (a, s')) e).map
        fun x => (x.1.1, x.1.2, x.2)).map
      fun x => (x.1, ihatSimStateToFixedNf (nfLen n) x.2.1, x.2.2)) =
    (ProbOracleComp.runWith oT (pure (b', sT)) e).map (fun x => (fT x.1.1, x.1.2, x.2)) ∧
    ∀ ans st', (ans, st') ∈ ((ProbOracleComp.runWith oW
      ((fun p => (fW p.1, p.2)) <$> pure (a, s')) e).map
        fun x => (x.1.1, x.1.2, x.2)).support → P_post st'.2 := by
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
    pmf_norm, hfg, hs']
  refine ⟨trivial, fun _ _ hm => ?_⟩
  supp_cases hm
  exact hpost_self

private lemma ihatUnlinkSimStepWord_step_issueStart {QExt S : Type} {specExt : QExt → Type}
    (nfLen : ℕ → ℕ) (n : ℕ) (oW : Unit × List Bool → StateT S PMF (List Bool))
    (oT : (q : QExt) → StateT S PMF (specExt q))
    (skW : FunctionOracleComp Unit (List Bool))
    (dcW : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool))
    (diW : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool))
    (skT : ProbOracleComp specExt (List Bool))
    (dcT : IhatComMsg (List Bool) (List Bool) → ProbOracleComp specExt (ℕ × List Bool))
    (diT : ℕ → IhatIssueStmt (List Bool) (List Bool) → ProbOracleComp specExt (List Bool))
    (P_post : S → Prop) (e : S) (pk ctxIss : List Bool)
    (s : IhatUnlinkSimState wordIhatCarriers)
    (hIssue : ProbOracleComp.runWith oW (do
        let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
        let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e =
      ProbOracleComp.runWith oT (do
        let nfKey ← skT; let cidc ← dcT ⟨nfKey, ctxIss⟩
        let pf ← diT cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e ∧
      ∀ x e', (x, e') ∈ (ProbOracleComp.runWith oW (do
        let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
        let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e).support → P_post e') :
    let stepW := (ProbOracleComp.runWith oW ((fun p =>
      (encIhatUnlinkReplyFor (.issueStart pk ctxIss) p.1, p.2)) <$> (do
        let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
        let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩
        pure ((s.pending.length, (⟨cidc.2, pf⟩ : IhatIssueRequest (List Bool) (List Bool))),
          { s with pending := s.pending ++
            [some (⟨cidc.1, pk, ctxIss, nfKey, cidc.2⟩ :
              IhatUnlinkSimPending wordIhatCarriers)] }))) e).map
      fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e'))
    let sT := ihatSimStateToFixedNf (nfLen n) s
    let stepT := (ProbOracleComp.runWith oT (do
        let nfKey ← skT; let cidc ← dcT ⟨nfKey, ctxIss⟩
        let pf ← diT cidc.1 ⟨ctxIss, cidc.2⟩
        pure ((sT.pending.length, (⟨cidc.2, pf⟩ : IhatIssueRequest (List Bool) (List Bool))),
          { sT with pending := sT.pending ++ [some (⟨cidc.1, pk, ctxIss, nfKey, cidc.2⟩ :
            IhatUnlinkSimPending (wordIhatCarriersOf (BitString (nfLen n))))] })) e).map
      fun ⟨⟨r, s'⟩, e'⟩ =>
        (encIhatUnlinkFixedNfReplyFor (nfLen n) (.issueStart pk ctxIss) r, (s', e'))
    stepW.map (fun (a, p) => (a, (ihatSimStateToFixedNf (nfLen n) p.1, p.2))) = stepT ∧
      ∀ ans st', (ans, st') ∈ stepW.support → P_post st'.2 := by
  obtain ⟨hEq, hSupp⟩ := hIssue
  have hEq' := congrArg (PMF.map fun (p : (List Bool × (ℕ × List Bool) × List Bool) × S) =>
    (encProd encNat encIhatIssueRequest (s.pending.length, ⟨p.1.2.1.2, p.1.2.2⟩),
      (ihatSimStateToFixedNf (nfLen n) { s with pending := s.pending ++
        [some ⟨p.1.2.1.1, pk, ctxIss, p.1.1, p.1.2.1.2⟩] }, p.2))) hEq
  simp only [encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm,
    ihatSimStateToFixedNf, List.length_map, List.map_append, List.map_singleton,
    Option.map_some] at hEq' ⊢
  refine ⟨hEq', fun ans st' hm => ?_⟩
  supp_cases hm with ⟨⟨nfKey, e₁⟩, hnf, ⟨cidc, e₂⟩, hcidc, ⟨pf, e₃⟩, hpf, _, hstEq⟩
  cases hstEq
  exact hSupp (nfKey, cidc, pf) e₃ (by
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨(nfKey, e₁), hnf, (cidc, e₂), hcidc, (pf, e₃), hpf, rfl⟩)

private theorem ihatUnlinkSimStepWord_step_eq_fixedNf {QExt S : Type} {specExt : QExt → Type}
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (n : ℕ) (ck : List Bool) (b : Bool)
    (oW : Unit × List Bool → StateT S PMF (List Bool))
    (oT : (q : QExt) → StateT S PMF (specExt q))
    (skW : FunctionOracleComp Unit (List Bool))
    (dcW : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool))
    (diW : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool))
    (ddW : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool))
    (drW : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (skT : ProbOracleComp specExt (List Bool))
    (dcT : IhatComMsg (List Bool) (List Bool) → ProbOracleComp specExt (ℕ × List Bool))
    (diT : ℕ → IhatIssueStmt (List Bool) (List Bool) → ProbOracleComp specExt (List Bool))
    (ddT : ℕ → List Bool → IhatDeriveArg (List Bool) → ProbOracleComp specExt (BitString (nfLen n)))
    (drT : ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
      ProbOracleComp specExt (Option (List Bool)))
    (P_post : S → Prop) (e : S) (hpost_self : P_post e)
    (hIssue : ∀ ctxIss,
      ProbOracleComp.runWith oW (do
          let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
          let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e =
        ProbOracleComp.runWith oT (do
          let nfKey ← skT; let cidc ← dcT ⟨nfKey, ctxIss⟩
          let pf ← diT cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e ∧
      ∀ x e', (x, e') ∈ (ProbOracleComp.runWith oW (do
          let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
          let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e).support → P_post e')
    (hRedeem : ∀ tid cid nfKey sig (params : IHAT.RedeemParams wordIhatTypes) showIndex idx,
      belowCap (cfg.maxShowsCap n) showIndex →
      ProbOracleComp.runWith oW (do
          let nf ← ddW tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, sig⟩
          return (nf, pf?)) e =
        ProbOracleComp.runWith oT (do
          let nf ← ddT tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drT cid
            (IhatRedeemStmt.ofParams
              (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) nf)
            ⟨idx, showIndex, sig⟩
          return (List.ofFn nf, pf?)) e ∧
      ∀ x e', (x, e') ∈ (ProbOracleComp.runWith oW (do
          let nf ← ddW tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, sig⟩
          return (nf, pf?)) e).support → P_post e')
    (req : Unit × List Bool) (s : IhatUnlinkSimState wordIhatCarriers) :
    let stepW :=
      (ProbOracleComp.runWith oW
        (ihatUnlinkSimStepWord cfg n ck b skW dcW diW ddW drW req s) e).map
        fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e'))
    let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
    let stepT :=
      (ProbOracleComp.runWith oT
        (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b skT dcT diT ddT drT q
          (ihatSimStateToFixedNf (nfLen n) s)) e).map
        fun ⟨⟨r, s'⟩, e'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', e'))
    stepW.map (fun (a, p) => (a, (ihatSimStateToFixedNf (nfLen n) p.1, p.2))) = stepT ∧
      ∀ ans st', (ans, st') ∈ stepW.support → P_post st'.2 := by
  dsimp only [ihatUnlinkSimStepWord]
  cases ihatUnlinkQueryDecoder.decode req.2 with
  | issueStart pk ctxIss =>
    exact ihatUnlinkSimStepWord_step_issueStart nfLen n oW oT skW dcW diW skT dcT diT
      P_post e pk ctxIss s (hIssue ctxIss)
  | issueFinish pid resp =>
    simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, ihatSimStateToFixedNf_pending,
      WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped, WordSignatureScheme.toScheme]
    rcases s.pending[pid]? with _ | _ | pend <;> simp only [Option.map_none, Option.map_some]
    · refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
    · refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
    · by_cases hv : cfg.sig.verify pend.pk (cfg.tag n ck pend.c pend.ctxIss) resp = true
      · simp only [hv, ↓reduceIte]
        exact ihatUnlinkSimStepWord_step_pure hpost_self
          (by simp only [encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, ihatSimStateToFixedNf,
            List.length_map])
          (by simp only [ihatSimStateToFixedNf, List.map_set, List.map_append, List.map_singleton,
            Option.map_none])
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact ihatUnlinkSimStepWord_step_pure hpost_self rfl
          (by simp only [ihatSimStateToFixedNf, List.map_set, Option.map_none])
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, ihatSimStateToFixedNf_tokens,
      IhatConfig.withinCaps, WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
      WordSignatureScheme.toScheme]
    rcases s.tokens[tid]? with _ | ht <;> simp only [Option.map_none, Option.map_some]
    · refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
    · simp only [ihatSimStateToFixedNf_chal, ihatSimStateToFixedNf_collides]
      by_cases hcol : IHAT.collidesWithChallenge s.chalQueries tid ctxRed showIndex = true
      · simp only [hcol, ↓reduceIte]
        refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
      · simp only [Bool.eq_false_iff.mpr hcol, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : (IHAT.validAnchorSet anchors && (withinCap (cfg.maxShowsCap n) maxShows &&
            withinCap (cfg.maxAnchorsCap n) anchors.length) && decide (showIndex < maxShows)) = true
        · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases List.findLastMatchIdx? (fun pk =>
              cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
          | none => refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
          | some idx =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            simpa only [encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, ihatSimStateToFixedNf,
              List.map_cons] using
              ihatUnlinkSimStepWord_step_redeemAux nfLen n oW oT ddW drW ddT drT P_post e tid ht
                ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ showIndex idx s
                { s with normQueries := ⟨tid, ctxRed, showIndex⟩ :: s.normQueries } _ _
                (fun _ pf? => by cases pf? <;> rfl) (fun _ pf? => by cases pf? <;> rfl)
                (hRedeem tid ht.cid ht.nfKey ht.sig ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
                  showIndex idx (IhatUnlink.belowCap_of_lt_of_withinCap hok.1.2.1 hok.2))
        · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte]
          refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, ihatSimStateToFixedNf_tokens]
    rcases s.tokens[tid0]? with _ | ht0 <;> simp only [Option.map_none, Option.map_some]
    · refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
    · rcases s.tokens[tid1]? with _ | ht1 <;> simp only [Option.map_none, Option.map_some]
      · refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl
      · simp only [ihatSimStateToFixedNf_norm, ihatSimStateToFixedNf_chal,
          ihatSimStateToFixedNf_mem_norm, ihatSimStateToFixedNf_pattern]
        rw [IhatUnlink.chalAdmBool_eq (C := wordIhatCarriers)]
        by_cases hadm : IhatUnlink.chalAdmBool s ht0 ht1 tid0 tid1 anchors ctxRed
            showIndex0 showIndex1 maxShows = true
        · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, IhatConfig.withinCaps,
            WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped, WordSignatureScheme.toScheme]
          let st' := { s with chalQueries :=
            ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: s.chalQueries }
          by_cases hcaps : (withinCap (cfg.maxShowsCap n) maxShows &&
              withinCap (cfg.maxAnchorsCap n) anchors.length) = true
          · simp only [hcaps, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let ht := if b then ht1 else ht0
            rw [show (if b then (⟨ht1.cid, ht1.pk, ht1.ctxIss, ht1.nfKey, ht1.c, ht1.sig⟩ :
                IhatSimToken (wordIhatCarriersOf (BitString (nfLen n))))
                else ⟨ht0.cid, ht0.pk, ht0.ctxIss, ht0.nfKey, ht0.c, ht0.sig⟩) =
              ⟨ht.cid, ht.pk, ht.ctxIss, ht.nfKey, ht.c, ht.sig⟩ by cases b <;> rfl]
            cases List.findLastMatchIdx? (fun pk =>
                cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
            | none =>
              exact ihatUnlinkSimStepWord_step_pure hpost_self rfl
                (by simp only [ihatSimStateToFixedNf, List.map_cons])
            | some idx =>
              simp only [IhatUnlink.chalAdmBool, Bool.and_eq_true, decide_eq_true_eq] at hadm
              have hbc : belowCap (cfg.maxShowsCap n) (if b then showIndex1 else showIndex0) :=
                IhatUnlink.belowCap_of_lt_of_withinCap (Bool.and_eq_true _ _ |>.mp hcaps).1
                  (by cases b <;> [exact hadm.1.1.1.1.2; exact hadm.1.1.1.2])
              simpa only [encIhatUnlinkReplyFor, encIhatUnlinkFixedNfReplyFor, st',
                ihatSimStateToFixedNf, List.map_cons] using
                ihatUnlinkSimStepWord_step_redeemAux nfLen n oW oT ddW drW ddT drT P_post e
                  (if b then tid1 else tid0) ht ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
                  (if b then showIndex1 else showIndex0) idx st' st' _ _
                  (fun _ pf? => by cases pf? <;> rfl) (fun _ pf? => by cases pf? <;> rfl)
                  (hRedeem (if b then tid1 else tid0) ht.cid ht.nfKey ht.sig
                    ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
                    (if b then showIndex1 else showIndex0) idx hbc)
          · simp only [Bool.eq_false_iff.mpr hcaps, Bool.not_false, ↓reduceIte]
            exact ihatUnlinkSimStepWord_step_pure hpost_self rfl
              (by simp only [ihatSimStateToFixedNf, List.map_cons])
        · simp only [Bool.eq_false_iff.mpr hadm, Bool.not_false, ↓reduceIte]
          refine ihatUnlinkSimStepWord_step_pure hpost_self ?_ ?_ <;> rfl

private lemma runWith_ihatUnlinkSimStepWord_eq_fixedNf_of_bit_eq {QExt S : Type}
    {specExt : QExt → Type}
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (A : WordIhatUnlinkAdversary)
    (n : ℕ) (ck : List Bool)
    (oW : Unit × List Bool → StateT S PMF (List Bool))
    (oT : (q : QExt) → StateT S PMF (specExt q))
    (skW : FunctionOracleComp Unit (List Bool))
    (dcW : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool))
    (diW : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool))
    (ddW : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool))
    (drW : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (skT : ProbOracleComp specExt (List Bool))
    (dcT : IhatComMsg (List Bool) (List Bool) → ProbOracleComp specExt (ℕ × List Bool))
    (diT : ℕ → IhatIssueStmt (List Bool) (List Bool) → ProbOracleComp specExt (List Bool))
    (ddT : ℕ → List Bool → IhatDeriveArg (List Bool) → ProbOracleComp specExt (BitString (nfLen n)))
    (drT : ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
      ProbOracleComp specExt (Option (List Bool)))
    (s₀ : S)
    (hbit : ∀ b : Bool,
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (st : IhatUnlinkSimState wordIhatCarriers × S) =>
          (ProbOracleComp.runWith oW
            (ihatUnlinkSimStepWord cfg n ck b skW dcW diW ddW drW req st.1) st.2).map
            fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e')))
        (A n ck) (⟨[], [], [], []⟩, s₀)).map Prod.fst =
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool)
            (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × S) =>
          let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
          (ProbOracleComp.runWith oT
            (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b skT dcT diT ddT drT q st.1)
            st.2).map fun ⟨⟨r, s'⟩, e'⟩ =>
              (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', e')))
        (A n ck) (⟨[], [], [], []⟩, s₀)).map Prod.fst) :
    (ProbOracleComp.runWith oW
      (do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let res ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (ihatUnlinkSimStepWord cfg n ck b skW dcW diW ddW drW))
            (A n ck)).run ⟨[], [], [], []⟩
        return decide (res.1 = b)) s₀).map Prod.fst =
      (ProbOracleComp.runWith oT
        (do
          let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
          let b := decide (coin.val = 1)
          let out ← (ProbOracleComp.simulateState
            (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b skT dcT diT ddT drT)
            (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩
          return (out.1 == b)) s₀).map Prod.fst := by
  rw [runWith_ihatUnlinkCoinFlip_toFixedNf]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform, ProbOracleComp.runWith_run_interpret]
  simp only [StateT.run, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  have hmap := congrArg (PMF.map fun guess => decide (guess = b)) (hbit b)
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hmap

/-- Parametric invariant-free simulation bridging a word-level `ihatUnlinkSimStepWord` game loop
on `A n ck` to the fixed-nullifier `ihatUnlinkSimStep` game loop on `A.toFixedNfTyped`. -/
theorem runWith_ihatUnlinkSimStepWord_eq_fixedNf {QExt S : Type} {specExt : QExt → Type}
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (A : WordIhatUnlinkAdversary)
    (n : ℕ) (ck : List Bool)
    (oW : Unit × List Bool → StateT S PMF (List Bool))
    (oT : (q : QExt) → StateT S PMF (specExt q))
    (skW : FunctionOracleComp Unit (List Bool))
    (dcW : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool))
    (diW : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool))
    (ddW : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool))
    (drW : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (skT : ProbOracleComp specExt (List Bool))
    (dcT : IhatComMsg (List Bool) (List Bool) → ProbOracleComp specExt (ℕ × List Bool))
    (diT : ℕ → IhatIssueStmt (List Bool) (List Bool) → ProbOracleComp specExt (List Bool))
    (ddT : ℕ → List Bool → IhatDeriveArg (List Bool) → ProbOracleComp specExt (BitString (nfLen n)))
    (drT : ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
      ProbOracleComp specExt (Option (List Bool)))
    (s₀ : S)
    (hIssue : ∀ ctxIss e,
      ProbOracleComp.runWith oW (do
          let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
          let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e =
        ProbOracleComp.runWith oT (do
          let nfKey ← skT; let cidc ← dcT ⟨nfKey, ctxIss⟩
          let pf ← diT cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e)
    (hRedeem : ∀ tid cid nfKey sig (params : IHAT.RedeemParams wordIhatTypes) showIndex idx e,
      belowCap (cfg.maxShowsCap n) showIndex →
      ProbOracleComp.runWith oW (do
          let nf ← ddW tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, sig⟩
          return (nf, pf?)) e =
        ProbOracleComp.runWith oT (do
          let nf ← ddT tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drT cid
            (IhatRedeemStmt.ofParams
              (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) nf)
            ⟨idx, showIndex, sig⟩
          return (List.ofFn nf, pf?)) e) :
    (ProbOracleComp.runWith oW
      (do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let res ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (ihatUnlinkSimStepWord cfg n ck b skW dcW diW ddW drW))
            (A n ck)).run ⟨[], [], [], []⟩
        return decide (res.1 = b)) s₀).map Prod.fst =
      (ProbOracleComp.runWith oT
        (do
          let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
          let b := decide (coin.val = 1)
          let out ← (ProbOracleComp.simulateState
            (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b skT dcT diT ddT drT)
            (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩
          return (out.1 == b)) s₀).map Prod.fst := by
  refine runWith_ihatUnlinkSimStepWord_eq_fixedNf_of_bit_eq cfg nfLen A n ck oW oT skW dcW diW ddW
    drW skT dcT diT ddT drT s₀ fun b => ?_
  simpa only [ihatSimStateToFixedNf, List.map_nil] using
    ProbOracleComp.runWith_map_fst_of_invariant _ _
      (fun st : IhatUnlinkSimState wordIhatCarriers × S =>
        (ihatSimStateToFixedNf (nfLen n) st.1, st.2))
      (fun _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun req ⟨s, e⟩ _ => (ihatUnlinkSimStepWord_step_eq_fixedNf cfg nfLen n ck b oW oT skW dcW
        diW ddW drW skT dcT diT ddT drT (fun _ => True) e trivial
        (fun ctxIss => ⟨hIssue ctxIss e, fun _ _ _ => trivial⟩)
        (fun tid cid nfKey sig params showIndex idx hbc =>
          ⟨hRedeem tid cid nfKey sig params showIndex idx e hbc, fun _ _ _ => trivial⟩)
        req s).1)
      (A n ck) (⟨[], [], [], []⟩, s₀) trivial

/-- Parametric query-bounded simulation bridging a word-level `ihatUnlinkSimStepWord` game loop
on `A n ck` to the fixed-nullifier `ihatUnlinkSimStep` game loop on `A.toFixedNfTyped`, threaded
through a step-indexed external-state invariant `inv : ℕ → S → Prop`. -/
theorem runWith_ihatUnlinkSimStepWord_eq_fixedNf_of_queryBounded {QExt S : Type}
    {specExt : QExt → Type}
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (A : WordIhatUnlinkAdversary)
    (n Q : ℕ) (ck : List Bool) (hQ : (A n ck).IsQueryBounded Q)
    (oW : Unit × List Bool → StateT S PMF (List Bool))
    (oT : (q : QExt) → StateT S PMF (specExt q))
    (skW : FunctionOracleComp Unit (List Bool))
    (dcW : IhatComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool))
    (diW : ℕ → IhatIssueStmt (List Bool) (List Bool) → FunctionOracleComp Unit (List Bool))
    (ddW : ℕ → List Bool → IhatDeriveArg (List Bool) → FunctionOracleComp Unit (List Bool))
    (drW : ℕ → IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) →
      IhatRedeemAux wordIhatCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (skT : ProbOracleComp specExt (List Bool))
    (dcT : IhatComMsg (List Bool) (List Bool) → ProbOracleComp specExt (ℕ × List Bool))
    (diT : ℕ → IhatIssueStmt (List Bool) (List Bool) → ProbOracleComp specExt (List Bool))
    (ddT : ℕ → List Bool → IhatDeriveArg (List Bool) → ProbOracleComp specExt (BitString (nfLen n)))
    (drT : ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
      ProbOracleComp specExt (Option (List Bool)))
    (s₀ : S) (inv : ℕ → S → Prop)
    (hinv_mono : ∀ rem e, inv (rem + 1) e → inv rem e) (hinv₀ : inv Q s₀)
    (hIssue : ∀ rem ctxIss e, inv (rem + 1) e →
      ProbOracleComp.runWith oW (do
          let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
          let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e =
        ProbOracleComp.runWith oT (do
          let nfKey ← skT; let cidc ← dcT ⟨nfKey, ctxIss⟩
          let pf ← diT cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e ∧
      ∀ x e', (x, e') ∈ (ProbOracleComp.runWith oW (do
          let nfKey ← skW; let cidc ← dcW ⟨nfKey, ctxIss⟩
          let pf ← diW cidc.1 ⟨ctxIss, cidc.2⟩; return (nfKey, cidc, pf)) e).support →
        inv rem e')
    (hRedeem : ∀ rem tid cid nfKey sig (params : IHAT.RedeemParams wordIhatTypes) showIndex idx e,
      inv (rem + 1) e → belowCap (cfg.maxShowsCap n) showIndex →
      ProbOracleComp.runWith oW (do
          let nf ← ddW tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, sig⟩
          return (nf, pf?)) e =
        ProbOracleComp.runWith oT (do
          let nf ← ddT tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drT cid
            (IhatRedeemStmt.ofParams
              (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) nf)
            ⟨idx, showIndex, sig⟩
          return (List.ofFn nf, pf?)) e ∧
      ∀ x e', (x, e') ∈ (ProbOracleComp.runWith oW (do
          let nf ← ddW tid nfKey ⟨params.ctxRed, showIndex⟩
          let pf? ← drW cid (IhatRedeemStmt.ofParams params nf) ⟨idx, showIndex, sig⟩
          return (nf, pf?)) e).support → inv rem e') :
    (ProbOracleComp.runWith oW
      (do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let res ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (ihatUnlinkSimStepWord cfg n ck b skW dcW diW ddW drW))
            (A n ck)).run ⟨[], [], [], []⟩
        return decide (res.1 = b)) s₀).map Prod.fst =
      (ProbOracleComp.runWith oT
        (do
          let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
          let b := decide (coin.val = 1)
          let out ← (ProbOracleComp.simulateState
            (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b skT dcT diT ddT drT)
            (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩
          return (out.1 == b)) s₀).map Prod.fst := by
  refine runWith_ihatUnlinkSimStepWord_eq_fixedNf_of_bit_eq cfg nfLen A n ck oW oT skW dcW diW ddW
    drW skT dcT diT ddT drT s₀ fun b => ?_
  let O_L := fun (req : Unit × List Bool) (st : IhatUnlinkSimState wordIhatCarriers × S) =>
    (ProbOracleComp.runWith oW
      (ihatUnlinkSimStepWord cfg n ck b skW dcW diW ddW drW req st.1) st.2).map
      fun ⟨⟨r, s'⟩, e'⟩ => (r, (s', e'))
  let O_R := fun (_ : Unit) (req : Unit × List Bool)
      (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × S) =>
    let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
    (ProbOracleComp.runWith oT
      (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b skT dcT diT ddT drT q st.1) st.2).map
      fun ⟨⟨r, s'⟩, e'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', e'))
  let rep : IhatUnlinkSimState wordIhatCarriers × S →
      IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × S :=
    fun st => (ihatSimStateToFixedNf (nfLen n) st.1, st.2)
  have hstep : ∀ rem req st, inv (rem + 1) st.2 →
      ((O_L req st).bind fun x => (PMF.pure ()).map fun k => (k, x.1, rep x.2)) =
        ((PMF.pure ()).bind fun k => (O_R k req (rep st)).map fun y => (k, y.1, y.2)) ∧
      ∀ ans st', (ans, st') ∈ (O_L req st).support → inv rem st'.2 := by
    intro rem req ⟨s, e⟩ he
    obtain ⟨hEq, hSupp⟩ := ihatUnlinkSimStepWord_step_eq_fixedNf cfg nfLen n ck b oW oT
      skW dcW diW ddW drW skT dcT diT ddT drT (inv rem) e (hinv_mono rem e he)
      (fun ctxIss => hIssue rem ctxIss e he)
      (fun tid cid nfKey sig params showIndex idx hbc =>
        hRedeem rem tid cid nfKey sig params showIndex idx e he hbc) req s
    refine ⟨?_, hSupp⟩
    simpa only [O_L, O_R, rep, PMF.pure_map, PMF.pure_bind, PMF.map, PMF.bind_bind,
      Function.comp_def] using congrArg (PMF.map fun p => ((), p.1, p.2)) hEq
  have hsim := (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
    O_L O_R (fun _ => PMF.pure ()) rep (fun rem st => inv rem st.2)
    (fun rem st h => hinv_mono rem st.2 h) hstep hQ (s := (⟨[], [], [], []⟩, s₀)) hinv₀).1
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  have hmap := congrArg (PMF.map fun x => x.2.1) hsim
  simpa only [O_L, O_R, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, rep,
    ihatSimStateToFixedNf, List.map_nil] using hmap

end Cslib.Crypto.AnonymousToken.MintPresent
