/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.MultiKeyLazyPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Transport
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT PRF Reduction for Commit-and-Prove IHAT Unlinkability

Certifies `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkPrfDist`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`) by
reusing `MultiKeyLazyPolyTime.lean`:

* `ihatUnlinkPrfHandlerWord`, `ihatUnlinkPrfProgWord`, `isOraclePPT_ihatUnlinkPrfProgWord`:
  word-level multi-key PRF distinguisher matching `ihatUnlinkPrfProg`.
* `ihatUnlinkPrfDistWord`, `isOraclePPT_ihatUnlinkPrfDistWord`: single-key PRF reduction reusing
  `PRF.multiKeyPrfReductionWord` and `PRF.isOraclePPT_multiKeyPrfReductionWord`.
* `eval_multiKeyPrfWordGame_ihatUnlinkPrfProgWord_eq`,
  `eval_prfExperiment_ihatUnlinkPrfDist_eq_typed`, and
  `advantage_prfGameOn_ihatUnlinkPrfDistWord_eq`: exact law and dyadic-scaled advantage equalities
  against `ihatUnlinkPrfProg` and `ihatUnlinkPrfDist`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section PRFReduction

/-- Per-query word-level handler for `ihatUnlinkPrfProgWord`, sampling dummy commitments locally,
simulating issuance and redemption proofs locally, and querying the multi-key PRF oracle with
`PRF.encWordMultiKeyPrfQuery ⟨min (Q n) tid, encIhatDeriveArg arg⟩` whenever `tid < Q n`. -/
noncomputable def ihatUnlinkPrfHandlerWord (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (n : ℕ) (ck : List Bool) (b : Bool) :
    Unit × List Bool → IhatUnlinkSimState wordIhatCarriers →
      FunctionOracleComp Unit (List Bool × IhatUnlinkSimState wordIhatCarriers) :=
  ihatUnlinkSimStepWord cfg n ck b
    (pure (dummyMsg n).nfKey)
    (fun _ => (fun r => (0, cfg.com.eval n ck (encIhatComMsg (dummyMsg n)) r)) <$>
      ProbOracleComp.sample (cfg.com.openSample n))
    (fun _ s => ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))
    (fun tid _ arg =>
      if tid < Q n then
        List.take (nfLen n) <$>
          ProbOracleComp.query
            ((), PRF.encWordMultiKeyPrfQuery ⟨min (Q n) tid, encIhatDeriveArg arg⟩)
      else
        pure (cfg.deriveNf n (dummyMsg n).nfKey arg.ctxRed arg.showIndex))
    (fun _ s _ => some <$>
      ProbOracleComp.sample (cfg.redeemSys.simulate n ck (encIhatRedeemStmt s)))

/-- Word-level adaptive multi-key PRF distinguisher certifying `ihatUnlinkPrfProg`, averaging
internally over `ck ← cfg.com.keyGen n` and `b ← ProbComp.uniform Bool`. -/
noncomputable def ihatUnlinkPrfProgWord (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary) :
    PRF.WordMultiKeyPrfDistinguisher := fun n _ => do
  let ck ← ProbOracleComp.sample (cfg.com.keyGen n)
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let res ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ihatUnlinkPrfHandlerWord cfg nfLen Q dummyMsg n ck b))
      (A n ck)).run ⟨[], [], [], []⟩
  return decide (res.1 = b)

/-- Word-level single-key PRF reduction certifying `ihatUnlinkPrfDist`, reusing
`PRF.multiKeyPrfReductionWord` on `ihatUnlinkPrfProgWord`. -/
noncomputable def ihatUnlinkPrfDistWord (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (cfg : WordIhatConfig)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary) :
    OracleDistinguisher :=
  PRF.multiKeyPrfReductionWord valid nfLen Q family
    (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A)

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkPrfProgWord`. -/
theorem isOraclePPT_ihatUnlinkPrfProgWord (cfg : WordIhatConfig)
    {nfLen Q : ℕ → ℕ} (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) := by
  obtain ⟨comBound, hcomPoly, _, hcomB⟩ := exists_ihatComLengthBound cfg.com
  let encP := encProd encUnary encBits
  let encC := encProd encP encBool
  let encDer := encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))
  let nfCap (c : (ℕ × List Bool) × Bool) (_ : List Bool) : ℕ := (dummyMsg c.1.1).nfKey.length
  let comCap (c : (ℕ × List Bool) × Bool) (_ : List Bool) : ℕ :=
    comBound c.1.1 (c.1.2.length + (encIhatComMsg (dummyMsg c.1.1)).length)
  let doCommit (c : (ℕ × List Bool) × Bool) (_ : IhatComMsg (List Bool) (List Bool)) :
      FunctionOracleComp Unit (ℕ × List Bool) :=
    (fun r => (0, cfg.com.eval c.1.1 c.1.2 (encIhatComMsg (dummyMsg c.1.1)) r)) <$>
      ProbOracleComp.sample (cfg.com.openSample c.1.1)
  let doDerive (c : (ℕ × List Bool) × Bool) (tid : ℕ) (_ : List Bool)
      (arg : IhatDeriveArg (List Bool)) : FunctionOracleComp Unit (List Bool) :=
    if tid < Q c.1.1 then
      List.take (nfLen c.1.1) <$> ProbOracleComp.query
        ((), PRF.encWordMultiKeyPrfQuery ⟨min (Q c.1.1) tid, encIhatDeriveArg arg⟩)
    else pure (cfg.deriveNf c.1.1 (dummyMsg c.1.1).nfKey arg.ctxRed arg.showIndex)
  have hskPpt : IsOraclePPTOn (Operation := Unit) encC encBits
      (fun c => pure (dummyMsg c.1.1).nfKey) := by
    have hd : ComputableInPolyTime (fun c : (ℕ × List Bool) × Bool => dummyMsg c.1.1)
        encC encIhatComMsg := hdummy.comp (by realize_ppt)
    exact (by realize_ppt : ComputableInPolyTime _ encC encBits).isOraclePPTOn
  have hdcPpt : IsOraclePPTOn (Operation := Unit) (encProd encC encIhatComMsg)
      (encProd encNat encBits) (fun p => doCommit p.1 p.2) := by
    have hdm : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool)) × List Bool =>
          encIhatComMsg (dummyMsg x.1.1.1.1))
        (encProd (encProd encC encIhatComMsg) encBits) encBits :=
      (hdummy.comp (by realize_ppt : ComputableInPolyTime _ _ encUnary)).encoding_comp
    exact ((by realize_ppt : IsPPTOn (encProd encC encIhatComMsg) encBits
        (fun p => cfg.com.openSample p.1.1.1)).map_with (right := encProd encNat encBits)
      (f := fun p r => (0, cfg.com.eval p.1.1.1 p.1.1.2 (encIhatComMsg (dummyMsg p.1.1.1)) r))
      (by realize_ppt)).isOraclePPTOn.of_eq fun _ => by
      simp only [doCommit, ProbOracleComp.sample_map]
  have hddPpt : IsOraclePPTOn (Operation := Unit) encDer encBits
      (fun p => doDerive p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) => p.1.1.1)
        encDer encUnary := by realize_ppt
    have htid : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) => p.2.1)
        encDer encNat := by realize_ppt
    have hq := (PRF.encWordMultiKeyPrfQuery_mk_polyTime
      (ComputableInPolyTime.binary_min_unary' (hQ.comp hn) htid)
      (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) => p.2.2.2)
        encDer encIhatDeriveArg).encoding_comp).encoding_comp
    have hdm : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          dummyMsg p.1.1.1) encDer encIhatComMsg := hdummy.comp hn
    refine (IsOraclePPTOn.cond
      (ComputableInPolyTime.binary_lt' htid
        (ComputableInPolyTime.unary_to_binary.comp (hQ.comp hn)))
      (IsOraclePPTOn.query_take () hq (hnfLen.comp hn))
      (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
          cfg.deriveNf p.1.1.1 (dummyMsg p.1.1.1).nfKey p.2.2.2.ctxRed p.2.2.2.showIndex)
        encDer encBits).isOraclePPTOn).of_eq fun p => by
      by_cases hlt : p.2.1 < Q p.1.1.1 <;>
        simp only [doDerive, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          Function.comp_apply]
  have hn : ComputableInPolyTime (fun p : ((ℕ × List Bool) × Bool) × List Bool => p.1.1.1)
      (encProd encC encBits) encUnary := by realize_ppt
  have hloop := isOraclePPTOn_ihatUnlinkGameLoopWord cfg
    (sampleKey := fun c => pure (dummyMsg c.1.1).nfKey) (doCommit := doCommit)
    (doIssueProve := fun c _ s =>
      ProbOracleComp.sample (cfg.issueSys.simulate c.1.1 c.1.2 (encIhatIssueStmt s)))
    (doDerive := doDerive)
    (doRedeemProve := fun c _ s _ =>
      some <$> ProbOracleComp.sample (cfg.redeemSys.simulate c.1.1 c.1.2 (encIhatRedeemStmt s)))
    (nfCap := nfCap) (cidCap := fun _ _ => 0) (comCap := comCap) hskPpt hdcPpt
    (by realize_ppt : IsPPTOn (encProd encC (encProd encNat encIhatIssueStmt)) encBits
      (fun p => cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))).isOraclePPTOn
    hddPpt (((by realize_ppt : IsPPTOn
      (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux))) encBits
      (fun p => cfg.redeemSys.simulate p.1.1.1 p.1.1.2
        (encIhatRedeemStmt p.2.2.1))).isOraclePPTOn).map (ComputableInPolyTime.optionSome encBits))
    (ComputableInPolyTime.length_bits_comp (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List Bool => (dummyMsg p.1.1.1).nfKey) _ encBits))
    (by fun_prop)
    (hcomPoly.comp (hn.prod ((by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × List Bool => p.1.1.2.length) _ encUnary).unary_add'
      (ComputableInPolyTime.length_bits_comp (hdummy.comp hn).encoding_comp))))
    (fun _ _ _ hnf => (OracleComp.eq_of_mem_supportWith_pure hnf) ▸ le_refl _)
    (fun c _ _ _ cidc hcidc => by
      simp only [doCommit, OracleComp.mem_supportWith_map_iff,
        ProbOracleComp.support_sample] at hcidc
      obtain ⟨r, hr, rfl⟩ := hcidc
      exact ⟨by simp [encNat], hcomB c.1.1 c.1.2 (encIhatComMsg (dummyMsg c.1.1)) r hr⟩) hA
  exact (IsOraclePPTOn.bind_with (middle := encBits)
    (by realize_ppt : IsPPTOn encP encBits (fun p => cfg.com.keyGen p.1)).isOraclePPTOn
    (hloop.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2)) (encProd encP encBits) encP))).of_eq
    fun _ => rfl

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkPrfDistWord`. -/
theorem isOraclePPT_ihatUnlinkPrfDistWord
    {valid : ℕ → List Bool → Bool} {nfLen Q : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} (cfg : WordIhatConfig)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)} {A : WordIhatUnlinkAdversary}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) :=
  PRF.isOraclePPT_multiKeyPrfReductionWord hvalid hnfLen hQ hfamily
    (isOraclePPT_ihatUnlinkPrfProgWord cfg hnfLen hQ hdummy hA)

/-! ### Generic injective-input transport for lazy multi-key PRF experiments and reductions -/

private lemma mapCaches_filter {α β γ : Type}
    (f : α ↪ β) (caches : List (ℕ × List (α × γ))) (slot : ℕ) :
    (caches.map fun p => (p.1, p.2.map fun e => (f e.1, e.2))).filter (fun p => p.1 != slot) =
      (caches.filter (fun p => p.1 != slot)).map
        fun p => (p.1, p.2.map fun e => (f e.1, e.2)) := by
  induction caches with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : (hd.1 != slot) = true
    · simp only [h, ↓reduceIte, List.map_cons, ih]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, ih]

private def mapPrfState {Key In₁ In₂ Out : Type} (f : In₁ ↪ In₂)
    (st : PRF.MultiKeyPrfState Key In₁ Out) : PRF.MultiKeyPrfState Key In₂ Out :=
  ⟨st.keys, st.caches.map fun p => (p.1, p.2.map fun e => (f e.1, e.2))⟩

private lemma evalIdealSlot_preserves_keys {Key In Out : Type} [DecidableEq In]
    [Fintype Out] [Nonempty Out] {P : Key → Prop} {slot : ℕ} {x : In}
    {st st' : PRF.MultiKeyPrfState Key In Out} {y : Out}
    (hst : ∀ e ∈ st.keys, P e.2)
    (hm : (y, st') ∈ (ProbComp.eval (PRF.evalIdealSlot slot x st)).support) :
    ∀ e ∈ st'.keys, P e.2 := by
  simp only [PRF.evalIdealSlot] at hm
  cases hlu : ((st.caches.lookup slot).getD []).lookup x with
  | some _ =>
    simp only [hlu, pmf_norm] at hm
    supp_cases hm
    exact hst
  | none =>
    simp only [hlu, pmf_norm] at hm
    supp_cases hm
    exact hst

private lemma evalRealSlot_preserves_keys {Key In Out : Type} {keyGen : ProbComp Key}
    {eval : Key → In → Out} {slot : ℕ} {x : In}
    {st st' : PRF.MultiKeyPrfState Key In Out} {y : Out}
    (hst : ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen).support)
    (hm : (y, st') ∈ (ProbComp.eval (PRF.evalRealSlot keyGen eval slot x st)).support) :
    ∀ e ∈ st'.keys, e.2 ∈ (ProbComp.eval keyGen).support := by
  simp only [PRF.evalRealSlot] at hm
  cases hlu : st.keys.lookup slot with
  | some _ =>
    simp only [hlu, pmf_norm] at hm
    supp_cases hm
    exact hst
  | none =>
    simp only [hlu, pmf_norm] at hm
    supp_cases hm with ⟨k, hk, _, rfl⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hk
    · exact hst e he

private lemma evalIdealSlot_mapPrfState {Key In₁ In₂ Out : Type} [DecidableEq In₁] [DecidableEq In₂]
    [Fintype Out] [Nonempty Out] (f : In₁ ↪ In₂) (slot : ℕ) (x : In₁)
    (st : PRF.MultiKeyPrfState Key In₁ Out) :
    (ProbComp.eval (PRF.evalIdealSlot slot x st)).map (Prod.map id (mapPrfState f)) =
      ProbComp.eval (PRF.evalIdealSlot slot (f x) (mapPrfState f st)) := by
  have hlu : ((st.caches.map fun p => (p.1, p.2.map fun e => (f e.1, e.2))).lookup slot).getD [] =
      ((st.caches.lookup slot).getD []).map fun e => (f e.1, e.2) := by
    rw [List.lookup_map_snd]
    cases st.caches.lookup slot <;> rfl
  have hkey : ∀ l : List (In₁ × Out), (l.map fun e => (f e.1, e.2)).lookup (f x) = l.lookup x :=
    fun l => by
      simpa only [Option.map_id, id_eq] using List.lookup_map_of_injective f.injective id l x
  simp only [PRF.evalIdealSlot, mapPrfState, hlu, hkey]
  cases ((st.caches.lookup slot).getD []).lookup x with
  | some _ => simp only [pmf_norm, Prod.map_apply, id_eq, mapPrfState]
  | none =>
    simp only [pmf_norm, Prod.map_apply, id_eq, mapPrfState, List.map_cons, mapCaches_filter]

private lemma evalRealSlot_mapPrfState {Key In₁ In₂ Out : Type}
    (keyGen₁ keyGen₂ : ProbComp Key) (eval₁ : Key → In₁ → Out) (eval₂ : Key → In₂ → Out)
    (f : In₁ ↪ In₂) (slot : ℕ) (x : In₁) (st : PRF.MultiKeyPrfState Key In₁ Out)
    (hkey : ProbComp.eval keyGen₁ = ProbComp.eval keyGen₂)
    (hkeys : ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen₁).support)
    (heval : ∀ k ∈ (ProbComp.eval keyGen₁).support, eval₁ k x = eval₂ k (f x)) :
    (ProbComp.eval (PRF.evalRealSlot keyGen₁ eval₁ slot x st)).map (Prod.map id (mapPrfState f)) =
      ProbComp.eval (PRF.evalRealSlot keyGen₂ eval₂ slot (f x) (mapPrfState f st)) := by
  simp only [PRF.evalRealSlot, mapPrfState]
  cases hlu : st.keys.lookup slot with
  | some k =>
    have hk := hkeys (slot, k) (List.mem_of_lookup_eq_some hlu)
    simp only [pmf_norm, Prod.map_apply, id_eq, mapPrfState, heval k hk]
  | none =>
    simp only [pmf_norm, Prod.map_apply, id_eq, mapPrfState, ← hkey]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by rw [heval k hk]

private lemma runWith_map_fst_of_queriesSatisfy {Q S₁ S₂ α : Type} {spec : Q → Type}
    (O₁ : (q : Q) → StateT S₁ PMF (spec q)) (O₂ : (q : Q) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂) (inv : S₁ → Prop) (p : Q → Prop)
    (hinv : ∀ q, p q → ∀ s, inv s → ∀ a s', (a, s') ∈ (O₁ q s).support → inv s')
    (hstep : ∀ q, p q → ∀ s, inv s → (O₁ q s).map (Prod.map id rep) = O₂ q (rep s))
    {prog : ProbOracleComp spec α} (hp : prog.QueriesSatisfy p) :
    ∀ s, inv s →
      (ProbOracleComp.runWith O₁ prog s).map Prod.fst =
        (ProbOracleComp.runWith O₂ prog (rep s)).map Prod.fst := by
  induction prog with
  | pure a =>
    intro s _
    change (ProbOracleComp.runWith O₁ (pure a) s).map Prod.fst =
      (ProbOracleComp.runWith O₂ (pure a) (rep s)).map Prod.fst
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | liftBind q cont ih =>
    intro s hs
    have hlb := (OracleComp.QueriesSatisfy.liftBind_iff
      (p := Sum.elim (fun _ => True) p) (q := q) (cont := cont)).mp hp
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_liftBind_inl, PMF.map_bind]
      exact congrArg _ (funext fun x => ih x (hlb.2 x) s hs)
    | inr q =>
      simp only [ProbOracleComp.runWith_liftBind_inr, PMF.map_bind]
      rw [← hstep q hlb.1 s hs, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hm => ?_
      simp only [Prod.map_apply, id_eq, Function.comp_def]
      exact ih r (hlb.2 r) s' (hinv q hlb.1 s hs r s' hm)

/-- Generic injective-input law equality for `PRF.multiKeyPrfExperiment`. -/
private theorem eval_multiKeyPrfExperiment_map_inj {Key In₁ In₂ Out : Type}
    [DecidableEq In₁] [DecidableEq In₂] [Fintype Out] [Nonempty Out]
    (keyGen₁ keyGen₂ : ProbComp Key) (eval₁ : Key → In₁ → Out) (eval₂ : Key → In₂ → Out)
    (f : In₁ ↪ In₂) (p : In₁ → Prop)
    (hkey : ProbComp.eval keyGen₁ = ProbComp.eval keyGen₂)
    (heval : ∀ k ∈ (ProbComp.eval keyGen₁).support, ∀ x, p x → eval₁ k x = eval₂ k (f x))
    (P : ProbOracleComp (fun _ : PRF.MultiKeyPrfQuery In₁ => Out) Bool)
    (hp : P.QueriesSatisfy fun q => p q.input) (ideal : Bool) :
    ProbComp.eval (PRF.multiKeyPrfExperiment keyGen₁ eval₁ P ideal) =
      (ProbOracleComp.runWith
        (fun (mq : PRF.MultiKeyPrfQuery In₁) st =>
          ProbComp.eval (if ideal then PRF.evalIdealSlot mq.slot (f mq.input) st
            else PRF.evalRealSlot keyGen₂ eval₂ mq.slot (f mq.input) st))
        P ⟨[], []⟩).map Prod.fst := by
  simp only [PRF.multiKeyPrfExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]
  refine runWith_map_fst_of_queriesSatisfy _ _ (mapPrfState f)
    (fun st => ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen₁).support)
    (fun mq => p mq.input) (fun mq _ st hst _ _ hm => ?_) (fun mq hmq st hst => ?_)
    hp ⟨[], []⟩ (fun _ h => nomatch h)
  · cases ideal
    · exact evalRealSlot_preserves_keys hst
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using hm)
    · exact evalIdealSlot_preserves_keys hst (by simpa only [↓reduceIte] using hm)
  · cases ideal
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        evalRealSlot_mapPrfState keyGen₁ keyGen₂ eval₁ eval₂ f mq.slot mq.input st hkey hst
          (fun k hk => heval k hk mq.input hmq)
    · simpa only [↓reduceIte] using evalIdealSlot_mapPrfState f mq.slot mq.input st

/-- Joint ideal-branch oracle for `PRF.multiKeyPrfReduction` run under `memoize (uniform Out)`. -/
private noncomputable def multiKeyPrfIdealOracle {Key In Out : Type} [DecidableEq In]
    [Fintype Out] [Nonempty Out] (kg : ProbComp Key) (ev : Key → In → Out) (slotStar : ℕ)
    (mq : PRF.MultiKeyPrfQuery In)
    (st : PRF.MultiKeyPrfState Key In Out × List (In × Out)) :
    PMF (Out × (PRF.MultiKeyPrfState Key In Out × List (In × Out))) :=
  if mq.slot < slotStar then
    (ProbComp.eval (PRF.evalIdealSlot mq.slot mq.input st.1)).map fun x => (x.1, (x.2, st.2))
  else if mq.slot = slotStar then
    (ProbComp.eval (memoize (fun _ => ProbComp.uniform Out) mq.input st.2)).map
      fun x => (x.1, (st.1, x.2))
  else (ProbComp.eval (PRF.evalRealSlot kg ev mq.slot mq.input st.1)).map
    fun x => (x.1, (x.2, st.2))

/-- Fold the nested `simulateState` + `runState memoize` ideal-branch evaluation of
`PRF.multiKeyPrfReduction` into a single `ProbOracleComp.runWith (multiKeyPrfIdealOracle ...)`. -/
private theorem eval_multiKeyPrfReduction_ideal_eq_runWith {Key In Out : Type} [DecidableEq In]
    [Fintype Out] [Nonempty Out] (kg : ProbComp Key) (ev : Key → In → Out) (slotStar : ℕ)
    (P' : ProbOracleComp (fun _ : PRF.MultiKeyPrfQuery In => Out) Bool) :
    (ProbComp.eval ((((ProbOracleComp.simulateState
        (fun mq st =>
          if mq.slot < slotStar then
            ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
          else if mq.slot = slotStar then
            ProbOracleComp.query mq.input >>= fun y => pure (y, st)
          else ProbOracleComp.sample (PRF.evalRealSlot kg ev mq.slot mq.input st))
        P').run ⟨[], []⟩).runState (memoize fun _ => ProbComp.uniform Out)).run [])).map
      (fun x => x.1.1) =
    (ProbOracleComp.runWith (multiKeyPrfIdealOracle kg ev slotStar) P' (⟨[], []⟩, [])).map
      Prod.fst := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.simulateState,
    ProbOracleComp.runWith_run_interpret, PMF.map_comp]
  refine congrArg (PMF.map Prod.fst) (congrArg (fun o => ProbOracleComp.runWith o _ _)
    (funext fun mq => funext fun ⟨s, ext⟩ => ?_))
  simp only [StateT.run, multiKeyPrfIdealOracle]
  split_ifs <;> simp only [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, pmf_norm,
    Function.comp_def]

/-- Generic injective-input law equality for `PRF.prfExperiment ... (PRF.multiKeyPrfReduction ...)`.
-/
private theorem eval_prfExperiment_multiKeyPrfReduction_map_inj {Key In₁ In₂ Out : Type}
    [DecidableEq In₁] [DecidableEq In₂] [Fintype Out] [Nonempty Out]
    (keyGen₁ keyGen₂ : ProbComp Key) (eval₁ : Key → In₁ → Out) (eval₂ : Key → In₂ → Out)
    (f : In₁ ↪ In₂) (p : In₁ → Prop) (Q : ℕ)
    (hkey : ProbComp.eval keyGen₁ = ProbComp.eval keyGen₂)
    (heval : ∀ k ∈ (ProbComp.eval keyGen₁).support, ∀ x, p x → eval₁ k x = eval₂ k (f x))
    (P : ProbOracleComp (fun _ : PRF.MultiKeyPrfQuery In₁ => Out) Bool)
    (hp : P.QueriesSatisfy fun q => p q.input) (ideal : Bool) :
    ProbComp.eval (PRF.prfExperiment keyGen₁ eval₁
        (PRF.multiKeyPrfReduction keyGen₁ eval₁ Q P) ideal) =
      ProbComp.eval (PRF.prfExperiment keyGen₂ eval₂
        (PRF.multiKeyPrfReduction keyGen₂ eval₂ Q
          (P.simulate fun mq => ProbOracleComp.query ⟨mq.slot, f mq.input⟩)) ideal) := by
  cases Q with
  | zero =>
    cases ideal <;>
      simp only [PRF.multiKeyPrfReduction, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.bind_const]
  | succ q =>
    cases ideal with
    | false =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        ProbOracleComp.run_simulateState, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbOracleComp.eval_runState, ← hkey]
      simp only [StateT.run]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun chalKey hchal =>
        congrArg _ (funext fun slotStar => ?_)
      have hsim : ∀ (In : Type) [DecidableEq In] (kg : ProbComp Key) (ev : Key → In → Out)
          (mq : PRF.MultiKeyPrfQuery In) (st : PRF.MultiKeyPrfState Key In Out),
          ProbComp.eval ((if mq.slot < slotStar.val then
              ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
            else if mq.slot = slotStar.val then
              ProbOracleComp.query mq.input >>= fun y => pure (y, st)
            else ProbOracleComp.sample (PRF.evalRealSlot kg ev mq.slot mq.input st)).run
            fun x => pure (ev chalKey x)) =
          if mq.slot < slotStar.val then ProbComp.eval (PRF.evalIdealSlot mq.slot mq.input st)
          else if mq.slot = slotStar.val then PMF.pure (ev chalKey mq.input, st)
          else ProbComp.eval (PRF.evalRealSlot kg ev mq.slot mq.input st) := fun _ _ _ _ _ _ => by
        split_ifs <;> simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind,
          ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, ProbComp.eval_pure]
      simp only [hsim, ProbOracleComp.runWith_simulate]
      simpa only [PMF.map, Function.comp_def, mapPrfState, List.map_nil] using
        runWith_map_fst_of_queriesSatisfy _ _ (mapPrfState f)
        (fun st => ∀ e ∈ st.keys, e.2 ∈ (ProbComp.eval keyGen₁).support) (fun mq => p mq.input)
        (fun mq _ st hst _ _ hm => by
          split_ifs at hm
          · exact evalIdealSlot_preserves_keys hst hm
          · supp_cases hm; exact hst
          · exact evalRealSlot_preserves_keys hst hm)
        (fun mq hmq st hst => by
          simp only [ProbOracleComp.runWith_query]
          split_ifs
          · exact evalIdealSlot_mapPrfState f mq.slot mq.input st
          · simp only [PMF.pure_map, Prod.map_apply, id_eq, heval chalKey hchal mq.input hmq]
          · exact evalRealSlot_mapPrfState keyGen₁ keyGen₂ eval₁ eval₂ f mq.slot mq.input st
              hkey hst (fun k hk => heval k hk mq.input hmq))
        hp ⟨[], []⟩ (fun _ h => nomatch h)
    | true =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, ↓reduceIte,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, pmf_norm]
      refine congrArg _ (funext fun slotStar => ?_)
      have hL := eval_multiKeyPrfReduction_ideal_eq_runWith keyGen₁ eval₁ slotStar.val P
      have hR := eval_multiKeyPrfReduction_ideal_eq_runWith keyGen₂ eval₂ slotStar.val
        (P.simulate fun mq => ProbOracleComp.query ⟨mq.slot, f mq.input⟩)
      simp only [ProbOracleComp.runWith_simulate] at hR
      have hmid := runWith_map_fst_of_queriesSatisfy
        (multiKeyPrfIdealOracle keyGen₁ eval₁ slotStar.val)
        (fun mq st => multiKeyPrfIdealOracle keyGen₂ eval₂ slotStar.val ⟨mq.slot, f mq.input⟩ st)
        (fun x : PRF.MultiKeyPrfState Key In₁ Out × List (In₁ × Out) =>
          (mapPrfState f x.1, x.2.map fun e => (f e.1, e.2)))
        (fun x => ∀ e ∈ x.1.keys, e.2 ∈ (ProbComp.eval keyGen₁).support) (fun mq => p mq.input)
        (fun mq _ ⟨s, ext⟩ hst _ ⟨s', ext'⟩ hm => by
          dsimp only [multiKeyPrfIdealOracle] at hst hm ⊢
          split_ifs at hm <;> (supp_cases hm with ⟨⟨_, s₁⟩, hm₁, hEq⟩; obtain ⟨_, rfl, rfl⟩ := hEq)
          · exact evalIdealSlot_preserves_keys hst hm₁
          · exact hst
          · exact evalRealSlot_preserves_keys hst hm₁)
        (fun mq hmq ⟨s, ext⟩ hst => by
          dsimp only [multiKeyPrfIdealOracle] at hst ⊢
          split_ifs
          · rw [← evalIdealSlot_mapPrfState f mq.slot mq.input s]
            simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq]
          · have hlu : (ext.map fun e => (f e.1, e.2)).lookup (f mq.input) = ext.lookup mq.input :=
              by simpa only [Option.map_id, id_eq] using
                List.lookup_map_of_injective f.injective id ext _
            simp only [memoize, hlu]
            cases ext.lookup mq.input <;>
              simp only [pmf_norm, Prod.map_apply, id_eq, List.map_cons]
          · rw [← evalRealSlot_mapPrfState keyGen₁ keyGen₂ eval₁ eval₂ f mq.slot mq.input s
              hkey hst (fun k hk => heval k hk mq.input hmq)]
            simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq])
        hp (⟨[], []⟩, []) (fun _ h => nomatch h)
      have hReq :
          (fun (mq : PRF.MultiKeyPrfQuery In₁) => ProbOracleComp.runWith
            (multiKeyPrfIdealOracle keyGen₂ eval₂ slotStar.val)
            (ProbOracleComp.query ⟨mq.slot, f mq.input⟩)) =
          (fun mq st =>
            multiKeyPrfIdealOracle keyGen₂ eval₂ slotStar.val ⟨mq.slot, f mq.input⟩ st) :=
        funext fun mq => funext fun st => ProbOracleComp.runWith_query _ _ _
      rw [hReq] at hR
      simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
        (hL.trans (hmid.trans hR.symm))

/-! ### Exact `ihatUnlinkPrfProgWord.toTyped` simulation and advantage equalities -/

/-- Exact oracle-parametric simulation relating `(ihatUnlinkPrfProgWord ...).toTyped` to the
`ck`-averaged `ihatUnlinkPrfProg` transported along `encIhatDeriveArg`, for ANY stateful oracle
`O : PRF.MultiKeyPrfQuery (List Bool) → StateT S PMF (BitString (nfLen n))`. -/
private theorem eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq {S : Type}
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (O : PRF.MultiKeyPrfQuery (List Bool) → StateT S PMF (BitString (nfLen n))) (s₀ : S) :
    (ProbOracleComp.runWith O
        ((ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A).toTyped valid nfLen Q n) s₀).map Prod.fst =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbOracleComp.runWith (fun mq st => O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st)
          (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) s₀).map Prod.fst := by
  let oWord : Unit × List Bool → StateT S PMF (List Bool) := fun req st =>
    let q := PRF.wordMultiKeyPrfQueryDecoder.decode req.2
    if q.slot < Q n && valid n q.input then
      (O ⟨q.slot, q.input⟩ st).map (Prod.map List.ofFn id)
    else PMF.pure ([], st)
  rw [PRF.WordMultiKeyPrfDistinguisher.toTyped, ProbOracleComp.runWith_simulate]
  have hOW :
      (fun req : Unit × List Bool => ProbOracleComp.runWith O
        (let q := PRF.wordMultiKeyPrfQueryDecoder.decode req.2
         if q.slot < Q n && valid n q.input then
           List.ofFn <$> ProbOracleComp.query ⟨q.slot, q.input⟩
         else pure [])) = oWord := by
    funext req st
    dsimp only [oWord]
    split_ifs <;> simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
  rw [hOW]
  rw [ihatUnlinkPrfProgWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind, PMF.bind_map]
  simp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ck => ?_)
  dsimp only [ihatUnlinkPrfProg, ihatUnlinkPrfHandlerWord]
  refine runWith_ihatUnlinkSimStepWord_eq_fixedNf cfg nfLen A n ck oWord
    (fun (mq : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool))) st =>
      O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st) _ _ _ _ _ _ _ _ _ _ s₀
    (fun ctxIss e => by
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, WordIhatConfig.toFixedNfTyped,
        ihatBlindComOfWord, blindComOfWord, WordPresentationSystem.toPresentationSystem, pmf_norm])
    (fun tid _ _ _ params showIndex _ e hbc => ?_)
  have hder :
      ProbOracleComp.runWith oWord
        (if tid < Q n then
          List.take (nfLen n) <$> ProbOracleComp.query
            ((), PRF.encWordMultiKeyPrfQuery
              ⟨min (Q n) tid, encIhatDeriveArg ⟨params.ctxRed, showIndex⟩⟩)
         else pure (cfg.deriveNf n (dummyMsg n).nfKey params.ctxRed showIndex)) e =
      (ProbOracleComp.runWith
        (fun (mq : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool))) st =>
          O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st)
        (if tid < Q n then
          ProbOracleComp.query
            (⟨tid, ⟨params.ctxRed, showIndex⟩⟩ : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool)))
         else pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval (dummyMsg n).nfKey
           ⟨params.ctxRed, showIndex⟩)) e).map (Prod.map List.ofFn id) := by
    by_cases hlt : tid < Q n
    · have hmin : min (Q n) tid = tid := Nat.min_eq_right (Nat.le_of_lt hlt)
      have hv := hvalid_arg ⟨params.ctxRed, showIndex⟩ hbc
      simp only [hlt, ↓reduceIte, hmin, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        oWord, PRF.wordMultiKeyPrfQueryDecoder.decode_enc, decide_true, hv, Bool.and_self,
        PMF.map_comp, Function.comp_def]
      refine congrArg (fun g => PMF.map g _) (funext fun ⟨y, s'⟩ => ?_)
      simp only [Prod.map_apply, id_eq]
      rw [List.take_of_length_le (by rw [List.length_ofFn])]
    · simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq,
        IhatConfig.deriveEval, WordIhatConfig.toFixedNfTyped,
        BitString.ofFn_ofList (hlen (dummyMsg n).nfKey params.ctxRed showIndex)]
  simp only [ProbOracleComp.runWith_bind, hder, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ⟨y, s'⟩ => ?_)
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem,
    IhatRedeemStmt.ofParams, Prod.map_apply, id_eq, pmf_norm]

/-- Exact `PMF Bool` law equality between `PRF.multiKeyPrfWordGame` on `ihatUnlinkPrfProgWord`
and the `ck`-averaged `PRF.multiKeyPrfExperiment` on `ihatUnlinkPrfProg` at `cfg.toFixedNfTyped`
and `A.toFixedNfTyped`, for both `ideal = false` and `ideal = true`. -/
theorem eval_multiKeyPrfWordGame_ihatUnlinkPrfProgWord_eq
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (ideal : Bool) (n : ℕ)
    (hkey : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hfamLen : ∀ k q, k.length = n → valid n q = true → (family k q).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ k (arg : IhatDeriveArg (List Bool)), k.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k (encIhatDeriveArg arg))) :
    ProbComp.eval (PRF.multiKeyPrfWordGame valid nfLen Q family
        (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) ideal n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (PRF.multiKeyPrfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) ideal) := by
  rw [PRF.eval_multiKeyPrfWordGame_eq_typed valid nfLen Q family
    (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) ideal n hfamLen]
  conv_lhs => simp only [PRF.multiKeyPrfExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]
  rw [eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq cfg valid nfLen Q dummyMsg A n hlen hvalid_arg
    (fun mq st => ProbComp.eval (if ideal then PRF.evalIdealSlot mq.slot mq.input st
      else PRF.evalRealSlot (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        mq.slot mq.input st)) ⟨[], []⟩]
  refine congrArg _ (funext fun ck => ?_)
  have hnf : (cfg.toFixedNfTyped nfLen n ck).nfKeyGen = cfg.nfKeyGen n := rfl
  have hkeyEq : ProbComp.eval (cfg.toFixedNfTyped nfLen n ck).nfKeyGen =
      ProbComp.eval (BitString.sampleList n) := by
    simpa only [hnf, BitString.eval_sampleList] using hkey
  have hqSat : (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
      (A.toFixedNfTyped nfLen n ck)).QueriesSatisfy
      fun mq => belowCap (cfg.maxShowsCap n) mq.input.showIndex :=
    (IhatUnlink.ihatUnlinkPrfProg_queriesSatisfy_gen (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
      (Q n) (A.toFixedNfTyped nfLen n ck)).mono fun _ h => h.2
  exact (eval_multiKeyPrfExperiment_map_inj
    (cfg.toFixedNfTyped nfLen n ck).nfKeyGen (BitString.sampleList n)
    (cfg.toFixedNfTyped nfLen n ck).deriveEval (PRF.wordPrfEval family (nfLen n))
    encIhatDeriveArg (fun arg => belowCap (cfg.maxShowsCap n) arg.showIndex) hkeyEq
    (fun k hk arg hbc => hderive k arg
      (BitString.length_of_mem_support_uniformList (by rwa [hnf, hkey] at hk)) hbc)
    (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
      (A.toFixedNfTyped nfLen n ck)) hqSat ideal).symm

/-- Exact `PMF Bool` equality equating the `ck`-averaged single-key PRF experiment of
`ihatUnlinkPrfDist` with `PRF.multiKeyPrfReduction` applied to
`(ihatUnlinkPrfProgWord ...).toTyped`. -/
theorem eval_prfExperiment_ihatUnlinkPrfDist_eq_typed
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (ideal : Bool) (n : ℕ)
    (hkey : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ k (arg : IhatDeriveArg (List Bool)), k.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k (encIhatDeriveArg arg))) :
    (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) ideal)) =
      ProbComp.eval (PRF.prfExperiment (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        (PRF.multiKeyPrfReduction (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n)) (Q n)
          ((ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A).toTyped valid nfLen Q n)) ideal) := by
  have hStep1 :
      (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
          (cfg.toFixedNfTyped nfLen n ck).deriveEval
          (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) ideal)) =
      (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval (PRF.prfExperiment (BitString.sampleList n)
          (PRF.wordPrfEval family (nfLen n))
          (PRF.multiKeyPrfReduction (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
            (Q n) ((ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
              (A.toFixedNfTyped nfLen n ck)).simulate
              fun mq => ProbOracleComp.query ⟨mq.slot, encIhatDeriveArg mq.input⟩)) ideal)) := by
    refine congrArg _ (funext fun ck => ?_)
    have hnf : (cfg.toFixedNfTyped nfLen n ck).nfKeyGen = cfg.nfKeyGen n := rfl
    exact eval_prfExperiment_multiKeyPrfReduction_map_inj
      (cfg.toFixedNfTyped nfLen n ck).nfKeyGen (BitString.sampleList n)
      (cfg.toFixedNfTyped nfLen n ck).deriveEval (PRF.wordPrfEval family (nfLen n))
      encIhatDeriveArg (fun arg => belowCap (cfg.maxShowsCap n) arg.showIndex) (Q n)
      (by simpa only [hnf, BitString.eval_sampleList] using hkey)
      (fun k hk arg hbc => hderive k arg
        (BitString.length_of_mem_support_uniformList (by rwa [hnf, hkey] at hk)) hbc)
      (ihatUnlinkPrfProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
        (A.toFixedNfTyped nfLen n ck))
      ((IhatUnlink.ihatUnlinkPrfProg_queriesSatisfy_gen
        (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
        (A.toFixedNfTyped nfLen n ck)).mono fun _ h => h.2) ideal
  rw [hStep1]
  cases hQ : Q n with
  | zero =>
    cases ideal <;>
      simp only [PRF.multiKeyPrfReduction, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
        PMF.bind_const]
  | succ q =>
    cases ideal with
    | false =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        ProbOracleComp.run_simulateState, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbOracleComp.eval_runState]
      simp only [StateT.run]
      pmf_swap with chalKey slotStar
      let O : PRF.MultiKeyPrfQuery (List Bool) →
          StateT (PRF.MultiKeyPrfState (List Bool) (List Bool) (BitString (nfLen n))) PMF
            (BitString (nfLen n)) := fun mq st =>
        ProbComp.eval ((if mq.slot < slotStar.val then
            ProbOracleComp.sample (PRF.evalIdealSlot mq.slot mq.input st)
          else if mq.slot = slotStar.val then
            ProbOracleComp.query mq.input >>= fun y => pure (y, st)
          else ProbOracleComp.sample (PRF.evalRealSlot (BitString.sampleList n)
            (PRF.wordPrfEval family (nfLen n)) mq.slot mq.input st)).run
          fun x => pure (PRF.wordPrfEval family (nfLen n) chalKey x))
      have hsim := (eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq cfg valid nfLen Q dummyMsg A n
        hlen hvalid_arg O ⟨[], []⟩).symm
      rw [hQ] at hsim
      have hReq :
          (fun (mq : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool))) =>
            ProbOracleComp.runWith O (ProbOracleComp.query ⟨mq.slot, encIhatDeriveArg mq.input⟩)) =
          (fun mq st => O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st) :=
        funext fun mq => funext fun st => ProbOracleComp.runWith_query _ _ _
      simpa only [ProbOracleComp.runWith_simulate, hReq, O, PMF.map, Function.comp_def] using hsim
    | true =>
      simp only [PRF.prfExperiment, PRF.multiKeyPrfReduction, ↓reduceIte,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, pmf_norm]
      pmf_swap with slotStar
      let O := multiKeyPrfIdealOracle (BitString.sampleList n) (PRF.wordPrfEval family (nfLen n))
        slotStar.val
      have hsim := (eval_ihatUnlinkPrfProgWord_toTyped_runWith_eq cfg valid nfLen Q dummyMsg A n
        hlen hvalid_arg O (⟨[], []⟩, [])).symm
      rw [hQ] at hsim
      have hfold (P' : ProbOracleComp (fun _ : PRF.MultiKeyPrfQuery (List Bool) =>
          BitString (nfLen n)) Bool) :=
        eval_multiKeyPrfReduction_ideal_eq_runWith (BitString.sampleList n)
          (PRF.wordPrfEval family (nfLen n)) slotStar.val P'
      have hReq :
          (fun (mq : PRF.MultiKeyPrfQuery (IhatDeriveArg (List Bool))) =>
            ProbOracleComp.runWith O (ProbOracleComp.query ⟨mq.slot, encIhatDeriveArg mq.input⟩)) =
          (fun mq st => O ⟨mq.slot, encIhatDeriveArg mq.input⟩ st) :=
        funext fun mq => funext fun st => ProbOracleComp.runWith_query _ _ _
      simp only [PMF.map, Function.comp_def] at hfold hsim
      simpa only [hfold, ProbOracleComp.runWith_simulate, hReq, O] using hsim

/-- Exact dyadic-scaled PRF-advantage equality between the `ck`-averaged `ihatUnlinkPrfDist`
experiment and `prfRealGameOn valid family` vs. `prfIdealGameOn valid nfLen` on
`ihatUnlinkPrfDistWord`. -/
theorem advantage_prfGameOn_ihatUnlinkPrfDistWord_eq
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary) (n : ℕ)
    (hkey : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hfamLen : ∀ k q, k.length = n → valid n q = true → (family k q).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ k (arg : IhatDeriveArg (List Bool)), k.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k (encIhatDeriveArg arg))) :
    ((Q n : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
              (cfg.toFixedNfTyped nfLen n ck).deriveEval
              (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval (PRF.prfExperiment (cfg.toFixedNfTyped nfLen n ck).nfKeyGen
              (cfg.toFixedNfTyped nfLen n ck).deriveEval
              (ihatUnlinkPrfDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n))
          (ProbComp.eval (prfIdealGameOn valid nfLen
            (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n)) : ℝ) := by
  rw [eval_prfExperiment_ihatUnlinkPrfDist_eq_typed cfg valid nfLen Q family dummyMsg A false n
      hkey hlen hvalid_arg hderive,
    eval_prfExperiment_ihatUnlinkPrfDist_eq_typed cfg valid nfLen Q family dummyMsg A true n
      hkey hlen hvalid_arg hderive]
  simpa only [ihatUnlinkPrfDistWord, PRF.prfAdvantage, Experiment.advantage] using
    PRF.advantage_prfGameOn_multiKeyPrfReductionWord_eq valid nfLen Q family
      (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) n hfamLen

end PRFReduction

end Cslib.Crypto.AnonymousToken.MintPresent
