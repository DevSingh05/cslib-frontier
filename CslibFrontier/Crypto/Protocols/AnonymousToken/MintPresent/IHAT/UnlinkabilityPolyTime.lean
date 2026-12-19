/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Hide
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.PRF
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.ZK
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Unlinkability
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Polynomial-time `IHAT-UNLINK` reduction witnesses for Commit-and-Prove IHAT

This module certifies all three unwitnessed unlinkability and issuer-hiding (`IHAT-UNLINK`)
reductions in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`
with uniform strict-PPT / strict-oracle-PPT word-level programs, exact `=` law and dyadic-scaled
advantage equalities, a concrete word-level advantage bound, and an asymptotic `Negligible`
headline theorem:

1. `ihatUnlinkZKDist` → `ihatUnlinkZKDistWord` (`isOraclePPT_ihatUnlinkZKDistWord`,
   `eval_ihatSecretOpeningZKWordGame_ihatUnlinkZKDistWord_eq`),
2. `ihatUnlinkHideDist` → `ihatUnlinkHideDistWord` (`isPPT_ihatUnlinkHideDistWord`,
   `eval_hidingExperiment_ihatUnlinkHideDist_eq_typed`,
   `advantage_hidingGame_ihatUnlinkHideDistWord_eq`, reusing `Commitment.slotHidingReductionWord`
   from `CslibFrontier/Crypto/Computational/Commitment/MultiHidingPolyTime.lean`),
3. `ihatUnlinkPrfDist` → `ihatUnlinkPrfDistWord` (`isOraclePPT_ihatUnlinkPrfDistWord`,
   `eval_prfExperiment_ihatUnlinkPrfDist_eq_typed`,
   `advantage_prfGameOn_ihatUnlinkPrfDistWord_eq`, reusing `PRF.multiKeyPrfReductionWord` from
   `CslibFrontier/Crypto/Primitives/PRF/MultiKeyLazyPolyTime.lean`).

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.advantage_ihatUnlinkWordGame_le`: concrete single-`n`
  word-level `IHAT-UNLINK` bound reducing `ihatUnlinkWordGame cfg A` to
  `ihatSecretOpeningZKWordGame` on `ihatUnlinkZKDistWord`, commitment hiding on
  `ihatUnlinkHideDistWord` (scaled by `2 * dyadicSize (Q n)`), and `PseudorandomFunctionOn`
  security on `ihatUnlinkPrfDistWord` (scaled by `2 * dyadicSize (Q n)`).
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_ihatUnlinkWordGame_of_assumptions`:
  asymptotic `Negligible` word-level `IHAT-UNLINK` headline applying secret-opening ZK
  (`Game.Indistinguishable`), `CommitmentScheme.ComputationalHiding`, and
  `PseudorandomFunctionOn` to the three certified `*Word` reduction programs.

## References

* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026], Security / Unlinkability and Issuer-Hiding
  (`IHAT-UNLINK`).
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], Commit-and-Prove IHAT construction and
  concrete wire caps.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 4.4
  and 8.12.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section Headline

/-- Concrete word-level `IHAT-UNLINK` advantage bound at security parameter `n`:
`Adv(ihatUnlinkWordGame) ≤ 2 * Adv^{SO-ZK}(ihatUnlinkZKDistWord) +`
`2 * dyadicSize (Q n) * Adv^{hide}(ihatUnlinkHideDistWord) +`
`2 * dyadicSize (Q n) * Adv^{PRF}(ihatUnlinkPrfDistWord)`. -/
theorem advantage_ihatUnlinkWordGame_le
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen Q : ℕ → ℕ)
    (comBound zkBound : ℕ → ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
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
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, (A n ck).IsQueryBounded (Q n))
    (hkey : ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ k' ctx idx, (cfg.deriveNf n k' ctx idx).length = nfLen n)
    (hfamLen : ∀ k' q, k'.length = n → valid n q = true → (family k' q).length = nfLen n)
    (hvalid_arg : ∀ arg : IhatDeriveArg (List Bool),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ k' (arg : IhatDeriveArg (List Bool)), k'.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k' arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k' (encIhatDeriveArg arg)))
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length))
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
    (Game.advantage
      (ProbComp.eval (ihatUnlinkWordGame cfg A false n))
      (ProbComp.eval (ihatUnlinkWordGame cfg A true n)) : ℝ) ≤
      2 * (Game.advantage
        (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
          (ihatUnlinkZKDistWord cfg Q zkBound A) false n))
        (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
          (ihatUnlinkZKDistWord cfg Q zkBound A) true n)) : ℝ) +
      2 * ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (ihatUnlinkHideDistWord cfg Q k Control machine c d) false n)
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (ihatUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) +
      2 * ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
        (ProbComp.eval (prfRealGameOn valid family
          (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n))
        (ProbComp.eval (prfIdealGameOn valid nfLen
          (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n)) : ℝ) := by
  let d₀ := ProbComp.eval (ihatSecretOpeningZKWordGame cfg
    (ihatUnlinkZKDistWord cfg Q zkBound A) false n)
  let d₁ := ProbComp.eval (ihatSecretOpeningZKWordGame cfg
    (ihatUnlinkZKDistWord cfg Q zkBound A) true n)
  let d₂ := ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
    (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com)
    (ihatUnlinkHideProgWord cfg comBound dummyMsg A) true n)
  let d₃ := ProbComp.eval (PRF.multiKeyPrfWordGame valid nfLen Q family
    (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) true n)
  have hd₀_bit :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (ihatUnlinkWordGame cfg A b n)).map (· == b)) = d₀ := by
    have hfix (b : Bool) := eval_ihatUnlinkWordGame_eq_fixedNf cfg nfLen A b n
      (fun k _ ctx idx _ => hlen k ctx idx)
    dsimp only [d₀]
    rw [eval_ihatSecretOpeningZKWordGame_ihatUnlinkZKDistWord_eq cfg nfLen Q zkBound A false n
      hlen hQ hzkCom hzkIssP hzkIssS hzkRedP hzkRedS]
    simp_rw [hfix, PMF.map_bind]
    pmf_swap with ck
    exact (IhatUnlink.eval_zkDist_false (cfg.toFixedNfTyped nfLen n ck)
      (A.toFixedNfTyped nfLen n ck)).symm
  have hd₃_unif : d₃ = PMF.uniformOfFintype Bool := by
    dsimp only [d₃]
    rw [eval_multiKeyPrfWordGame_ihatUnlinkPrfProgWord_eq cfg valid nfLen Q family dummyMsg A true
      n hkey hlen hfamLen hvalid_arg hderive]
    exact (Probability.PMF.bind_congr_on_support _ _ _ fun ck hck =>
      IhatUnlink.eval_prfIdeal_eq_uniform_bool (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
        (A.toFixedNfTyped nfLen n ck) (A.toFixedNfTyped_isQueryBounded nfLen (hQ ck hck))).trans
      (PMF.bind_const _ _)
  have hhide0 : d₁ = ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
      (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com)
      (ihatUnlinkHideProgWord cfg comBound dummyMsg A) false n) :=
    (eval_ihatSecretOpeningZKWordGame_ihatUnlinkZKDistWord_eq cfg nfLen Q zkBound A true n hlen hQ
      hzkCom hzkIssP hzkIssS hzkRedP hzkRedS).trans <|
    (congrArg (PMF.bind _) (funext fun ck => IhatUnlink.eval_zkDist_true
      (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (A.toFixedNfTyped nfLen n ck))).trans
      (eval_multiCommitWordGame_ihatUnlinkHideProgWord_eq cfg nfLen comBound dummyMsg A false n
        hlen hcomMono hcomB).symm
  have hprf0 : d₂ = ProbComp.eval (PRF.multiKeyPrfWordGame valid nfLen Q family
      (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) false n) :=
    (eval_multiCommitWordGame_ihatUnlinkHideProgWord_eq cfg nfLen comBound dummyMsg A true n hlen
      hcomMono hcomB).trans <|
    (Probability.PMF.bind_congr_on_support _ _ _ fun ck hck =>
      IhatUnlink.eval_hideProg_true_eq_prfReal (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
        (A.toFixedNfTyped nfLen n ck) (A.toFixedNfTyped_isQueryBounded nfLen (hQ ck hck))).trans
      (eval_multiKeyPrfWordGame_ihatUnlinkPrfProgWord_eq cfg valid nfLen Q family dummyMsg A false
        n hkey hlen hfamLen hvalid_arg hderive).symm
  have hhop2 : (Game.advantage d₁ d₂ : ℝ) = ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
      (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
        (ihatUnlinkHideDistWord cfg Q k Control machine c d) false n)
      (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
        (ihatUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
    dsimp only [d₂]
    rw [hhide0]
    simpa only [ihatUnlinkHideDistWord, eval_ihatWordKeyGen] using
      Commitment.advantage_multiCommitWordGame_eq cfg.com.toCommitmentScheme
      (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com)
      (fun m key msg => by
        simp only [ihatWordCommit, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
          ProbComp.eval_map, (Decoder.unary.pair Decoder.bits).decode_enc])
      (fun _ _ => trivial) Q (ihatUnlinkHideProgWord cfg comBound dummyMsg A)
      k Control machine c d hreal n fun key hkey' => by
        simp only [ihatWordKeyGen, ProbComp.eval_map, PMF.mem_support_map_iff] at hkey'
        obtain ⟨ck, hck, rfl⟩ := hkey'
        exact isQueryBounded_ihatUnlinkHideProgWord cfg comBound dummyMsg A (key := (n, ck))
          (hQ ck hck)
  have hhop3 : (Game.advantage d₂ d₃ : ℝ) = ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
      (ProbComp.eval (prfRealGameOn valid family
        (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n))
      (ProbComp.eval (prfIdealGameOn valid nfLen
        (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n)) : ℝ) := by
    dsimp only [d₃]
    rw [hprf0]
    exact PRF.advantage_multiKeyPrfWordGame_eq valid nfLen Q family
      (ihatUnlinkPrfProgWord cfg nfLen Q dummyMsg A) n hfamLen
  have hbit := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b => ProbComp.eval (ihatUnlinkWordGame cfg A b n))
  have htri : Game.advantage d₀ d₃ ≤
      Game.advantage d₀ d₁ + Game.advantage d₁ d₂ + Game.advantage d₂ d₃ := by
    game_trans [d₁, d₂] using [le_rfl, le_rfl, le_rfl]
  have htriR : (Game.advantage d₀ d₃ : ℝ) ≤
      (Game.advantage d₀ d₁ : ℝ) + (Game.advantage d₁ d₂ : ℝ) + (Game.advantage d₂ d₃ : ℝ) := by
    exact_mod_cast htri
  have hbitR : (Game.advantage (ProbComp.eval (ihatUnlinkWordGame cfg A false n))
      (ProbComp.eval (ihatUnlinkWordGame cfg A true n)) : ℝ) = 2 * (Game.advantage d₀ d₃ : ℝ) := by
    rw [show Game.advantage (ProbComp.eval (ihatUnlinkWordGame cfg A false n))
        (ProbComp.eval (ihatUnlinkWordGame cfg A true n)) = 2 * Game.advantage d₀ d₃ by
      rw [← hd₀_bit, hd₃_unif]
      exact hbit]
    exact_mod_cast rfl
  rw [hbitR]
  rw [hhop2, hhop3] at htriR
  linarith

/-- Asymptotic word-level `IHAT-UNLINK` security headline: if the combined issuance/redemption
secret-opening ZK game `ihatSecretOpeningZKWordGame` is indistinguishable for uniform strict
oracle-PPT distinguishers, `cfg.com.toCommitmentScheme` is computationally hiding under
`cfg.com.keyDist`, and `family` is a `PseudorandomFunctionOn valid nfLen` matching `cfg.deriveNf`
on in-cap show indices under uniform `n`-bit keys `cfg.nfKeyGen n`, then every uniform strict
oracle-PPT adversary `A : WordIhatUnlinkAdversary` has negligible advantage in
`ihatUnlinkWordGame cfg A`. -/
theorem negligible_ihatUnlinkWordGame_of_assumptions
    (cfg : WordIhatConfig) (valid : ℕ → List Bool → Bool) (nfLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (hZK : Game.Indistinguishable
      (fun D n => ProbComp.eval (ihatSecretOpeningZKWordGame cfg D false n))
      (fun D n => ProbComp.eval (ihatSecretOpeningZKWordGame cfg D true n))
      (fun D => IsOraclePPT encBool D))
    (hHide : cfg.com.toCommitmentScheme.ComputationalHiding cfg.com.keyDist)
    (hPrf : PseudorandomFunctionOn valid nfLen family)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hnfLen : ComputableInPolyTime nfLen encUnary encUnary)
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    (hkey : ∀ n, ProbComp.eval (cfg.nfKeyGen n) = BitString.uniformList n)
    (hlen : ∀ n k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hvalid_arg : ∀ n (arg : IhatDeriveArg (List Bool)),
      belowCap (cfg.maxShowsCap n) arg.showIndex → valid n (encIhatDeriveArg arg) = true)
    (hderive : ∀ n k (arg : IhatDeriveArg (List Bool)), k.length = n →
      belowCap (cfg.maxShowsCap n) arg.showIndex →
      BitString.ofList (nfLen n) (cfg.deriveNf n k arg.ctxRed arg.showIndex) =
        BitString.ofList (nfLen n) (family k (encIhatDeriveArg arg)))
    (A : WordIhatUnlinkAdversary) (hA : IsOraclePPT encBool A) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (ihatUnlinkWordGame cfg A false n))
        (ProbComp.eval (ihatUnlinkWordGame cfg A true n)) := by
  obtain ⟨Q, hQ_poly, hQ⟩ := exists_ihatUnlinkQueryBound cfg hA
  obtain ⟨comBound, hcomPoly, hcomMono, hcomB⟩ := exists_ihatComLengthBound cfg.com
  obtain ⟨zkBound, hzkPoly, hzkMono, hzkCom, hzkIssP, hzkIssS, hzkRedP, hzkRedS⟩ :=
    exists_ihatZKReplyBound cfg
  obtain ⟨k, Control, hfin, machine, c, d, _, hreal⟩ :=
    (isOraclePPT_ihatUnlinkHideProgWord cfg hcomPoly hcomMono hdummy hA).on.exists_savedCoins
  let := hfin
  have hzkNeg := hZK
    (ihatUnlinkZKDistWord cfg Q zkBound A)
    (isOraclePPT_ihatUnlinkZKDistWord cfg hQ_poly hzkPoly hzkMono hA)
  have hhideNeg := hHide
    (ihatUnlinkHideDistWord cfg Q k Control machine c d)
    (isPPT_ihatUnlinkHideDistWord cfg hQ_poly k Control machine c d)
  have hprfProgPPT := isOraclePPT_ihatUnlinkPrfProgWord cfg hnfLen hQ_poly hdummy hA
  have hprfNeg := hPrf.secure
    (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A)
    (PRF.isOraclePPT_multiKeyPrfReductionWord hvalid hnfLen hQ_poly hPrf.polyTime hprfProgPPT)
  have hle : ∀ n,
      (Game.advantage
        (ProbComp.eval (ihatUnlinkWordGame cfg A false n))
        (ProbComp.eval (ihatUnlinkWordGame cfg A true n)) : ℝ) ≤
      2 * (Game.advantage
        (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
          (ihatUnlinkZKDistWord cfg Q zkBound A) false n))
        (ProbComp.eval (ihatSecretOpeningZKWordGame cfg
          (ihatUnlinkZKDistWord cfg Q zkBound A) true n)) : ℝ) +
      2 * ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (ihatUnlinkHideDistWord cfg Q k Control machine c d) false n)
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (ihatUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) +
      2 * ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
        (ProbComp.eval (prfRealGameOn valid family
          (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n))
        (ProbComp.eval (prfIdealGameOn valid nfLen
          (ihatUnlinkPrfDistWord valid nfLen Q family cfg dummyMsg A) n)) : ℝ) := fun n =>
    advantage_ihatUnlinkWordGame_le cfg valid nfLen Q comBound zkBound family dummyMsg A
      k Control machine c d (fun m w => hreal (m, w)) n
      (hQ n) (hkey n) (hlen n)
      (fun k' q hk hq => by simpa only [hk] using hPrf.length_eq k' q (hk ▸ hq))
      (hvalid_arg n) (hderive n) (hcomMono n) (hcomB n)
      (hzkCom n) (hzkIssP n) (hzkIssS n) (hzkRedP n) (hzkRedS n)
  negligible using hle

end Headline

end Cslib.Crypto.AnonymousToken.MintPresent
