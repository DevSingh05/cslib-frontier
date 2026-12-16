/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Primitives.PRF.MultiKeyLazy
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time multi-key lazy-cache PRF reduction witness

This module provides a uniform strict oracle-PPT word-level realization of
`Cslib.Crypto.PRF.multiKeyPrfReduction` (`CslibFrontier/Crypto/Primitives/PRF/MultiKeyLazy.lean`)
over `Cslib.Crypto.PseudorandomFunctionOn` (arbitrary parameter-indexed valid input domains
`valid : ℕ → List Bool → Bool`, including infinite domains, with unary polynomial-time output width
`outLen` and slot bound `Q`).

Because `IsOraclePPT` fixes a finite oracle operation type, a `WordMultiKeyPrfDistinguisher`
queries the single `Unit` word port with `WordMultiKeyPrfQuery` words (framed unary `slot`, then
raw `input` bits), decoded totally by `wordMultiKeyPrfQueryDecoder`. Requests with `slot ≥ Q n` or
`valid n input = false` receive `[]` locally without querying the external oracle or mutating state.

Because strict-PPT machines flip fair coins, `multiKeyPrfReductionWord` draws its challenge slot
from `ProbComp.sampleDyadicIndex (Q n)` (uniform on `Fin (dyadicSize (Q n))`, where
`Q n < dyadicSize (Q n) ≤ 2 * (Q n + 1)`). On active slots `slotStar < Q n`, it answers slots
`< slotStar` with a lazy uniform `outLen n`-bit cache (`Cslib.memoize`), forwards slot `slotStar`
to the external single-key PRF oracle (truncating replies to `outLen n` bits), and answers slots
`> slotStar` with lazily sampled `n`-bit real keys (`Cslib.memoize`) evaluated under `family`
(truncated to `outLen n` bits). On inactive padding slots `slotStar ≥ Q n`, it returns `false`
immediately in both worlds so `mul_uniform_eq_padded_ite` gives an exact dyadic-scaled advantage
equality against `multiKeyPrfReduction` across both real and ideal worlds.

## Main definitions

* `Cslib.Crypto.PRF.WordMultiKeyPrfQuery`,
  `Cslib.Crypto.PRF.encWordMultiKeyPrfQuery`,
  `Cslib.Crypto.PRF.wordMultiKeyPrfQueryDecoder`: single-port multi-key PRF query, framed
  encoding, and total decoder.
* `Cslib.Crypto.PRF.WordMultiKeyPrfDistinguisher`,
  `Cslib.Crypto.PRF.wordPrfEval`,
  `Cslib.Crypto.PRF.WordMultiKeyPrfDistinguisher.toTyped`: word-level multi-key PRF distinguisher,
  fixed-width `BitString` view of `family`, and typed adapter satisfying `slot < Q n` and
  `valid n input = true`.
* `Cslib.Crypto.PRF.WordMultiKeyPrfState`,
  `Cslib.Crypto.PRF.multiKeyPrfWordOracle`,
  `Cslib.Crypto.PRF.multiKeyPrfWordGame`: word-level lazy multi-key PRF state, oracle, and
  experiment (`ideal = false` real vs. `ideal = true` independent lazy uniform random functions).
* `Cslib.Crypto.PRF.wordSlotPrfHandler`,
  `Cslib.Crypto.PRF.multiKeyPrfReductionWord`: stateful lazy word-level slot handler and
  dyadic-sampled single-key PRF reduction.

## Main results

* `Cslib.Crypto.PRF.isQueryBounded_multiKeyPrfReductionWord`: 1-to-1 external query preservation.
* `Cslib.Crypto.PRF.isOraclePPT_multiKeyPrfReductionWord`: uniform strict `IsOraclePPT`
  certificate for `multiKeyPrfReductionWord`.
* `Cslib.Crypto.PRF.eval_multiKeyPrfWordGame_eq_typed`: exact `PMF` law equality between
  `multiKeyPrfWordGame` and `multiKeyPrfExperiment` for both worlds.
* `Cslib.Crypto.PRF.advantage_prfGameOn_multiKeyPrfReductionWord_eq`: exact dyadic-scaled
  advantage equality between `multiKeyPrfReduction` and `multiKeyPrfReductionWord` across both
  worlds (including `Q n = 0`).
* `Cslib.Crypto.PRF.advantage_multiKeyPrfWordGame_eq`: exact `dyadicSize (Q n)`-factor
  word-level multi-key PRF identity.
* `Cslib.Crypto.PRF.negligible_multiKeyPrfWordGame_of_prf`,
  `Cslib.Crypto.PRF.negligible_multiKeyPrfWordGame_of_prfOver`: asymptotic multi-key lazy PRF
  security from `PseudorandomFunctionOn` and `PseudorandomFunctionOver`.

## References

Original word-level strict-PPT certification of `PRF.multiKeyPrfReduction` over
`PseudorandomFunctionOn` ([BonehShoup2023], Attack Game 4.2, Definitions 4.2 and 4.4, and
Exercise 4.26, pp. 132–141 and 174–175).
-/

public section

namespace Cslib.Crypto.PRF

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Word-level encodings and adversary interface -/

/-- Word-level multi-key PRF query `(slot, input)` carried on the single `Unit` oracle port. -/
structure WordMultiKeyPrfQuery where
  /-- Key-slot index (encoded in unary). -/
  slot : ℕ
  /-- PRF input bit string. -/
  input : List Bool
  deriving DecidableEq

/-- Framed encoding and total decoder for `WordMultiKeyPrfQuery` (framed unary `slot`, then raw
`input` bits). -/
dec_structure encWordMultiKeyPrfQuery wordMultiKeyPrfQueryDecoder : WordMultiKeyPrfQuery where
  slot : Decoder.unary, input : Decoder.bits

attribute [fun_prop] encWordMultiKeyPrfQuery_slot_polyTime encWordMultiKeyPrfQuery_input_polyTime
  encWordMultiKeyPrfQuery_mk_polyTime

/-- Adaptive word-level multi-key PRF distinguisher querying `WordMultiKeyPrfQuery` words on the
single `Unit` oracle port. -/
abbrev WordMultiKeyPrfDistinguisher : Type := OracleDistinguisher

/-- View a word-level keyed function `family` as outputting `BitString outWidth` words. -/
@[expose] def wordPrfEval (family : List Bool → List Bool → List Bool) (outWidth : ℕ)
    (key input : List Bool) : BitString outWidth :=
  BitString.ofList outWidth (family key input)

/-- Adapt a `WordMultiKeyPrfDistinguisher` to the typed `MultiKeyPrfQuery (List Bool)` interface at
security parameter `n`. Queries with `slot ≥ Q n` or `valid n input = false` return `[]` locally
without calling the typed oracle, so every typed query satisfies `slot < Q n` and
`valid n input = true`. -/
@[expose] def WordMultiKeyPrfDistinguisher.toTyped (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    ProbOracleComp (fun _ : MultiKeyPrfQuery (List Bool) => BitString (outLen n)) Bool :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := wordMultiKeyPrfQueryDecoder.decode req.2
      if q.slot < Q n && valid n q.input then
        List.ofFn <$> ProbOracleComp.query ⟨q.slot, q.input⟩
      else pure [])
    (P n [])

/-- Every query emitted by `WordMultiKeyPrfDistinguisher.toTyped` targets a slot `< Q n`. -/
theorem WordMultiKeyPrfDistinguisher.toTyped_queriesSatisfy_slot
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    (P.toTyped valid outLen Q n).QueriesSatisfy fun q => q.slot < Q n := by
  refine ProbOracleComp.queriesSatisfy_simulate (fun req => ?_) (P n [])
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.QueriesSatisfy.query h.1)
  · exact OracleComp.QueriesSatisfy.pure []

/-- Every query emitted by `WordMultiKeyPrfDistinguisher.toTyped` satisfies `valid n q.input`. -/
theorem WordMultiKeyPrfDistinguisher.toTyped_queriesSatisfy_valid
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    (P.toTyped valid outLen Q n).QueriesSatisfy fun q => valid n q.input = true := by
  refine ProbOracleComp.queriesSatisfy_simulate (fun req => ?_) (P n [])
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.QueriesSatisfy.query h.2)
  · exact OracleComp.QueriesSatisfy.pure []

/-! ### Word-level lazy multi-key PRF state, experiment, and reduction -/

/-- Lazy state for word-level multi-key PRF experiments and hybrid reductions: lazily sampled
`n`-bit real keys per slot and lazily sampled `outLen n`-bit ideal outputs per `(slot, input)`. -/
structure WordMultiKeyPrfState where
  /-- Lazily sampled real PRF keys indexed by slot. -/
  keys : List (ℕ × List Bool)
  /-- Lazily sampled ideal random-function outputs indexed by `(slot, input)`. -/
  caches : List (WordMultiKeyPrfQuery × List Bool)
  deriving DecidableEq

/-- Internal framed encoding of `WordMultiKeyPrfState`. -/
private enc_structure encWordMultiKeyPrfState : WordMultiKeyPrfState where
  keys : (encMemoCache encUnary encBits),
  caches : (encMemoCache encWordMultiKeyPrfQuery encBits)

attribute [fun_prop] encWordMultiKeyPrfState_keys_polyTime encWordMultiKeyPrfState_caches_polyTime
  encWordMultiKeyPrfState_mk_polyTime

/-- Stateful word-level multi-key PRF oracle (`ideal = false` real lazily sampled `n`-bit keys
evaluated under `family`, `ideal = true` independent lazy uniform `outLen n`-bit caches). Out-of-
range slots (`slot ≥ Q n`) and invalid inputs (`valid n input = false`) return `[]`. -/
@[expose] noncomputable def multiKeyPrfWordOracle (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool) (ideal : Bool) (n : ℕ)
    (req : Unit × List Bool) (st : WordMultiKeyPrfState) :
    ProbComp (List Bool × WordMultiKeyPrfState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if ideal then do
      let (y, caches') ← memoize (fun _ => BitString.sampleList (outLen n)) q st.caches
      return (y, ⟨st.keys, caches'⟩)
    else do
      let (k, keys') ← memoize (fun _ => BitString.sampleList n) q.slot st.keys
      return ((family k q.input).take (outLen n), ⟨keys', st.caches⟩)
  else
    pure ([], st)

/-- Word-level adaptive `Q n`-key lazy PRF experiment (`ideal = false` real vs. `ideal = true`
independent lazy uniform random functions). -/
@[expose] noncomputable def multiKeyPrfWordGame (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) (ideal : Bool) (n : ℕ) : ProbComp Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (multiKeyPrfWordOracle valid outLen Q family ideal n))
    (P n [])).run ⟨[], []⟩

/-- Stateful lazy word-level PRF hybrid handler embedding the external single-key PRF oracle at
`slotStar`: valid in-range slots `< slotStar` use a lazy uniform `outLen n`-bit cache, slot
`slotStar` forwards `q.input` to the external oracle (capped at `outLen n` bits), and slots
`> slotStar` lazily sample `n`-bit real keys evaluated under `family` (capped at `outLen n` bits).
Out-of-range or invalid requests return `[]` locally. -/
@[expose] noncomputable def wordSlotPrfHandler (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (n slotStar : ℕ) (req : Unit × List Bool) (st : WordMultiKeyPrfState) :
    FunctionOracleComp Unit (List Bool × WordMultiKeyPrfState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if q.slot < slotStar then do
      let (y, caches') ←
        ProbOracleComp.sample (memoize (fun _ => BitString.sampleList (outLen n)) q st.caches)
      return (y, ⟨st.keys, caches'⟩)
    else if q.slot = slotStar then do
      let y ← List.take (outLen n) <$> ProbOracleComp.query ((), q.input)
      return (y, st)
    else do
      let (k, keys') ←
        ProbOracleComp.sample (memoize (fun _ => BitString.sampleList n) q.slot st.keys)
      return ((family k q.input).take (outLen n), ⟨keys', st.caches⟩)
  else
    pure ([], st)

/-- Word-level strict oracle-PPT realization of `multiKeyPrfReduction`: draws `slotStar` uniformly
from `Fin (dyadicSize (Q n))`, simulates `P n aux` with `wordSlotPrfHandler` when `slotStar < Q n`,
and returns `false` without querying the external oracle on padding indices `slotStar ≥ Q n`. -/
@[expose] noncomputable def multiKeyPrfReductionWord (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) : OracleDistinguisher :=
  fun n aux => do
    let slotStar ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q n))
    if slotStar < Q n then
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordSlotPrfHandler valid outLen Q family n slotStar))
        (P n aux)).run ⟨[], []⟩
    else
      pure false

/-! ### Query-budget and uniform strict oracle-PPT certificates -/

/-- `multiKeyPrfReductionWord` preserves any external query budget `qEval`. -/
theorem isQueryBounded_multiKeyPrfReductionWord (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) {n qEval : ℕ} {aux : List Bool}
    (hP : (P n aux).IsQueryBounded qEval) :
    (multiKeyPrfReductionWord valid outLen Q family P n aux).IsQueryBounded qEval := by
  refine ProbOracleComp.isCostBounded_sample_bind fun slotStar => ?_
  split_ifs
  · refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun req st => ?_) hP
      (⟨[], []⟩ : WordMultiKeyPrfState)
    simp only [StateT.run, wordSlotPrfHandler]
    split_ifs
    · exact ((ProbOracleComp.IsQueryBounded.sample _).bind_zero_right
        fun _ => .pure _ 0).mono (Nat.zero_le 1)
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).bind_zero_right fun _ => .pure _ 0
    · exact ((ProbOracleComp.IsQueryBounded.sample _).bind_zero_right
        fun _ => .pure _ 0).mono (Nat.zero_le 1)
    · exact .pure _ 1
  · exact .pure false qEval

private lemma wordMultiKeyPrfQuery_decode_slot_le (w : List Bool) :
    (wordMultiKeyPrfQueryDecoder.decode w).slot ≤ w.length := by
  simpa only [wordMultiKeyPrfQueryDecoder, Decoder.unary, Decoder.bits, Decoder.pair, Decoder.map,
    Function.comp_def] using length_undelimit_le w

private lemma wordMultiKeyPrfQuery_decode_input_le (w : List Bool) :
    (wordMultiKeyPrfQueryDecoder.decode w).input.length ≤ w.length := by
  simpa only [wordMultiKeyPrfQueryDecoder, Decoder.unary, Decoder.bits, Decoder.pair, Decoder.map,
    Function.comp_def, id_eq] using length_dropDelimited_le w

private lemma length_encWordMultiKeyPrfQuery_decode_le (w : List Bool) :
    (encWordMultiKeyPrfQuery (wordMultiKeyPrfQueryDecoder.decode w)).length ≤ 3 * w.length + 2 := by
  have hslot := wordMultiKeyPrfQuery_decode_slot_le w
  have hinp := wordMultiKeyPrfQuery_decode_input_le w
  enc_len [encWordMultiKeyPrfQuery_apply]

private lemma wordSlotPrfHandler_bounds (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (n slotStar : ℕ) (req : Unit × List Bool) (st : WordMultiKeyPrfState)
    (hcache : ∀ entry ∈ st.caches, entry.2.length ≤ outLen n)
    (res : List Bool × WordMultiKeyPrfState)
    (hres : res ∈ OracleComp.support (wordSlotPrfHandler valid outLen Q family n slotStar req st)) :
    (∀ entry ∈ res.2.caches, entry.2.length ≤ outLen n) ∧ res.1.length ≤ outLen n ∧
      (encWordMultiKeyPrfState res.2).length ≤
        (encWordMultiKeyPrfState st).length +
          (16 * req.2.length + 4 * n + 2 * outLen n + 20) := by
  have hslot := wordMultiKeyPrfQuery_decode_slot_le req.2
  have hqlen := length_encWordMultiKeyPrfQuery_decode_le req.2
  simp only [wordSlotPrfHandler] at hres
  split_ifs at hres
  · simp only [OracleComp.mem_supportWith_bind_iff, ProbOracleComp.support_sample,
      ProbComp.eval_memoize, BitString.eval_sampleList] at hres
    obtain ⟨⟨y, caches'⟩, hm, hres'⟩ := hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres'
    obtain ⟨hreply, hcache', hgrowth⟩ := memoize_call_size_le encWordMultiKeyPrfQuery encBits
      (fun _ => BitString.uniformList (outLen n))
      (wordMultiKeyPrfQueryDecoder.decode req.2) st.caches (outLen n)
      (by simpa only [encBits_apply] using hcache)
      (fun word hw => by
        simpa only [encBits_apply] using (BitString.length_of_mem_support_uniformList hw).le)
      (y, caches') hm
    refine ⟨by simpa only [encBits_apply] using hcache',
      by simpa only [encBits_apply] using hreply, ?_⟩
    enc_len [encWordMultiKeyPrfState_apply] at hgrowth ⊢
  · simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_map_iff] at hres
    obtain ⟨y, ⟨_, _, rfl⟩, hres'⟩ := hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres'
    exact ⟨hcache, List.length_take_le _ _, Nat.le_add_right _ _⟩
  · simp only [OracleComp.mem_supportWith_bind_iff, ProbOracleComp.support_sample,
      ProbComp.eval_memoize, BitString.eval_sampleList] at hres
    obtain ⟨⟨k, keys'⟩, hm, hres'⟩ := hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres'
    have hgrowth := memoize_cache_growth_le encUnary encBits
      (fun _ => BitString.uniformList n)
      (wordMultiKeyPrfQueryDecoder.decode req.2).slot st.keys n
      (fun word hw => by
        simpa only [encBits_apply] using (BitString.length_of_mem_support_uniformList hw).le)
      (k, keys') hm
    refine ⟨hcache, List.length_take_le _ _, ?_⟩
    enc_len [encWordMultiKeyPrfState_apply] at hgrowth ⊢
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hcache, Nat.zero_le _, Nat.le_add_right _ _⟩

/-- `multiKeyPrfReductionWord` is uniformly strict oracle-PPT whenever `valid`, unary `outLen`,
unary `Q`, and `family` are computable in plain polynomial time and `P` is uniformly strict
oracle-PPT. -/
theorem isOraclePPT_multiKeyPrfReductionWord
    {valid : ℕ → List Bool → Bool} {outLen Q : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {P : WordMultiKeyPrfDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hP : IsOraclePPT encBool P) :
    IsOraclePPT encBool (multiKeyPrfReductionWord valid outLen Q family P) := by
  let callerEnc : (ℕ × List Bool) × ℕ ↪ List Bool :=
    encProd (encProd encUnary encBits) encUnary
  let encCall := encHandlerCall callerEnc (encFinEnum Unit) encWordMultiKeyPrfState
  have hhandler : IsOraclePPTOn encCall (encProd encBits encWordMultiKeyPrfState)
      (fun ⟨caller, req, st⟩ =>
        wordSlotPrfHandler valid outLen Q family caller.1.1 caller.2 req st) := by
    dsimp only [encCall, callerEnc, encHandlerCall, wordSlotPrfHandler]
    realize_ppt
  have hrun := hP.on.run_interpret_preprocess_open
    (input := callerEnc) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encWordMultiKeyPrfState)
    (handler := fun caller req st =>
      wordSlotPrfHandler valid outLen Q family caller.1.1 caller.2 req st)
    (prepare := Prod.fst)
    (initial := fun _ => (⟨[], []⟩ : WordMultiKeyPrfState))
    (resources := fun caller req =>
      16 * req.length + 4 * caller.1.1 + 2 * outLen caller.1.1 + 20)
    (by dsimp only [callerEnc]; realize_ppt)
    hhandler
    (.const (⟨[], []⟩ : WordMultiKeyPrfState))
    (fun caller st => ∀ entry ∈ st.caches, entry.2.length ≤ outLen caller.1.1)
    (fun _ => by simp)
    (by dsimp only [callerEnc]; realize_ppt)
    (fun caller req st hst res hres => by
      obtain ⟨hst', hreply, hgrowth⟩ := wordSlotPrfHandler_bounds valid outLen Q family
        caller.1.1 caller.2 req st hst res hres
      exact ⟨hst', by omega, hgrowth⟩)
  have _ : IsOraclePPTOn callerEnc encBool (fun caller =>
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordSlotPrfHandler valid outLen Q family caller.1.1 caller.2))
        (P caller.1.1 caller.1.2)).run ⟨[], []⟩) :=
    hrun.map (f := Prod.fst) (by realize_ppt)
  have _ : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (Q p.1)) :=
    isPPTOn_sampleDyadicIndex (hQ.comp (ComputableInPolyTime.fst _ _))
  realize_ppt [multiKeyPrfReductionWord]

/-! ### Semantic state bridge and exact law equalities -/

private structure SemMultiState where
  keys : ℕ → Option (List Bool)
  caches : ℕ → List Bool → Option (List Bool)

private structure SemExtState where
  keys : ℕ → Option (List Bool)
  caches : ℕ → List Bool → Option (List Bool)
  ext : List Bool → Option (List Bool)

private def typedToSem {w : ℕ}
    (st : MultiKeyPrfState (List Bool) (List Bool) (BitString w)) : SemMultiState :=
  ⟨fun s => st.keys.lookup s, fun s x => ((st.caches.lookup s).getD []).lookup x |>.map List.ofFn⟩

private def wordToSem (st : WordMultiKeyPrfState) : SemMultiState :=
  ⟨fun s => st.keys.lookup s, fun s x => st.caches.lookup ⟨s, x⟩⟩

private def typedExtToSem {w : ℕ}
    (st : MultiKeyPrfState (List Bool) (List Bool) (BitString w) ×
      List (List Bool × BitString w)) : SemExtState :=
  ⟨fun s => st.1.keys.lookup s,
    fun s x => ((st.1.caches.lookup s).getD []).lookup x |>.map List.ofFn,
    fun x => (st.2.lookup x).map List.ofFn⟩

private def wordExtToSem
    (st : WordMultiKeyPrfState × List (List Bool × List Bool)) : SemExtState :=
  ⟨fun s => st.1.keys.lookup s,
    fun s x => st.1.caches.lookup ⟨s, x⟩,
    fun x => st.2.lookup x⟩

private lemma beq_of_decEq_eq {α : Type*} [b : BEq α] [LawfulBEq α] (d : DecidableEq α) :
    @instBEqOfDecidableEq α d = b := by
  have hfn : (fun x y => @decide (x = y) (d x y)) = b.beq := by
    funext x y
    by_cases h : x = y
    · subst h; rw [decide_eq_true rfl]; exact (beq_self_eq_true (a := x)).symm
    · rw [decide_eq_false h]; exact (beq_eq_false_iff_ne.mpr h).symm
  cases b
  exact congrArg BEq.mk hfn

private lemma list_lookup_decEq {β : Type*} (d : DecidableEq (List Bool))
    (x : List Bool) (l : List (List Bool × β)) :
    @List.lookup (List Bool) β (@instBEqOfDecidableEq (List Bool) d) x l =
      List.lookup x l := by
  rw [beq_of_decEq_eq d]

private lemma memoize_decEq {β : Type} (d : DecidableEq (List Bool))
    (f : List Bool → ProbComp β) :
    @memoize (List Bool) β ProbComp _ (@instBEqOfDecidableEq (List Bool) d) f =
      memoize f := by
  rw [beq_of_decEq_eq d]

private lemma mem_of_list_lookup {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup_cons] at h
    cases hab : (k == a) with
    | true =>
      rw [hab] at h
      obtain rfl := beq_iff_eq.mp hab
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    | false =>
      rw [hab] at h
      exact List.mem_cons_of_mem _ (ih h)

private lemma lookup_filter_bne_eq' {β : Type*} (l : List (ℕ × β)) {i slot : ℕ} (hne : i ≠ slot) :
    (l.filter fun p => p.1 != slot).lookup i = l.lookup i := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hk : k = slot
    · subst hk
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.lookup_cons, beq_eq_false_iff_ne.mpr hne, ih]
    · have hbne : (k != slot) = true := bne_iff_ne.mpr hk
      simp only [List.filter_cons, hbne, ↓reduceIte, List.lookup_cons]
      by_cases hi : i = k
      · subst hi; simp only [beq_self_eq_true]
      · rw [beq_eq_false_iff_ne.mpr hi]; exact ih

private lemma typed_caches_update {w : ℕ}
    (caches : List (ℕ × List (List Bool × BitString w))) (slot : ℕ) (x : List Bool)
    (y : BitString w) :
    (fun s z =>
      ((((slot, (x, y) :: (caches.lookup slot).getD []) ::
        caches.filter fun p => p.1 != slot).lookup s).getD []).lookup z |>.map List.ofFn) =
      Function.update (fun s z => ((caches.lookup s).getD []).lookup z |>.map List.ofFn) slot
        (Function.update (fun z => ((caches.lookup slot).getD []).lookup z |>.map List.ofFn) x
          (some (List.ofFn y))) := by
  funext s z
  by_cases hs : s = slot
  · subst hs
    simp only [List.lookup_cons, beq_self_eq_true, Option.getD_some, Function.update_self]
    by_cases hz : z = x
    · subst hz; simp only [beq_self_eq_true, Option.map_some, Function.update_self]
    · simp only [beq_eq_false_iff_ne.mpr hz, Function.update_of_ne hz]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hs, lookup_filter_bne_eq' caches hs,
      Function.update_of_ne hs]

private lemma word_caches_update (caches : List (WordMultiKeyPrfQuery × List Bool))
    (slot : ℕ) (x y : List Bool) :
    (fun s z => ((⟨slot, x⟩, y) :: caches).lookup ⟨s, z⟩) =
      Function.update (fun s z => caches.lookup ⟨s, z⟩) slot
        (Function.update (fun z => caches.lookup ⟨slot, z⟩) x (some y)) := by
  funext s z
  by_cases hs : s = slot
  · subst hs
    by_cases hz : z = x
    · subst hz
      simp only [List.lookup_cons, beq_self_eq_true, Function.update_self]
    · have hne : (⟨s, z⟩ : WordMultiKeyPrfQuery) ≠ ⟨s, x⟩ := fun h => hz (by cases h; rfl)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, Function.update_self,
        Function.update_of_ne hz]
  · have hne : (⟨s, z⟩ : WordMultiKeyPrfQuery) ≠ ⟨slot, x⟩ := fun h => hs (by cases h; rfl)
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, Function.update_of_ne hs]

private lemma keys_lookup_update (keys : List (ℕ × List Bool)) (slot : ℕ) (k : List Bool) :
    (fun s => ((slot, k) :: keys).lookup s) =
      Function.update (fun s => keys.lookup s) slot (some k) := by
  funext s
  by_cases hs : s = slot
  · subst hs; simp only [List.lookup_cons, beq_self_eq_true, Function.update_self]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hs, Function.update_of_ne hs]

private lemma ext_lookup_update {w : ℕ} (ext : List (List Bool × BitString w))
    (x : List Bool) (y : BitString w) :
    (fun z => (((x, y) :: ext).lookup z).map List.ofFn) =
      Function.update (fun z => (ext.lookup z).map List.ofFn) x (some (List.ofFn y)) := by
  funext z
  by_cases hz : z = x
  · subst hz; simp only [List.lookup_cons, beq_self_eq_true, Option.map_some, Function.update_self]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hz, Function.update_of_ne hz]

private lemma word_ext_lookup_update (ext : List (List Bool × List Bool))
    (x y : List Bool) :
    (fun z => ((x, y) :: ext).lookup z) =
      Function.update (fun z => ext.lookup z) x (some y) := by
  funext z
  by_cases hz : z = x
  · subst hz; simp only [List.lookup_cons, beq_self_eq_true, Function.update_self]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hz, Function.update_of_ne hz]

private noncomputable def semEvalIdeal (w : ℕ) (slot : ℕ) (x : List Bool)
    (fs : SemMultiState) : PMF (List Bool × SemMultiState) :=
  match fs.caches slot x with
  | some y => PMF.pure (y, fs)
  | none => (BitString.uniformList w).bind fun y =>
      PMF.pure (y, SemMultiState.mk fs.keys
        (Function.update fs.caches slot (Function.update (fs.caches slot) x (some y))))

private noncomputable def semEvalReal (n : ℕ) (family : List Bool → List Bool → List Bool)
    (slot : ℕ) (x : List Bool) (fs : SemMultiState) : PMF (List Bool × SemMultiState) :=
  match fs.keys slot with
  | some k => PMF.pure (family k x, fs)
  | none => (BitString.uniformList n).bind fun k =>
      PMF.pure (family k x, SemMultiState.mk (Function.update fs.keys slot (some k)) fs.caches)

private noncomputable def semGameOracle (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (ideal : Bool) (n : ℕ)
    (req : Unit × List Bool) (fs : SemMultiState) : PMF (List Bool × SemMultiState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if ideal then semEvalIdeal (outLen n) q.slot q.input fs
    else semEvalReal n family q.slot q.input fs
  else PMF.pure ([], fs)

private lemma runWith_map_fst_of_deterministic_inv {Q S₁ S₂ α : Type} {spec : Q → Type}
    (O₁ : (q : Q) → StateT S₁ PMF (spec q))
    (O₂ : (q : Q) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂) (inv : S₁ → Prop)
    (hinv : ∀ q s, inv s → ∀ a s', (a, s') ∈ (O₁ q s).support → inv s')
    (hstep : ∀ q s, inv s → (O₁ q s).map (fun (a, s') => (a, rep s')) = O₂ q (rep s))
    (P : ProbOracleComp spec α) (s₀ : S₁) (hs₀ : inv s₀) :
    (ProbOracleComp.runWith O₁ P s₀).map Prod.fst =
      (ProbOracleComp.runWith O₂ P (rep s₀)).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    O₁ O₂ (fun s => PMF.pure (rep s)) inv hinv
    (fun q s hs => by
      simp only [PMF.pure_bind, PMF.pure_map]
      exact hstep q s hs)
    P s₀ hs₀
  simpa only [PMF.pure_bind] using hsim

private lemma memoize_uniformList_len_inv {Key : Type} [BEq Key]
    {w : ℕ} {key : Key} {cache : List (Key × List Bool)}
    (hcache : ∀ e ∈ cache, e.2.length = w)
    {res : List Bool × List (Key × List Bool)}
    (hres : res ∈ (memoize (fun _ => BitString.uniformList w) key cache).support) :
    ∀ e ∈ res.2, e.2.length = w := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hres with ⟨_, heq⟩ | ⟨_, hv, heq⟩
  · exact heq ▸ hcache
  · intro e he
    rw [heq, List.mem_cons] at he
    exact he.elim (fun h => h ▸ BitString.length_of_mem_support_uniformList hv) (hcache e)

/-- Exact `PMF` law equality between `multiKeyPrfWordGame` and `multiKeyPrfExperiment` for both
worlds `ideal : Bool`, whenever `family` outputs `outLen n`-bit words on `n`-bit keys and valid
queries. -/
theorem eval_multiKeyPrfWordGame_eq_typed (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (ideal : Bool) (n : ℕ)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P ideal n) =
      ProbComp.eval (multiKeyPrfExperiment (BitString.sampleList n)
        (wordPrfEval family (outLen n)) (P.toTyped valid outLen Q n) ideal) := by
  let invWord (st : WordMultiKeyPrfState) : Prop := ∀ e ∈ st.keys, e.2.length = n
  let invTyped (st : MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n))) : Prop :=
    ∀ e ∈ st.keys, e.2.length = n
  have hword : ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P ideal n) =
      (ProbOracleComp.runWith (semGameOracle valid outLen Q family ideal n) (P n [])
        ⟨fun _ => none, fun _ _ => none⟩).map Prod.fst := by
    rw [multiKeyPrfWordGame, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    exact runWith_map_fst_of_deterministic_inv _ _ wordToSem invWord
      (fun req st hst a st' hmem => by
        simp only [multiKeyPrfWordOracle] at hmem
        split_ifs at hmem with hqv hi
        · rcases (PMF.mem_support_bind_iff _ _ _).mp
            (by simpa only [ProbComp.eval_bind] using hmem) with ⟨⟨y, caches'⟩, _, hmem'⟩
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem'
          rcases Prod.mk.inj hmem' with ⟨_, rfl⟩
          exact hst
        · rcases (PMF.mem_support_bind_iff _ _ _).mp
            (by simpa only [ProbComp.eval_bind, ProbComp.eval_memoize,
              BitString.eval_sampleList] using hmem) with ⟨⟨k, keys'⟩, hm, hmem'⟩
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem'
          rcases Prod.mk.inj hmem' with ⟨_, rfl⟩
          exact memoize_uniformList_len_inv hst hm
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          rcases Prod.mk.inj hmem with ⟨_, rfl⟩
          exact hst)
      (fun req st hst => by
        simp only [multiKeyPrfWordOracle, semGameOracle, wordToSem]
        split_ifs with hqv hi
        · simp only [semEvalIdeal, ProbComp.eval_bind, ProbComp.eval_memoize,
            BitString.eval_sampleList]
          simp only [memoize]
          cases st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2) with
          | some y => simp [pmf_norm]
          | none => simp only [pmf_norm, PMF.map_bind, PMF.pure_map, word_caches_update]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [semEvalReal, ProbComp.eval_bind, ProbComp.eval_memoize,
            BitString.eval_sampleList]
          simp only [memoize]
          cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
          | some k =>
            have hk : k.length = n := hst _ (mem_of_list_lookup hlu)
            simp [pmf_norm, List.take_of_length_le (hlen k _ hk hqv.2).le]
          | none =>
            simp only [pmf_norm, PMF.map_bind, PMF.pure_map, keys_lookup_update]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
            have hkl := BitString.length_of_mem_support_uniformList hk
            simp [List.take_of_length_le (hlen k _ hkl hqv.2).le]
        · simp [pmf_norm])
      (P n []) ⟨[], []⟩ (by simp [invWord])
  have htyped :
      ProbComp.eval (multiKeyPrfExperiment (BitString.sampleList n)
        (wordPrfEval family (outLen n)) (P.toTyped valid outLen Q n) ideal) =
      (ProbOracleComp.runWith (semGameOracle valid outLen Q family ideal n) (P n [])
        ⟨fun _ => none, fun _ _ => none⟩).map Prod.fst := by
    simp only [multiKeyPrfExperiment, WordMultiKeyPrfDistinguisher.toTyped, ProbComp.eval_map,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
    exact runWith_map_fst_of_deterministic_inv _ _ typedToSem invTyped
      (fun req st hst a st' hmem => by
        by_cases hqv : (wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n ∧
            valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input = true
        · have hqv' : (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
              valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = true := by
            simp [hqv.1, hqv.2]
          simp only [hqv', ↓reduceIte, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query] at hmem
          cases ideal with
          | true =>
            simp only [↓reduceIte, evalIdealSlot, list_lookup_decEq] at hmem
            cases hlu : ((st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot).getD
                []).lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
            | some y =>
              rw [hlu] at hmem
              simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hmem
              rcases Prod.mk.inj hmem with ⟨_, rfl⟩
              exact hst
            | none =>
              rw [hlu] at hmem
              simp only [pmf_norm, PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff] at hmem
              obtain ⟨_, _, heq⟩ := hmem
              rcases Prod.mk.inj heq with ⟨_, rfl⟩
              exact hst
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalRealSlot] at hmem
            cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
            | some k =>
              rw [hlu] at hmem
              simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hmem
              rcases Prod.mk.inj hmem with ⟨_, rfl⟩
              exact hst
            | none =>
              rw [hlu] at hmem
              simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
              obtain ⟨k, hk, heq⟩ := hmem
              rcases Prod.mk.inj heq with ⟨_, rfl⟩
              intro e he
              simp only [id_eq, List.mem_cons] at he
              exact he.elim (fun h => h ▸ BitString.length_of_mem_support_uniformList hk) (hst e)
        · have hqv' : (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
              valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases hs : (wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n
            · right; exact Bool.eq_false_iff.mpr fun hv => hqv ⟨hs, hv⟩
            · left; exact hs
          simp only [hqv', Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff] at hmem
          rcases Prod.mk.inj hmem with ⟨_, rfl⟩
          exact hst)
      (fun req st hst => by
        dsimp only [semGameOracle, typedToSem]
        by_cases hqv : (wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n ∧
            valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input = true
        · have hqv' : (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
              valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = true := by
            simp [hqv.1, hqv.2]
          simp only [hqv', ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          cases ideal with
          | true =>
            simp only [↓reduceIte, evalIdealSlot, semEvalIdeal, list_lookup_decEq]
            cases ((st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot).getD
                []).lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
            | some y => simp [pmf_norm]
            | none =>
              simp only [pmf_norm, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map,
                typed_caches_update, BitString.uniformList, PMF.bind_map, Function.comp_def,
                Prod.map_apply, id_eq, Option.map_none]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalRealSlot, semEvalReal]
            cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
            | some k =>
              have hk : k.length = n := hst _ (mem_of_list_lookup hlu)
              simp [pmf_norm, wordPrfEval, BitString.ofFn_ofList (hlen k _ hk hqv.2)]
            | none =>
              simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
              have hkl := BitString.length_of_mem_support_uniformList hk
              simp [wordPrfEval, BitString.ofFn_ofList (hlen k _ hkl hqv.2), keys_lookup_update]
        · have hqv' : (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
              valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases hs : (wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n
            · right; exact Bool.eq_false_iff.mpr fun hv => hqv ⟨hs, hv⟩
            · left; exact hs
          simp [hqv', ProbOracleComp.runWith_pure, pmf_norm])
      (P n []) ⟨[], []⟩ (by simp [invTyped])
  exact hword.trans htyped.symm

private noncomputable def semSlotRealOracle (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n slotStar : ℕ) (chalKey : List Bool)
    (req : Unit × List Bool) (fs : SemMultiState) : PMF (List Bool × SemMultiState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if q.slot < slotStar then semEvalIdeal (outLen n) q.slot q.input fs
    else if q.slot = slotStar then PMF.pure (family chalKey q.input, fs)
    else semEvalReal n family q.slot q.input fs
  else PMF.pure ([], fs)

private noncomputable def semSlotIdealOracle (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n slotStar : ℕ)
    (req : Unit × List Bool) (fs : SemExtState) : PMF (List Bool × SemExtState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if q.slot < slotStar then
      match fs.caches q.slot q.input with
      | some y => PMF.pure (y, fs)
      | none => (BitString.uniformList (outLen n)).bind fun y =>
          PMF.pure (y, SemExtState.mk fs.keys
            (Function.update fs.caches q.slot (Function.update (fs.caches q.slot) q.input (some y)))
            fs.ext)
    else if q.slot = slotStar then
      match fs.ext q.input with
      | some y => PMF.pure (y, fs)
      | none => (BitString.uniformList (outLen n)).bind fun y =>
          PMF.pure (y, SemExtState.mk fs.keys fs.caches
            (Function.update fs.ext q.input (some y)))
    else
      match fs.keys q.slot with
      | some k => PMF.pure (family k q.input, fs)
      | none => (BitString.uniformList n).bind fun k =>
          PMF.pure (family k q.input,
            SemExtState.mk (Function.update fs.keys q.slot (some k)) fs.caches fs.ext)
  else PMF.pure ([], fs)

private noncomputable def semSlotGame (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (n slotStar : ℕ) (b : Bool) : Game :=
  if b then
    (ProbOracleComp.runWith (semSlotIdealOracle valid outLen Q family n slotStar) (P n [])
      ⟨fun _ => none, fun _ _ => none, fun _ => none⟩).map Prod.fst
  else
    (BitString.uniformList n).bind fun chalKey =>
      (ProbOracleComp.runWith (semSlotRealOracle valid outLen Q family n slotStar chalKey)
        (P n []) ⟨fun _ => none, fun _ _ => none⟩).map Prod.fst

private noncomputable def wordSlotProg (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (n slotStar : ℕ) : FunctionOracleComp Unit Bool :=
  Prod.fst <$> (ProbOracleComp.simulateState
    (wordSlotPrfHandler valid outLen Q family n slotStar) (P n [])).run ⟨[], []⟩

private noncomputable def typedSlotHandler (outLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n slotStar : ℕ)
    (qry : MultiKeyPrfQuery (List Bool)) :
    StateT (MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n)))
      (ProbOracleComp (fun _ : List Bool => BitString (outLen n))) (BitString (outLen n)) :=
  fun st =>
    if qry.slot < slotStar then
      ProbOracleComp.sample (evalIdealSlot qry.slot qry.input st)
    else if qry.slot = slotStar then do
      let y ← ProbOracleComp.query qry.input
      return (y, st)
    else
      ProbOracleComp.sample
        (evalRealSlot (BitString.sampleList n) (wordPrfEval family (outLen n))
          qry.slot qry.input st)

private noncomputable def typedSlotProg (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (n slotStar : ℕ) : ProbOracleComp (fun _ : List Bool => BitString (outLen n)) Bool := do
  let (res, _) ← (ProbOracleComp.simulateState
    (typedSlotHandler outLen family n slotStar) (P.toTyped valid outLen Q n)).run ⟨[], []⟩
  return res

private lemma eval_wordSlot_eq_sem (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (n slotStar : ℕ) (b : Bool)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    ProbComp.eval (if b then
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun req => cachedRandomFunctionOracle (valid n) (outLen n) req.2))
        (wordSlotProg valid outLen Q family P n slotStar)).run []
    else
      BitString.sampleList n >>= fun key =>
        (wordSlotProg valid outLen Q family P n slotStar).run
          fun req => pure (prfOracleOn (valid n) family key req.2)) =
      semSlotGame valid outLen Q family P n slotStar b := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, semSlotGame, ProbComp.eval_bind,
      BitString.eval_sampleList]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun chalKey hchal => ?_
    have hcl := BitString.length_of_mem_support_uniformList hchal
    have hrun :
        ProbComp.eval ((wordSlotProg valid outLen Q family P n slotStar).run
          fun req => pure (prfOracleOn (valid n) family chalKey req.2)) =
        (ProbOracleComp.runWith
          (fun req st => ProbComp.eval
            ((wordSlotPrfHandler valid outLen Q family n slotStar req st).run
              fun r => pure (prfOracleOn (valid n) family chalKey r.2)))
          (P n []) ⟨[], []⟩).map Prod.fst := by
      simp only [wordSlotProg, ProbOracleComp.run_map, ProbOracleComp.run_simulateState,
        ProbComp.eval_map, ProbOracleComp.eval_runState]
      rfl
    rw [hrun]
    exact runWith_map_fst_of_deterministic_inv _ _ wordToSem
      (fun st => ∀ e ∈ st.keys, e.2.length = n)
      (fun req st hst a st' hmem => by
        simp only [wordSlotPrfHandler] at hmem
        split_ifs at hmem with hqv hlt heq
        · rcases (PMF.mem_support_bind_iff _ _ _).mp
            (by simpa only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_pure, ProbComp.eval_bind] using hmem) with ⟨⟨y, caches'⟩, _, hmem'⟩
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem'
          rcases Prod.mk.inj hmem' with ⟨_, rfl⟩
          exact hst
        · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
            ProbOracleComp.run_pure, pmf_norm, PMF.mem_support_pure_iff] at hmem
          rcases Prod.mk.inj hmem with ⟨_, rfl⟩
          exact hst
        · rcases (PMF.mem_support_bind_iff _ _ _).mp
            (by simpa only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_memoize,
              BitString.eval_sampleList] using hmem) with ⟨⟨k, keys'⟩, hm, hmem'⟩
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem'
          rcases Prod.mk.inj hmem' with ⟨_, rfl⟩
          exact memoize_uniformList_len_inv hst hm
        · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
          rcases Prod.mk.inj hmem with ⟨_, rfl⟩
          exact hst)
      (fun req st hst => by
        simp only [wordSlotPrfHandler, semSlotRealOracle, wordToSem]
        split_ifs with hqv hlt heq
        · simp only [semEvalIdeal, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_memoize,
            BitString.eval_sampleList]
          simp only [memoize]
          cases st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2) with
          | some y => simp [pmf_norm]
          | none => simp only [pmf_norm, PMF.map_bind, PMF.pure_map, word_caches_update]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
            ProbOracleComp.run_pure, prfOracleOn, hqv.2, ↓reduceIte,
            List.take_of_length_le (hlen chalKey _ hcl hqv.2).le, pmf_norm]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [semEvalReal, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_memoize,
            BitString.eval_sampleList]
          simp only [memoize]
          cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
          | some k =>
            have hk : k.length = n := hst _ (mem_of_list_lookup hlu)
            simp [pmf_norm, List.take_of_length_le (hlen k _ hk hqv.2).le]
          | none =>
            simp only [pmf_norm, PMF.map_bind, PMF.pure_map, keys_lookup_update]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
            have hkl := BitString.length_of_mem_support_uniformList hk
            simp [List.take_of_length_le (hlen k _ hkl hqv.2).le]
        · simp [ProbOracleComp.run_pure, pmf_norm])
      (P n []) ⟨[], []⟩ (by simp)
  | true =>
    simp only [↓reduceIte, semSlotGame]
    let O := fun req : Unit × List Bool => cachedRandomFunctionOracle (valid n) (outLen n) req.2
    have hrun :
        ProbComp.eval (Prod.fst <$>
          ((wordSlotProg valid outLen Q family P n slotStar).runState O).run []) =
        (ProbOracleComp.runWith
          (fun req (s : WordMultiKeyPrfState × List (List Bool × List Bool)) =>
            ((fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
              (((wordSlotPrfHandler valid outLen Q family n slotStar req s.1).runState O).run
                s.2)).eval)
          (P n []) (⟨[], []⟩, [])).map Prod.fst := by
      simp only [wordSlotProg, ProbOracleComp.runState_map, ProbOracleComp.runState_simulateState,
        StateT.run_map, ProbComp.eval_map, ProbOracleComp.eval_runState, PMF.map_comp,
        Function.comp_def]
      rfl
    change ProbComp.eval (Prod.fst <$>
      ((wordSlotProg valid outLen Q family P n slotStar).runState O).run []) = _
    rw [hrun]
    exact runWith_map_fst_of_deterministic_inv _ _ wordExtToSem
      (fun s => (∀ e ∈ s.1.keys, e.2.length = n) ∧ (∀ e ∈ s.2, e.2.length = outLen n))
      (fun req ⟨st, ext⟩ ⟨hst, hext⟩ a ⟨st', ext'⟩ hmem => by
        simp only [wordSlotPrfHandler] at hmem
        split_ifs at hmem with hqv hlt heq
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          obtain ⟨⟨y, caches'⟩, _, _, ⟨rfl, rfl⟩⟩ := hmem
          exact ⟨hst, hext⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_map, StateT.run_pure] at hmem
          simp only [O, StateT.run, cachedRandomFunctionOracle, cachedSamplerOracle, hqv.2,
            ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_memoize,
            BitString.eval_sampleList, pmf_norm, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          obtain ⟨⟨y, ext₁⟩, hm, _, ⟨rfl, rfl⟩⟩ := hmem
          exact ⟨hst, memoize_uniformList_len_inv hext hm⟩
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_memoize, BitString.eval_sampleList,
            pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          obtain ⟨⟨k, keys'⟩, hm, _, ⟨rfl, rfl⟩⟩ := hmem
          exact ⟨memoize_uniformList_len_inv hst hm, hext⟩
        · simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_map,
            ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, ⟨rfl, rfl⟩⟩
          exact ⟨hst, hext⟩)
      (fun req ⟨st, ext⟩ ⟨hst, hext⟩ => by
        simp only [wordSlotPrfHandler, semSlotIdealOracle, wordExtToSem]
        split_ifs with hqv hlt heq
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_memoize, BitString.eval_sampleList]
          simp only [memoize]
          cases st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2) with
          | some y => simp [pmf_norm]
          | none => simp only [pmf_norm, PMF.map_bind, PMF.pure_map, word_caches_update]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_map,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_map, StateT.run_pure]
          simp only [O, StateT.run, cachedRandomFunctionOracle, cachedSamplerOracle, hqv.2,
            ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_memoize,
            BitString.eval_sampleList]
          simp only [memoize]
          cases hlu : ext.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
          | some y =>
            have hyl : y.length = outLen n := hext _ (mem_of_list_lookup hlu)
            simp [pmf_norm, List.take_of_length_le hyl.le]
          | none =>
            simp only [pmf_norm, PMF.map_bind, PMF.pure_map, word_ext_lookup_update]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
            have hyl := BitString.length_of_mem_support_uniformList hy
            simp [List.take_of_length_le hyl.le]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_memoize, BitString.eval_sampleList]
          simp only [memoize]
          cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
          | some k =>
            have hk : k.length = n := hst _ (mem_of_list_lookup hlu)
            simp [pmf_norm, List.take_of_length_le (hlen k _ hk hqv.2).le]
          | none =>
            simp only [pmf_norm, PMF.map_bind, PMF.pure_map, keys_lookup_update]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
            have hkl := BitString.length_of_mem_support_uniformList hk
            simp [List.take_of_length_le (hlen k _ hkl hqv.2).le]
        · simp [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm])
      (P n []) (⟨[], []⟩, []) (by simp)

private lemma eval_typedSlot_eq_sem (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (n slotStar : ℕ) (b : Bool)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    ProbComp.eval (prfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
      (typedSlotProg valid outLen Q family P n slotStar) b) =
      semSlotGame valid outLen Q family P n slotStar b := by
  cases b with
  | false =>
    simp only [prfExperiment, Bool.false_eq_true, ↓reduceIte, semSlotGame, ProbComp.eval_bind,
      BitString.eval_sampleList]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun chalKey hchal => ?_
    have hcl := BitString.length_of_mem_support_uniformList hchal
    have hrun :
        ProbComp.eval ((typedSlotProg valid outLen Q family P n slotStar).run
          fun x => pure (wordPrfEval family (outLen n) chalKey x)) =
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) st =>
            let q := wordMultiKeyPrfQueryDecoder.decode req.2
            if q.slot < Q n && valid n q.input then
              (((typedSlotHandler outLen family n slotStar ⟨q.slot, q.input⟩ st).run
                fun x => pure (wordPrfEval family (outLen n) chalKey x)).eval).map
                fun (y, st') => (List.ofFn y, st')
            else PMF.pure ([], st))
          (P n []) ⟨[], []⟩).map Prod.fst := by
      simp only [typedSlotProg, WordMultiKeyPrfDistinguisher.toTyped, ProbOracleComp.run_bind,
        ProbOracleComp.run_pure, ProbOracleComp.run_simulateState, ProbComp.eval_bind,
        ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate, ProbComp.eval_pure]
      have hstep :
          (fun (req : Unit × List Bool) st =>
            ProbOracleComp.runWith
              (fun qry state =>
                (((typedSlotHandler outLen family n slotStar qry).run state).run fun x =>
                  pure (wordPrfEval family (outLen n) chalKey x)).eval)
              (if (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
                  valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = true then
                List.ofFn <$> ProbOracleComp.query
                  ⟨(wordMultiKeyPrfQueryDecoder.decode req.2).slot,
                    (wordMultiKeyPrfQueryDecoder.decode req.2).input⟩
              else pure []) st) =
          (fun (req : Unit × List Bool) st =>
            if (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
                valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = true then
              (((typedSlotHandler outLen family n slotStar
                ⟨(wordMultiKeyPrfQueryDecoder.decode req.2).slot,
                  (wordMultiKeyPrfQueryDecoder.decode req.2).input⟩ st).run
                fun x => pure (wordPrfEval family (outLen n) chalKey x)).eval).map
                fun (y, st') => (List.ofFn y, st')
            else PMF.pure ([], st)) := by
        funext req st
        split_ifs
        · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pmf_norm]
          rfl
        · simp only [ProbOracleComp.runWith_pure, pmf_norm]
      exact congrArg (fun O => (ProbOracleComp.runWith O (P n [])
        (⟨[], []⟩ : MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n)))).map
        Prod.fst) hstep
    rw [hrun]
    exact runWith_map_fst_of_deterministic_inv _ _ typedToSem
      (fun st => ∀ e ∈ st.keys, e.2.length = n)
      (fun req st hst a st' hmem => by
        dsimp only at hmem
        split_ifs at hmem with hqv
        · simp only [typedSlotHandler] at hmem
          split_ifs at hmem
          · simp only [ProbOracleComp.run_sample, evalIdealSlot, list_lookup_decEq] at hmem
            cases hlu : ((st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot).getD
                []).lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
            | some _ =>
              rw [hlu] at hmem
              simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hmem
              rcases Prod.mk.inj hmem with ⟨_, rfl⟩
              exact hst
            | none =>
              rw [hlu] at hmem
              simp only [pmf_norm, PMF.map_bind, PMF.pure_map,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
              obtain ⟨_, _, heq⟩ := hmem
              rcases Prod.mk.inj heq with ⟨_, rfl⟩
              exact hst
          · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query,
              ProbOracleComp.run_pure, pmf_norm, PMF.mem_support_pure_iff] at hmem
            rcases Prod.mk.inj hmem with ⟨_, rfl⟩
            exact hst
          · simp only [ProbOracleComp.run_sample, evalRealSlot] at hmem
            cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
            | some _ =>
              rw [hlu] at hmem
              simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hmem
              rcases Prod.mk.inj hmem with ⟨_, rfl⟩
              exact hst
            | none =>
              rw [hlu] at hmem
              simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind,
                PMF.pure_map, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff] at hmem
              obtain ⟨k, hk, heq⟩ := hmem
              rcases Prod.mk.inj heq with ⟨_, rfl⟩
              intro e he
              rw [List.mem_cons] at he
              exact he.elim (fun h => h ▸ BitString.length_of_mem_support_uniformList hk) (hst e)
        · simp only [PMF.mem_support_pure_iff] at hmem
          rcases Prod.mk.inj hmem with ⟨_, rfl⟩
          exact hst)
      (fun req st hst => by
        dsimp only [semSlotRealOracle, typedToSem]
        split_ifs with hqv hlt heq
        · simp only [typedSlotHandler, hlt, ↓reduceIte, ProbOracleComp.run_sample, evalIdealSlot,
            semEvalIdeal, list_lookup_decEq]
          cases ((st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot).getD
              []).lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
          | some y => simp [pmf_norm]
          | none =>
            simp only [pmf_norm, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map,
              typed_caches_update, BitString.uniformList, PMF.bind_map, Function.comp_def,
              Option.map_none]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [typedSlotHandler, heq, lt_irrefl, ↓reduceIte, ProbOracleComp.run_bind,
            ProbOracleComp.run_query, ProbOracleComp.run_pure, pmf_norm, wordPrfEval,
            BitString.ofFn_ofList (hlen chalKey _ hcl hqv.2)]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [typedSlotHandler, hlt, heq, ↓reduceIte, ProbOracleComp.run_sample,
            evalRealSlot, semEvalReal]
          cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
          | some k =>
            have hk : k.length = n := hst _ (mem_of_list_lookup hlu)
            simp [pmf_norm, wordPrfEval, BitString.ofFn_ofList (hlen k _ hk hqv.2)]
          | none =>
            simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
            have hkl := BitString.length_of_mem_support_uniformList hk
            simp [wordPrfEval, BitString.ofFn_ofList (hlen k _ hkl hqv.2), keys_lookup_update]
        · simp [pmf_norm])
      (P n []) ⟨[], []⟩ (by simp)
  | true =>
    simp only [prfExperiment, ↓reduceIte, semSlotGame, memoize_decEq]
    let O : List Bool → StateT (List (List Bool × BitString (outLen n))) ProbComp
        (BitString (outLen n)) :=
      memoize fun _ => ProbComp.uniform (BitString (outLen n))
    have hrun :
        ProbComp.eval (Prod.fst <$>
          ((typedSlotProg valid outLen Q family P n slotStar).runState O).run []) =
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool)
              (s : MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n)) ×
                List (List Bool × BitString (outLen n))) =>
            let q := wordMultiKeyPrfQueryDecoder.decode req.2
            if q.slot < Q n && valid n q.input then
              ((fun ⟨⟨y, s'⟩, t'⟩ => (List.ofFn y, s', t')) <$>
                (((typedSlotHandler outLen family n slotStar ⟨q.slot, q.input⟩ s.1).runState
                  O).run s.2)).eval
            else PMF.pure ([], s))
          (P n []) (⟨[], []⟩, [])).map Prod.fst := by
      simp only [typedSlotProg, WordMultiKeyPrfDistinguisher.toTyped, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
        ProbOracleComp.runState_simulateState, ProbComp.eval_map, ProbComp.eval_bind,
        ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate, ProbComp.eval_pure,
        PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
      have hstep :
          (fun (req : Unit × List Bool)
              (s : MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n)) ×
                List (List Bool × BitString (outLen n))) =>
            ProbOracleComp.runWith
              (fun qry (st : MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n)) ×
                  List (List Bool × BitString (outLen n))) =>
                PMF.map (fun x => (x.1.1, x.1.2, x.2))
                  (ProbOracleComp.runWith (fun q state => (O q state).eval)
                    ((typedSlotHandler outLen family n slotStar qry).run st.1) st.2))
              (if (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
                  valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = true then
                List.ofFn <$> ProbOracleComp.query
                  ⟨(wordMultiKeyPrfQueryDecoder.decode req.2).slot,
                    (wordMultiKeyPrfQueryDecoder.decode req.2).input⟩
              else pure []) s) =
          (fun (req : Unit × List Bool)
              (s : MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n)) ×
                List (List Bool × BitString (outLen n))) =>
            if (decide ((wordMultiKeyPrfQueryDecoder.decode req.2).slot < Q n) &&
                valid n (wordMultiKeyPrfQueryDecoder.decode req.2).input) = true then
              PMF.map (fun x => (List.ofFn x.1.1, x.1.2, x.2))
                (ProbOracleComp.runWith (fun q state => (O q state).eval)
                  ((typedSlotHandler outLen family n slotStar
                    ⟨(wordMultiKeyPrfQueryDecoder.decode req.2).slot,
                      (wordMultiKeyPrfQueryDecoder.decode req.2).input⟩).run s.1) s.2)
            else PMF.pure ([], s)) := by
        funext req s
        split_ifs
        · simp [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pmf_norm, PMF.map_comp,
            Function.comp_def]
        · simp [ProbOracleComp.runWith_pure]
      exact congrArg (fun O' => (ProbOracleComp.runWith O' (P n [])
        ((⟨[], []⟩ : MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n))), [])).map
        Prod.fst) hstep
    change ProbComp.eval (Prod.fst <$>
      ((typedSlotProg valid outLen Q family P n slotStar).runState O).run []) = _
    rw [hrun]
    exact runWith_map_fst_of_deterministic_inv _ _ typedExtToSem
      (fun s => ∀ e ∈ s.1.keys, e.2.length = n)
      (fun req ⟨st, ext⟩ hst a ⟨st', ext'⟩ hmem => by
        dsimp only at hmem
        split_ifs at hmem with hqv
        · simp only [typedSlotHandler] at hmem
          split_ifs at hmem
          · simp only [ProbOracleComp.runState_sample, StateT.run_lift, evalIdealSlot,
              list_lookup_decEq] at hmem
            cases hlu : ((st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot).getD
                []).lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
            | some _ =>
              rw [hlu] at hmem
              simp only [pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, ⟨rfl, _⟩⟩
              exact hst
            | none =>
              rw [hlu] at hmem
              simp only [pmf_norm, PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              obtain ⟨_, _, _, ⟨rfl, _⟩⟩ := hmem
              exact hst
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
              ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure] at hmem
            simp only [O, StateT.run, memoize] at hmem
            cases hlu : ext.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
            | some _ =>
              rw [hlu] at hmem
              simp only [pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, ⟨rfl, _⟩⟩
              exact hst
            | none =>
              rw [hlu] at hmem
              simp only [pmf_norm, PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              obtain ⟨_, _, _, ⟨rfl, _⟩⟩ := hmem
              exact hst
          · simp only [ProbOracleComp.runState_sample, StateT.run_lift, evalRealSlot] at hmem
            cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
            | some _ =>
              rw [hlu] at hmem
              simp only [pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, ⟨rfl, _⟩⟩
              exact hst
            | none =>
              rw [hlu] at hmem
              simp only [BitString.eval_sampleList, pmf_norm, PMF.map_bind, PMF.pure_map,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              obtain ⟨k, hk, _, ⟨rfl, _⟩⟩ := hmem
              intro e he
              rw [List.mem_cons] at he
              exact he.elim (fun h => h ▸ BitString.length_of_mem_support_uniformList hk) (hst e)
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, ⟨rfl, _⟩⟩
          exact hst)
      (fun req ⟨st, ext⟩ hst => by
        dsimp only [semSlotIdealOracle, typedExtToSem]
        split_ifs with hqv hlt heq
        · simp only [typedSlotHandler, hlt, ↓reduceIte, ProbOracleComp.runState_sample,
            StateT.run_lift, evalIdealSlot, list_lookup_decEq]
          cases ((st.caches.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot).getD
              []).lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
          | some y => simp [pmf_norm]
          | none =>
            simp only [pmf_norm, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map,
              typed_caches_update, BitString.uniformList, PMF.bind_map, Function.comp_def,
              Option.map_none]
        · simp only [typedSlotHandler, heq, lt_irrefl, ↓reduceIte, ProbOracleComp.runState_bind,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_pure]
          simp only [O, StateT.run, memoize]
          cases ext.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).input with
          | some y => simp [pmf_norm]
          | none =>
            simp only [pmf_norm, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map,
              ext_lookup_update, BitString.uniformList, PMF.bind_map, Function.comp_def,
              Option.map_none]
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simp only [typedSlotHandler, hlt, heq, ↓reduceIte, ProbOracleComp.runState_sample,
            StateT.run_lift, evalRealSlot]
          cases hlu : st.keys.lookup (wordMultiKeyPrfQueryDecoder.decode req.2).slot with
          | some k =>
            have hk : k.length = n := hst _ (mem_of_list_lookup hlu)
            simp [pmf_norm, wordPrfEval, BitString.ofFn_ofList (hlen k _ hk hqv.2)]
          | none =>
            simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
            have hkl := BitString.length_of_mem_support_uniformList hk
            simp [wordPrfEval, BitString.ofFn_ofList (hlen k _ hkl hqv.2), keys_lookup_update]
        · simp [pmf_norm])
      (P n []) (⟨[], []⟩, []) (by simp)

private lemma eval_word_multiKeyPrfReduction_eq_uniform (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) (n : ℕ) (b : Bool)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    ProbComp.eval (if b then
        prfIdealGameOn valid outLen (multiKeyPrfReductionWord valid outLen Q family P) n
      else
        prfRealGameOn valid family (multiKeyPrfReductionWord valid outLen Q family P) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind fun i =>
        if i.val < Q n then semSlotGame valid outLen Q family P n i.val b else PMF.pure false := by
  have hred : multiKeyPrfReductionWord valid outLen Q family P n [] =
      ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q n)) >>= fun s =>
        if s < Q n then wordSlotProg valid outLen Q family P n s else pure false := rfl
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, prfRealGameOn, hred,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < Q n
    · simp only [hi, ↓reduceIte]
      simpa only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind] using
        eval_wordSlot_eq_sem valid outLen Q family P n i.val false hlen
    · simp only [hi, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.bind_const]
  | true =>
    simp only [↓reduceIte, prfIdealGameOn, hred,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_map, ProbComp.eval_sampleDyadicIndex,
      pmf_norm, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < Q n
    · simp only [hi, ↓reduceIte]
      simpa only [↓reduceIte, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith] using
        eval_wordSlot_eq_sem valid outLen Q family P n i.val true hlen
    · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private lemma eval_typed_multiKeyPrfReduction_eq_uniform (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) (n q : ℕ) (b : Bool)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    ProbComp.eval (prfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
        (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (q + 1)
          (P.toTyped valid outLen Q n)) b) =
      (PMF.uniformOfFintype (Fin (q + 1))).bind fun i =>
        semSlotGame valid outLen Q family P n i.val b := by
  have hred : multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (q + 1)
        (P.toTyped valid outLen Q n) =
      ProbOracleComp.sample (ProbComp.unifFin q) >>= fun s =>
        typedSlotProg valid outLen Q family P n s.val := rfl
  rw [hred]
  cases b with
  | false =>
    simp only [prfExperiment, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_unifFin]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun i => ?_)
    simpa only [prfExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind] using
      eval_typedSlot_eq_sem valid outLen Q family P n i.val false hlen
  | true =>
    simp only [prfExperiment, ↓reduceIte, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, pmf_norm,
      ProbComp.eval_unifFin]
    refine congrArg _ (funext fun i => ?_)
    simpa only [prfExperiment, ↓reduceIte, ProbComp.eval_map] using
      eval_typedSlot_eq_sem valid outLen Q family P n i.val true hlen

/-- Exact dyadic-scaled PRF-advantage equality between `multiKeyPrfReduction` (at
`BitString.sampleList n`, `wordPrfEval family (outLen n)`, `Q n`, and `P.toTyped valid outLen Q n`)
and `multiKeyPrfReductionWord` (in `prfRealGameOn valid family` vs. `prfIdealGameOn valid outLen`),
covering both worlds and every `Q n` (including `Q n = 0`). -/
theorem advantage_prfGameOn_multiKeyPrfReductionWord_eq
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher) (n : ℕ)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    ((Q n : ℕ) : ℝ) *
        (prfAdvantage (BitString.sampleList n) (wordPrfEval family (outLen n))
          (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
            (P.toTyped valid outLen Q n)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (multiKeyPrfReductionWord valid outLen Q family P) n))
          (ProbComp.eval (prfIdealGameOn valid outLen
            (multiKeyPrfReductionWord valid outLen Q family P) n)) : ℝ) := by
  have hwf := eval_word_multiKeyPrfReduction_eq_uniform valid outLen Q family P n false hlen
  have hwt := eval_word_multiKeyPrfReduction_eq_uniform valid outLen Q family P n true hlen
  simp only [Bool.false_eq_true, ↓reduceIte] at hwf hwt
  cases hQ : Q n with
  | zero =>
    have h0f : ProbComp.eval (prfRealGameOn valid family
        (multiKeyPrfReductionWord valid outLen Q family P) n) = PMF.pure false := by
      rw [hwf]; simp [hQ, PMF.bind_const]
    have h0t : ProbComp.eval (prfIdealGameOn valid outLen
        (multiKeyPrfReductionWord valid outLen Q family P) n) = PMF.pure false := by
      rw [hwt]; simp [hQ, PMF.bind_const]
    rw [h0f, h0t, Game.advantage_self]
    simp
  | succ q =>
    let f (i : ℕ) : ℝ :=
      (Game.succProbability (semSlotGame valid outLen Q family P n i false) : ℝ) -
        Game.succProbability (semSlotGame valid outLen Q family P n i true)
    have hdiff (i : Fin (dyadicSize (q + 1))) :
        (Game.succProbability (if i.val < q + 1 then
            semSlotGame valid outLen Q family P n i.val false else PMF.pure false) : ℝ) -
          Game.succProbability (if i.val < q + 1 then
            semSlotGame valid outLen Q family P n i.val true else PMF.pure false) =
        if i.val < q + 1 then f i.val else 0 := by
      by_cases hi : i.val < q + 1 <;> simp only [f, hi, ↓reduceIte, sub_self]
    rw [hQ] at hwf hwt
    have htf := eval_typed_multiKeyPrfReduction_eq_uniform valid outLen Q family P n q false hlen
    have htt := eval_typed_multiKeyPrfReduction_eq_uniform valid outLen Q family P n q true hlen
    simp_rw [prfAdvantage, Experiment.advantage, Game.coe_advantage, htf, htt, hwf, hwt,
      Game.succProbability_uniform, Fintype.card_fin]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, ← sub_div,
      ← Finset.sum_sub_distrib, hdiff]
    have heq := congrArg abs (mul_uniform_eq_padded_ite (q + 1) (dyadicSize (q + 1))
      (Nat.succ_pos q) (lt_dyadicSize _).le f)
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at heq
    simpa only [f] using heq

/-! ### Concrete and asymptotic word-level multi-key lazy PRF security -/

/-- Exact dyadic-scaled word-level multi-key lazy PRF identity for every `n : ℕ` (including
`Q n = 0`), with loss factor `dyadicSize (Q n) ≤ 2 * (Q n + 1)`. -/
theorem advantage_multiKeyPrfWordGame_eq
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher) (n : ℕ)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    (Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P true n)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (multiKeyPrfReductionWord valid outLen Q family P) n))
          (ProbComp.eval (prfIdealGameOn valid outLen
            (multiKeyPrfReductionWord valid outLen Q family P) n)) : ℝ) := by
  rw [eval_multiKeyPrfWordGame_eq_typed valid outLen Q family P false n hlen,
    eval_multiKeyPrfWordGame_eq_typed valid outLen Q family P true n hlen]
  have hhyb : (Experiment.advantage
      (multiKeyPrfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
        (P.toTyped valid outLen Q n) false)
      (multiKeyPrfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
        (P.toTyped valid outLen Q n) true) : ℝ) =
      ((Q n : ℕ) : ℝ) *
        (prfAdvantage (BitString.sampleList n) (wordPrfEval family (outLen n))
          (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
            (P.toTyped valid outLen Q n)) : ℝ) := by
    exact_mod_cast multiKeyPrf_advantage_eq (BitString.sampleList n)
      (wordPrfEval family (outLen n)) (Q n) (P.toTyped valid outLen Q n)
      (P.toTyped_queriesSatisfy_slot valid outLen Q n)
  exact hhyb.trans (advantage_prfGameOn_multiKeyPrfReductionWord_eq valid outLen Q family P n hlen)

/-- Asymptotic word-level multi-key lazy PRF security step: if `family` satisfies
`PseudorandomFunctionOn valid outLen`, with polynomial-time `valid`, unary `outLen`, and unary
slot bound `Q`, then every uniform strict oracle-PPT `WordMultiKeyPrfDistinguisher` has negligible
distinguishing advantage in `multiKeyPrfWordGame`. -/
theorem negligible_multiKeyPrfWordGame_of_prf
    {valid : ℕ → List Bool → Bool} {outLen Q : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunctionOn valid outLen family)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (P : WordMultiKeyPrfDistinguisher) (hP : IsOraclePPT encBool P) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P true n)) := by
  have hsingle := hprf.secure
    (multiKeyPrfReductionWord valid outLen Q family P)
    (isOraclePPT_multiKeyPrfReductionWord hvalid houtLen hQ hprf.polyTime hP)
  have hle : ∀ n,
      (Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P true n)) : ℝ) ≤
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (multiKeyPrfReductionWord valid outLen Q family P) n))
          (ProbComp.eval (prfIdealGameOn valid outLen
            (multiKeyPrfReductionWord valid outLen Q family P) n)) : ℝ) :=
    fun n => (advantage_multiKeyPrfWordGame_eq valid outLen Q family P n
      (fun key query hk hq => by simpa only [hk] using hprf.length_eq key query (hk ▸ hq))).le
  negligible using hle

/-- Specialization of `negligible_multiKeyPrfWordGame_of_prf` to fixed-length
`PseudorandomFunctionOver inLen outLen family`. -/
theorem negligible_multiKeyPrfWordGame_of_prfOver
    {inLen outLen Q : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunctionOver inLen outLen family)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (P : WordMultiKeyPrfDistinguisher) (hP : IsOraclePPT encBool P) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame (fun m q => q.length == inLen m)
          outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame (fun m q => q.length == inLen m)
          outLen Q family P true n)) := by
  have hprfOn : PseudorandomFunctionOn (fun m q => q.length == inLen m) outLen family :=
    { polyTime := hprf.polyTime
      length_eq := fun key query hq =>
        hprf.length_eq key query (beq_iff_eq.mp hq)
      secure := fun A hA => by
        simpa only [eval_prfRealGameOn_length_eq, eval_prfIdealGameOn_length_eq] using
          hprf.secure A hA }
  exact negligible_multiKeyPrfWordGame_of_prf hprfOn
    (by realize_ppt) (hprf.outLen_polyTime hinLen) hQ P hP

end Cslib.Crypto.PRF
