/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Uniform
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE
public import CslibFrontier.Languages.Probabilistic.BitString
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Word-Level VOLE Records and Ring Families for Uniform Gilboa Base-VOLE

Provides the shared uniform-complexity VOLE infrastructure consumed by both
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformForward.lean` and
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformReverse.lean` (reusing word-level
Base-OT records and `BaseOTFamily` / `ExecBaseOTFamily` from
`CslibFrontier/Crypto/Protocols/OT/BaseOT/Uniform.lean`):

1. **Word-level VOLE records and framed encodings:** named word structures (`WordVOLECorr`,
   `WordGilboaSenderView`, `WordGilboaReceiverView`, `WordRevGilboaReceiverView`,
   `WordRevGilboaSenderView`, `WordBlockOTSenderChal`, `WordBlockOTRecvChal`,
   `WordRevGilboaBlock`) and their `enc_structure` encodings plus named compound input encodings
   (`encWordVecInput`, `encGilboaSenderInput`, `encGilboaRecvInput`, `encRevGilboaRecvInput`,
   `encRevGilboaSenderInput`, `encBlockOTSenderChalInput`, `encBlockOTRecvChalInput`).
2. **Growing dyadic commutative-ring family (`BitRingFamily`):** pairs
   `Carrier n ≃ BitString (bitLen n)` with length-bounded polynomial-time word arithmetic
   (`wordZero`, `wordAdd`, `wordNeg`, `wordMul`), giving exact fair-coin uniform sampling
   (`BitString.sampleList (bitLen n)`), polynomial-time list sums (`wordSum`), basis-dot-bit
   decoding (`wordToDelta`), canonicalization (`wordCanonVec`), and uniform strict-PPT additive
   secret sharing (`wordSampleAdditiveShares`, matching `ProbComp.sampleAdditiveShares`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.WordVOLECorr`,
  `Cslib.Crypto.Protocols.VOLE.WordGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.WordGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.WordRevGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.WordRevGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.WordBlockOTSenderChal`,
  `Cslib.Crypto.Protocols.VOLE.WordBlockOTRecvChal`,
  `Cslib.Crypto.Protocols.VOLE.WordRevGilboaBlock`: word-level VOLE view, correlation,
  block-indexed OT challenge, and block-hybrid records, together with their `enc_structure`
  encodings and named compound input encodings (`encWordVecInput`, `encGilboaSenderInput`,
  `encGilboaRecvInput`, `encRevGilboaRecvInput`, `encRevGilboaSenderInput`,
  `encBlockOTSenderChalInput`, `encBlockOTRecvChalInput`).
* `Cslib.Crypto.Protocols.VOLE.wordCanonBits`: fixed-length bit-list canonicalization.
* `Cslib.Crypto.Protocols.VOLE.BitRingFamily`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSub`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSum`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordToDelta`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordCanonVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSampleAdditiveShares`: growing dyadic commutative
  ring family and word-level ring/sharing combinators.
* `Cslib.Crypto.Protocols.VOLE.zMod2EquivBool`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamily`,
  `Cslib.Crypto.Protocols.VOLE.bitVecWordPow2`: canonical growing product ring family
  `Fin (n + 1) → ZMod 2` inhabiting `BitRingFamily`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.wordCanonBits_eq`,
  `Cslib.Crypto.Protocols.VOLE.wordCanonBits_ofFn`,
  `Cslib.Crypto.Protocols.VOLE.poly_wordCanonBits`: correctness and polynomial-time certificate for
  fixed-length bit-list canonicalization.
* `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSum_encodeVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordToDelta_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.eval_sampleList_eq_uniform`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.eval_sampleVec_eq_uniform`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.eval_wordSampleAdditiveShares_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.poly_wordCanonVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.poly_wordSum`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.poly_wordToDelta`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.isPPTOn_wordSampleAdditiveShares`: correctness and
  polynomial-time / strict-PPT certificates for word-level ring arithmetic and additive sharing.
* `Cslib.Crypto.Protocols.VOLE.bitVecRingFamily_isEfficient`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamily_charTwo`,
  `Cslib.Crypto.Protocols.VOLE.bitVecWordPow2_eq`: efficiency, characteristic-2, and all-ones basis
  encoding lemmas for `bitVecRingFamily`.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ## 1. Word-Level VOLE Records and Framed Encodings -/

section WordRecords

/-- Word-encoded VOLE correlation `(u, v, delta, w)`. -/
@[ext] structure WordVOLECorr where
  /-- Sender vector `u`. -/
  u : List (List Bool)
  /-- Sender share `v`. -/
  v : List (List Bool)
  /-- Receiver scalar `Δ`. -/
  delta : List Bool
  /-- Receiver share `w`. -/
  w : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Sender view for Forward Gilboa Base-VOLE. -/
@[ext] structure WordGilboaSenderView where
  /-- Sender input vector `u`. -/
  u : List (List Bool)
  /-- Seed pairs `k`. -/
  k : List WordMsgPair
  /-- OT-Sender transcript. -/
  trOT : List Bool
  /-- Sender share `v`. -/
  v : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Receiver view for Forward Gilboa Base-VOLE. -/
@[ext] structure WordGilboaReceiverView where
  /-- Receiver choice bits `δ`. -/
  δ : List Bool
  /-- Receiver chosen seeds `kAct`. -/
  kAct : List (List Bool)
  /-- OT-Receiver transcript. -/
  trOT : List Bool
  /-- Correction words `cw`. -/
  cw : List (List (List Bool))
  /-- Receiver share `w`. -/
  w : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Receiver view for Reverse-Gilboa Base-VOLE. -/
@[ext] structure WordRevGilboaReceiverView where
  /-- Receiver scalar `Δ`. -/
  delta : List Bool
  /-- Mask matrix `r`. -/
  r : List (List (List Bool))
  /-- Per-block OT-Sender transcripts. -/
  trOT : List (List Bool)
  /-- Receiver share `w`. -/
  w : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Sender view for Reverse-Gilboa Base-VOLE. -/
@[ext] structure WordRevGilboaSenderView where
  /-- Per-block choice bit vectors `γ`. -/
  γ : List (List Bool)
  /-- Per-block chosen OT messages. -/
  chosen : List (List (List Bool))
  /-- Per-block OT-Receiver transcripts. -/
  trOT : List (List Bool)
  /-- Sender share `v`. -/
  v : List (List Bool)
  deriving DecidableEq

/-- Word-encoded block-indexed OT-Sender challenge `(blockIdx, masks, chal)` for Reverse-Gilboa. -/
@[ext] structure WordBlockOTSenderChal where
  /-- Challenged VOLE block index `j`. -/
  blockIdx : ℕ
  /-- Additive masks `r_j` for block `j`. -/
  masks : List (List Bool)
  /-- Inner randomized-input OT-Sender challenge `(m, trS, chosen)`. -/
  chal : WordOTSenderChal
  deriving DecidableEq

/-- Word-encoded block-indexed OT-Receiver challenge `(blockIdx, masks, chal)` for
Reverse-Gilboa. -/
@[ext] structure WordBlockOTRecvChal where
  /-- Challenged VOLE block index `j`. -/
  blockIdx : ℕ
  /-- Additive masks `r_j` for block `j`. -/
  masks : List (List Bool)
  /-- Inner randomized-input OT-Receiver challenge `(m, chosen, trR)`. -/
  chal : WordOTRecvChal
  deriving DecidableEq

/-- Word-encoded per-block hybrid record `(row, trOT, share)` for Reverse-Gilboa block loops:
`row` holds either the receiver's mask row `r_k` or the sender's chosen OT messages, `trOT` is the
block OT transcript, and `share` is the complementary VOLE share (`v_k` or `w_k`). -/
@[ext] structure WordRevGilboaBlock where
  /-- Per-slot vector (`r_k` for corrupted receiver; `chosen_k` for corrupted sender). -/
  row : List (List Bool)
  /-- Block OT transcript (`trS_k` or `trR_k`). -/
  trOT : List Bool
  /-- Complementary block VOLE share (`v_k` for corrupted receiver; `w_k` for corrupted sender). -/
  share : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordVOLECorr` in field order `u, v, delta, w`: `u`, `v`, and `delta` are
length-framed via `encProd`, and `w` is the trailing `encList encBits` field. -/
enc_structure encWordVOLECorr : WordVOLECorr where
  u : (encList encBits), v : (encList encBits), delta : encBits, w : (encList encBits)

/-- Framed encoding of `WordGilboaSenderView` in field order `u, k, trOT, v`: `u`, `k`, and `trOT`
are length-framed via `encProd`, and `v` is the trailing `encList encBits` field. -/
enc_structure encWordGilboaSenderView : WordGilboaSenderView where
  u : (encList encBits), k : (encList encWordMsgPair), trOT : encBits, v : (encList encBits)

/-- Framed encoding of `WordGilboaReceiverView` in field order `δ, kAct, trOT, cw, w`: the first
four fields are length-framed via `encProd`, and `w` is trailing. -/
enc_structure encWordGilboaReceiverView : WordGilboaReceiverView where
  δ : encBits, kAct : (encList encBits), trOT : encBits,
  cw : (encList (encList encBits)), w : (encList encBits)

/-- Framed encoding of `WordRevGilboaReceiverView` in field order `delta, r, trOT, w`: the first
three fields are length-framed via `encProd`, and `w` is trailing. -/
enc_structure encWordRevGilboaReceiverView : WordRevGilboaReceiverView where
  delta : encBits, r : (encList (encList encBits)), trOT : (encList encBits),
  w : (encList encBits)

/-- Framed encoding of `WordRevGilboaSenderView` in field order `γ, chosen, trOT, v`: the first
three fields are length-framed via `encProd`, and `v` is trailing. -/
enc_structure encWordRevGilboaSenderView : WordRevGilboaSenderView where
  γ : (encList encBits), chosen : (encList (encList encBits)), trOT : (encList encBits),
  v : (encList encBits)

/-- Framed encoding of `WordBlockOTSenderChal` in field order `blockIdx, masks, chal`: `blockIdx`
(`encUnary`) and `masks` (`encList encBits`) are length-framed via `encProd`, and `chal`
(`encWordOTSenderChal`) is trailing. -/
enc_structure encWordBlockOTSenderChal : WordBlockOTSenderChal where
  blockIdx : encUnary, masks : (encList encBits), chal : encWordOTSenderChal

/-- Framed encoding of `WordBlockOTRecvChal` in field order `blockIdx, masks, chal`: `blockIdx`
(`encUnary`) and `masks` (`encList encBits`) are length-framed via `encProd`, and `chal`
(`encWordOTRecvChal`) is trailing. -/
enc_structure encWordBlockOTRecvChal : WordBlockOTRecvChal where
  blockIdx : encUnary, masks : (encList encBits), chal : encWordOTRecvChal

/-- Framed encoding of `WordRevGilboaBlock` in field order `row, trOT, share`: `row`
(`encList encBits`) and `trOT` (`encBits`) are length-framed via `encProd`, and `share` (`encBits`)
is trailing. -/
enc_structure encWordRevGilboaBlock : WordRevGilboaBlock where
  row : (encList encBits), trOT : encBits, share : encBits

/-- Framed encoding of `(1ⁿ, vec)` for word-level ring vectors (`u`, `v`, `w`, or PRG outputs):
`n` (`encUnary`) is length-framed via `encProd`, and `vec` (`encList encBits`) is trailing. -/
abbrev encWordVecInput : ℕ × List (List Bool) ↪ List Bool :=
  encProd encUnary (encList encBits)

/-- Framed encoding of `(1ⁿ, (WordGilboaSenderView, WordVOLECorr))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed view/correlation pair. -/
abbrev encGilboaSenderInput :
    ℕ × (WordGilboaSenderView × WordVOLECorr) ↪ List Bool :=
  encProd encUnary (encProd encWordGilboaSenderView encWordVOLECorr)

/-- Framed encoding of `(1ⁿ, (WordVOLECorr, WordGilboaReceiverView))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed correlation/view pair. -/
abbrev encGilboaRecvInput :
    ℕ × (WordVOLECorr × WordGilboaReceiverView) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordGilboaReceiverView)

/-- Framed encoding of `(1ⁿ, (WordVOLECorr, WordRevGilboaReceiverView))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed correlation/view pair. -/
abbrev encRevGilboaRecvInput :
    ℕ × (WordVOLECorr × WordRevGilboaReceiverView) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordRevGilboaReceiverView)

/-- Framed encoding of `(1ⁿ, (WordRevGilboaSenderView, WordVOLECorr))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed view/correlation pair. -/
abbrev encRevGilboaSenderInput :
    ℕ × (WordRevGilboaSenderView × WordVOLECorr) ↪ List Bool :=
  encProd encUnary (encProd encWordRevGilboaSenderView encWordVOLECorr)

/-- Framed encoding of `(1ⁿ, chal)` for block-indexed OT-Sender challenges: `n` (`encUnary`) is
length-framed via `encProd`, and `chal` (`encWordBlockOTSenderChal`) is trailing. -/
abbrev encBlockOTSenderChalInput : ℕ × WordBlockOTSenderChal ↪ List Bool :=
  encProd encUnary encWordBlockOTSenderChal

/-- Framed encoding of `(1ⁿ, chal)` for block-indexed OT-Receiver challenges: `n` (`encUnary`) is
length-framed via `encProd`, and `chal` (`encWordBlockOTRecvChal`) is trailing. -/
abbrev encBlockOTRecvChalInput : ℕ × WordBlockOTRecvChal ↪ List Bool :=
  encProd encUnary encWordBlockOTRecvChal

end WordRecords

/-! ## 2. Canonical Bit-List Helpers -/

section Helpers

/-- Canonicalize a bit list to exact length `d` by zero-padding / truncation. -/
@[expose] def wordCanonBits (d : ℕ) (bs : List Bool) : List Bool :=
  (List.range d).map fun i => bs.getD i false

/-- `wordCanonBits d bs` equals `List.ofFn` of the length-`d` `getD`-padded bit vector. -/
theorem wordCanonBits_eq (d : ℕ) (bs : List Bool) :
    wordCanonBits d bs = List.ofFn (fun i : Fin d => bs.getD i.val false) := by
  apply List.ext_getElem (by simp [wordCanonBits])
  intro i hi _
  simp only [wordCanonBits, List.length_map, List.length_range] at hi
  simp [wordCanonBits]

/-- `wordCanonBits d` is the identity on canonical length-`d` `List.ofFn f` bit lists. -/
theorem wordCanonBits_ofFn {d : ℕ} (f : Fin d → Bool) :
    wordCanonBits d (List.ofFn f) = List.ofFn f := by
  rw [wordCanonBits_eq]
  congr 1
  funext i
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- `wordCanonBits` is polynomial-time computable in unary length `d` and bit-list `bs`. -/
theorem poly_wordCanonBits {α : Type} {encIn : α ↪ List Bool} {d : α → ℕ} {bs : α → List Bool}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun a => wordCanonBits (d a) (bs a)) encIn encBits := by
  have hstep : ComputableInPolyTime (fun p : α × ℕ => (bs p.1).getD p.2 false)
      (encProd encIn encUnary) encBool := by polytime
  exact ComputableInPolyTime.mapToBitsWithInput (by polytime) hstep

end Helpers

/-! ## 3. Bit-String Commutative Ring Family (`BitRingFamily`) -/

section BitRing

/-- Growing family of finite commutative rings `Carrier n` in bijection with `BitString (bitLen n)`
equipped with length-bounded word-level ring operations. -/
structure BitRingFamily where
  /-- Ring carrier at security parameter `n`. -/
  Carrier : ℕ → Type
  /-- Commutative ring structure on `Carrier n`. -/
  [ring : ∀ n, CommRing (Carrier n)]
  /-- Finiteness of `Carrier n`. -/
  [fintype : ∀ n, Fintype (Carrier n)]
  /-- Bit length representing elements of `Carrier n`. -/
  bitLen : ℕ → ℕ
  /-- Canonical bijection between `Carrier n` and `BitString (bitLen n)`. -/
  equiv : ∀ n, Carrier n ≃ BitString (bitLen n)
  /-- Word encoding of `0 : Carrier n`. -/
  wordZero : ℕ → List Bool
  /-- Word-level addition. -/
  wordAdd : ℕ → List Bool → List Bool → List Bool
  /-- Word-level negation. -/
  wordNeg : ℕ → List Bool → List Bool
  /-- Word-level multiplication. -/
  wordMul : ℕ → List Bool → List Bool → List Bool
  /-- Length bound on `wordZero`. -/
  wordZero_length : ∀ n, (wordZero n).length ≤ bitLen n
  /-- Length bound on `wordAdd` (preserving the `bitLen n` accumulator invariant). -/
  wordAdd_length : ∀ n a b, (wordAdd n a b).length ≤ bitLen n
  /-- Length bound on `wordNeg`. -/
  wordNeg_length : ∀ n a, (wordNeg n a).length ≤ bitLen n
  /-- Length bound on `wordMul`. -/
  wordMul_length : ∀ n a b, (wordMul n a b).length ≤ bitLen n
  /-- `wordZero` encodes `0`. -/
  wordZero_eq : ∀ n, wordZero n = List.ofFn (equiv n 0)
  /-- `wordAdd` matches ring addition on canonical words. -/
  wordAdd_eq : ∀ n (x y : Carrier n),
    wordAdd n (List.ofFn (equiv n x)) (List.ofFn (equiv n y)) = List.ofFn (equiv n (x + y))
  /-- `wordNeg` matches ring negation on canonical words. -/
  wordNeg_eq : ∀ n (x : Carrier n),
    wordNeg n (List.ofFn (equiv n x)) = List.ofFn (equiv n (-x))
  /-- `wordMul` matches ring multiplication on canonical words. -/
  wordMul_eq : ∀ n (x y : Carrier n),
    wordMul n (List.ofFn (equiv n x)) (List.ofFn (equiv n y)) = List.ofFn (equiv n (x * y))

attribute [instance] BitRingFamily.ring BitRingFamily.fintype

namespace BitRingFamily

/-- Canonical bit-list encoding of a ring element. -/
@[expose] def encodeElem (R : BitRingFamily) (n : ℕ) (x : R.Carrier n) : List Bool :=
  List.ofFn (R.equiv n x)

/-- Decoding a bit list to `R.Carrier n` via `BitString.ofList` and `(R.equiv n).symm`. -/
@[expose] def decodeElem (R : BitRingFamily) (n : ℕ) (w : List Bool) : R.Carrier n :=
  (R.equiv n).symm (BitString.ofList (R.bitLen n) w)

/-- Canonical bit-list encoding of a `Fin k`-indexed vector of ring elements. -/
@[expose] def encodeVec (R : BitRingFamily) (n : ℕ) {k : ℕ} (v : Fin k → R.Carrier n) :
    List (List Bool) :=
  List.ofFn fun i => R.encodeElem n (v i)

/-- Decoding a list of bit-lists to `Fin k → R.Carrier n`. -/
@[expose] def decodeVec (R : BitRingFamily) (n k : ℕ) (ws : List (List Bool)) :
    Fin k → R.Carrier n :=
  fun i => R.decodeElem n (ws.getD i.val [])

/-- Canonicalize a list of bit-lists to `k` words of length `R.bitLen n`. -/
@[expose] def wordCanonVec (R : BitRingFamily) (n k : ℕ) (ws : List (List Bool)) :
    List (List Bool) :=
  (List.range k).map fun j => BitString.listXor (R.bitLen n) [ws.getD j []]

/-- Word-level subtraction `a - b` via `wordAdd n a (wordNeg n b)`. -/
@[expose] def wordSub (R : BitRingFamily) (n : ℕ) (a b : List Bool) : List Bool :=
  R.wordAdd n a (R.wordNeg n b)

/-- Word-level sum of a list of ring elements via `List.foldl`. -/
@[expose] def wordSum (R : BitRingFamily) (n : ℕ) (xs : List (List Bool)) : List Bool :=
  xs.foldl (R.wordAdd n) (R.wordZero n)

/-- Word-level `toDelta`, matching `toDelta pow2 δ`. -/
@[expose] def wordToDelta (R : BitRingFamily) (n d : ℕ) (pow2W : List (List Bool))
    (δ : List Bool) : List Bool :=
  R.wordSum n ((List.range d).map fun i =>
    if δ.getD i false then pow2W.getD i (R.wordZero n) else R.wordZero n)

/-- Word-level additive secret sharing of `target` into `d` shares, matching
`ProbComp.sampleAdditiveShares d`. -/
@[expose] noncomputable def wordSampleAdditiveShares (R : BitRingFamily) (n d : ℕ)
    (target : List Bool) : ProbComp (List (List Bool)) := do
  let init ← (List.range (d - 1)).mapM fun _ => BitString.sampleList (R.bitLen n)
  let last := R.wordSub n target (R.wordSum n init)
  return (List.range d).map fun i => if i < d - 1 then init.getD i [] else last

/-- Polynomial-time computability bundle for a `BitRingFamily`. -/
structure IsEfficient (R : BitRingFamily) : Prop where
  /-- `bitLen` is unary-polytime computable. -/
  bitLen : ComputableInPolyTime R.bitLen encUnary encUnary
  /-- `wordZero` is polytime computable. -/
  wordZero : ComputableInPolyTime R.wordZero encUnary encBits
  /-- `wordAdd` is polytime computable. -/
  wordAdd : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
    R.wordAdd p.1.1 p.1.2 p.2) (encProd (encProd encUnary encBits) encBits) encBits
  /-- `wordNeg` is polytime computable. -/
  wordNeg : ComputableInPolyTime (fun p : ℕ × List Bool => R.wordNeg p.1 p.2)
    (encProd encUnary encBits) encBits
  /-- `wordMul` is polytime computable. -/
  wordMul : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
    R.wordMul p.1.1 p.1.2 p.2) (encProd (encProd encUnary encBits) encBits) encBits

/-- Decoding `R.encodeElem n x` recovers `x`. -/
theorem decodeElem_encodeElem (R : BitRingFamily) (n : ℕ) (x : R.Carrier n) :
    R.decodeElem n (R.encodeElem n x) = x := by
  simp only [decodeElem, encodeElem, BitString.ofList_ofFn, Equiv.symm_apply_apply]

/-- Re-encoding a decoded word equals single-element `BitString.listXor (R.bitLen n) [w]`. -/
theorem encodeElem_decodeElem_eq_listXor (R : BitRingFamily) (n : ℕ) (w : List Bool) :
    R.encodeElem n (R.decodeElem n w) = BitString.listXor (R.bitLen n) [w] := by
  simp only [encodeElem, decodeElem, Equiv.apply_symm_apply, BitString.listXor_singleton_eq_ofFn]

/-- Decoding `R.encodeVec n v` recovers `v`. -/
theorem decodeVec_encodeVec (R : BitRingFamily) (n k : ℕ) (v : Fin k → R.Carrier n) :
    R.decodeVec n k (R.encodeVec n v) = v := by
  funext i
  simp only [decodeVec, encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some, decodeElem_encodeElem]

/-- `R.wordCanonVec n k ws` equals the canonical encoding of `R.decodeVec n k ws`. -/
theorem wordCanonVec_eq (R : BitRingFamily) (n k : ℕ) (ws : List (List Bool)) :
    R.wordCanonVec n k ws = R.encodeVec n (R.decodeVec n k ws) := by
  apply List.ext_getElem (by simp [wordCanonVec, encodeVec])
  intro j hj _
  simp only [wordCanonVec, List.length_map, List.length_range] at hj
  simp [wordCanonVec, encodeVec, decodeVec, encodeElem_decodeElem_eq_listXor]

/-- `R.wordCanonVec n k` is the identity on canonical encodings `R.encodeVec n v`. -/
theorem wordCanonVec_encodeVec (R : BitRingFamily) (n : ℕ) {k : ℕ} (v : Fin k → R.Carrier n) :
    R.wordCanonVec n k (R.encodeVec n v) = R.encodeVec n v := by
  rw [wordCanonVec_eq, decodeVec_encodeVec]

/-- `R.wordSub` matches ring subtraction on canonical words. -/
theorem wordSub_eq (R : BitRingFamily) (n : ℕ) (x y : R.Carrier n) :
    R.wordSub n (R.encodeElem n x) (R.encodeElem n y) = R.encodeElem n (x - y) := by
  simp only [wordSub, encodeElem, R.wordNeg_eq, R.wordAdd_eq, sub_eq_add_neg]

private theorem foldl_wordAdd_eq (R : BitRingFamily) (n : ℕ) :
    ∀ (xs : List (R.Carrier n)) (acc : R.Carrier n),
      (xs.map (R.encodeElem n)).foldl (R.wordAdd n) (R.encodeElem n acc) =
        R.encodeElem n (acc + xs.sum)
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have hadd : R.wordAdd n (R.encodeElem n acc) (R.encodeElem n x) = R.encodeElem n (acc + x) :=
      R.wordAdd_eq n acc x
    rw [hadd, foldl_wordAdd_eq R n xs (acc + x), add_assoc]

/-- `R.wordSum n (R.encodeVec n v)` encodes the finite ring sum `∑ i, v i`. -/
theorem wordSum_encodeVec (R : BitRingFamily) (n : ℕ) {k : ℕ} (v : Fin k → R.Carrier n) :
    R.wordSum n (R.encodeVec n v) = R.encodeElem n (∑ i : Fin k, v i) := by
  have hmap : R.encodeVec n v = (List.ofFn v).map (R.encodeElem n) := by
    simp [encodeVec, List.map_ofFn, Function.comp_def]
  rw [wordSum, hmap, R.wordZero_eq]
  change ((List.ofFn v).map (R.encodeElem n)).foldl (R.wordAdd n) (R.encodeElem n 0) = _
  rw [foldl_wordAdd_eq, zero_add, List.sum_ofFn]

/-- `R.wordToDelta` matches `toDelta pow2 δ` on canonical basis and choice encodings. -/
theorem wordToDelta_eq (R : BitRingFamily) (n d : ℕ) (pow2 : Fin d → R.Carrier n)
    (δ : Fin d → Bool) :
    R.wordToDelta n d (R.encodeVec n pow2) (List.ofFn δ) = R.encodeElem n (toDelta pow2 δ) := by
  have hvec : ((List.range d).map fun i =>
      if (List.ofFn δ).getD i false then (R.encodeVec n pow2).getD i (R.wordZero n)
      else R.wordZero n) =
      R.encodeVec n (fun i : Fin d => if δ i then pow2 i else 0) := by
    apply List.ext_getElem (by simp [encodeVec])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [encodeVec, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    cases δ ⟨i, hi⟩ <;> simp [encodeElem, R.wordZero_eq]
  rw [wordToDelta, hvec, R.wordSum_encodeVec]
  rfl

/-- Fair-coin bit sampling `BitString.sampleList (R.bitLen n)` matches uniform sampling in
`R.Carrier n` pushed forward along `R.encodeElem n`. -/
theorem eval_sampleList_eq_uniform (R : BitRingFamily) (n : ℕ) :
    ProbComp.eval (BitString.sampleList (R.bitLen n)) =
      (ProbComp.eval (ProbComp.uniform (R.Carrier n))).map (R.encodeElem n) := by
  rw [BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform]
  relabel_uniform (R.equiv n) with x

/-- Sampling `k` fair-coin words of length `R.bitLen n` matches uniform sampling in
`Fin k → R.Carrier n` pushed forward along `R.encodeVec n`. -/
theorem eval_sampleVec_eq_uniform (R : BitRingFamily) (n k : ℕ) :
    ProbComp.eval ((List.range k).mapM fun _ => BitString.sampleList (R.bitLen n)) =
      (ProbComp.eval (ProbComp.uniform (Fin k → R.Carrier n))).map (R.encodeVec n) := by
  rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin k => ProbComp.uniform (R.Carrier n))
    (R.encodeElem n) fun _ => R.eval_sampleList_eq_uniform n]
  simp only [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]
  rfl

/-- `R.wordSampleAdditiveShares` agrees distributionally with `ProbComp.sampleAdditiveShares`
under `R.encodeVec n`. -/
theorem eval_wordSampleAdditiveShares_eq (R : BitRingFamily) (n d : ℕ) (target : R.Carrier n) :
    ProbComp.eval (R.wordSampleAdditiveShares n d (R.encodeElem n target)) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).map (R.encodeVec n) := by
  unfold wordSampleAdditiveShares ProbComp.sampleAdditiveShares
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    R.eval_sampleVec_eq_uniform n (d - 1), PMF.bind_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun init => ?_)
  dsimp only [Function.comp_def]
  rw [R.wordSum_encodeVec, R.wordSub_eq]
  apply List.ext_getElem (by simp [encodeVec])
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, encodeVec, List.getElem_ofFn,
    ProbComp.completeShares]
  by_cases hlt : i < d - 1
  · simp [hlt, List.getD_eq_getElem?_getD]
  · simp [hlt]

/-- `R.wordCanonVec` is polynomial-time computable when `R` is efficient. -/
theorem poly_wordCanonVec {R : BitRingFamily} (hR : R.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param k : α → ℕ} {ws : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun a => R.wordCanonVec (param a) (k a) (ws a))
      encIn (encList encBits) := by
  have _ := hR.bitLen
  have hstep : ComputableInPolyTime (fun p : α × ℕ =>
      BitString.listXor (R.bitLen (param p.1)) [(ws p.1).getD p.2 []])
      (encProd encIn encUnary) encBits := by polytime
  exact ComputableInPolyTime.mapWithInput (by polytime) hstep

/-- `R.wordSum` is polynomial-time computable when `R` is efficient. -/
theorem poly_wordSum {R : BitRingFamily} (hR : R.IsEfficient) {α : Type} {encIn : α ↪ List Bool}
    {param : α → ℕ} {xs : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encBits)) :
    ComputableInPolyTime (fun a => R.wordSum (param a) (xs a)) encIn encBits := by
  have hbitLen_poly : PolyBounded (fun a => (encIn a).length) (fun a => R.bitLen (param a)) := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (hR.bitLen.comp hparam).polyBounded_length
  exact ComputableInPolyTime.foldlWith_inv hparam hxs (hR.wordZero.comp hparam) hR.wordAdd
    (fun a acc => acc.length ≤ R.bitLen (param a))
    (fun a => R.wordZero_length (param a))
    (fun a _ _ _ _ => R.wordAdd_length (param a) _ _)
    hbitLen_poly (fun _ _ h => h)

/-- `R.wordToDelta` is polynomial-time computable when `R` is efficient. -/
theorem poly_wordToDelta {R : BitRingFamily} (hR : R.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param d : α → ℕ} {pow2W : α → List (List Bool)} {δ : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hpow2 : ComputableInPolyTime pow2W encIn (encList encBits))
    (hδ : ComputableInPolyTime δ encIn encBits) :
    ComputableInPolyTime (fun a => R.wordToDelta (param a) (d a) (pow2W a) (δ a))
      encIn encBits := by
  have _ := hR.wordZero
  have hterms : ComputableInPolyTime (fun a => (List.range (d a)).map fun i =>
      if (δ a).getD i false then (pow2W a).getD i (R.wordZero (param a))
      else R.wordZero (param a)) encIn (encList encBits) := by
    have hstep : ComputableInPolyTime (fun p : α × ℕ =>
        if (δ p.1).getD p.2 false then (pow2W p.1).getD p.2 (R.wordZero (param p.1))
        else R.wordZero (param p.1)) (encProd encIn encUnary) encBits := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hstep
  exact poly_wordSum hR hparam hterms

/-- `R.wordSampleAdditiveShares` is uniform strict-PPT when `R` is efficient. -/
theorem isPPTOn_wordSampleAdditiveShares {R : BitRingFamily} (hR : R.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param d : α → ℕ} {target : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (htarget : ComputableInPolyTime target encIn encBits) :
    IsPPTOn encIn (encList encBits) fun a =>
      R.wordSampleAdditiveShares (param a) (d a) (target a) := by
  have _ := hR.bitLen; have _ := hR.wordAdd; have _ := hR.wordNeg
  have hinit : IsPPTOn encIn (encList encBits) fun a =>
      (List.range (d a - 1)).mapM fun _ => BitString.sampleList (R.bitLen (param a)) := by
    have hs : IsPPTOn (encProd encIn encUnary) encBits fun p =>
        BitString.sampleList (R.bitLen (param p.1)) := by realize_ppt
    exact hs.mapMWith (by polytime)
  have hsum : ComputableInPolyTime (fun p : α × List (List Bool) =>
      R.wordSum (param p.1) p.2) (encProd encIn (encList encBits)) encBits :=
    poly_wordSum hR (by polytime) (by polytime)
  have _ : ComputableInPolyTime (fun q : (α × List (List Bool)) × ℕ =>
      R.wordSub (param q.1.1) (target q.1.1) (R.wordSum (param q.1.1) q.1.2))
      (encProd (encProd encIn (encList encBits)) encUnary) encBits := by
    unfold BitRingFamily.wordSub
    have _ := hsum; polytime
  realize_ppt [wordSampleAdditiveShares]

end BitRingFamily

/-! ## 3. Canonical Growing Product-Ring Family `(ZMod 2)^(n + 1)` -/

/-- Canonical equivalence `ZMod 2 ≃ Bool` mapping `1 ↦ true` and `0 ↦ false`. -/
@[expose] def zMod2EquivBool : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Growing characteristic-2 product ring family `Carrier n := Fin (n + 1) → ZMod 2` with coordinate
bitwise XOR/AND arithmetic, providing a canonical inhabitant of `BitRingFamily`. -/
@[expose] def bitVecRingFamily : BitRingFamily where
  Carrier n := Fin (n + 1) → ZMod 2
  bitLen n := n + 1
  equiv n := Equiv.piCongrRight fun _ => zMod2EquivBool
  wordZero n := List.replicate (n + 1) false
  wordAdd n a b := BitString.listXor (n + 1) [a, b]
  wordNeg n a := BitString.listXor (n + 1) [a]
  wordMul n a b := (List.range (n + 1)).map fun i => a.getD i false && b.getD i false
  wordZero_length n := by simp
  wordAdd_length n _ _ := by simp
  wordNeg_length n _ := by simp
  wordMul_length n _ _ := by simp
  wordZero_eq n := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_replicate] at hi
    simp only [List.getElem_replicate, List.getElem_ofFn]
    rfl
  wordAdd_eq n x y := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [BitString.length_listXor] at hi
    simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_some, Bool.false_xor, List.getElem_ofFn, Equiv.piCongrRight_apply,
      Pi.map_apply, Pi.add_apply, zMod2EquivBool, Equiv.coe_fn_mk]
    exact (by decide : ∀ a b : ZMod 2,
      (decide (a = 1) ^^ decide (b = 1)) = decide (a + b = 1)) _ _
  wordNeg_eq n x := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [BitString.length_listXor] at hi
    simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_some, Bool.false_xor, List.getElem_ofFn, Equiv.piCongrRight_apply,
      Pi.map_apply, Pi.neg_apply, zMod2EquivBool, Equiv.coe_fn_mk]
    exact (by decide : ∀ a : ZMod 2, decide (a = 1) = decide (-a = 1)) _
  wordMul_eq n x y := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, Equiv.piCongrRight_apply,
      Pi.map_apply, Pi.mul_apply, zMod2EquivBool, Equiv.coe_fn_mk]
    exact (by decide : ∀ a b : ZMod 2,
      (decide (a = 1) && decide (b = 1)) = decide (a * b = 1)) _ _

/-- `bitVecRingFamily` has polynomial-time word arithmetic. -/
theorem bitVecRingFamily_isEfficient : bitVecRingFamily.IsEfficient where
  bitLen := by dsimp only [bitVecRingFamily]; polytime
  wordZero := by dsimp only [bitVecRingFamily]; polytime
  wordAdd := by dsimp only [bitVecRingFamily]; polytime
  wordNeg := by dsimp only [bitVecRingFamily]; polytime
  wordMul := by
    dsimp only [bitVecRingFamily]
    have hs : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
          q.1.1.2.getD q.2 false && q.1.2.getD q.2 false)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBool := by polytime
    exact ComputableInPolyTime.mapToBitsWithInput (by polytime) hs

/-- Each coordinate ring `bitVecRingFamily.Carrier n` has characteristic `2`. -/
theorem bitVecRingFamily_charTwo (n : ℕ) : CharP (bitVecRingFamily.Carrier n) 2 := ⟨fun k => by
  change ((k : Fin (n + 1) → ZMod 2) = 0) ↔ 2 ∣ k
  rw [funext_iff]
  simp only [Pi.natCast_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => h ⟨0, Nat.succ_pos n⟩, fun h _ => h⟩⟩

/-- Word encoding of the `(n + 1)`-element all-ones basis in `bitVecRingFamily`. -/
@[expose] def bitVecWordPow2 (n : ℕ) : List (List Bool) :=
  List.replicate (n + 1) (List.replicate (n + 1) true)

/-- `bitVecWordPow2 n` agrees with `bitVecRingFamily.encodeVec n (fun _ : Fin (n + 1) => 1)`. -/
theorem bitVecWordPow2_eq (n : ℕ) :
    bitVecWordPow2 n = bitVecRingFamily.encodeVec n (fun _ : Fin (n + 1) => 1) := by
  apply List.ext_getElem (by simp [bitVecWordPow2, BitRingFamily.encodeVec])
  intro i hi _
  simp only [bitVecWordPow2, List.length_replicate] at hi
  simp only [bitVecWordPow2, List.getElem_replicate, BitRingFamily.encodeVec, List.getElem_ofFn,
    BitRingFamily.encodeElem, bitVecRingFamily]
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_replicate] at hj
  simp only [List.getElem_replicate, List.getElem_ofFn]
  rfl

end BitRing

end Cslib.Crypto.Protocols.VOLE
