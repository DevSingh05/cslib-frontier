/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Reciprocal

/-!
# Fixed expressions with reciprocals as digit procedures

`Turing.CounterProgram.WithCalls.Digits.Compiled` compiles the plain expressions, which have no
reciprocal. This file adds the reciprocal of a plain operand (`NumExpr.PlainRecip`), answered by
`recipBody` (`recipBody_digitProc`). The reciprocal of the early word reads the operand at the
clock in a global register `ck`, so the operand and its leaves must not depend on that register
and the register is `0` between requests. Reciprocals are not nested: the operand of each is
plain, so one clock register serves all of them.

A reciprocal doubles the cost of a place: its operand is compiled at the cost `D` of the leaves
(`Compiled.digitProc`), and the nodes above the reciprocals at the cost `2 * D`.

## Main definitions

* `Cslib.SignedDigitStream.NumExpr.PlainRecip`: plain, except for reciprocals of plain operands.
* `Turing.CounterProgram.WithCalls.Digits.CompiledRecip`: the bodies of the procedures of the
  nodes, with the eight procedures of a reciprocal at the paths `2 :: π`, …, `8 :: π` and its
  operand at `0 :: π`.
* `Turing.CounterProgram.WithCalls.Digits.exprNeedRecip`,
  `Turing.CounterProgram.WithCalls.Digits.exprCostRecip`: the places and the budget lost.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.CompiledRecip.digitProc`: the procedure of the root
  answers the digits of the expression.
-/

public section

namespace Cslib.SignedDigitStream.NumExpr

variable {ι : Type}

/-- **A plain expression with reciprocals**: as `Plain`, except that a reciprocal of a plain
operand is allowed. -/
@[expose] def PlainRecip (p : ι → Prop) : NumExpr ι → Prop
  | leaf i => p i
  | const _ _ => True
  | neg x => PlainRecip p x
  | add v r x y => r ≤ v + 1 ∧ PlainRecip p x ∧ PlainRecip p y
  | mul x y => PlainRecip p x ∧ PlainRecip p y
  | maximum x y => PlainRecip p x ∧ PlainRecip p y
  | minimum x y => PlainRecip p x ∧ PlainRecip p y
  | recip x => Plain p x

end Cslib.SignedDigitStream.NumExpr

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ} {ι : Type}

/-- `CompiledRecip P pl ck ix lf π e`: as `Compiled`, and a reciprocal at the path `π` is
`recipBody` with the clock `ck`, its window, shift and clip, average, product, early
coefficients and suffix at the paths `2 :: π`, …, `8 :: π`, and its plain operand compiled at
`0 :: π`. -/
@[expose] def CompiledRecip (P : WithCalls) (pl ck : ℕ) (ix : List ℕ → ℕ) (lf : ι → ℕ) :
    List ℕ → NumExpr ι → Prop
  | π, .leaf i => ix π = lf i
  | π, .const p q => P.body (ix π) = constBody pl p q
  | π, .neg e => P.body (ix π) = negBody (ix (0 :: π)) ∧ CompiledRecip P pl ck ix lf (0 :: π) e
  | π, .add v r a b => P.body (ix π) = clipBody pl (ix (2 :: π)) (v + 1 - r) ∧
      P.body (ix (2 :: π)) = avgBody pl (ix (0 :: π)) (ix (1 :: π)) ∧
      CompiledRecip P pl ck ix lf (0 :: π) a ∧ CompiledRecip P pl ck ix lf (1 :: π) b
  | π, .mul a b => P.body (ix π) = prodBody pl (ix (0 :: π)) (ix (1 :: π)) ∧
      CompiledRecip P pl ck ix lf (0 :: π) a ∧ CompiledRecip P pl ck ix lf (1 :: π) b
  | π, .maximum a b => P.body (ix π) = selBody pl (ix (0 :: π)) (ix (1 :: π)) true ∧
      CompiledRecip P pl ck ix lf (0 :: π) a ∧ CompiledRecip P pl ck ix lf (1 :: π) b
  | π, .minimum a b => P.body (ix π) = selBody pl (ix (0 :: π)) (ix (1 :: π)) false ∧
      CompiledRecip P pl ck ix lf (0 :: π) a ∧ CompiledRecip P pl ck ix lf (1 :: π) b
  | π, .recip a => P.body (ix π) = recipBody pl ck (ix (2 :: π)) ∧
      P.body (ix (2 :: π)) = winBody pl (ix (3 :: π)) ∧
      P.body (ix (3 :: π)) = clipBody pl (ix (4 :: π)) 1 ∧
      P.body (ix (4 :: π)) = avgBody pl (ix (5 :: π)) (ix (6 :: π)) ∧
      P.body (ix (6 :: π)) = prodBody pl (ix (7 :: π)) (ix (8 :: π)) ∧
      P.body (ix (5 :: π)) = earlyBody pl ck (ix (0 :: π)) false ∧
      P.body (ix (7 :: π)) = earlyBody pl ck (ix (0 :: π)) true ∧
      P.body (ix (8 :: π)) = sufBody pl ck (ix (0 :: π)) ∧
      Compiled P pl ix lf (0 :: π) a

/-- The places that the procedure of an expression with reciprocals answers fewer than its
leaves. -/
@[expose] def exprNeedRecip : NumExpr ι → ℕ
  | .leaf _ => 0
  | .const _ q => constNeed q
  | .neg e => exprNeedRecip e
  | .add v r a b => max (exprNeedRecip a) (exprNeedRecip b) + (v + 1 - r) + 10
  | .mul a b => max (exprNeedRecip a) (exprNeedRecip b) + 18
  | .maximum a b => max (exprNeedRecip a) (exprNeedRecip b) + 5
  | .minimum a b => max (exprNeedRecip a) (exprNeedRecip b) + 5
  | .recip a => exprNeed a + 33

/-- The budget that the procedure of an expression with reciprocals needs beyond its leaves, for
the cost `D` of a place of the leaves: the nodes above the reciprocals pay `2 * D` a place. -/
@[expose] def exprCostRecip (D : ℕ) : NumExpr ι → ℕ
  | .leaf _ => 0
  | .const _ _ => 0
  | .neg e => exprCostRecip D e + 1
  | .add v r a b => max (exprCostRecip D a) (exprCostRecip D b) + (v + 1 - r + 10) * (2 * D) + 182
  | .mul a b => max (exprCostRecip D a) (exprCostRecip D b) + 16 * (2 * D) + 2000
  | .maximum a b => max (exprCostRecip D a) (exprCostRecip D b) + 5 * (2 * D) + 127
  | .minimum a b => max (exprCostRecip D a) (exprCostRecip D b) + 5 * (2 * D) + 127
  | .recip a => exprCost D a + 40 * D + 2400

private theorem abs_le_of_valid' {x : List ℕ → ι → ℕ → Dig} {g : List ℕ} {e : NumExpr ι}
    (h : e.Valid fun i => streamVal fun j => (x g i j).val) :
    |streamVal fun j => (e.digits (x g) j).val| ≤ 1 := by
  rw [NumExpr.streamVal_digits _ h]
  exact NumExpr.abs_eval_le_one h

private theorem abs_mul_le_one' {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- **A compiled expression with reciprocals** is answered by the procedure of its root. The
leaves are digit procedures on the global registers `Ok₀` at the cost `D` of a place, which
writing the clock `ck` keeps, together with the digits of the leaves. The root answers on the
global registers of `Ok₀` whose clock is `0`, at the cost `2 * D` of a place. -/
theorem CompiledRecip.digitProc {pl ck J D b B M : ℕ} {ix : List ℕ → ℕ} {lf : ι → ℕ}
    {Ok₀ : List ℕ → Prop} {x : List ℕ → ι → ℕ → Dig} {L : ι → Prop}
    (hleaf : ∀ i, L i → DigitProc P w W G pl (lf i) Ok₀ (fun g t => (x g i t).val) J D b)
    (hck : ∀ g s, Ok₀ g → s ≤ J → Ok₀ (write g ck s) ∧ x (write g ck s) = x g)
    (hpc : pl ≠ ck) (hD : 8 ≤ D)
    (hG : ∀ g, Ok₀ g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hM : J + 1024 ≤ 2 ^ M) (hWM : 12 * (2 * M + 1) ≤ W) (hWB : 16 * (2 * B + 1) ≤ W)
    (hJB : 2 * J + 24 ≤ B) :
    ∀ (e : NumExpr ι) (π : List ℕ) (J' : ℕ),
      e.PlainRecip L →
      CompiledRecip P pl ck ix lf π e →
      (∀ g, Ok₀ g → e.Valid fun i => streamVal fun j => (x g i j).val) →
      J' + exprNeedRecip e ≤ J →
      DigitProc P w W G pl (ix π) (fun g => Ok₀ g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
        (fun g t => (e.digits (x g) t).val) J' (2 * D) (b + exprCostRecip D e) := by
  set Ok : List ℕ → Prop := fun g => Ok₀ g ∧ g.getD ck 0 = 0 ∧ ck < g.length
  have hJB' : J < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB : J / 4 + 24 ≤ B := by omega
  have hGJ : ∀ {J'}, J' ≤ J → ∀ g, Ok g → ∀ j ≤ J', width (write g pl j) ≤ G :=
    fun hJ g hg j hj => hG g hg.1 j (hj.trans hJ)
  have hsig : ∀ (e : NumExpr ι) g, IsSignedStream fun t => (e.digits (x g) t).val :=
    fun e g => isSignedStream_val _
  have hD2 : 8 ≤ 2 * D := by omega
  intro e
  induction e with
  | leaf i =>
    intro π J' hp hc _ hJ
    rw [show ix π = lf i from hc]
    intro g hg j hj
    exact (hleaf i hp g hg.1 j (hj.trans (by simpa [exprNeedRecip] using hJ))).mono
      (by simp only [exprCostRecip]; nlinarith)
  | const p q =>
    intro π J' _ hb hv hJ g hg
    obtain ⟨hpq, hq0⟩ : p ≤ q ∧ 0 < q := hv g hg.1
    have hq : q ≤ J' + constNeed q + 1023 := by unfold constNeed; omega
    have hJ' : J' + constNeed q ≤ J := hJ
    have hr : |((p : ℚ) / (q : ℕ))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hq0)]
      exact_mod_cast hpq
    refine DigitProc.congr (y := fun g t => ((NumExpr.const p q).digits (x g) t).val)
      ((constBody_digitProc (w := w) (D := 2 * D) (J := J' + constNeed q)
        (b := b + exprCostRecip D (NumExpr.const p q : NumExpr ι))
        (Ok := Ok) hb hq0 hpq hq (hGJ hJ') (by omega) hWM).anti
          (Nat.le_add_right J' _)) (fun g _ => ?_) g hg
    funext t
    simp only [NumExpr.digits, ofApprox]
    exact (toDig_val (ratStream_isSignedStream hr t)).symm
  | neg e ih =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hc⟩ := hc
    have h := ih (0 :: π) J' hp hc hv (by simpa [exprNeedRecip] using hJ)
    have hJ' : J' ≤ J := by have := hJ; simp only [exprNeedRecip] at this; omega
    refine (negBody_digitProc hb h (fun g _ => hsig e g) (hGJ hJ') (by omega)).congr
      fun g _ => ?_
    funext t
    exact (digits_neg_val (x g) e t).symm
  | add v r a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hrv, hpa, hpc'⟩ := hp
    obtain ⟨hb, havg, hca, hcc⟩ := hc
    simp only [exprNeedRecip] at hJ
    set s := v + 1 - r
    have ha := (iha (0 :: π) (J' + s + 10) hpa hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCostRecip D c)) b)
    have hc' := (ihc (1 :: π) (J' + s + 10) hpc' hcc (fun g hg => (hv g hg).2.1)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCostRecip D a) _) b)
    have hav := avgBody_digitProc (J' := J' + s + 5) havg ha hc' (fun g _ => hsig a g)
      (fun g _ => hsig c g)
      (fun g hg => abs_le_of_valid' (hv g hg.1).1)
      (fun g hg => abs_le_of_valid' (hv g hg.1).2.1)
      (by omega) (hGJ (by omega)) (by omega) hWM (by omega)
    have hsa : ∀ g, Ok g → IsSignedStream (diffDigit (pairAvgApprox
        (fun t => (a.digits (x g) t).val) (fun t => (c.digits (x g) t).val))) := fun g hg => by
      have h1 := abs_le_of_valid' (hv g hg.1).1
      have h2 := abs_le_of_valid' (hv g hg.1).2.1
      refine diffDigit_isSignedStream ?_ (pairAvgApprox_isScaledApprox (hsig a g) (hsig c g))
      rw [abs_div, abs_two]
      linarith [abs_add_le (streamVal fun t => (a.digits (x g) t).val)
        (streamVal fun t => (c.digits (x g) t).val)]
    refine ((clipBody_digitProc (J' := J') hb hav hsa (by omega) (hGJ (by omega)) (by omega) hWM
      (by omega)).mono ?_).congr fun g hg => ?_
    · simp only [exprCostRecip, s]
      have : (v + 1 - r + 5) * (2 * D) + 5 * (2 * D) = (v + 1 - r + 10) * (2 * D) := by ring
      omega
    · funext t
      rw [digits_add_val (x g) v r (abs_le_of_valid' (hv g hg.1).1)
        (abs_le_of_valid' (hv g hg.1).2.1) t]
      congr 2
      push_cast [s, Nat.cast_sub hrv]
      ring
  | mul a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hca, hcc⟩ := hc
    simp only [exprNeedRecip] at hJ
    have ha := (iha (0 :: π) (J' + 18) hp.1 hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCostRecip D c)) b)
    have hc' := (ihc (1 :: π) (J' + 18) hp.2 hcc (fun g hg => (hv g hg).2)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCostRecip D a) _) b)
    refine ((prodBody_digitProc (J' := J') hb ha hc' (fun g _ => hsig a g) (fun g _ => hsig c g)
      (fun g hg => abs_le_of_valid' (hv g hg.1).1) (fun g hg => abs_le_of_valid' (hv g hg.1).2)
      hD2 (hGJ (by omega)) hWB (by omega) (by omega) le_rfl).mono ?_).congr fun g hg => ?_
    · simp only [exprCostRecip]; omega
    · funext t
      exact (toDig_val (diffDigit_isSignedStream (abs_mul_le_one'
        (abs_le_of_valid' (hv g hg.1).1) (abs_le_of_valid' (hv g hg.1).2))
        (mulApprox_isScaledApprox (hsig a g) (hsig c g)) t)).symm
  | maximum a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hca, hcc⟩ := hc
    simp only [exprNeedRecip] at hJ
    have ha := (iha (0 :: π) (J' + 5) hp.1 hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCostRecip D c)) b)
    have hc' := (ihc (1 :: π) (J' + 5) hp.2 hcc (fun g hg => (hv g hg).2)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCostRecip D a) _) b)
    refine ((selBody_digitProc (J' := J') true hb ha hc' (fun g _ => hsig a g)
      (fun g _ => hsig c g) (fun g hg => abs_le_of_valid' (hv g hg.1).1)
      (fun g hg => abs_le_of_valid' (hv g hg.1).2) (by omega) (hGJ (by omega)) (by omega) hWM
      le_rfl).mono ?_).congr fun g hg => ?_
    · simp only [exprCostRecip]; omega
    · funext t
      exact (toDig_val (diffDigit_isSignedStream (abs_le.2 ⟨le_max_of_le_left
        (abs_le.1 (abs_le_of_valid' (hv g hg.1).1)).1, max_le (abs_le.1 (abs_le_of_valid'
          (hv g hg.1).1)).2 (abs_le.1 (abs_le_of_valid' (hv g hg.1).2)).2⟩)
        (maxApprox_isScaledApprox (hsig a g) (hsig c g)) t)).symm
  | minimum a c iha ihc =>
    intro π J' hp hc hv hJ
    obtain ⟨hb, hca, hcc⟩ := hc
    simp only [exprNeedRecip] at hJ
    have ha := (iha (0 :: π) (J' + 5) hp.1 hca (fun g hg => (hv g hg).1)
      (by omega)).mono (Nat.add_le_add_left (le_max_left _ (exprCostRecip D c)) b)
    have hc' := (ihc (1 :: π) (J' + 5) hp.2 hcc (fun g hg => (hv g hg).2)
      (by omega)).mono (Nat.add_le_add_left (le_max_right (exprCostRecip D a) _) b)
    refine ((selBody_digitProc (J' := J') false hb ha hc' (fun g _ => hsig a g)
      (fun g _ => hsig c g) (fun g hg => abs_le_of_valid' (hv g hg.1).1)
      (fun g hg => abs_le_of_valid' (hv g hg.1).2) (by omega) (hGJ (by omega)) (by omega) hWM
      le_rfl).mono ?_).congr fun g hg => ?_
    · simp only [exprCostRecip]; omega
    · funext t
      exact (toDig_val (diffDigit_isSignedStream (abs_le.2 ⟨le_min (abs_le.1 (abs_le_of_valid'
          (hv g hg.1).1)).1 (abs_le.1 (abs_le_of_valid' (hv g hg.1).2)).1, min_le_of_left_le
          (abs_le.1 (abs_le_of_valid' (hv g hg.1).1)).2⟩)
        (minApprox_isScaledApprox (hsig a g) (hsig c g)) t)).symm
  | recip a _ =>
    intro π J' hp hc hv hJ
    obtain ⟨hr, hh, hC, hH, hP, hA, hB', hS, hca⟩ := hc
    simp only [exprNeedRecip] at hJ
    have hop := Compiled.digitProc (P := P) (w := w) (W := W) (G := G) (Ok := Ok₀) (x := x)
      (ix := ix) (lf := lf) hleaf hD hG hM hWM hWB hJB' hB a (0 :: π) (J' + 33) hp hca
      (fun g hg => (hv g hg).1) (by omega)
    have hrec := recipBody_digitProc (J := J' + 33) (JR := J') (B := B) hr hh hC hH hP hA hB' hS
      hop (fun g _ => hsig a g)
      (fun g hg => by
        rw [NumExpr.streamVal_digits _ (hv g hg).1]
        exact (hv g hg).2)
      (fun g s hg hs => by
        obtain ⟨h1, h2⟩ := hck g s hg (by omega)
        exact ⟨h1, by rw [h2]⟩)
      hpc hD (fun g hg j hj => hG g hg j (by omega)) hWB (by omega) le_rfl
    refine (hrec.mono (by simp only [exprCostRecip]; omega)).congr fun g hg => ?_
    funext t
    simp only [NumExpr.digits, ofApprox, recip64Stream]
    exact (toDig_val (recip64Stream_isSignedStream (hsig a g) (by
      rw [NumExpr.streamVal_digits _ (hv g hg.1).1]
      exact (hv g hg.1).2) t)).symm

end Turing.CounterProgram.WithCalls.Digits
