/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.FittedExec
public import CslibFrontier.Computability.WordRAM.Randomized.FittedExec

/-!
# Positive and boundary checks for word-width-bounded structured execution judgments

Exercises `BoundedExecWithin`, `InitExecWithin`, `BoundedExecCodeDist`, and `InitExecCodeDist` on
concrete input-reading deterministic and randomized word-RAM programs, together with negative
witnesses showing that inputs or machine states exceeding `2 ^ w - 1` are rejected at the type
level.
-/

public section

namespace Cslib.WordRAM.Tests.FittedExec

open scoped ENNReal

/-- Load `input[0]` (memory cell `1`) into register `0`. -/
@[expose] def loadFirstCode : Code .standard 2 :=
  .seq (.op (.const 0 1)) (.op (.load 0 0))

/-- Load `input[1]` (memory cell `2`) into register `1` and add it into register `0`. -/
@[expose] def addSecondCode : Code .standard 2 :=
  .seq (.op (.const 1 2)) (.seq (.op (.load 1 1)) (.op (.bin .add 0 0 1)))

/-- Load the first two input words and place their sum in register `0`. -/
@[expose] def addFirstTwoCode : Code .standard 2 :=
  .seq loadFirstCode addSecondCode

/-- Load `input[0]` into register `0` and sample uniformly from `[0, input[0]]` into
register `1`. -/
@[expose] def loadAndSampleCode : Code .standard 2 :=
  .seq loadFirstCode (.rand 1 0)

private theorem addFirstTwoCode_not_readsWidth : ¬addFirstTwoCode.ReadsWidth := by
  decide

private theorem loadFirst_exec {w : ℕ} (hw : Fits w 1) (x : Data 2) :
    ExecWithin w loadFirstCode x ((x.set 0 1).set 0 (x.mem 1)) 2 := by
  have h1 : ExecWithin (B := .standard) w (.op (.const 0 1)) x (x.set 0 1) 1 :=
    ExecWithin.const hw
  have h2 : ExecWithin (B := .standard) w (.op (.load 0 0)) (x.set 0 1)
      ((x.set 0 1).set 0 (x.mem 1)) 1 := by
    simpa [Data.set] using (ExecWithin.load (B := .standard) (w := w) (d := 0) (a := 0)
      (x := x.set 0 1))
  exact h1.seq h2

private theorem addSecond_exec {w : ℕ} (hw2 : Fits w 2) (x : Data 2)
    (hsum : Fits w (x.regs 0 + x.mem 2)) :
    ExecWithin w addSecondCode x
      (((x.set 1 2).set 1 (x.mem 2)).set 0 (x.regs 0 + x.mem 2)) 3 := by
  have h1 : ExecWithin (B := .standard) w (.op (.const 1 2)) x (x.set 1 2) 1 :=
    ExecWithin.const hw2
  have h2 : ExecWithin (B := .standard) w (.op (.load 1 1)) (x.set 1 2)
      ((x.set 1 2).set 1 (x.mem 2)) 1 := by
    simpa [Data.set] using (ExecWithin.load (B := .standard) (w := w) (d := 1) (a := 1)
      (x := x.set 1 2))
  have h3 : ExecWithin (B := .standard) w (.op (.bin .add 0 0 1)) ((x.set 1 2).set 1 (x.mem 2))
      (((x.set 1 2).set 1 (x.mem 2)).set 0 (x.regs 0 + x.mem 2)) 1 := by
    simpa [Data.set, BinOp.eval] using
      (ExecWithin.bin (w := w) (f := .add) (d := 0) (i := 0) (j := 1)
        (x := (x.set 1 2).set 1 (x.mem 2)) (by simpa [Data.set, BinOp.eval] using hsum))
  exact h1.seq (h2.seq h3)

/-- Concrete positive witness exercising `BoundedExecWithin.of_init`, `.bounded`, `.seq`,
`.mono`, `.mono_width`, `.execWithin`, and `.to_program` on `addFirstTwoCode` with input `[2, 3]`
lifted from width `3` to width `8`. -/
theorem addFirstTwo_bounded_witness :
    ∃ y, BoundedExecWithin 8 addFirstTwoCode (.init [2, 3]) y 6 ∧
      ExecWithin 8 addFirstTwoCode (.init [2, 3]) y 6 ∧
      y.regs 0 = 5 ∧ y.Bounded 8 ∧
      ∃ n ≤ 6, Runs 8 (addFirstTwoCode.program 0) (State.init [2, 3])
          ⟨addFirstTwoCode.size, y⟩ n ∧
        Executes 8 (addFirstTwoCode.program 0) (State.init [2, 3]) 5 (n + 1) := by
  let x₀ : Data 2 := .init [2, 3]
  let y₁ : Data 2 := (x₀.set 0 1).set 0 (x₀.mem 1)
  let y₂ : Data 2 := ((y₁.set 1 2).set 1 (y₁.mem 2)).set 0 (y₁.regs 0 + y₁.mem 2)
  have hfit : InputFits 3 [2, 3] := by decide
  have hb₁ : BoundedExecWithin 3 loadFirstCode x₀ y₁ 2 :=
    BoundedExecWithin.of_init hfit (loadFirst_exec (by decide) x₀)
  have hreg : y₁.regs 0 + y₁.mem 2 = 5 := by
    simp [y₁, x₀, Data.set, Data.init]
  have hb₂ : BoundedExecWithin 3 addSecondCode y₁ y₂ 3 :=
    ⟨hb₁.bounded, addSecond_exec (by decide) y₁ (by rw [hreg]; decide)⟩
  have hseq : BoundedExecWithin 3 addFirstTwoCode x₀ y₂ 5 := hb₁.seq hb₂
  have hwide : BoundedExecWithin 8 addFirstTwoCode x₀ y₂ 6 :=
    (hseq.mono (by decide)).mono_width addFirstTwoCode_not_readsWidth (by decide)
  have hout : y₂.regs 0 = 5 := by simp [y₂, Data.set, hreg]
  obtain ⟨n, hn, hruns, hexec, hyb⟩ := hwide.to_program 0
  exact ⟨y₂, hwide, hwide.execWithin, hout, hyb, n, hn, hruns, hout ▸ hexec⟩

/-- Concrete positive witness exercising `InitExecWithin.of_flatEndpoint`, `.mono`, `.execWithin`,
`.bounded`, and `.to_executesList` on `addFirstTwoCode` with input `[2, 3]` lifted from minimum
width `3` to width `8`. -/
theorem addFirstTwo_init_witness :
    ∃ y, InitExecWithin 8 addFirstTwoCode [2, 3] y 6 ∧
      ExecWithin 8 addFirstTwoCode (.init [2, 3]) y 6 ∧
      y.regs 0 = 5 ∧ y.Bounded 8 ∧
      (∃ n ≤ 6, ExecutesList 8 (addFirstTwoCode.program 1) (State.init [2, 3])
          (outputList y.mem (y.regs 1)) (n + 1) ∧ y.Bounded 8) := by
  let x₀ : Data 2 := .init [2, 3]
  let y₁ : Data 2 := (x₀.set 0 1).set 0 (x₀.mem 1)
  let y₂ : Data 2 := ((y₁.set 1 2).set 1 (y₁.mem 2)).set 0 (y₁.regs 0 + y₁.mem 2)
  have hreg : y₁.regs 0 + y₁.mem 2 = 5 := by
    simp [y₁, x₀, Data.set, Data.init]
  have hex : ExecWithin 3 addFirstTwoCode (.init [2, 3]) y₂ 5 :=
    (loadFirst_exec (by decide) x₀).seq (addSecond_exec (by decide) y₁ (by rw [hreg]; decide))
  have hE : FlatEndpoint addFirstTwoCode 0 (fun _ : Unit => 3) (fun _ => 8)
      (fun _ => [2, 3]) (fun _ => 5) (fun _ y => y.regs 0 = 5 ∧ y.regs 1 = 3 ∧ y.mem = x₀.mem) :=
    { not_readsWidth := addFirstTwoCode_not_readsWidth
      inputFits_min := fun _ => by decide
      two_pow_wMin_le := fun _ => by decide
      exec_min := fun _ => ⟨y₂, hex, by simp [y₂, y₁, x₀, Data.set, Data.init]⟩ }
  obtain ⟨y, hy, hreg0, hreg1, hmem⟩ := InitExecWithin.of_flatEndpoint hE () (W := 8) (by decide)
  have hy6 : InitExecWithin 8 addFirstTwoCode [2, 3] y 6 := hy.mono (by decide)
  have hlistFit : Fits 8 (y.regs 1 + (outputList y.mem (y.regs 1)).length) := by
    have hlen : (outputList y.mem (y.regs 1)).length = 0 := by
      simp [outputList, hreg1, hmem, x₀, Data.init]
    rw [hlen, hreg1]
    decide
  exact ⟨y, hy6, hy6.execWithin, hreg0, hy6.bounded, hy6.to_executesList 1 hlistFit⟩

/-- Concrete positive witness exercising `InitExecWithin.mono_width`, `.toBounded`,
`.to_executesList` (on a non-empty list output `[2, 3]` returned from address `0` in register `1`),
and `.to_program` on `loadFirstCode`. -/
theorem loadFirst_init_list_witness :
    ∃ y, InitExecWithin 8 loadFirstCode [2, 3] y 2 ∧
      BoundedExecWithin 8 loadFirstCode (.init [2, 3]) y 2 ∧
      y.regs 0 = 2 ∧
      (∃ n ≤ 2, ExecutesList 8 (loadFirstCode.program 1) (State.init [2, 3]) [2, 3] (n + 1) ∧
        y.Bounded 8) ∧
      ∃ n ≤ 2, Runs 8 (loadFirstCode.program 0) (State.init [2, 3]) ⟨loadFirstCode.size, y⟩ n ∧
        Executes 8 (loadFirstCode.program 0) (State.init [2, 3]) 2 (n + 1) ∧
        y.Bounded 8 := by
  let x₀ : Data 2 := .init [2, 3]
  let y₁ : Data 2 := (x₀.set 0 1).set 0 (x₀.mem 1)
  have hinit3 : InitExecWithin 3 loadFirstCode [2, 3] y₁ 2 :=
    ⟨by decide, loadFirst_exec (by decide) x₀⟩
  have hinit8 : InitExecWithin 8 loadFirstCode [2, 3] y₁ 2 :=
    hinit3.mono_width (by decide) (by decide)
  have hout0 : y₁.regs 0 = 2 := by simp [y₁, x₀, Data.set, Data.init]
  have houtList : outputList y₁.mem (y₁.regs 1) = [2, 3] := by
    have hreg1 : y₁.regs 1 = 0 := by simp [y₁, x₀, Data.set, Data.init]
    rw [hreg1]
    exact outputList_init (r := 2) [2, 3]
  have hlistFit : Fits 8 (y₁.regs 1 + (outputList y₁.mem (y₁.regs 1)).length) := by
    have hreg1 : y₁.regs 1 = 0 := by simp [y₁, x₀, Data.set, Data.init]
    rw [houtList, hreg1]
    decide
  obtain ⟨n, hn, hlist, hyb⟩ := hinit8.to_executesList 1 hlistFit
  obtain ⟨m, hm, hruns, hexec, hyb'⟩ := hinit8.to_program 0
  rw [houtList] at hlist
  rw [hout0] at hexec
  exact ⟨y₁, hinit8, hinit8.toBounded, hout0, ⟨n, hn, hlist, hyb⟩, m, hm, hruns, hexec, hyb'⟩

/-- Concrete positive witness exercising `InitExecCodeDist.toBounded`, `BoundedExecCodeDist.seq`,
`.mono`, `.bounded_support`, and `.program_halts` on `loadAndSampleCode` with input `[3]` at
width `2`. -/
theorem loadAndSample_bounded_dist_witness :
    ∃ μ, BoundedExecCodeDist 2 loadAndSampleCode (.init [3]) μ 3 ∧
      (∀ y ∈ μ.support, y.Bounded 2) ∧
      expectedTime 2 (loadAndSampleCode.program 1) ⟨0, .init [3]⟩ ≤ 4 ∧
      RandFaultFree 2 (loadAndSampleCode.program 1) ⟨0, .init [3]⟩ ∧
      AlmostSurelyHalts 2 (loadAndSampleCode.program 1) ⟨0, .init [3]⟩ := by
  let x₀ : Data 2 := .init [3]
  let y₁ : Data 2 := (x₀.set 0 1).set 0 (x₀.mem 1)
  have hfit : InputFits 2 [3] := by decide
  have hstage1 : InitExecCodeDist 2 loadFirstCode [3] (PMF.pure y₁) 2 :=
    ⟨hfit, ExecCodeDist.of_execWithin (loadFirst_exec (by decide) x₀)⟩
  have hseq : BoundedExecCodeDist 2 loadAndSampleCode x₀
      ((PMF.pure y₁).bind fun y => (ProbComp.unifFin (y.regs 0)).eval.map fun k => y.set 1 k.val)
      (2 + ∑' y, (PMF.pure y₁) y * (1 : ℝ≥0∞)) :=
    hstage1.toBounded.seq fun y _ hyb => ⟨hyb, ExecCodeDist.rand (hyb.1 0)⟩
  have htime : (2 : ℝ≥0∞) + ∑' y, (PMF.pure y₁) y * (1 : ℝ≥0∞) ≤ 3 := by
    rw [tsum_eq_single y₁ (fun y hy => by simp [PMF.pure_apply, hy])]
    simp only [PMF.pure_apply_self, one_mul]
    norm_num
  have hb : BoundedExecCodeDist 2 loadAndSampleCode x₀ _ 3 := hseq.mono htime
  obtain ⟨hexp, hff, hash, _, _⟩ := hb.program_halts 1
  exact ⟨_, hb, hb.bounded_support, by simpa [show (3 : ℝ≥0∞) + 1 = 4 by norm_num] using hexp,
    hff, hash (by norm_num)⟩

/-- Concrete positive witness exercising `BoundedExecCodeDist.execCodeDist`,
`InitExecCodeDist.mono`, `.execCodeDist`, `.bounded_support`, and `.program_halts` on
`loadAndSampleCode` with input `[3]` at width `2`. -/
theorem loadAndSample_dist_witness :
    ∃ μ, InitExecCodeDist 2 loadAndSampleCode [3] μ 4 ∧
      ExecCodeDist 2 loadAndSampleCode (.init [3]) μ 4 ∧
      (∀ y ∈ μ.support, y.Bounded 2) ∧
      expectedTime 2 (loadAndSampleCode.program 1) (State.init [3]) ≤ 5 ∧
      RandFaultFree 2 (loadAndSampleCode.program 1) (State.init [3]) ∧
      AlmostSurelyHalts 2 (loadAndSampleCode.program 1) (State.init [3]) := by
  obtain ⟨μ, hb, -, -, -, -⟩ := loadAndSample_bounded_dist_witness
  have hinit3 : InitExecCodeDist 2 loadAndSampleCode [3] μ 3 :=
    ⟨by decide, hb.execCodeDist⟩
  have hinit4 : InitExecCodeDist 2 loadAndSampleCode [3] μ 4 :=
    hinit3.mono (by norm_num)
  obtain ⟨hexp, hff, hash, _, _⟩ := hinit4.program_halts 1
  exact ⟨μ, hinit4, hinit4.execCodeDist, hinit4.bounded_support,
    by simpa [show (4 : ℝ≥0∞) + 1 = 5 by norm_num] using hexp, hff, hash (by norm_num)⟩

-- Negative boundary witnesses: inputs or states exceeding `2 ^ w - 1` are rejected at type level.

example {y : Data 2} {T : ℕ} : ¬InitExecWithin 2 loadFirstCode [4] y T := by
  intro h
  have h4 : Fits 2 4 := h.inputFits.2 4 (by simp)
  exact absurd h4 (by decide)

example {y : Data 2} {T : ℕ} : ¬InitExecWithin 2 loadFirstCode [0, 1, 2, 3] y T := by
  intro h
  exact absurd h.inputFits.1 (by decide)

example {y : Data 2} {T : ℕ} :
    ¬BoundedExecWithin 2 loadFirstCode ((Data.init [1]).set 0 4) y T := by
  intro h
  have h4 : Fits 2 4 := by simpa [Data.set] using h.bounded_start.1 0
  exact absurd h4 (by decide)

example {μ : PMF (Data 2)} {T : ℝ≥0∞} : ¬InitExecCodeDist 2 loadAndSampleCode [4] μ T := by
  intro h
  have h4 : Fits 2 4 := h.inputFits.2 4 (by simp)
  exact absurd h4 (by decide)

example {μ : PMF (Data 2)} {T : ℝ≥0∞} :
    ¬BoundedExecCodeDist 2 loadAndSampleCode ((Data.init [1]).set 0 4) μ T := by
  intro h
  have h4 : Fits 2 4 := by simpa [Data.set] using h.bounded_start.1 0
  exact absurd h4 (by decide)

end Cslib.WordRAM.Tests.FittedExec
