/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Expected

/-!
# Word-width-bounded distributional randomized word-RAM executions

Compositional randomized word-RAM proofs establish distributional execution certificates
`ExecCodeDist w c x μ T`, pairing a terminal state distribution `μ : PMF (Data r)` with an
expected instruction bound `T : ℝ≥0∞`. As in the deterministic setting
(`CslibFrontier/Computability/WordRAM/FittedExec.lean`), ensuring that every state in `μ.support`
holds only `w`-bit words relies on starting from a `w`-bit-bounded machine state (`Data.Bounded w`)
or an admitted input (`InputFits w`), which `ExecCodeDist.bounded` preserves across the support.

This module packages those word-width preconditions directly into the distributional execution
judgment:

* `Cslib.WordRAM.BoundedExecCodeDist w c x μ T`: `x.Bounded w ∧ ExecCodeDist w c x μ T`.
* `Cslib.WordRAM.InitExecCodeDist w c input μ T`:
  `InputFits w input ∧ ExecCodeDist w c (.init input) μ T`.

## Main definitions

* `Cslib.WordRAM.BoundedExecCodeDist`: word-width-bounded distributional structured execution.
* `Cslib.WordRAM.InitExecCodeDist`: initialized word-width-bounded distributional structured
  execution.

## Main results

* `Cslib.WordRAM.BoundedExecCodeDist.bounded_support`: every state in `μ.support` satisfies
  `Data.Bounded w`.
* `Cslib.WordRAM.BoundedExecCodeDist.seq`: sequential composition supplying `y.Bounded w` on every
  supported intermediate state `y ∈ μ₁.support`.
* `Cslib.WordRAM.BoundedExecCodeDist.program_halts`,
  `Cslib.WordRAM.InitExecCodeDist.program_halts`: compile to flat randomized halting bounds
  (`expectedTime`, `RandFaultFree`, `AlmostSurelyHalts`, halting probabilities) together with
  support-wide `Data.Bounded w`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal

variable {B : Basis} {r : ℕ}

/-- Word-width-bounded distributional structured execution: the starting machine state `x` holds
only `w`-bit words (`x.Bounded w`) and `c` executes from `x` into `μ` in expected time at most
`T`. -/
@[expose] def BoundedExecCodeDist (w : ℕ) (c : Code B r) (x : Data r) (μ : PMF (Data r))
    (T : ℝ≥0∞) : Prop :=
  x.Bounded w ∧ ExecCodeDist w c x μ T

/-- Initialized word-width-bounded distributional structured execution: the input fits in `w`-bit
words (`InputFits w input`) and `c` executes from `Data.init input` into `μ` in expected time at
most `T`. -/
@[expose] def InitExecCodeDist (w : ℕ) (c : Code B r) (input : List ℕ) (μ : PMF (Data r))
    (T : ℝ≥0∞) : Prop :=
  InputFits w input ∧ ExecCodeDist w c (.init input) μ T

namespace BoundedExecCodeDist

variable {w : ℕ} {c c₁ c₂ : Code B r} {x : Data r} {μ μ₁ : PMF (Data r)} {T T' T₁ : ℝ≥0∞}

/-- Extract the starting word-width bound `x.Bounded w`. -/
theorem bounded_start (h : BoundedExecCodeDist w c x μ T) : x.Bounded w :=
  h.1

/-- Extract the underlying distributional execution `ExecCodeDist w c x μ T`. -/
theorem execCodeDist (h : BoundedExecCodeDist w c x μ T) : ExecCodeDist w c x μ T :=
  h.2

/-- Every state in the support of the terminal distribution `μ` is `w`-bit word-bounded. -/
theorem bounded_support (h : BoundedExecCodeDist w c x μ T) :
    ∀ y ∈ μ.support, y.Bounded w :=
  h.2.bounded h.1

/-- Enlarge the expected instruction bound from `T` to `T'`. -/
theorem mono (h : BoundedExecCodeDist w c x μ T) (hle : T ≤ T') :
    BoundedExecCodeDist w c x μ T' :=
  ⟨h.1, h.2.mono hle⟩

/-- Sequentially compose word-width-bounded distributional executions, automatically supplying
`y.Bounded w` for every intermediate state `y ∈ μ₁.support`. -/
theorem seq {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞}
    (h₁ : BoundedExecCodeDist w c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, y.Bounded w → BoundedExecCodeDist w c₂ y (μ₂ y) (T₂ y)) :
    BoundedExecCodeDist w (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) :=
  ⟨h₁.1, h₁.2.seq fun y hy => (h₂ y hy (h₁.bounded_support y hy)).2⟩

/-- Compile a word-width-bounded distributional execution with `c.program out`, yielding flat
expected-time, fault-freedom, almost-sure halting, halting-probability bounds, and support-wide
`Data.Bounded w`. -/
theorem program_halts (h : BoundedExecCodeDist w c x μ T) (out : Fin r) :
    expectedTime w (c.program out) ⟨0, x⟩ ≤ T + 1 ∧
    RandFaultFree w (c.program out) ⟨0, x⟩ ∧
    (T ≠ ⊤ → AlmostSurelyHalts w (c.program out) ⟨0, x⟩) ∧
    (∀ y : Data r,
      μ y ≤ ⨆ T_hor : ℕ, evalRand w (c.program out) T_hor ⟨0, x⟩ (.halted (y.regs out) y)) ∧
    ∀ y ∈ μ.support, y.Bounded w :=
  let ⟨hexp, hff, hash, hhalted⟩ := h.2.program_halts out
  ⟨hexp, hff, hash, hhalted, h.bounded_support⟩

end BoundedExecCodeDist

namespace InitExecCodeDist

variable {w : ℕ} {c : Code B r} {input : List ℕ} {μ : PMF (Data r)} {T T' : ℝ≥0∞}

/-- Extract the input word-fit hypothesis `InputFits w input`. -/
theorem inputFits (h : InitExecCodeDist w c input μ T) : InputFits w input :=
  h.1

/-- Extract the underlying distributional execution `ExecCodeDist w c (.init input) μ T`. -/
theorem execCodeDist (h : InitExecCodeDist w c input μ T) :
    ExecCodeDist w c (.init input) μ T :=
  h.2

/-- View an initialized word-width-bounded distributional execution as a `BoundedExecCodeDist`
from `.init input`. -/
theorem toBounded (h : InitExecCodeDist w c input μ T) :
    BoundedExecCodeDist w c (.init input) μ T :=
  ⟨Data.Bounded.init h.1, h.2⟩

/-- Every state in the support of the terminal distribution `μ` is `w`-bit word-bounded. -/
theorem bounded_support (h : InitExecCodeDist w c input μ T) :
    ∀ y ∈ μ.support, y.Bounded w :=
  h.toBounded.bounded_support

/-- Enlarge the expected instruction bound from `T` to `T'`. -/
theorem mono (h : InitExecCodeDist w c input μ T) (hle : T ≤ T') :
    InitExecCodeDist w c input μ T' :=
  ⟨h.1, h.2.mono hle⟩

/-- Compile an initialized word-width-bounded distributional execution with `c.program out`,
yielding flat expected-time, fault-freedom, almost-sure halting, halting-probability bounds from
`State.init input`, and support-wide `Data.Bounded w`. -/
theorem program_halts (h : InitExecCodeDist w c input μ T) (out : Fin r) :
    expectedTime w (c.program out) (State.init input) ≤ T + 1 ∧
    RandFaultFree w (c.program out) (State.init input) ∧
    (T ≠ ⊤ → AlmostSurelyHalts w (c.program out) (State.init input)) ∧
    (∀ y : Data r,
      μ y ≤ ⨆ T_hor : ℕ, evalRand w (c.program out) T_hor (State.init input)
        (.halted (y.regs out) y)) ∧
    ∀ y ∈ μ.support, y.Bounded w :=
  h.toBounded.program_halts out

end InitExecCodeDist

end Cslib.WordRAM
