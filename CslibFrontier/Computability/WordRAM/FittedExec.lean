/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FlatEndpoint
public import CslibFrontier.Computability.WordRAM.ListOutput

/-!
# Word-width-bounded structured word-RAM executions

In the word-RAM model (`CslibFrontier/Computability/WordRAM/Defs.lean`), `Op.load`, `Op.store`,
`Op.copy`, and register comparisons do not re-check `Fits w` on values already present in registers
or memory. Maintaining the machine word-width invariant therefore relies on starting from a
`w`-bit-bounded state (`Data.Bounded w`) or an input whose length and entries fit in `w` bits
(`InputFits w`), which `ExecWithin.bounded` preserves along every execution.

This module packages those word-width preconditions directly into the structured execution judgment:

* `Cslib.WordRAM.BoundedExecWithin w c x y T`: `x.Bounded w ∧ ExecWithin w c x y T`.
* `Cslib.WordRAM.InitExecWithin w c input y T`:
  `InputFits w input ∧ ExecWithin w c (.init input) y T`.

This is distinct from `CslibFrontier.Computability.WordRAM.BoundedExec` (`ExecBounded`), which
restricts memory *addresses* accessed by `load` and `store` to stay strictly below an allocation
frontier `L`. Here, `BoundedExecWithin` and `InitExecWithin` enforce the *word-width* bound `2 ^ w`
on all starting register and memory words (or input length and input words).

## Main definitions

* `Cslib.WordRAM.BoundedExecWithin`: word-width-bounded structured execution from `x` to `y`.
* `Cslib.WordRAM.InitExecWithin`: initialized word-width-bounded structured execution from `input`.

## Main results

* `Cslib.WordRAM.BoundedExecWithin.bounded`: terminal data remain `w`-bit word-bounded.
* `Cslib.WordRAM.BoundedExecWithin.mono_width`: width-independent executions lift to wider words.
* `Cslib.WordRAM.BoundedExecWithin.seq`: sequential composition of word-width-bounded executions.
* `Cslib.WordRAM.BoundedExecWithin.to_program`: lift to flat `Runs`, halting `Executes`, and
  `Data.Bounded w`.
* `Cslib.WordRAM.InitExecWithin.toBounded`, `Cslib.WordRAM.InitExecWithin.to_program`,
  `Cslib.WordRAM.InitExecWithin.to_executesList`: initialized lifts to `BoundedExecWithin`, flat
  `Runs`/`Executes`, and list-valued `ExecutesList`.
* `Cslib.WordRAM.InitExecWithin.of_flatEndpoint`: extract `InitExecWithin` at any admitted width
  `W ≥ wMin a` from a `FlatEndpoint` certificate.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-- Word-width-bounded structured execution: the starting machine state `x` holds only `w`-bit
words (`x.Bounded w`) and `c` executes from `x` to `y` within `T` instructions. -/
@[expose] def BoundedExecWithin (w : ℕ) (c : Code B r) (x y : Data r) (T : ℕ) : Prop :=
  x.Bounded w ∧ ExecWithin w c x y T

/-- Initialized word-width-bounded structured execution: the input fits in `w`-bit words
(`InputFits w input`) and `c` executes from `Data.init input` to `y` within `T` instructions. -/
@[expose] def InitExecWithin (w : ℕ) (c : Code B r) (input : List ℕ) (y : Data r) (T : ℕ) : Prop :=
  InputFits w input ∧ ExecWithin w c (.init input) y T

namespace BoundedExecWithin

variable {w W T T' T₁ T₂ : ℕ} {c c₁ c₂ : Code B r} {x y z : Data r}

/-- Extract the starting word-width bound `x.Bounded w`. -/
theorem bounded_start (h : BoundedExecWithin w c x y T) : x.Bounded w :=
  h.1

/-- Extract the underlying structured execution `ExecWithin w c x y T`. -/
theorem execWithin (h : BoundedExecWithin w c x y T) : ExecWithin w c x y T :=
  h.2

/-- Terminal machine data remain `w`-bit word-bounded. -/
theorem bounded (h : BoundedExecWithin w c x y T) : y.Bounded w :=
  h.2.bounded h.1

/-- Enlarge the instruction budget from `T` to `T'`. -/
theorem mono (h : BoundedExecWithin w c x y T) (hT : T ≤ T') :
    BoundedExecWithin w c x y T' :=
  ⟨h.1, h.2.mono hT⟩

/-- Lift a word-width-bounded execution of width-independent code to any larger word size
`W ≥ w`. -/
theorem mono_width (h : BoundedExecWithin w c x y T) (hc : ¬c.ReadsWidth) (hw : w ≤ W) :
    BoundedExecWithin W c x y T :=
  ⟨h.1.mono hw, h.2.mono_width hc hw⟩

/-- Sequentially compose two word-width-bounded executions. -/
theorem seq (h₁ : BoundedExecWithin w c₁ x y T₁) (h₂ : BoundedExecWithin w c₂ y z T₂) :
    BoundedExecWithin w (.seq c₁ c₂) x z (T₁ + T₂) :=
  ⟨h₁.1, h₁.2.seq h₂.2⟩

/-- Lift a word-width-bounded structured execution to flat `Runs`, halting `Executes` (charging
one final `halt`), and word-bounded final data. -/
theorem to_program (h : BoundedExecWithin w c x y T) (out : Fin r) :
    ∃ n ≤ T, Runs w (c.program out) ⟨0, x⟩ ⟨c.size, y⟩ n ∧
      Executes w (c.program out) ⟨0, x⟩ (y.regs out) (n + 1) ∧
      y.Bounded w := by
  obtain ⟨n, hn, hruns, hexec⟩ := h.2.to_program out
  exact ⟨n, hn, hruns, hexec, h.bounded⟩

/-- Construct a word-width-bounded execution from an admitted input and an initialized execution. -/
theorem of_init {input : List ℕ} (hi : InputFits w input)
    (he : ExecWithin w c (.init input) y T) :
    BoundedExecWithin w c (.init input) y T :=
  ⟨Data.Bounded.init hi, he⟩

end BoundedExecWithin

namespace InitExecWithin

variable {w W T T' : ℕ} {c : Code B r} {input : List ℕ} {y : Data r}

/-- Extract the input word-fit hypothesis `InputFits w input`. -/
theorem inputFits (h : InitExecWithin w c input y T) : InputFits w input :=
  h.1

/-- Extract the underlying initialized execution `ExecWithin w c (.init input) y T`. -/
theorem execWithin (h : InitExecWithin w c input y T) : ExecWithin w c (.init input) y T :=
  h.2

/-- View an initialized word-width-bounded execution as a `BoundedExecWithin` from `.init input`. -/
theorem toBounded (h : InitExecWithin w c input y T) :
    BoundedExecWithin w c (.init input) y T :=
  ⟨Data.Bounded.init h.1, h.2⟩

/-- Terminal machine data remain `w`-bit word-bounded. -/
theorem bounded (h : InitExecWithin w c input y T) : y.Bounded w :=
  h.toBounded.bounded

/-- Enlarge the instruction budget from `T` to `T'`. -/
theorem mono (h : InitExecWithin w c input y T) (hT : T ≤ T') :
    InitExecWithin w c input y T' :=
  ⟨h.1, h.2.mono hT⟩

/-- Lift an initialized word-width-bounded execution of width-independent code to `W ≥ w`. -/
theorem mono_width (h : InitExecWithin w c input y T) (hc : ¬c.ReadsWidth) (hw : w ≤ W) :
    InitExecWithin W c input y T :=
  ⟨h.1.mono hw, h.2.mono_width hc hw⟩

/-- Lift an initialized word-width-bounded execution to flat `Runs`, halting `Executes` (charging
one final `halt`), and word-bounded final data. -/
theorem to_program (h : InitExecWithin w c input y T) (out : Fin r) :
    ∃ n ≤ T, Runs w (c.program out) (State.init input) ⟨c.size, y⟩ n ∧
      Executes w (c.program out) (State.init input) (y.regs out) (n + 1) ∧
      y.Bounded w :=
  h.2.to_program_init h.1 out

/-- Lift an initialized word-width-bounded execution to a list-valued `ExecutesList` run (charging
one final `halt`) and word-bounded final data, given that the final occupied output address fits. -/
theorem to_executesList (h : InitExecWithin w c input y T) (out : Fin r)
    (hfit : Fits w (y.regs out + (outputList y.mem (y.regs out)).length)) :
    ∃ n ≤ T, ExecutesList w (c.program out) (State.init input)
        (outputList y.mem (y.regs out)) (n + 1) ∧
      y.Bounded w := by
  obtain ⟨n, hn, hex⟩ := h.2
  exact ⟨n, hn, hex.executesList out hfit, h.bounded⟩

/-- Extract an initialized word-width-bounded structured execution at any admitted physical width
`W ≥ wMin a` from a `FlatEndpoint` certificate. -/
theorem of_flatEndpoint {α : Type*} {code : Code B r} {out : Fin r}
    {wMin wordEnv : α → ℕ} {inp : α → List ℕ} {time : α → ℕ} {post : α → Data r → Prop}
    (E : FlatEndpoint code out wMin wordEnv inp time post)
    (a : α) {W : ℕ} (hW : wMin a ≤ W) :
    ∃ y, InitExecWithin W code (inp a) y (time a) ∧ post a y := by
  obtain ⟨y, hy, hpost⟩ := E.exec_min a
  exact ⟨y, ⟨E.inputFits a hW, hy.mono_width E.not_readsWidth hW⟩, hpost⟩

end InitExecWithin

end Cslib.WordRAM
