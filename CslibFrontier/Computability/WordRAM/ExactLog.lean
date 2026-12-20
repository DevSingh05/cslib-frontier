/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Structured
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Exact-basis Word-RAM binary logarithms and arithmetic helpers

This file provides structured subprograms over `Cslib.WordRAM.Basis.exact` for floor and ceiling
base-`2` logarithms (`log2Loop` and `clog2Loop`), an equal-cost register-maximum gadget (`maxCode`),
and an `.exactBin` execution helper (`exec_exactBin`).

Whereas `Cslib.WordRAM.NatLog` and `Cslib.WordRAM.NatClog` are `Code .standard 4` programs with
`ExecWithin` upper bounds, the subprograms here operate in the `.exact` basis using right-shift
division by `2` (`>>> 1`) and carry exact closed-form `Exec` step counts
(`4 * Nat.log 2 rem + 2` and `5 * Nat.clog 2 rem + 2`) together with explicit final-state
formulas (`log2LoopData` and `clog2LoopData`) for embedding via `Code.rename`. Both loops share
the generic exact-basis halving specification `halvingLoop_exec`, which also backs
`Cslib.WordRAM.NatLog.shiftLoop_exec` via `Basis.Simulates.exactStandard`.

## Main definitions

* `Cslib.WordRAM.ExactLog.maxCode`: 3-instruction equal-cost branch computing the
  maximum of two registers.
* `Cslib.WordRAM.ExactLog.log2Body`,
  `Cslib.WordRAM.ExactLog.log2Loop`,
  `Cslib.WordRAM.ExactLog.log2LoopData`: floor-`log₂` loop over `Basis.exact`.
* `Cslib.WordRAM.ExactLog.clog2Body`,
  `Cslib.WordRAM.ExactLog.clog2Loop`,
  `Cslib.WordRAM.ExactLog.clog2LoopData`: ceiling-`log₂` loop over `Basis.exact`.

## Main results

* `Cslib.WordRAM.ExactLog.exec_exactBin`: single-instruction execution of `.exactBin`.
* `Cslib.WordRAM.ExactLog.maxCode_exec`: 3-instruction execution of `maxCode`.
* `Cslib.WordRAM.ExactLog.halvingLoop_exec`: shared exact-basis specification for three-register
  halving loops `while 1 < reg 0 do body`.
* `Cslib.WordRAM.ExactLog.log2Loop_exec`: exact `4 * Nat.log 2 rem + 2`-instruction
  execution of `log2Loop`.
* `Cslib.WordRAM.ExactLog.clog2Loop_exec`: exact `5 * Nat.clog 2 rem + 2`-instruction
  execution of `clog2Loop`.
-/

public section

namespace Cslib.WordRAM.ExactLog

open Cslib.WordRAM

/-- Execute a single `.exactBin` operation when `evalExact` returns `some v` and `Fits w v`. -/
theorem exec_exactBin {w r : ℕ} {f : BinOp} {dst i j : Fin r} {d : Data r} {v : ℕ}
    (hev : f.evalExact (d.regs i) (d.regs j) = some v) (hfit : Fits w v) :
    Exec w (.op (.exactBin f dst i j) : Code .exact r) d (d.set dst v) 1 := by
  apply Exec.op
  rw [Op.eval_exactBin, hev]
  exact Data.put_of_fits hfit

/-- 3-instruction equal-cost branch setting register `dst` to `max (x.regs a) (x.regs b)`. -/
@[expose] def maxCode {n : ℕ} (dst a b : Fin n) : Code .exact n :=
  .branch (.lt a b) (.seq (.op (.copy dst b)) (.op (.copy dst dst))) (.op (.copy dst a))

/-- `maxCode dst a b` executes deterministically in 3 instructions and sets `dst` to
`max (x.regs a) (x.regs b)`. -/
theorem maxCode_exec {w n : ℕ} (dst a b : Fin n) (x : Data n) :
    Exec w (maxCode dst a b) x (x.set dst (max (x.regs a) (x.regs b))) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [maxCode]
  · rw [Data.set_set, max_eq_right hc.le]
  · rw [max_eq_left (not_lt.mp hc)]

/-- Shared exact-basis specification for three-register halving loops `while 1 < reg 0 do body`
(`reg 0 = rem`, `reg 1 = acc`, `reg 2 = 1`): if each iteration from `1 < rem` runs `body` in `T`
instructions, transforms `(reg 0, reg 1)` to `(step rem, acc + 1)` while preserving `reg 2 = 1`
and memory, preserves `P` on `rem`, and decrements `f` by `1` (with `f r = 0` for `r ≤ 1` and
`step r ≠ 0` for `1 < r`), then the loop executes deterministically in `(T + 2) * f rem + 2`
instructions and leaves `(if rem = 0 then 0 else 1, acc + f rem)` in `(reg 0, reg 1)`. -/
theorem halvingLoop_exec {w T : ℕ} (body : Code .exact 3) (step f : ℕ → ℕ) (P : ℕ → Prop)
    (hf0 : ∀ r ≤ 1, f r = 0)
    (hstep_lt : ∀ r, 1 < r → step r < r)
    (hstep_pos : ∀ r, 1 < r → step r ≠ 0)
    (hf_step : ∀ r, 1 < r → f r = f (step r) + 1)
    (hP_step : ∀ r, 1 < r → P r → P (step r))
    (hbody : ∀ {rem acc : ℕ} {x : Data 3}, 1 < rem →
      x.regs 0 = rem → x.regs 1 = acc → x.regs 2 = 1 →
      P rem → Fits w (acc + 1) →
      Exec w body x ((x.set 0 (step rem)).set 1 (acc + 1)) T)
    (rem : ℕ) {acc : ℕ} {x : Data 3}
    (hrem : x.regs 0 = rem) (hacc : x.regs 1 = acc) (hone : x.regs 2 = 1)
    (hP : P rem) (hfit_acc : Fits w (acc + f rem)) :
    Exec w (.loop (.lt 2 0) body) x
      ((x.set 0 (if rem = 0 then 0 else 1)).set 1 (acc + f rem))
      ((T + 2) * f rem + 2) := by
  induction rem using Nat.strong_induction_on generalizing acc x with
  | _ rem ih =>
    by_cases hlt : 1 < rem
    · have hf := hf_step rem hlt
      have hb := hbody hlt hrem hacc hone hP (by fits)
      have hl := ih (step rem) (hstep_lt rem hlt) (acc := acc + 1)
        (x := (x.set 0 (step rem)).set 1 (acc + 1)) rfl rfl hone
        (hP_step rem hlt hP) (by fits)
      have hstate : (((x.set 0 (step rem)).set 1 (acc + 1)).set 0
          (if step rem = 0 then 0 else 1)).set 1 (acc + 1 + f (step rem)) =
          (x.set 0 (if rem = 0 then 0 else 1)).set 1 (acc + f rem) := by
        ext i : 2
        · match i with
          | 0 | 2 => wram_simp [show rem ≠ 0 by omega, hstep_pos rem hlt]
          | 1 => wram_simp [hf]; omega
        · rfl
      have hcost : T + ((T + 2) * f (step rem) + 2) + 2 = (T + 2) * f rem + 2 := by
        rw [hf, Nat.mul_succ]; omega
      rw [← hstate, ← hcost]
      exact Exec.loop_iter (by simp only [Cond.holds_lt, hrem, hone, hlt]) hb hl
    · have hf0' : f rem = 0 := hf0 rem (by omega)
      have h0 : (if rem = 0 then 0 else 1) = x.regs 0 := by split_ifs <;> omega
      rw [h0, hf0', add_zero, ← hacc, Data.set_eq_self, Data.set_eq_self, mul_zero, zero_add]
      exact Exec.loop_exit (by simp only [Cond.holds_lt, hrem, hone]; exact hlt)

/-- One iteration of the floor-`log₂` loop on `Data 3` (`reg 0 = rem`, `reg 1 = acc`,
`reg 2 = 1`): shifts `rem` right by `1` (`rem / 2`) and increments `acc`. -/
@[expose] def log2Body : Code .exact 3 :=
  .seq (.op (.exactBin .shiftRight 0 0 2))
       (.op (.exactBin .add 1 1 2))

/-- Floor-`log₂` loop `while 1 < rem do [ rem ← rem >>> 1; acc ← acc + 1 ]`. -/
@[expose] def log2Loop : Code .exact 3 :=
  .loop (.lt 2 0) log2Body

/-- Closed-form final state of `log2Loop` starting from `rem` in register `0` and `acc` in
register `1`. -/
@[expose] def log2LoopData (rem acc : ℕ) (x : Data 3) : Data 3 :=
  (x.set 0 (if rem = 0 then 0 else 1)).set 1 (acc + Nat.log 2 rem)

/-- `log2Loop` executes deterministically in `4 * Nat.log 2 rem + 2` instructions, accumulating
`acc + Nat.log 2 rem` into register `1` and preserving all memory. -/
theorem log2Loop_exec {w : ℕ} (rem : ℕ) {acc : ℕ} {x : Data 3}
    (hrem : x.regs 0 = rem) (hacc : x.regs 1 = acc) (hone : x.regs 2 = 1)
    (hfit_rem : Fits w rem) (hfit_acc : Fits w (acc + Nat.log 2 rem)) :
    Exec w log2Loop x (log2LoopData rem acc x) (4 * Nat.log 2 rem + 2) :=
  halvingLoop_exec log2Body (· / 2) (Nat.log 2) (Fits w)
    (fun _ h => Nat.log_of_lt (by omega)) (fun _ _ => by omega) (fun _ _ => by omega)
    (fun _ h => Nat.log_of_one_lt_of_le (by decide) h) (fun _ _ _ => by fits)
    (fun {r _ _} _ hr ha h1 _ _ => WP.Exact.exec <| by
      wram_exec [log2Body, hr, ha, h1, Nat.shiftRight_eq_div_pow, pow_one,
        show Fits w (r / 2) by fits]
      rfl)
    rem hrem hacc hone hfit_rem hfit_acc

/-- Body of `clog2Loop` on `Data 3` (`reg 0 = rem`, `reg 1 = acc`, `reg 2 = 1`): updates
`rem ← (rem + 1) >>> 1` (`= (rem + 1) / 2`) and `acc ← acc + 1`. -/
@[expose] def clog2Body : Code .exact 3 :=
  .seq (.op (.exactBin .add 0 0 2))
  (.seq (.op (.exactBin .shiftRight 0 0 2))
        (.op (.exactBin .add 1 1 2)))

/-- Ceiling-`log₂` loop `while 1 < rem do [ rem ← (rem + 1) >>> 1; acc ← acc + 1 ]`. -/
@[expose] def clog2Loop : Code .exact 3 :=
  .loop (.lt 2 0) clog2Body

/-- Closed-form final state of `clog2Loop`. -/
@[expose] def clog2LoopData (rem acc : ℕ) (x : Data 3) : Data 3 :=
  (x.set 0 (if rem = 0 then 0 else 1)).set 1 (acc + Nat.clog 2 rem)

/-- `clog2Loop` executes deterministically in `5 * Nat.clog 2 rem + 2` instructions, accumulating
`acc + Nat.clog 2 rem` into register `1` and preserving all memory. -/
theorem clog2Loop_exec {w : ℕ} (rem : ℕ) {acc : ℕ} {x : Data 3}
    (hrem : x.regs 0 = rem) (hacc : x.regs 1 = acc) (hone : x.regs 2 = 1)
    (hfit_rem1 : Fits w (rem + 1)) (hfit_acc : Fits w (acc + Nat.clog 2 rem)) :
    Exec w clog2Loop x (clog2LoopData rem acc x) (5 * Nat.clog 2 rem + 2) :=
  halvingLoop_exec clog2Body (fun r => (r + 1) / 2) (Nat.clog 2) (fun r => Fits w (r + 1))
    (fun _ h => Nat.clog_of_right_le_one h 2) (fun _ _ => by omega) (fun _ _ => by omega)
    (fun _ h => Nat.clog_of_one_lt (by decide) h) (fun _ _ _ => by fits)
    (fun {r _ _} _ hr ha h1 _ _ => WP.Exact.exec <| by
      wram_exec [clog2Body, hr, ha, h1, Nat.shiftRight_eq_div_pow, pow_one,
        show Fits w ((r + 1) / 2) by fits]
      rw [Data.set_set])
    rem hrem hacc hone hfit_rem1 hfit_acc

end Cslib.WordRAM.ExactLog
