/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context

/-!
# Counter programs with calls: a usability client

Two programs whose space bounds come from `Turing.CounterProgram.WithCalls.computableInSpace`: one
whose first procedure stores a global register and calls the second, which reads the first bit of
the input, and one that returns the length of the input by a primitive.
-/

public section

namespace CslibFrontierTests.CounterProgramWithCalls

open Turing CounterProgram WithCalls MultiTapeTM

/-- Procedure `0` stores `1` in global register `0` and calls procedure `1` on the argument `0`;
procedure `1` reads the input at the position in its local register `0`. -/
def firstBit : WithCalls where
  procs := [.seq (.store 0 (.const 1)) (.call 0 1 [.const 0]), .read 0 (.reg 0)]

theorem width_readCode (b : Option Bool) : width [readCode b] ≤ 10 := by
  rcases b with _ | _ | _ <;> decide

example : ComputableInSpace (fun w : List Bool => readCode w[0]?) encBits encNat
    fun w => 0 + 10 + 10 + 20 + Nat.log2 (encBits w).length := by
  refine firstBit.computableInSpace 0 (glob := fun _ => []) (args := fun _ => [])
    (S := fun _ => 0) (W := fun _ => 10) (G := fun _ => 10) (B := fun _ => 20)
    (ComputableInSpace.budget_const []) (ComputableInSpace.budget_const []) fun w =>
    ⟨([1], [readCode (encBits w)[0]?]), ?_, rfl⟩
  have hread : firstBit.Runs (encBits w) 10 10 (firstBit.body 1) ([1], [0]) 0
      ([1], [readCode (encBits w)[0]?]) :=
    .read ⟨by decide, by decide⟩ ⟨(by decide : width [1] ≤ 10), width_readCode _⟩
  have hcall : firstBit.Runs (encBits w) 10 10 (.call 0 1 [.const 0]) ([1], []) 20
      ([1], write [] 0 ([readCode (encBits w)[0]?].getD 0 0)) :=
    .call ⟨by decide, by decide⟩ hread ⟨(by decide : width [1] ≤ 10), width_readCode _⟩
      (by decide)
  exact .seq (.store ⟨by decide, by decide⟩ ⟨by decide, by decide⟩) hcall

/-- The length of the input word, as a primitive. -/
def inputLength : Prim :=
  ⟨fun x => x.2.length, ComputableInSpace.budget_inputLength (encA := encBits) (.refl _)⟩

/-- Procedure `0` stores the length of the input in its local register `0`. -/
def length : WithCalls where
  procs := [.prim 0 0 []]
  prims := [inputLength]

example : ComputableInSpace (fun w : List Bool => w.length) encBits encNat
    fun w => 0 + width [w.length] + 0 + 0 + Nat.log2 (encBits w).length :=
  length.computableInSpace 0 (glob := fun _ => []) (args := fun _ => []) (S := fun _ => 0)
    (ComputableInSpace.budget_const []) (ComputableInSpace.budget_const []) fun w =>
    ⟨([], [w.length]), .prim ⟨le_rfl, Nat.zero_le _⟩ ⟨le_rfl, le_rfl⟩, rfl⟩

/-- info: 'Turing.CounterProgram.WithCalls.computableInSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Turing.CounterProgram.WithCalls.computableInSpace

end CslibFrontierTests.CounterProgramWithCalls
