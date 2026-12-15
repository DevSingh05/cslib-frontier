/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace

/-!
# Counter programs with calls: a usability client

A program whose first procedure calls the second, which reads the first bit of the input. Its runs
give the space bound by `Turing.CounterProgram.WithCalls.computableInSpace`.
-/

public section

namespace CslibFrontierTests.CounterProgramWithCalls

open Turing CounterProgram WithCalls MultiTapeTM

/-- Procedure `0` calls procedure `1` on the argument `0`; procedure `1` reads the input at the
position in its register `0`. -/
def firstBit : WithCalls where
  procs := [.call 0 1 [.const 0], .read 0 (.reg 0)]

theorem width_readCode (b : Option Bool) : width [readCode b] ≤ 10 := by
  rcases b with _ | _ | _ <;> decide

example : ComputableInSpace (fun w : List Bool => readCode w[0]?) encBits encNat
    fun w => 0 + 10 + 20 + Nat.log2 (encBits w).length := by
  refine firstBit.computableInSpace 0 (args := fun _ => []) (S := fun _ => 0)
    (W := fun _ => 10) (B := fun _ => 20) (ComputableInSpace.budget_const []) fun w =>
    ⟨[readCode (encBits w)[0]?], ?_, rfl⟩
  have hread : firstBit.Runs (encBits w) 10 (firstBit.body 1) [0] 0
      [readCode (encBits w)[0]?] :=
    .read (by decide) (width_readCode _)
  change firstBit.Runs (encBits w) 10 (.call 0 1 [.const 0]) [] 20
    (write [] 0 ([readCode (encBits w)[0]?].getD 0 0))
  exact .call (by decide) hread (width_readCode _) (by decide)

/-- info: 'Turing.CounterProgram.WithCalls.computableInSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Turing.CounterProgram.WithCalls.computableInSpace

end CslibFrontierTests.CounterProgramWithCalls
