/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO

/-!
# Structural and encoding-length lemmas for `listMax`

Collects the append identity `Turing.MultiTapeTM.listMax_append` and the general framed-list upper
bound `Turing.MultiTapeTM.listMax_enc_le_encList`.

## Main results

* `Turing.MultiTapeTM.listMax_append`: `listMax` distributes over list concatenation as `max`.
* `Turing.MultiTapeTM.listMax_enc_le_encList`: the maximum encoded element length of `xs` is at
  most `(encList encA xs).length`.
-/

public section

namespace Turing.MultiTapeTM

/-- `listMax` distributes over list concatenation as `max`. -/
theorem listMax_append {α : Type*} (f : α → ℕ) (a b : List α) :
    listMax f (a ++ b) = max (listMax f a) (listMax f b) := by
  induction a with
  | nil => simp [listMax]
  | cons x a ih =>
    change max (f x) (listMax f (a ++ b)) = max (max (f x) (listMax f a)) (listMax f b)
    rw [ih, max_assoc]

/-- The maximum encoded element length is at most the encoded list length. -/
theorem listMax_enc_le_encList {α : Type} (encA : α ↪ List Bool) (xs : List α) :
    listMax (fun a => (encA a).length) xs ≤ (encList encA xs).length :=
  listMax_le (SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) xs)

end Turing.MultiTapeTM
