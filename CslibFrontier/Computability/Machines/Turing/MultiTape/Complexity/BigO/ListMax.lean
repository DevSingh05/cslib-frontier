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
* `Turing.MultiTapeTM.foldl_max_eq_listMax`: left-folding `max` with initial value `m` equals
  `max m (listMax f l)`.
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

/-- Left-folding `max` with initial value `m` over `l` equals `max m (listMax f l)`. -/
theorem foldl_max_eq_listMax {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ) :
    l.foldl (fun acc a => max acc (f a)) m = max m (listMax f l) := by
  induction l generalizing m with
  | nil => simp [listMax]
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, listMax]
    exact Nat.max_assoc m (f a) (listMax f rest)

/-- The maximum encoded element length is at most the encoded list length. -/
theorem listMax_enc_le_encList {α : Type} (encA : α ↪ List Bool) (xs : List α) :
    listMax (fun a => (encA a).length) xs ≤ (encList encA xs).length :=
  listMax_le (SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) xs)

end Turing.MultiTapeTM
