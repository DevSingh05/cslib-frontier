/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic

/-!
# Encoding length of framed list appends

Exact bit-length formulas for appending to a framed list encoding (`Cslib.Encoding.encList`).

## Main results

* `Turing.MultiTapeTM.length_encList_append_singleton`: appending a single element `x` adds
  `2 * (enc x).length + 1` bits to `(encList enc l).length`.
* `Turing.MultiTapeTM.encList_replicate`: encoding `List.replicate k x` repeats the framed token
  `delimit (enc x)` `k` times.
* `Turing.MultiTapeTM.encList_flatten_replicate`: encoding a flattened replicate repeats the
  encoded block.
* `Turing.MultiTapeTM.encList_flatMap`: `encList` commutes with `List.flatMap`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

/-- Appending one element to a framed list adds `2 * (enc x).length + 1` bits to its encoding
length. -/
theorem length_encList_append_singleton {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + (2 * (enc x).length + 1) := by
  simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
    length_delimit]

/-- Encoding `List.replicate k x` repeats the framed token `delimit (enc x)` `k` times. -/
theorem encList_replicate {α : Type*} (enc : α ↪ List Bool) (k : ℕ) (x : α) :
    encList enc (List.replicate k x) = (List.replicate k (delimit (enc x))).flatten := by
  induction k with
  | zero => simp [encList_nil]
  | succ k ih =>
    rw [List.replicate_succ, encList_cons, ih, List.replicate_succ, List.flatten_cons]

/-- Encoding a flattened list of `k` copies of `w` repeats the encoding of `w` `k` times. -/
theorem encList_flatten_replicate {α : Type*} (enc : α ↪ List Bool) (k : ℕ) (w : List α) :
    encList enc (List.replicate k w).flatten = (List.replicate k (encList enc w)).flatten := by
  induction k with
  | zero => simp [encList_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, encList_append, ih, List.replicate_succ,
      List.flatten_cons]

/-- Encoding a `flatMap` commutes with `encList`. -/
theorem encList_flatMap {α β : Type*} (enc : α ↪ List Bool) (l : List β) (f : β → List α) :
    encList enc (l.flatMap f) = l.flatMap fun x => encList enc (f x) := by
  induction l with
  | nil => simp [encList_nil]
  | cons x l ih => rw [List.flatMap_cons, encList_append, ih, List.flatMap_cons]

end Turing.MultiTapeTM
