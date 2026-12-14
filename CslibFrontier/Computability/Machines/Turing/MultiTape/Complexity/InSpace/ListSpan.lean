/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import Mathlib.Data.List.TakeDrop

/-!
# Splitting a stored list at a predicate

`ComputableInSpace.listSpan` separates the longest prefix satisfying a predicate from the
rest of a framed list. Its right fold maintains the two lists and uses `listAppend` at each
boundary. Both operations use space linear in the encoded input.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

open Cslib.Encoding

variable {β : Type} (eb : β ↪ List Bool)

/-- Appending two lists uses space linear in their combined encoding. -/
theorem listAppend :
    let el := encList eb
    ComputableInSpace (fun x : List β × List β => x.1 ++ x.2)
      (encPair el el) el fun x => (encPair el el x).length := by
  intro el
  have step := budget_cons (snd el eb) (fst el eb)
  refine (budget_foldr (C := 2) step (fun q acc => by
    simp only [el, encList_cons, List.length_append, length_frame]
    omega) (fst el el) (snd el el)).of_enc_eq ?_
  intro x
  rw [List.foldr_cons_eq_append, List.map_id_fun']
  rfl

/-- Splitting off the longest prefix satisfying a predicate uses linear space
when the predicate itself uses linear space. -/
theorem listSpan (test : β → Bool)
    (tested : ComputableInSpace test eb encBool fun x => (eb x).length) :
    let el := encList eb
    ComputableInSpace (List.span test) el (encPair el el) fun x => (el x).length := by
  intro el
  let ep := encPair el el
  let next (q : β) (prev : List β × List β) :=
    if test q then (q :: prev.1, prev.2) else ([], q :: (prev.1 ++ prev.2))
  have query := snd ep eb
  have before := (fst ep eb).fst'
  have after := (fst ep eb).snd'
  have step : ComputableInSpace (fun x => next x.2 x.1) (encPair ep eb) ep
      fun x => (encPair ep eb x).length :=
    budget_ite (budget_comp_linear tested query) (budget_prod (budget_cons query before) after)
      (budget_prod (budget_const [])
        (budget_cons query (budget_comp_linear (listAppend eb) (fst ep eb))))
  have grow (q : β) (prev : List β × List β) :
      (ep (next q prev)).length ≤ (ep prev).length + 4 * ((eb q).length + 1) := by
    unfold next
    split
    · simp [ep, el, encList_cons, length_frame]; omega
    · simp [ep, el, encList_cons, encList_append, length_frame]; omega
  refine (budget_foldr step grow (budget_id (.refl _)) (budget_const ([], []))).of_enc_eq ?_
  intro x
  congr 1
  rw [List.span_eq_takeWhile_dropWhile]
  induction x with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.takeWhile_cons, List.dropWhile_cons, List.foldr_cons]
    rw [← ih]
    by_cases h : test q = true
    · simp [next, h]
    · simp [next, h, List.takeWhile_append_dropWhile]

end Turing.MultiTapeTM.ComputableInSpace
