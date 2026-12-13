/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow

/-!
# No positions past the capacity of a list

`CandidateRow.pos` looks up the kept candidates of a group by ordinal, and nothing in its
definition stops at the capacity `n j` of the group. A test that keeps only candidates above the
threshold keeps fewer than `n j` of them, so ordinals from `n j` on have no position. A row whose
terms have no endpoints has no positions at all.

## Main results

* `Cslib.RowCompression.PosList.card_filter_lt`: fewer than `n` listed candidates lie above the
  threshold of capacity `n`.
* `Cslib.RowCompression.nthCand_eq_none_of_card_le`: ordinals past the number of candidates
  name none.
* `Cslib.RowCompression.CandidateRow.pos_succ_eq_none_of_le`: with sound tests, a group's list
  has no position at an ordinal of at least its capacity.
* `Cslib.RowCompression.CandidateRow.pos_eq_none_of_term`: without endpoints, no positions.
-/

public section

namespace Cslib.RowCompression

open Finset

variable {ι : Type*}

/-- **Fewer than `n` listed candidates lie above the threshold** of capacity `n`. -/
theorem PosList.card_filter_lt {s : Finset ι} {z ρ : ℝ} {w : ι → Fin 2 → ℝ} {N n : ℕ}
    {pos : ℕ → Option ι} (h : PosList s z w N pos) (hn : 0 < n) {p : ℕ → Prop}
    [DecidablePred p]
    (hp : ∀ c < N, p c → ∃ y, pos c = some y ∧ threshold s n ρ z w < entrySize (w y)) :
    #{c ∈ range N | p c} < n := by
  classical
  refine Nat.lt_of_le_of_lt ?_ (card_candidates_lt (s := s) (ρ := ρ) (z := z) (w := w) hn)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨y₀⟩⟩
  · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c hc hpc => ?_)).trans_le
      (Nat.zero_le _)
    obtain ⟨y, -, -⟩ := hp c (mem_range.mp hc) hpc
    exact hι.false y
  have spec {c : ℕ} (hc : c ∈ ({c ∈ range N | p c} : Finset ℕ)) :
      ∃ y, pos c = some y ∧ threshold s n ρ z w < entrySize (w y) :=
    hp c (mem_range.mp (mem_filter.mp hc).1) (mem_filter.mp hc).2
  refine card_le_card_of_injOn (fun c => (pos c).getD y₀) (fun c hc => ?_) fun c hc c' hc' he => ?_
  · obtain ⟨y, hy, hsize⟩ := spec hc
    simp only [hy, Option.getD_some]
    exact mem_filter.mpr ⟨h.mem c (mem_range.mp (mem_filter.mp hc).1) y hy, hsize⟩
  · obtain ⟨y, hy, -⟩ := spec hc
    obtain ⟨y', hy', -⟩ := spec hc'
    simp only [hy, hy', Option.getD_some] at he
    subst he
    exact h.inj c (mem_range.mp (mem_filter.mp hc).1) c' (mem_range.mp (mem_filter.mp hc').1) y
      hy hy'

/-- **Ordinals past the number of candidates name none.** -/
theorem nthCand_eq_none_of_card_le {N : ℕ} {p : ℕ → Prop} [DecidablePred p] {o : ℕ}
    (h : #{c ∈ range N | p c} ≤ o) : nthCand N p o = none := by
  classical
  unfold nthCand
  refine List.getElem?_eq_none (le_of_eq_of_le ?_ h)
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext c
  simp

namespace CandidateRow

variable {s : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (n : ℕ → ℕ)

/-- **A group's list has no position at an ordinal of at least its capacity**, when the tests of
that group and of the earlier ones keep only candidates above the threshold. -/
theorem pos_succ_eq_none_of_le {K : ℕ → ℕ} {ρ R : ℕ → ℝ} (hn : ∀ j, 0 < n j)
    (hR : ∀ j, 0 ≤ R j) {j : ℕ} (ht : ∀ i ≤ j, X.Tests n K ρ R i) {o : ℕ} (ho : n j ≤ o) :
    X.pos n (j + 1) o = none := by
  classical
  have hlist := posList_reps (X.posList hn hR j fun i hi => ht i hi.le)
  have hcard := hlist.card_filter_lt (hn j) (p := fun c => X.keep j c = true)
    fun c hc hk => (ht j le_rfl).sound c hc hk
  rw [pos_succ, nthCand_eq_none_of_card_le (hcard.le.trans ho), Option.bind_none]

/-- **Without endpoints, no positions**: a row none of whose terms has an endpoint has no
position in any group's list. -/
theorem pos_eq_none_of_term (h : ∀ j e, X.term j e = none) (j o : ℕ) : X.pos n j o = none := by
  induction j generalizing o with
  | zero => rfl
  | succ j ih =>
    have hc (c : ℕ) : candPos (oldLen n j) (X.pos n j) (X.term j) c = none := by
      unfold candPos
      split_ifs
      · exact ih c
      · exact h j _
    simp only [CandidateRow.pos, hc, ite_self]
    cases nthCand _ _ o <;> rfl

end CandidateRow

end Cslib.RowCompression
