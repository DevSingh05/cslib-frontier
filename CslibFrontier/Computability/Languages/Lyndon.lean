/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.Language
public import Mathlib.Data.List.Rotate
public import CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger

/-!
# Lyndon's theorems on commuting words, conjugates, and primitive words

This module formalizes the results on commuting words in [Mateescu and Salomaa,
Section 2.2][MateescuSalomaa1997Intro], often called Lyndon's theorems:

* **Theorem 2.1**: if `xy = yz` with `x ≠ ε`, then `x = uv`, `y = (uv)ᵏu`, and `z = vu`.
* **Theorem 2.2**: if `xy = yx`, then `x` and `y` are powers of a common word.
* **Theorem 2.3**: a nonempty word `w` has `|w|` distinct conjugates iff it is primitive.

From Section 2.3 it proves the "only if" half of **Theorem 2.5**: if `w = uⁱ` with `i ≥ 2`,
then `w*` is not star-free, because it is not noncounting (Lemma 2.2).

Powers are written `(List.replicate k u).flatten`. The conjugates of `w` are its rotations
`w.rotate k` for `k < |w|`.

## Main definitions

* `Cslib.Language.IsPrimitive`: `w` is not a proper power `uᵏ` with `k ≥ 2`.
* `Cslib.Language.conjugates`: the finite set of rotations of `w`.

## Main results

* `Cslib.Language.exists_of_append_eq_append`: Theorem 2.1.
* `Cslib.Language.exists_pow_of_append_comm`: Theorem 2.2.
* `Cslib.Language.isPrimitive_iff_card_conjugates`: Theorem 2.3.
* `Cslib.Language.not_isStarFree_kstar_of_pow`, `Cslib.Language.isPrimitive_of_isStarFree_kstar`:
  the "only if" half of Theorem 2.5.

## References

* [A. Mateescu and A. Salomaa, *Formal Languages: an Introduction and a Synopsis*, Handbook of
  Formal Languages, Vol. 1, Ch. 1][MateescuSalomaa1997Intro]
-/

@[expose] public section

open scoped Computability

namespace Cslib.Language

variable {α : Type*}

/-- `k` copies of `u`. -/
private abbrev pw (k : ℕ) (u : List α) : List α := (List.replicate k u).flatten

private theorem pw_succ (k : ℕ) (u : List α) : pw (k + 1) u = u ++ pw k u := by
  simp [pw, List.replicate_succ]

private theorem pw_add (i j : ℕ) (u : List α) : pw (i + j) u = pw i u ++ pw j u := by
  simp only [pw, List.replicate_add, List.flatten_append]

private theorem length_pw (k : ℕ) (u : List α) : (pw k u).length = k * u.length := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- **Theorem 2.1** [MateescuSalomaa1997Intro]: if `xy = yz` and `x ≠ ε`, then there are words
`u`, `v` and `k ≥ 0` with `x = uv`, `y = (uv)ᵏu`, and `z = vu`. -/
theorem exists_of_append_eq_append {x y z : List α} (hx : x ≠ []) (h : x ++ y = y ++ z) :
    ∃ u v : List α, ∃ k : ℕ, x = u ++ v ∧ y = (List.replicate k (u ++ v)).flatten ++ u ∧
      z = v ++ u := by
  induction hn : y.length using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases List.append_eq_append_iff.mp h with ⟨a, hy, hy'⟩ | ⟨c, hxc, hz⟩
    · -- `y = x a = a z`, so `x a = a z` with `|a| < |y|`.
      have ha : x ++ a = a ++ z := hy.symm.trans hy'
      have hlt : a.length < n := by
        rw [← hn, hy, List.length_append]
        have := List.length_pos_iff.mpr hx
        omega
      obtain ⟨u, v, k, rfl, rfl, rfl⟩ := ih _ hlt ha rfl
      refine ⟨u, v, k + 1, rfl, ?_, rfl⟩
      rw [hy]
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    · exact ⟨y, c, 0, hxc, by simp, hz⟩

/-- **Theorem 2.2** [MateescuSalomaa1997Intro]: if `xy = yx`, then `x` and `y` are powers of
a common word. -/
theorem exists_pow_of_append_comm {x y : List α} (h : x ++ y = y ++ x) :
    ∃ w : List α, ∃ i j : ℕ, x = (List.replicate i w).flatten ∧
      y = (List.replicate j w).flatten := by
  induction hn : x.length + y.length using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    rcases eq_or_ne x [] with rfl | hx
    · exact ⟨y, 0, 1, by simp, by simp⟩
    rcases eq_or_ne y [] with rfl | hy
    · exact ⟨x, 1, 0, by simp, by simp⟩
    rcases List.append_eq_append_iff.mp h with ⟨a, hya, hya'⟩ | ⟨c, hxc, hxc'⟩
    · have ha : x ++ a = a ++ x := hya.symm.trans hya'
      have hlt : x.length + a.length < n := by
        rw [← hn, hya, List.length_append]
        have := List.length_pos_iff.mpr hx
        omega
      obtain ⟨w, i, j, rfl, rfl⟩ := ih _ hlt ha rfl
      refine ⟨w, i, i + j, rfl, ?_⟩
      rw [hya]
      exact (pw_add i j w).symm
    · have hc : c ++ y = y ++ c := hxc'.symm.trans hxc
      have hlt : c.length + y.length < n := by
        rw [← hn, hxc, List.length_append]
        have := List.length_pos_iff.mpr hy
        omega
      obtain ⟨w, i, j, rfl, rfl⟩ := ih _ hlt hc rfl
      refine ⟨w, j + i, j, ?_, rfl⟩
      rw [hxc]
      exact (pw_add j i w).symm

/-- A word is **primitive** if it is not a proper power `uᵏ` with `k ≥ 2`. -/
def IsPrimitive (w : List α) : Prop :=
  ∀ (u : List α) (k : ℕ), w = (List.replicate k u).flatten → k ≤ 1

open Classical in
/-- The conjugates of `w`: its rotations `w.rotate k` for `k < |w|`. -/
noncomputable def conjugates (w : List α) : Finset (List α) :=
  (Finset.range w.length).image w.rotate

theorem card_conjugates_le (w : List α) : (conjugates w).card ≤ w.length := by
  classical
  unfold conjugates
  convert Finset.card_image_le
  simp

private theorem rotate_sub_eq_self {w : List α} {i j : ℕ} (hij : i < j) (hj : j < w.length)
    (h : w.rotate i = w.rotate j) : w.rotate (j - i) = w := by
  have h' := congrArg (fun l => l.rotate (w.length - i)) h
  simp only [List.rotate_rotate] at h'
  rw [show i + (w.length - i) = w.length by omega, List.rotate_length,
    show j + (w.length - i) = (j - i) + w.length by omega, ← List.rotate_rotate] at h'
  have e := List.rotate_length (w.rotate (j - i))
  rw [List.length_rotate] at e
  rw [e] at h'
  exact h'.symm

/-- **Theorem 2.3** [MateescuSalomaa1997Intro]: a nonempty word `w` has exactly `|w|`
different conjugates iff `w` is primitive. -/
theorem isPrimitive_iff_card_conjugates {w : List α} (hw : w ≠ []) :
    IsPrimitive w ↔ (conjugates w).card = w.length := by
  classical
  have hn := List.length_pos_iff.mpr hw
  constructor
  · intro hprim
    unfold conjugates
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    -- Reduce to `w.rotate d = w` with `0 < d < |w|`.
    obtain ⟨d, hd0, hdn, hd⟩ : ∃ d, 0 < d ∧ d < w.length ∧ w.rotate d = w := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨j - i, by omega, by omega, rotate_sub_eq_self hlt hj hij⟩
      · exact ⟨i - j, by omega, by omega, rotate_sub_eq_self hlt hi hij.symm⟩
    rw [List.rotate_eq_drop_append_take hdn.le] at hd
    have hcomm : w.take d ++ w.drop d = w.drop d ++ w.take d := by
      rw [List.take_append_drop]; exact hd.symm
    obtain ⟨t, a, b, ha, hb⟩ := exists_pow_of_append_comm hcomm
    have hta : w.take d ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    have htb : w.drop d ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    have ha1 : 1 ≤ a := by
      rcases a with _ | a
      · rw [List.replicate_zero, List.flatten_nil] at ha; exact absurd ha hta
      · omega
    have hb1 : 1 ≤ b := by
      rcases b with _ | b
      · rw [List.replicate_zero, List.flatten_nil] at hb; exact absurd hb htb
      · omega
    have := hprim t (a + b) (by
      rw [← List.take_append_drop d w, ha, hb]
      exact (pw_add a b t).symm)
    omega
  · intro hcard u k hwk
    by_contra hk
    push Not at hk
    have hu : u ≠ [] := by
      rintro rfl
      exact hw (hwk.trans (by simp))
    have hlen : w.length = k * u.length := by rw [hwk]; exact length_pw k u
    have hupos := List.length_pos_iff.mpr hu
    have hm : u.length < w.length := by
      rw [hlen]
      nlinarith
    -- Rotating by `|u|` fixes `w`.
    have hrot : w.rotate u.length = w := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hwk]
      change (pw (k' + 1) u).rotate u.length = pw (k' + 1) u
      rw [pw_succ, List.rotate_append_length_eq, ← pw_succ]
      simp only [pw, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    have hsub : conjugates w ⊆ ((Finset.range w.length).erase u.length).image w.rotate := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      by_cases hiu : i = u.length
      · refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_range]; omega
        · rw [hiu, hrot, List.rotate_zero]
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hiu, hi⟩, rfl⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range] at this
    omega

/-! ### Powers of an imprimitive word are not star-free -/

/-- The language `w* = {wⁿ | n ≥ 0}` written with Mathlib's Kleene star of `{w}`. -/
theorem mem_kstar_singleton_iff {w v : List α} :
    v ∈ ({w} : _root_.Language α)∗ ↔ ∃ n, v = (List.replicate n w).flatten := by
  rw [_root_.Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.length, by rw [List.eq_replicate_iff.mpr ⟨rfl, fun y hy => hS y hy⟩]; simp⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n w, rfl, fun y hy => List.eq_of_mem_replicate hy⟩

private theorem pw_mul (r i : ℕ) (u : List α) : pw (r * i) u = pw r (pw i u) := by
  induction r with
  | zero => simp [pw]
  | succ r ih => rw [Nat.succ_mul, pw_add, ih]; simp [pw, List.replicate_succ']

private theorem pw_mem_kstar_iff {u : List α} (hu : u ≠ []) {i m : ℕ} :
    pw m u ∈ ({pw i u} : _root_.Language α)∗ ↔ ∃ r, m = r * i := by
  rw [mem_kstar_singleton_iff]
  have hupos := List.length_pos_iff.mpr hu
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have := congrArg List.length hr
    have hflat : ((List.replicate r (pw i u)).flatten).length = r * (i * u.length) := by
      rw [← length_pw i u]; exact length_pw r (pw i u)
    rw [length_pw, hflat, ← Nat.mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_right hupos this
  · rintro ⟨r, rfl⟩
    exact ⟨r, pw_mul r i u⟩

/-- **Theorem 2.5, "only if" half** [MateescuSalomaa1997Intro]: if `w = uⁱ` with `u ≠ ε` and
`i ≥ 2`, then `w*` is not star-free (it is not noncounting, Lemma 2.2). -/
theorem not_isStarFree_kstar_of_pow {u : List α} (hu : u ≠ []) {i : ℕ} (hi : 2 ≤ i) :
    ¬ IsStarFree ({(List.replicate i u).flatten} : _root_.Language α)∗ := by
  intro hsf
  obtain ⟨n, hn⟩ := hsf.exists_isAperiodicOfIndex
  -- Choose `j` with `i ∣ j + n`; then `u^(j+n) ∈ w*` but `u^(j+n+1) ∉ w*`.
  set j := i - n % i with hj
  have hdiv : ∃ r, j + n = r * i := by
    refine ⟨n / i + 1, ?_⟩
    have := Nat.mod_lt n (by omega : 0 < i)
    have := Nat.div_add_mod n i
    rw [hj, Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / i) i]
    generalize i * (n / i) = t at *
    omega
  have key := hn (pw j u) u []
  simp only [List.append_nil] at key
  rw [← pw_add, ← pw_add] at key
  change pw (j + n) u ∈ _ ↔ pw (j + (n + 1)) u ∈ _ at key
  rw [pw_mem_kstar_iff hu, pw_mem_kstar_iff hu] at key
  obtain ⟨r, hr⟩ := key.mp hdiv
  obtain ⟨r', hr'⟩ := hdiv
  have : r * i = r' * i + 1 := by omega
  have h1 : i ∣ 1 := by
    refine (Nat.dvd_add_right (Dvd.intro_left r' rfl)).mp ?_
    rw [← this]
    exact Dvd.intro_left r rfl
  have := Nat.le_of_dvd one_pos h1
  omega

/-- **Theorem 2.5, "only if" half**, stated with `IsPrimitive`: for `w ≠ ε`, if `w*` is
star-free then `w` is primitive. -/
theorem isPrimitive_of_isStarFree_kstar {w : List α} (hw : w ≠ [])
    (h : IsStarFree ({w} : _root_.Language α)∗) : IsPrimitive w := by
  intro u k hwk
  by_contra hk
  push Not at hk
  have hu : u ≠ [] := by
    rintro rfl
    exact hw (hwk.trans (by simp))
  exact not_isStarFree_kstar_of_pow hu hk (hwk ▸ h)

end Cslib.Language
