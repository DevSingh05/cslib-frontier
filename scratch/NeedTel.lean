import Mathlib

theorem need_le_of_calls {α β a b C : ℕ} (need : ℕ → ℕ → ℕ) (Same : ℕ → ℕ → ℕ → Prop)
    (Low : ℕ → ℕ → ℕ → ℕ → Prop)
    (hsame : ∀ {M ℓ ℓ'}, Same M ℓ ℓ' → ℓ < ℓ' ∧ 2 ^ ℓ' ≤ M)
    (hlow : ∀ {M ℓ M' ℓ'}, Low M ℓ M' ℓ' → M' + 2 ^ ℓ ≤ M ∧ 2 ^ ℓ' ≤ M')
    (hneed : ∀ {M ℓ X}, 2 ^ ℓ ≤ M → b ≤ X →
      (∀ ℓ', Same M ℓ ℓ' → a * 2 ^ ℓ' + b + need M ℓ' ≤ X) →
      (∀ M' ℓ', Low M ℓ M' ℓ' → a * 2 ^ ℓ + b + need M' ℓ' ≤ X) → need M ℓ ≤ X)
    (hβ : 2 * a + b ≤ β) (hα : β + a + b ≤ α) (hC : b ≤ C) :
    ∀ M ℓ, 2 ^ ℓ ≤ M → need M ℓ + β * 2 ^ ℓ ≤ α * M + C := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro ℓ
  induction h : M - ℓ using Nat.strong_induction_on generalizing ℓ with
  | _ k ihk =>
  intro hℓ
  have hp : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hβM : β * 2 ^ ℓ ≤ α * M := Nat.mul_le_mul (by omega) hℓ
  have key := hneed (X := α * M + C - β * 2 ^ ℓ) hℓ (by
      have : β * 2 ^ ℓ ≤ α * M := hβM; omega)
    (fun ℓ' hs => by
      obtain ⟨hlt, hq⟩ := hsame hs
      have hlt' : ℓ' < M := lt_of_lt_of_le (Nat.lt_two_pow_self) hq
      have ih := ihk (M - ℓ') (by omega) ℓ' rfl hq
      have h2 : 2 * 2 ^ ℓ ≤ 2 ^ ℓ' := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
      have : a * 2 ^ ℓ' + b + β * 2 ^ ℓ ≤ β * 2 ^ ℓ' := by nlinarith
      omega)
    (fun M' ℓ' hl => by
      obtain ⟨hM', hq⟩ := hlow hl
      have ih := ihM M' (by omega) ℓ' hq
      have : a * 2 ^ ℓ + b + α * M' + β * 2 ^ ℓ ≤ α * M := by nlinarith
      omega)
  omega
