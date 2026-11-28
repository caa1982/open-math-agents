import OMAStatements.S_oeis_a051222
import Mathlib

open OMA.S_oeis_a051222

theorem q4mod (q : ℕ) (h2 : q % 2 = 1) (h3 : q % 3 ≠ 0) : q ^ 4 % 24 = 1 := by
  rw [Nat.pow_mod]
  have h : q % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have e2 : q % 24 % 2 = 1 := by omega
  have e3 : q % 24 % 3 ≠ 0 := by omega
  generalize q % 24 = t at h e2 e3 ⊢
  interval_cases t <;> simp_all

theorem odd3 (r : ℕ) (hr : r.Prime) (h : 3 < r) : r % 2 = 1 ∧ r % 3 ≠ 0 := by
  constructor
  · by_contra h0
    rcases hr.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  · intro h0
    rcases hr.eq_one_or_self_of_dvd 3 (by omega) with h' | h' <;> omega

theorem rhs4 : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 5 ≤ q →
    2 ∣ (p + q ^ 4) → Nat.Prime ((p + q ^ 4) / 2) → p % 12 = 1 := by
  intro p q hp hq hq5 hd hr
  obtain ⟨a2, a3⟩ := odd3 q hq (by omega)
  have hQ := q4mod q a2 a3
  have hQ5 : 625 ≤ q ^ 4 := by
    calc 625 = 5 ^ 4 := by norm_num
      _ ≤ q ^ 4 := Nat.pow_le_pow_left hq5 4
  generalize q ^ 4 = Q at hQ hQ5 hd hr
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.mul_div_cancel_left _ (by norm_num)] at hr
  obtain ⟨r2, r3⟩ := odd3 _ hr (by omega)
  have hp2 := hp.two_le
  by_contra hne
  have hk12 : k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 := by omega
  have : p % 3 = 0 := by
    rcases hk12 with h | h | h | h <;> omega
  rcases hp.eq_one_or_self_of_dvd 3 (by omega) with h' | h' <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051222.main) := by
  intro h
  have h4 := (h 4).2 rhs4
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four] at h4
  revert h4
  norm_num
