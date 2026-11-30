import OMAStatements.S_mo_380524
import Mathlib

open OMA.S_mo_380524

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← sq, ha])
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← sq, hb])
  have key : (a * b) ^ 2 ≠ 1 := by
    intro h2
    apply hab
    calc a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← sq, h2])
      _ = b * a := by rw [mul_inv_rev, ha', hb']
  have hd : orderOf (a * b) ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one (by simpa using h4)
  rcases (Nat.dvd_prime_pow Nat.prime_two).1 hd with ⟨k, hk, hk'⟩
  interval_cases k
  · have h1 : a * b = 1 := orderOf_eq_one_iff.1 (by simpa using hk')
    exact absurd (by rw [h1]; simp) key
  · have h2 : (a * b) ^ 2 = 1 := by
      have := pow_orderOf_eq_one (a * b)
      rwa [hk', pow_one] at this
    exact absurd h2 key
  · simpa using hk'
