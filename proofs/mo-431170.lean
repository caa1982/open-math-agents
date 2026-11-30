import OMAStatements.S_mo_431170
import Mathlib

open OMA.S_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (c : ℤ) := by
      rw [← h]
      exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left a b)) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right a b)) _)
    exact Int.natCast_dvd_natCast.1 h1
  · rintro ⟨k, hk⟩
    refine ⟨Nat.gcdA a b * k, Nat.gcdB a b * k, ?_⟩
    rw [hk]
    push_cast
    rw [Nat.gcd_eq_gcd_ab]
    ring
