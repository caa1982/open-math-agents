import OMAStatements.S_oeis_a110668
import Mathlib

open OMA.S_oeis_a110668
open PowerSeries

noncomputable def Gm (m : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (arr m n : ℚ)

theorem arr_zero (m : ℕ) : arr m 0 = 0 := by
  cases m <;> simp [arr, a0]

theorem step (m : ℕ) : Gm (m + 1) * (1 - X) = Gm m := by
  ext n
  rw [mul_sub, mul_one]
  rcases n with _ | n
  · simp [Gm, arr_zero]
  · rw [map_sub, coeff_succ_mul_X]
    simp only [Gm, coeff_mk, arr]
    push_cast
    ring

theorem base : Gm 0 * (X ^ 2 - X + 1) ^ 2 = X * (1 - 2 * X) := by
  have hq : ∀ F : PowerSeries ℚ, F * (X ^ 2 - X + 1) ^ 2 =
      F * X ^ 4 - C (2 : ℚ) * (F * X ^ 3) + C (3 : ℚ) * (F * X ^ 2) - C (2 : ℚ) * (F * X ^ 1) + F := by
    intro F; simp only [map_ofNat]; ring
  have hr : (X * (1 - 2 * X) : PowerSeries ℚ) = X ^ 1 - C (2 : ℚ) * X ^ 2 := by
    simp only [map_ofNat]; ring
  rw [hq, hr]
  ext n
  simp only [Gm, map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_X_pow]
  by_cases hn : n < 4
  · interval_cases n <;> simp [arr, a0, per]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [show m + 4 - 3 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 1 = m + 3 by omega, show m + 4 - 4 = m by omega, show 3 ≤ m + 4 by omega,
      show 2 ≤ m + 4 by omega, show 1 ≤ m + 4 by omega, show 4 ≤ m + 4 by omega, if_true,
      show m + 4 ≠ 1 by omega, if_false, arr, a0]
    have h6 : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5)
      with h | h | h | h | h | h <;> simp [per, Nat.add_mod, h] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a110668.main := by
  have e : G = Gm 3 := rfl
  have h0 : Gm 0 = Gm 3 * (1 - X) ^ 3 := by
    rw [← step 0, ← step 1, ← step 2]; ring
  have : G * ((X ^ 2 - X + 1) ^ 2 * (X - 1) ^ 3) = - (Gm 0 * (X ^ 2 - X + 1) ^ 2) := by
    rw [e, h0]; ring
  rw [this, base]; ring
