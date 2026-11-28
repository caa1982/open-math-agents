import OMAStatements.S_oeis_a265159
import Mathlib

open OMA.S_oeis_a265159

theorem n0 : A005836 1 = 0 := by
  simp only [A005836]
  exact Nat.nth_zero_of_zero (by simp)

theorem nP (m : ℕ) (h : 2 ∉ Nat.digits 3 m) (c : ℕ)
    (hc : Nat.count (fun m => 2 ∉ Nat.digits 3 m) m = c) :
    Nat.nth (fun m => 2 ∉ Nat.digits 3 m) c = m := by
  rw [← hc]; exact Nat.nth_count h

theorem n1 : A005836 2 = 1 := by
  simp only [A005836]
  exact nP 1 (by norm_num) 1 (by simp [Nat.count_succ])

theorem n3 : A005836 3 = 3 := by
  simp only [A005836]
  exact nP 3 (by norm_num) 2 (by simp [Nat.count_succ])

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a265159.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 1 le_rfl 1 le_rfl
    simp only [A, A055246, show 2 ^ (1 - 1) * (2 * 1 - 1) = 1 by norm_num, n0] at this
    omega
  · have := congrArg (coeff 1) (h 2 (by norm_num))
    have e : (1 - X) * (1 - 3 * X) = (1 : PowerSeries ℤ) - C (4 : ℤ) * X + C (3 : ℤ) * X ^ 2 := by
      simp only [map_ofNat]; ring
    rw [e] at this
    simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_succ_X_mul,
      coeff_mk, mul_sub, coeff_X_pow_mul', coeff_zero_eq_constantCoeff] at this
    simp only [A, A265100, show 2 ^ (1 - 1) * (2 * 2 - 1) = 3 by norm_num, n3, n1] at this
    norm_num at this
    rw [map_ofNat] at this
    norm_num at this
