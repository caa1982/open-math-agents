import OMAStatements.S_mse_209470
import Mathlib

open OMA.S_mse_209470

theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  by_contra hlt
  push Not at hlt
  have hab := abc (x ^ n) (y ^ n) (z ^ n) (by positivity) (by positivity) (Nat.Coprime.pow n n hc) h
  have hrad : rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
    unfold rad
    rw [← mul_pow, ← mul_pow, Nat.primeFactors_pow _ hn.ne']
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have hxz : x < z := by
    have hp : 0 < y ^ n := by positivity
    have : x ^ n < z ^ n := by omega
    exact lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) this
  have hyz : y < z := by
    have hp : 0 < x ^ n := by positivity
    have : y ^ n < z ^ n := by omega
    exact lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) this
  have hz2 : 2 ≤ z := by omega
  have hxyz : x * y * z ≤ z ^ 3 := by
    calc x * y * z ≤ z * z * z := Nat.mul_le_mul (Nat.mul_le_mul hxz.le hyz.le) le_rfl
      _ = z ^ 3 := by ring
  have hup : z ^ n ≤ K * z ^ 6 := by
    calc z ^ n ≤ K * rad (x ^ n * y ^ n * z ^ n) ^ 2 := hab
      _ ≤ K * (z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (hrad.trans hxyz) 2)
      _ = K * z ^ 6 := by ring
  have hlow : 2 ^ K * z ^ 6 ≤ z ^ n := by
    calc 2 ^ K * z ^ 6 ≤ z ^ K * z ^ 6 := Nat.mul_le_mul (Nat.pow_le_pow_left hz2 K) le_rfl
      _ = z ^ (K + 6) := by ring
      _ ≤ z ^ n := Nat.pow_le_pow_right (by omega) hlt
  have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
  have h6 : 0 < z ^ 6 := by positivity
  have : K * z ^ 6 < 2 ^ K * z ^ 6 := Nat.mul_lt_mul_of_pos_right hK2 h6
  omega
