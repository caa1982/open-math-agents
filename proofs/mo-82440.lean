import OMAStatements.S_mo_82440
import Mathlib

open OMA.S_mo_82440

theorem key (n : ℕ) : ((63 : ℤ) * 4 ^ (n + 1)) ^ 3 - ((63 : ℤ) * 4 ^ n) ^ 3 =
    ((63 : ℤ) ^ 2 * 8 ^ n) ^ 2 := by
  have h : ((4 : ℤ) ^ n) ^ 3 = ((8 : ℤ) ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm n 3, mul_comm n 2, pow_mul, pow_mul]; norm_num
  rw [pow_succ]
  linear_combination (63 : ℤ) ^ 4 * h

theorem OMA.solution : type_of% @OMA.S_mo_82440.main := by
  refine ⟨⟨fun n => (63 : ℚ) * 4 ^ n, fun n => ⟨(63 : ℚ) ^ 2 * 8 ^ n, by positivity, ?_⟩⟩,
    ⟨fun n => (63 : ℤ) * 4 ^ n, fun n => ⟨(63 : ℤ) ^ 2 * 8 ^ n, by positivity, key n⟩⟩⟩
  have := congrArg (fun z : ℤ => (z : ℚ)) (key n)
  push_cast at this
  exact this
