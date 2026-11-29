import OMAStatements.S_oeis_a121177
import Mathlib

open OMA.S_oeis_a121177

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold a m
  have h1 : (-1 : ℚ) ^ (2 * (k + 1)) = 1 := by rw [pow_mul]; norm_num
  have h2 : (2 * (k + 1)) / 2 = k + 1 := by omega
  have h3 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
  rw [h1, h2, h3, zpow_natCast, pow_succ]
  ring
