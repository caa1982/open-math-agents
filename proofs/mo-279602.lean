import OMAStatements.S_mo_279602
import Mathlib

open OMA.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    calc ‖S N z‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl fun n _ => by
          rw [Complex.norm_cpow_of_ne_zero hz0]; simp [hz]
      _ = N := by simp
  · simp [S, Complex.one_cpow]
