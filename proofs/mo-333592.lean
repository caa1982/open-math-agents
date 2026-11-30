import OMAStatements.S_mo_333592
import Mathlib

open OMA.S_mo_333592

theorem OMA.solution : type_of% @OMA.S_mo_333592.main := by
  intro a b ha hb
  refine ⟨fun x hx => ?_, ⟨1, by simp, by simp⟩, ?_⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  · rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < a + b), div_lt_one (by linarith)]
    rw [abs_lt]; constructor <;> linarith
