import OMAStatements.S_mo_296403
import Mathlib

open OMA.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p h0 h1
  have hm : 0 ≤ min p (1 - p) := le_min h0 (by linarith)
  refine ⟨fun c => ?_, ?_⟩
  · have ha : 1 ≤ |1 - c| + |c| := by
      calc (1 : ℝ) = |(1 - c) + c| := by norm_num
        _ ≤ |1 - c| + |c| := abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (abs_nonneg (1 - c)),
      mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (abs_nonneg c),
      mul_nonneg hm (sub_nonneg.2 ha)]
  · rcases le_total p (1 - p) with h | h
    · exact ⟨0, by simp [min_eq_left h]⟩
    · exact ⟨1, by simp [min_eq_right h]⟩
