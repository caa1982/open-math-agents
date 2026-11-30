import OMAStatements.S_mo_74053
import Mathlib

open OMA.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨fun x y => by unfold D; positivity, fun x y => by unfold D; simp only [dist_comm],
    fun x y => ⟨fun h => ?_, fun h => by subst h; simp [D]⟩, fun x y z => by
      unfold D
      linarith [dist_triangle (x 0) (y 0) (z 0), dist_triangle (x 1) (y 1) (z 1),
        dist_triangle (x 2) (y 2) (z 2), dist_triangle (x 3) (y 3) (z 3)]⟩
  unfold D at h
  have a0 := dist_nonneg (x := x 0) (y := y 0)
  have a1 := dist_nonneg (x := x 1) (y := y 1)
  have a2 := dist_nonneg (x := x 2) (y := y 2)
  have a3 := dist_nonneg (x := x 3) (y := y 3)
  have e0 : x 0 = y 0 := dist_eq_zero.1 (by linarith)
  have e1 : x 1 = y 1 := dist_eq_zero.1 (by linarith)
  have e2 : x 2 = y 2 := dist_eq_zero.1 (by linarith)
  have e3 : x 3 = y 3 := dist_eq_zero.1 (by linarith)
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
