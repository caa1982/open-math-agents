import OMAStatements.S_mo_426457
import Mathlib

open OMA.S_mo_426457

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  refine ⟨fun x y => x^2 - y^2, by fun_prop, fun x y => ?_, (1/2, 0), (-1/2, 0),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h1 : deriv (fun t : ℝ => t^2 - y^2) = fun t => 2*t := by funext t; simp
  have h2 : deriv (fun t : ℝ => x^2 - t^2) = fun t => -(2*t) := by funext t; simp
  rw [h1, h2]
  simp
