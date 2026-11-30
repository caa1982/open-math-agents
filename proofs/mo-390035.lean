import OMAStatements.S_mo_390035
import Mathlib

open OMA.S_mo_390035

theorem OMA.solution : type_of% @OMA.S_mo_390035.main := by
  intro y hy
  refine ⟨by field_simp, by field_simp, fun h => ?_⟩
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have : (0:ℝ) < y^2 := by positivity
  nlinarith
