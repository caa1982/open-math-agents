import OMAStatements.S_mo_417118
import Mathlib

open OMA.S_mo_417118

theorem OMA.solution : type_of% @OMA.S_mo_417118.main := by
  have hs1 : (10954158/10000000 : ℝ) < Real.sqrt (6/5) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt (6/5) < (10958103/10000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith
