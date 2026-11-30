import OMAStatements.S_mo_226014
import Mathlib

open OMA.S_mo_226014

theorem OMA.solution : type_of% @OMA.S_mo_226014.main := by
  intro n z c
  calc (n:ℝ) = ∑ j ∈ Finset.Icc 1 n, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj.1
  have h1 : 1 ≤ Real.sqrt ((n:ℝ)/j) := by
    rw [Real.one_le_sqrt]
    exact (one_le_div hj0).mpr (by exact_mod_cast hj.2)
  have h2 := Real.one_le_cosh (z * Real.log ((n : ℝ)/(j : ℝ)) - c)
  nlinarith
