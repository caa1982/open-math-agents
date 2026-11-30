import OMAStatements.S_mo_339745
import Mathlib

open OMA.S_mo_339745

theorem OMA.solution : type_of% @OMA.S_mo_339745.main := by
  intro x y h
  have hp : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
  have hs := Real.sq_sqrt hp.le
  have hz : 0 < Real.sqrt (1 - x ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hp
  refine ⟨Real.sqrt (1 - x ^ 2 - y ^ 2), hz, by linarith, by rw [neg_sq]; linarith, by linarith⟩
