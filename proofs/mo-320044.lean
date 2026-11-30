import OMAStatements.S_mo_320044
import Mathlib

open OMA.S_mo_320044

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [integral_id]
    field_simp
    ring
  · rw [integral_pow]
    field_simp
    ring
