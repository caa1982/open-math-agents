import OMAStatements.S_mo_428798
import Mathlib

open OMA.S_mo_428798

theorem OMA.solution : type_of% @OMA.S_mo_428798.main := by
  refine ⟨?_, fun i j k hij hik hjk => ?_⟩
  · unfold unitDist
    decide +kernel
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [cross, px, py] at *
