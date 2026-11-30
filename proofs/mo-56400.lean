import OMAStatements.S_mo_56400
import Mathlib

open OMA.S_mo_56400

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  have hL : (0:ℝ) < C + 1 := by linarith
  have hs := Real.sqrt_pos.2 hL
  have hd : C / (C + 1) < 1 := (div_lt_one hL).2 (by linarith)
  refine ⟨C + 1, hL, by simp, ?_⟩
  nlinarith
