import OMAStatements.S_mo_313235
import Mathlib

open OMA.S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L h1 h2
  have hL : 0 < L := by linarith [Real.pi_pos]
  have a : Real.pi / L < 1 := (div_lt_one hL).2 h1
  have b : 0 < Real.pi / L := div_pos Real.pi_pos hL
  refine ⟨by nlinarith, fun n hn => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have c : 1 ≤ (n : ℝ) * Real.pi / L := by
    rw [le_div_iff₀ hL]
    nlinarith [Real.pi_pos]
  nlinarith
