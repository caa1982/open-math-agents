import OMAStatements.S_mo_262946
import Mathlib

open OMA.S_mo_262946

theorem OMA.solution : type_of% @OMA.S_mo_262946.main := by
  rintro ⟨D, h0, hmul, heps⟩
  have h := hmul DualNumber.eps DualNumber.eps
  rw [DualNumber.eps_mul_eps, h0, heps, mul_one] at h
  have h2 := congrArg TrivSqZeroExt.snd h
  norm_num at h2
