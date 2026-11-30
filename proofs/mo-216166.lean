import OMAStatements.S_mo_216166
import Mathlib

open OMA.S_mo_216166

theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  intro bracket
  simp only [bracket]
  refine ⟨by simp, ?_, by simp; norm_num⟩
  simp [Polynomial.derivative_X_pow]
  ring
