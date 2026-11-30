import OMAStatements.S_mo_272185
import Mathlib

open OMA.S_mo_272185
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  have key : (Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U) = Uᴴ * (Yᴴ * Y * U) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
  rw [key, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
