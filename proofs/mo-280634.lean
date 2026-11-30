import OMAStatements.S_mo_280634
import Mathlib

open OMA.S_mo_280634
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [f, derivative_mul, derivative_pow, derivative_sq] <;> ring
