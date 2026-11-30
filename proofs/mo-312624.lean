import OMAStatements.S_mo_312624
import Mathlib

open OMA.S_mo_312624

theorem OMA.solution : type_of% @OMA.S_mo_312624.main := by
  intro n m A B P Q hPQ hQP hB
  rw [hB, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
