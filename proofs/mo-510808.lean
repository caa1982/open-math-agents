import OMAStatements.S_mo_510808
import Mathlib

open OMA.S_mo_510808

theorem OMA.solution : type_of% @OMA.S_mo_510808.main := by
  intro K _ f p q
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := f
  ext i
  fin_cases i <;>
    simp [cross, grad, hessGrad₂, hessDeriv₂, hess, Pi.single_apply] <;> ring
