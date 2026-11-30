import OMAStatements.S_mo_263439
import Mathlib

open OMA.S_mo_263439

theorem OMA.solution : type_of% @OMA.S_mo_263439.main := by
  intro A _ S hS
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := fun x : A => x) continuousOn_id
  exact ⟨C, fun x hx n => hC _ (S.pow_mem hx n)⟩
