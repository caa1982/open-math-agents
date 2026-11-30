import OMAStatements.S_mo_360350
import Mathlib

open OMA.S_mo_360350

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  refine ⟨LinearMap.single A (fun _ : Fin (k + 1) => A) 0, LinearMap.proj 0, ?_⟩
  ext
  simp
