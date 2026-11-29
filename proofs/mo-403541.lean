import OMAStatements.S_mo_403541
import Mathlib

open OMA.S_mo_403541

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl, fun u v hu hv => ?_, ⟨[()], [(), ()], [()], by simp, rfl, rfl, ?_⟩⟩
  · unfold evenWord at *
    rw [List.length_append]
    omega
  · unfold evenWord
    decide
