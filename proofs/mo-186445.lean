import OMAStatements.S_mo_186445
import Mathlib

open OMA.S_mo_186445

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have hi : ∀ i : Fin 3, J i i < 0 := by
    intro i
    have := h (Pi.single i 1) (by simp)
    simp [Pi.single_apply] at this
    linarith
  simp only [Fin.sum_univ_three]
  linarith [hi 0, hi 1, hi 2]
