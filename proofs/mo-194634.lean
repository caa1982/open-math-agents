import OMAStatements.S_mo_194634
import Mathlib

open OMA.S_mo_194634

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  have := (h.neg.exp).const_mul c
  exact this.congr_deriv (by simp only [Pi.neg_apply]; ring)
