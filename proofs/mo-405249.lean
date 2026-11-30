import OMAStatements.S_mo_405249
import Mathlib

open OMA.S_mo_405249

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have := (((hasDerivAt_id t).const_mul c).const_sub x).pow 2
    exact this.congr_deriv (by simp; ring)
  · have := ((hasDerivAt_id x).sub_const (c * t)).pow 2
    exact this.congr_deriv (by simp)
