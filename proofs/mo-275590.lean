import OMAStatements.S_mo_275590
import Mathlib

open OMA.S_mo_275590

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro x y
    constructor
    · exact ((hasDerivAt_pow 2 x).add_const (y^2)).congr_deriv (by norm_num)
    · exact ((hasDerivAt_pow 2 y).const_add (x^2)).congr_deriv (by norm_num)
  · intro x y r hr h
    by_contra hc
    push_neg at hc
    have hx : x = 0 := by linarith [hc.1]
    have hy : y = 0 := by linarith [hc.2]
    subst hx hy
    have : r ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
