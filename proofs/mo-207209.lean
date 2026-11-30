import OMAStatements.S_mo_207209
import Mathlib

open OMA.S_mo_207209

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨?_, ?_, mul_ne_zero ha (Real.exp_pos _).ne'⟩
  · intro z
    have he := (Real.exp_pos (g z)).ne'
    constructor
    · intro h
      have : (f z - c) * Real.exp (g z) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · exact absurd h1 he
    · intro h
      rw [h]
      ring
  · have h := ((hf.sub_const c).mul hg.exp).const_add c
    refine h.congr_deriv ?_
    rw [hfx]
    ring
