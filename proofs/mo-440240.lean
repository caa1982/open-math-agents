import OMAStatements.S_mo_440240
import Mathlib

open OMA.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf2 hg hg2
  have := (hf.mul hg2).sub (hg.mul hf2)
  rw [hg.deriv, hf.deriv] at this
  exact this.congr_deriv (by ring)
