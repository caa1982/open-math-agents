import OMAStatements.S_mo_440451
import Mathlib

open OMA.S_mo_440451

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨fun a b hab => ?_, fun a => by push_cast; simp⟩
  have h1 : (1:ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    have : (1:ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    exact_mod_cast this
  linarith
