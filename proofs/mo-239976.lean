import OMAStatements.S_mo_239976
import Mathlib

open OMA.S_mo_239976

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro a b h
  by_cases hb : b = 0
  · subst hb
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    have e : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two.ne_rat _ e
