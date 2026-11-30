import OMAStatements.S_mo_510869
import Mathlib

open OMA.S_mo_510869

/-- Witness x = -2, y = 2, z = -1: then x^3 + y^3 = 0 = z^3 + 1 and x*y*z = 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-2, 2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  · rintro ⟨r, hr⟩
    have h : r * r = 2 := hr.symm
    have hq : Irrational (Real.sqrt 2) := irrational_sqrt_two
    apply hq
    refine ⟨|r|, ?_⟩
    have : ((|r| : ℚ) : ℝ) ^ 2 = 2 := by
      have : ((r : ℝ)) * r = 2 := by exact_mod_cast h
      push_cast; rw [sq_abs]; nlinarith
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ ((|r| : ℚ) : ℝ)), this]
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
