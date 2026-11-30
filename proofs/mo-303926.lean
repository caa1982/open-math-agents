import OMAStatements.S_mo_303926
import Mathlib

open OMA.S_mo_303926

theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · have := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    have e : a * -Real.sin t + b * Real.cos t = fp a b t := by unfold fp; ring
    rw [e] at this; exact this
  · have := ((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)
    have e : -a * Real.cos t + b * -Real.sin t = -f a b t := by unfold f; ring
    rw [e] at this; exact this
  · simp only [f, fp]
    linear_combination (-(a ^ 2 + b ^ 2)) * Real.sin_sq_add_cos_sq t
