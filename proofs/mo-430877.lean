import OMAStatements.S_mo_430877
import Mathlib

open OMA.S_mo_430877

theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  refine ⟨fun t => ⟨by rw [add_comm]; exact Real.sin_sq_add_cos_sq t, Real.hasDerivAt_cos t,
    Real.hasDerivAt_sin t⟩, ?_⟩
  have h : ∀ t, Real.sqrt ((-Real.sin t) ^ 2 + (Real.cos t) ^ 2) = 1 := fun t => by
    rw [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  simp only [h]
  simp
