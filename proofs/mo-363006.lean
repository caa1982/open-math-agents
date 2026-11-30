import OMAStatements.S_mo_363006
import Mathlib

open OMA.S_mo_363006

theorem OMA.solution : type_of% @OMA.S_mo_363006.main := by
  refine ⟨?_, fun _ _ => by ring, ⟨1, 0, Or.inl one_ne_zero, by ring⟩⟩
  intro x₁ x₂ y₁ y₂ v₁ v₂ w₁ w₂
  have L : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  have := ((L x₁ v₁).mul (L y₂ w₂)).sub ((L x₂ v₂).mul (L y₁ w₁))
  exact this.congr_deriv (by ring)
