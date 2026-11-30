import OMAStatements.S_mo_412635
import Mathlib

open OMA.S_mo_412635

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨fun x y => ⟨fun t => x + (y - x) * t, by simp, by simp, fun t => ?_⟩, fun ρ h x => ?_⟩
  · simpa using ((hasDerivAt_id t).const_mul (y - x)).const_add x
  · exact is_const_of_deriv_eq_zero (fun t => (h x t).differentiableAt)
      (fun t => (h x t).deriv) 1 0
