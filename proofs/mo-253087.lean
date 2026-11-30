import OMAStatements.S_mo_253087
import Mathlib

open OMA.S_mo_253087

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have d1 : ∀ c : ℝ, deriv (fun s => Real.sin s * c) = fun u => Real.cos u * c :=
    fun c => funext fun u => ((Real.hasDerivAt_sin u).mul_const c).deriv
  have d2 : ∀ c : ℝ, deriv (fun s => Real.cos s * c) = fun u => -Real.sin u * c :=
    fun c => funext fun u => ((Real.hasDerivAt_cos u).mul_const c).deriv
  refine ⟨?_, by simp, by simp, ?_, ?_, ?_⟩
  · have h1 := Real.sin_sq_add_cos_sq t
    have h2 := Real.sin_sq_add_cos_sq θ
    linear_combination (Real.sin t) ^ 2 * h2 + h1
  · rw [d1, d2]; ring
  · rw [d1, d2]; ring
  · rw [show (fun u => deriv Real.cos u) = fun u => -Real.sin u from
      funext fun u => (Real.hasDerivAt_cos u).deriv]
    exact (Real.hasDerivAt_sin t).neg.deriv
