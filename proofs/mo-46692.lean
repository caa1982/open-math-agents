import OMAStatements.S_mo_46692
import Mathlib

open OMA.S_mo_46692

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have d1 : ∀ z, deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z = z := fun z =>
    (((hasDerivAt_pow 2 z).add_const (y ^ 2)).div_const 2).deriv.trans (by simp)
  have d2 : ∀ z, deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z = z := fun z =>
    (((hasDerivAt_pow 2 z).const_add (x ^ 2)).div_const 2).deriv.trans (by simp)
  refine ⟨d1 x, d2 y, ?_, ?_⟩
  · simp_rw [d1]; simp
  · simp_rw [d2]; simp
