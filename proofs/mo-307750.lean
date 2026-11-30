import OMAStatements.S_mo_307750
import Mathlib

open OMA.S_mo_307750

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  have d1 : ∀ z, deriv (fun x : ℝ => (x + y - 1) ^ 2) z = 2 * (z + y - 1) := fun z =>
    ((((hasDerivAt_id' z).add_const y).sub_const 1).pow 2).deriv.trans (by simp)
  refine ⟨by ring, ?_, by rw [deriv_const']; exact deriv_const _ _⟩
  rw [show deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun z => 2 * (z + y - 1) from funext d1]
  exact ((((hasDerivAt_id' (1 - y)).add_const y).sub_const 1).const_mul 2).deriv.trans (by simp)
