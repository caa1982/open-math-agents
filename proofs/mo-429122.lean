import OMAStatements.S_mo_429122
import Mathlib

open OMA.S_mo_429122

theorem OMA.solution : type_of% @OMA.S_mo_429122.main := by
  intro f hs hd
  have hdiff : Differentiable ℝ f := fun x =>
    differentiableAt_of_deriv_ne_zero (hd x).ne'
  exact ⟨(strictMono_of_deriv_pos hd).injective, hs⟩
