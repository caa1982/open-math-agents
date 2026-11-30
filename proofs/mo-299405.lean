import OMAStatements.S_mo_299405
import Mathlib

open OMA.S_mo_299405

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have h : ∀ y, Real.log (density y) = -Real.log (Real.sqrt (2*Real.pi)) - y^2/2 := by
    intro y
    unfold density
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_div]
  ring
