import OMAStatements.S_mo_299754
import Mathlib

open OMA.S_mo_299754

theorem OMA.solution : type_of% @OMA.S_mo_299754.main := by
  intro G X _ _ f Y hf ⟨x, hx⟩
  have h1 : Y 1 = 1 := by
    have := hf 1 x
    rw [one_smul] at this
    have h : (Y 1 - 1) * f x = 0 := by linear_combination -this
    have := (mul_eq_zero.mp h).resolve_right hx
    linear_combination this
  have hmul : ∀ g h, Y (g * h) = Y g * Y h := by
    intro g h
    have e1 := hf (g * h) x
    rw [mul_smul, hf g, hf h] at e1
    have e : (Y (g * h) - Y g * Y h) * f x = 0 := by linear_combination -e1
    have := (mul_eq_zero.mp e).resolve_right hx
    linear_combination this
  refine ⟨h1, hmul, ?_⟩
  intro g hg
  have := hmul g g⁻¹
  rw [mul_inv_cancel, h1, hg, zero_mul] at this
  exact one_ne_zero this
