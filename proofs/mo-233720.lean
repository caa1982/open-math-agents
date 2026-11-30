import OMAStatements.S_mo_233720
import Mathlib

open OMA.S_mo_233720

theorem OMA.solution : type_of% @OMA.S_mo_233720.main := by
  intro E _ _ x y h
  have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_real h
  have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by simp only [sq]; exact h0
  refine ⟨h1, ?_⟩
  constructor
  · intro hlt hy
    subst hy
    simp at hlt
  · intro hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    by_contra hc
    push_neg at hc
    have := mul_le_mul hc hc (norm_nonneg _) (norm_nonneg _)
    nlinarith
