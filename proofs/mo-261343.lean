import OMAStatements.S_mo_261343
import Mathlib

open OMA.S_mo_261343

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r h
  have ha : 0 < |a₁| := abs_pos.2 h
  constructor
  · rintro ⟨x, hx, hx0⟩
    have e : a₀ = -(a₁ * x) := by linarith
    rw [e, abs_neg, abs_mul, mul_comm r]
    exact mul_lt_mul_of_pos_left hx ha
  · intro h0
    refine ⟨-a₀ / a₁, ?_, by field_simp; ring⟩
    rw [abs_div, abs_neg, div_lt_iff₀ ha]
    exact h0
