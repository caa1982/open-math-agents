import OMAStatements.S_mo_99052
import Mathlib

open OMA.S_mo_99052

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have : z = -(x+y) := by linear_combination h
    subst this
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (by norm_num : 0 < 2)
    obtain ⟨y0, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (by norm_num : 0 < 2)
    have h2 : (X+Y-Z - 2*x*y0) * (X+Y-Z + 2*x*y0) = 0 := by
      rw [← hx, ← hy] at h ⊢
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · refine ⟨x, -y0, -(x + -y0), by ring, hx, by rw [← hy]; ring, ?_⟩
      linear_combination hx + hy + h3
    · refine ⟨x, y0, -(x + y0), by ring, hx, hy, ?_⟩
      linear_combination hx + hy + h3
