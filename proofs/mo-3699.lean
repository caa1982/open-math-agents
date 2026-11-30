import OMAStatements.S_mo_3699
import Mathlib

open OMA.S_mo_3699

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · have key : Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ ≤ 1 := by
      rw [← Real.cos_sub]; exact Real.cos_le_one _
    have e : Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ) =
        (Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ) / Real.cos θ := by
      field_simp
    rw [e]
    exact (div_le_div_iff_of_pos_right hθ).2 key
  · intro hφ
    have e : Real.cos φ + Real.sin φ * (Real.sin φ / Real.cos φ) =
        (Real.sin φ ^ 2 + Real.cos φ ^ 2) / Real.cos φ := by
      field_simp; ring
    rw [e, Real.sin_sq_add_cos_sq]
