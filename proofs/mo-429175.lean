import OMAStatements.S_mo_429175
import Mathlib

open OMA.S_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  have hx : (Pi.single 0 1 : Fin 3 → ℚ) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  by_cases h : B 0 0 = 0 ∧ A 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, Pi.single 0 1, hx, ?_⟩
    simp [Fin.sum_univ_three, Pi.single_apply, h.2]
  · refine ⟨B 0 0, A 0 0, ?_, Pi.single 0 1, hx, ?_⟩
    · tauto
    · simp [Fin.sum_univ_three, Pi.single_apply]
      ring
