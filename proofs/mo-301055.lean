import OMAStatements.S_mo_301055
import Mathlib

open OMA.S_mo_301055

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hK x hx
  obtain ⟨a, rfl⟩ := hx
  rw [← pow_mul, ← pow_mul]
  have h : 2 * ((k + 1) * 2) = Fintype.card K + 1 := by rw [hK]; ring
  rw [h, pow_succ, FiniteField.pow_card, sq]
