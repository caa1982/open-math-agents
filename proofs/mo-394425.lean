import OMAStatements.S_mo_394425
import Mathlib

open OMA.S_mo_394425

theorem OMA.solution : type_of% @OMA.S_mo_394425.main := by
  exact fun K _ n x y b => ⟨fun h => by rw [h]; ring, fun h => by rw [← pow_mul, mul_comm n 2, h]; ring⟩
