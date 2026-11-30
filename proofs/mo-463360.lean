import OMAStatements.S_mo_463360
import Mathlib

open OMA.S_mo_463360

theorem OMA.solution : type_of% @OMA.S_mo_463360.main := by
  intro n d N
  refine ⟨by simp [Finset.card_powersetCard], ?_⟩
  calc (n.choose (d + 1)).choose N ≤ (n.choose (d + 1)) ^ N := Nat.choose_le_pow _ _
    _ ≤ (n ^ (d + 1)) ^ N := Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _
    _ = n ^ ((d + 1) * N) := (pow_mul _ _ _).symm
