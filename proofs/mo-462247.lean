import OMAStatements.S_mo_462247
import Mathlib

open OMA.S_mo_462247

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  refine ⟨h, ?_⟩
  calc (n + 1) ^ 2 * (Nat.choose (2 * (n + 1)) (n + 1)) ^ 2
      = ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) ^ 2 := by ring
    _ = _ := by rw [h]; ring
