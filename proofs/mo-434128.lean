import OMAStatements.S_mo_434128
import Mathlib

open OMA.S_mo_434128

theorem OMA.solution : type_of% @OMA.S_mo_434128.main := by
  intro A B
  have h : (1 + 2 • A) * (1 + 2 • B) - (1 + 2 • B) * (1 + 2 • A) = 4 • (A * B - B * A) := by
    noncomm_ring
  have h4 : (4 • (A * B - B * A) : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 0 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul]
    rw [show ((4 : ℕ) : ZMod 4) = 0 from rfl, zero_mul]
  rw [h4] at h
  exact sub_eq_zero.mp h
