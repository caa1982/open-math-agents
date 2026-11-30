import OMAStatements.S_mo_134452
import Mathlib

open OMA.S_mo_134452

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_diagonal] at h1
  rw [← h1]
  simp only [Units.val_mul, Matrix.det_mul]
  have hA : (↑A : Matrix (Fin n) (Fin n) ℂ).det * (↑A⁻¹ : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hB : (↑B : Matrix (Fin n) (Fin n) ℂ).det * (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  linear_combination (↑B : Matrix (Fin n) (Fin n) ℂ).det * (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ).det * hA + hB
