import OMAStatements.S_mo_140820
import Mathlib

open OMA.S_mo_140820

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hC
  have hA' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hC' : (1 + U.transpose * A⁻¹ * U) * (1 + U.transpose * A⁻¹ * U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  apply Matrix.inv_eq_right_inv
  set C := (1 + U.transpose * A⁻¹ * U)⁻¹ with hCdef
  have e1 : U * C + U * (U.transpose * A⁻¹ * U) * C = U := by
    calc U * C + U * (U.transpose * A⁻¹ * U) * C = U * ((1 + U.transpose * A⁻¹ * U) * C) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc U]
      _ = U := by rw [hC', Matrix.mul_one]
  calc (A + U * U.transpose) * (A⁻¹ - A⁻¹ * U * C * U.transpose * A⁻¹)
      = A * A⁻¹ + U * U.transpose * A⁻¹ - A * A⁻¹ * U * C * U.transpose * A⁻¹
          - U * U.transpose * A⁻¹ * U * C * U.transpose * A⁻¹ := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = 1 + U * U.transpose * A⁻¹ - (U * C + U * (U.transpose * A⁻¹ * U) * C) * (U.transpose * A⁻¹) := by
        rw [hA']
        simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    _ = 1 := by
        rw [e1]
        simp only [Matrix.mul_assoc]; abel
