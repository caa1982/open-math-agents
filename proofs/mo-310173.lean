import OMAStatements.S_mo_310173
import Mathlib

open OMA.S_mo_310173

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hC
  have hA' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hC' : (1 + V * B * A⁻¹ * U) * (1 + V * B * A⁻¹ * U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  apply Matrix.inv_eq_right_inv
  set C := (1 + V * B * A⁻¹ * U)⁻¹ with hCdef
  have e1 : U * C + U * (V * B * A⁻¹ * U) * C = U := by
    calc U * C + U * (V * B * A⁻¹ * U) * C = U * ((1 + V * B * A⁻¹ * U) * C) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc U]
      _ = U := by rw [hC', Matrix.mul_one]
  calc (A + U * V * B) * (A⁻¹ - A⁻¹ * U * C * V * B * A⁻¹)
      = A * A⁻¹ + U * V * B * A⁻¹ - A * A⁻¹ * U * C * V * B * A⁻¹
          - U * V * B * A⁻¹ * U * C * V * B * A⁻¹ := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = 1 + U * V * B * A⁻¹ - (U * C + U * (V * B * A⁻¹ * U) * C) * (V * B * A⁻¹) := by
        rw [hA']
        simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    _ = 1 := by
        rw [e1]
        simp only [Matrix.mul_assoc]; abel
