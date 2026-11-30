import OMAStatements.S_mo_255857
import Mathlib

open OMA.S_mo_255857

theorem OMA.solution : type_of% @OMA.S_mo_255857.main := by
  intro R _ a q N
  calc ((a : R) * (1 - q)) * ((∑ k ∈ Finset.range N, q^k) * (↑a⁻¹ : R))
      = (a : R) * ((1 - q) * (∑ k ∈ Finset.range N, q^k)) * (↑a⁻¹ : R) := by
        simp only [mul_assoc]
    _ = 1 - (a : R) * q^N * (↑a⁻¹ : R) := by
        rw [mul_neg_geom_sum, mul_sub, sub_mul, mul_one, Units.mul_inv]
