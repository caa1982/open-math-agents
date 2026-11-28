import OMAStatements.S_mo_368623
import Mathlib

open scoped Matrix.Norms.Operator

/-- The weighted shift used as the counterexample family. -/
noncomputable def mo368623_A (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, t, 0, 0; 0, 0, t⁻¹, 0; 0, 0, 0, t; 0, 0, 0, 0]

theorem mo368623_A_sq (t : ℝ) (ht : t ≠ 0) : mo368623_A t ^ 2 = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mo368623_A, pow_two, Matrix.mul_apply, Fin.sum_univ_four, ht]

theorem mo368623_A_cube (t : ℝ) (ht : t ≠ 0) : mo368623_A t ^ 3 = !![0, 0, 0, t; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [pow_succ, mo368623_A_sq t ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mo368623_A, Matrix.mul_apply, Fin.sum_univ_four]

theorem mo368623_norm4 (M : Matrix (Fin 4) (Fin 4) ℝ) : ‖M‖ = max (max (∑ j, ‖M 0 j‖) (∑ j, ‖M 1 j‖)) (max (∑ j, ‖M 2 j‖) (∑ j, ‖M 3 j‖)) := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [this]
  simp [Finset.sup_insert, NNReal.coe_max, max_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_368623.main := by
  intro C hC
  have ht : (0 : ℝ) < (C + 1) ^ 3 := by positivity
  refine ⟨mo368623_A ((C + 1) ^ 3), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mo368623_A] <;> positivity
  · rw [mo368623_A_sq _ ht.ne', mo368623_norm4]
    simp [Fin.sum_univ_four]
  · have h2 : ‖mo368623_A ((C + 1) ^ 3) ^ (2 : ℕ)‖ = 1 := by
      rw [mo368623_A_sq _ ht.ne', mo368623_norm4]
      simp [Fin.sum_univ_four]
    have h3 : ‖mo368623_A ((C + 1) ^ 3) ^ (3 : ℕ)‖ = (C + 1) ^ 3 := by
      rw [mo368623_A_cube _ ht.ne', mo368623_norm4]
      simp [Fin.sum_univ_four]
      rw [abs_of_pos (show (0:ℝ) < C + 1 by linarith)]
    rw [h2, h3, Real.one_rpow, mul_one]
    have : ((C + 1) ^ 3) ^ (1 / 3 : ℝ) = C + 1 := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
    rw [this]
    linarith
