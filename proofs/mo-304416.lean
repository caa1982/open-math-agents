import OMAStatements.S_mo_304416
import Mathlib

open OMA.S_mo_304416

theorem OMA.solution : type_of% @OMA.S_mo_304416.main := by
  refine ⟨fun x a v hx hv => ?_, ?_⟩
  · simp only [area, rotationField, cross_apply, dotProduct, Fin.sum_univ_three] at *
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (a 0 * v 0 + a 1 * v 1 + a 2 * v 2) * hx -
      (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) * hv
  · refine ⟨![0, 0, 1], ![1, 0, 0], ![0, 1, 0], by simp [dotProduct, Fin.sum_univ_three], ?_, ?_, ?_⟩
    · refine ⟨fun t => !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t],
        fun t => ?_, ?_, ?_⟩
      · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
        have hs := Real.sin_sq_add_cos_sq t
        constructor
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
        · simp [Matrix.det_fin_three]
          nlinarith
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
      · have e : (fun t => (!![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] :
            Matrix (Fin 3) (Fin 3) ℝ).mulVec ![0, 0, 1]) = fun t => ![0, -Real.sin t, Real.cos t] := by
          funext t
          ext i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [e]
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simp [rotationField, cross_apply]
          exact hasDerivAt_const _ _
        · simp [rotationField, cross_apply]
          have h := (Real.hasDerivAt_sin 0).neg
          rw [Real.cos_zero] at h
          exact h
        · simp [rotationField, cross_apply]
          simpa using (Real.hasDerivAt_cos 0)
    · refine ⟨fun t => !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t],
        fun t => ?_, ?_, ?_⟩
      · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
        have hs := Real.sin_sq_add_cos_sq t
        constructor
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
        · simp [Matrix.det_fin_three]
          nlinarith
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
      · have e : (fun t => (!![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t] :
            Matrix (Fin 3) (Fin 3) ℝ).mulVec ![0, 0, 1]) = fun t => ![Real.sin t, 0, Real.cos t] := by
          funext t
          ext i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [e]
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simp [rotationField, cross_apply]
          simpa using (Real.hasDerivAt_sin 0)
        · simp [rotationField, cross_apply]
          exact hasDerivAt_const _ _
        · simp [rotationField, cross_apply]
          simpa using (Real.hasDerivAt_cos 0)
    · simp [area, rotationField, cross_apply, dotProduct, Fin.sum_univ_three]
