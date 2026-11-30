import OMAStatements.S_mo_514052
import Mathlib

open OMA.S_mo_514052
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr W k
  have hr0 : ∀ i, r i ≠ 0 := fun i => (hr i).ne'
  let V : Mat := Matrix.of fun i j =>
    ![x i / r i, y i / r i, (x i ^ 2 + y i ^ 2 - r i ^ 2 - 1) / (2 * r i),
      (x i ^ 2 + y i ^ 2 - r i ^ 2 + 1) / (2 * r i)] j
  let η : Mat := diagonal ![1, 1, 1, -1]
  let w : Fin 4 → ℝ := ![0, 0, -1, -1]
  have hW : W = V * η * Vᵀ := by
    ext i j
    have := hr0 i
    have := hr0 j
    simp [W, weight, V, η, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
    field_simp
    ring
  have hk : k = V *ᵥ (η *ᵥ w) := by
    funext i
    have := hr0 i
    simp [k, curvature, V, η, w, mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal]
    field_simp
    ring
  have hηη : η * η = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [η]
  have P1 : W.det ≠ 0 → k ⬝ᵥ (W⁻¹ *ᵥ k) = 0 := by
    intro hdet
    set u := W⁻¹ *ᵥ k with hu
    have hdetU : IsUnit W.det := isUnit_iff_ne_zero.2 hdet
    have hWu : W *ᵥ u = k := by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetU, Matrix.one_mulVec]
    have hdetV : IsUnit V.det := by
      apply isUnit_iff_ne_zero.2
      intro h
      apply hdet
      rw [hW, det_mul, det_mul, det_transpose, h]
      ring
    have inj : ∀ a b, V *ᵥ (η *ᵥ a) = V *ᵥ (η *ᵥ b) → a = b := by
      intro a b h
      have h' := congrArg (fun z => (η * V⁻¹) *ᵥ z) h
      simp only [Matrix.mulVec_mulVec] at h'
      have e : η * V⁻¹ * (V * η) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc V⁻¹, Matrix.nonsing_inv_mul _ hdetV,
          Matrix.one_mul, hηη]
      rwa [e, Matrix.one_mulVec, Matrix.one_mulVec] at h'
    have h1 : V *ᵥ (η *ᵥ (Vᵀ *ᵥ u)) = V *ᵥ (η *ᵥ w) := by
      rw [← hk, ← hWu, hW]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have key : Vᵀ *ᵥ u = w := inj _ _ h1
    rw [hk, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, key]
    simp [w, η, dotProduct, mulVec, Fin.sum_univ_four, Matrix.diagonal]
  refine ⟨fun hdet => ?_, fun htan => ?_⟩
  · have hD : degree W - laplacian W = W := by simp only [laplacian, sub_sub_cancel]
    rw [hD]
    exact P1 hdet
  · have hWij : ∀ i j, W i j = if i = j then 1 else -1 := by
      intro i j
      have := hr0 i
      have := hr0 j
      by_cases hij : i = j
      · subst hij
        simp only [W, weight, if_true, sub_self]
        field_simp
        ring
      · simp only [W, weight, if_neg hij]
        rw [htan i j hij]
        field_simp
        ring
    have hL : completeLaplacian - (2 : ℝ) • (1 : Mat) = W := by
      ext i j
      rw [hWij]
      by_cases hij : i = j
      · subst hij; simp [completeLaplacian]; norm_num
      · simp [completeLaplacian, hij, Matrix.one_apply_ne hij]
    have hWW : W * W = (4 : ℝ) • (1 : Mat) := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [hWij, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hdet : W.det ≠ 0 := by
      intro h
      have := congrArg Matrix.det hWW
      rw [det_mul, h, det_smul, det_one] at this
      norm_num at this
    have hinv : W⁻¹ = (1 / 4 : ℝ) • W := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, hWW, smul_smul]
      norm_num
    have := P1 hdet
    rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    rw [hL]
    linarith
