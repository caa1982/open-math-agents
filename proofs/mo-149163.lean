import OMAStatements.S_mo_149163
import Mathlib

open OMA.S_mo_149163
open Matrix

theorem memS {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) (v : Fin n → ℝ) :
    v ∈ spatialModes X μ ↔ (X * Xᵀ) *ᵥ v = μ • v := by
  unfold spatialModes
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem memT {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) (w : Fin T → ℝ) :
    w ∈ temporalModes X μ ↔ (Xᵀ * X) *ᵥ w = μ • w := by
  unfold temporalModes
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem OMA.solution : type_of% @OMA.S_mo_149163.main := by
  intro n T X hle
  refine ⟨?_, ?_⟩
  · have := Matrix.charpoly_mul_comm_of_le Xᵀ X (by simpa using hle)
    simpa using this
  intro μ hμ
  set s := (Real.sqrt μ)⁻¹ with hs
  have hss : s * s * μ = 1 := by
    rw [hs, ← mul_inv, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
  have key : ∀ (A : Matrix (Fin T) (Fin n) ℝ) (B : Matrix (Fin n) (Fin T) ℝ) (x : Fin n → ℝ),
      A *ᵥ (B *ᵥ (A *ᵥ x)) = A *ᵥ ((B * A) *ᵥ x) := by
    intro A B x; rw [Matrix.mulVec_mulVec x B A]
  have key2 : ∀ (A : Matrix (Fin n) (Fin T) ℝ) (B : Matrix (Fin T) (Fin n) ℝ) (x : Fin T → ℝ),
      A *ᵥ (B *ᵥ (A *ᵥ x)) = A *ᵥ ((B * A) *ᵥ x) := by
    intro A B x; rw [Matrix.mulVec_mulVec x B A]
  have fwd : ∀ v : spatialModes X μ, s • (Xᵀ *ᵥ v.val) ∈ temporalModes X μ := by
    intro v
    have hv := (memS X μ v.val).mp v.2
    rw [memT, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, key, hv, Matrix.mulVec_smul, smul_comm]
  have bwd : ∀ w : temporalModes X μ, s • (X *ᵥ w.val) ∈ spatialModes X μ := by
    intro w
    have hw := (memT X μ w.val).mp w.2
    rw [memS, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, key2, hw, Matrix.mulVec_smul, smul_comm]
  have lr : ∀ v : spatialModes X μ, s • (X *ᵥ (s • (Xᵀ *ᵥ v.val))) = v.val := by
    intro v
    have hv := (memS X μ v.val).mp v.2
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul, smul_smul, hss, one_smul]
  have rl : ∀ w : temporalModes X μ, s • (Xᵀ *ᵥ (s • (X *ᵥ w.val))) = w.val := by
    intro w
    have hw := (memT X μ w.val).mp w.2
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hw, smul_smul, smul_smul, hss, one_smul]
  let e : spatialModes X μ ≃ₗ[ℝ] temporalModes X μ :=
    { toFun := fun v => ⟨s • (Xᵀ *ᵥ v.val), fwd v⟩
      map_add' := by
        intro v w; apply Subtype.ext
        simp [Matrix.mulVec_add, smul_add]
      map_smul' := by
        intro r v; apply Subtype.ext
        simp [Matrix.mulVec_smul, smul_comm s r]
      invFun := fun w => ⟨s • (X *ᵥ w.val), bwd w⟩
      left_inv := by
        intro v; apply Subtype.ext; exact lr v
      right_inv := by
        intro w; apply Subtype.ext; exact rl w }
  refine ⟨e, fun v => rfl, fun w => rfl, ?_⟩
  intro v w
  have hw := (memS X μ w.val).mp w.2
  show dotProduct (s • (Xᵀ *ᵥ v.val)) (s • (Xᵀ *ᵥ w.val)) = dotProduct v.val w.val
  rw [dotProduct_smul, smul_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hw, dotProduct_smul, smul_smul, smul_smul, smul_eq_mul, mul_comm (s * s) μ]
  rw [show μ * (s * s) = 1 by linarith, one_mul]
