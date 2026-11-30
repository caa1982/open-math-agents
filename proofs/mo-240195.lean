import OMAStatements.S_mo_240195
import Mathlib

open OMA.S_mo_240195

open scoped TensorProduct InnerProductSpace
open UniformSpace

namespace HV26mo240195

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- extension of a linear isometry equivalence to the completion -/
noncomputable def cmap (f : E ≃ₗᵢ[ℂ] E) : Completion E ≃ₗᵢ[ℂ] Completion E where
  toFun := Completion.map f
  invFun := Completion.map f.symm
  map_add' := by
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp =>
      apply isClosed_eq
      · exact Completion.continuous_map.comp continuous_add
      · exact Continuous.add (Completion.continuous_map.comp continuous_fst)
          (Completion.continuous_map.comp continuous_snd)
    | ih a b =>
      rw [← Completion.coe_add, Completion.map_coe f.isometry.uniformContinuous,
        Completion.map_coe f.isometry.uniformContinuous,
        Completion.map_coe f.isometry.uniformContinuous, map_add, Completion.coe_add]
  map_smul' := by
    intro c x
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp (continuous_const_smul c))
        ((continuous_const_smul ((RingHom.id ℂ) c)).comp Completion.continuous_map)
    | ih a =>
      rw [← Completion.coe_smul, Completion.map_coe f.isometry.uniformContinuous,
        Completion.map_coe f.isometry.uniformContinuous, map_smul, Completion.coe_smul]
      rfl
  left_inv := by
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id
    | ih a =>
      rw [Completion.map_coe f.isometry.uniformContinuous,
        Completion.map_coe f.symm.isometry.uniformContinuous, LinearIsometryEquiv.symm_apply_apply]
  right_inv := by
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id
    | ih a =>
      rw [Completion.map_coe f.symm.isometry.uniformContinuous,
        Completion.map_coe f.isometry.uniformContinuous, LinearIsometryEquiv.apply_symm_apply]
  norm_map' := by
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (Completion.continuous_map.norm) continuous_norm
    | ih a =>
      change ‖Completion.map f (a : Completion E)‖ = _
      rw [Completion.map_coe f.isometry.uniformContinuous, Completion.norm_coe,
        Completion.norm_coe, LinearIsometryEquiv.norm_map]

lemma cmap_coe (f : E ≃ₗᵢ[ℂ] E) (a : E) : cmap f (a : Completion E) = ((f a : E) : Completion E) :=
  Completion.map_coe f.isometry.uniformContinuous a

lemma cmap_ext {f g : Completion E ≃ₗᵢ[ℂ] Completion E}
    (h : ∀ a : E, f (a : Completion E) = g a) : f = g := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a => exact h a

end HV26mo240195

open HV26mo240195 in
theorem OMA.solution : type_of% @OMA.S_mo_240195.main := by
  intro G H K _ _ _ _ _ _ _ ρ π L
  let T : G → (H ⊗[ℂ] K ≃ₗᵢ[ℂ] H ⊗[ℂ] K) := fun g => TensorProduct.congrIsometry (ρ g) (π g)
  have hT : ∀ g h (z : H ⊗[ℂ] K), T (g * h) z = T g (T h z) := by
    intro g h z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [T, TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul, map_mul]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have hT1 : ∀ z : H ⊗[ℂ] K, T 1 z = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [T, TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul, map_one]
      rfl
    | add a b ha hb => rw [map_add, ha, hb]
  let τ : G →* (L ≃ₗᵢ[ℂ] L) :=
    { toFun := fun g => cmap (T g)
      map_one' := by
        apply cmap_ext
        intro a
        rw [cmap_coe, hT1]
        rfl
      map_mul' := by
        intro g h
        apply cmap_ext
        intro a
        rw [cmap_coe, hT, LinearIsometryEquiv.coe_mul, Function.comp_apply, cmap_coe, cmap_coe] }
  refine ⟨τ, ?_, ?_⟩
  · intro g x y
    change cmap (T g) _ = _
    rw [cmap_coe]
    simp only [T, TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
    rfl
  · intro U _ hU g
    refine ⟨⟨hU g, (τ g).injective.injOn, ?_⟩, ?_⟩
    · intro y hy
      refine ⟨τ g⁻¹ y, hU g⁻¹ hy, ?_⟩
      rw [← Function.comp_apply (f := τ g), ← LinearIsometryEquiv.coe_mul, ← map_mul,
        mul_inv_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq]
    · intro x _ y _
      exact (τ g).inner_map_map x y
