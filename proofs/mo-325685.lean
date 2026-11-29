import OMAStatements.S_mo_325685
import Mathlib

open OMA.S_mo_325685
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_325685.main := by
  refine ⟨fun n hn => ?_, fun n A b d hA => ?_⟩
  · refine ⟨1, 1, fun _ => 1, isUnit_one, isUnit_one, ?_⟩
    rintro ⟨x, hx⟩
    have h0 := congrFun hx ⟨0, hn⟩
    simp only [quadraticResidual, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at h0
    nlinarith [sq_nonneg (x ⟨0, hn⟩ + 1 / 2)]
  · have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hres : ∀ x, quadraticResidual A (A * diagonal b) (A *ᵥ d) x =
        A *ᵥ (fun i => x i ^ 2 + b i * x i + d i) := by
      intro x
      have hd : diagonal b *ᵥ x = fun i => b i * x i := funext fun i => Matrix.mulVec_diagonal _ _ _
      unfold quadraticResidual
      rw [← Matrix.mulVec_mulVec, hd, ← Matrix.mulVec_add, ← Matrix.mulVec_add]
      rfl
    have hinj : ∀ v : Fin n → ℝ, A *ᵥ v = 0 ↔ v = 0 := by
      intro v
      constructor
      · intro h
        have := congrArg (fun w => A⁻¹ *ᵥ w) h
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet] using this
      · rintro rfl; simp
    simp only [hres, hinj, funext_iff, Pi.zero_apply]
    constructor
    · rintro ⟨x, hx⟩ i
      have := hx i
      nlinarith [sq_nonneg (2 * x i + b i)]
    · intro h
      refine ⟨fun i => (-b i + Real.sqrt (b i ^ 2 - 4 * d i)) / 2, fun i => ?_⟩
      have hs := Real.sq_sqrt (h i)
      linear_combination (1 / 4 : ℝ) * hs
