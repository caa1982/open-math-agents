import OMAStatements.S_mo_326694
import Mathlib

open OMA.S_mo_326694

theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hf A
  have key : ∀ x y, inner ℝ ((energyRiesz E).symm (B x)) y = B x y := by
    intro x y
    simp only [energyRiesz]
    exact InnerProductSpace.toDual_symm_apply
  have hA : ∀ x, A x = x + (energyRiesz E).symm (B x) := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := ((energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt (x := fderiv ℝ f u)).comp u hf
    convert h1 using 1
    · funext x
      rfl
    · ext x
      rw [hA]
      simp
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change inner ℝ (A x) y = inner ℝ x (A y)
    rw [hA, hA, inner_add_left, inner_add_right, key, real_inner_comm ((energyRiesz E).symm (B y)) x, key, hB]
  · intro x y
    rw [hA, inner_add_left, key]
  · intro F _ _ _ J M hM
    ext x
    rw [hA]
    show x + _ = x + J.adjoint (M (J x))
    congr 1
    apply ext_inner_right ℝ
    intro y
    rw [key, hM, ContinuousLinearMap.adjoint_inner_left]
