import OMAStatements.S_mo_370366
import Mathlib

open OMA.S_mo_370366

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨LinearEquiv.ofLinear f g (LinearMap.ext h2) (LinearMap.ext h1), LinearEquiv.refl K V,
      fun x => rfl, fun x => ?_⟩
    show f (g x) = x
    exact h2 x
  · rintro ⟨e₀, e₁, h1, h2⟩
    have hf : ∀ x, f x = e₁.symm (e₀ x) := fun x => by rw [← h1, LinearEquiv.symm_apply_apply]
    have hg : ∀ x, g x = e₀.symm (e₁ x) := fun x => by rw [← h2, LinearEquiv.symm_apply_apply]
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [hf, hg, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    · rw [hg, hf, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
