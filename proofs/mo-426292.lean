import OMAStatements.S_mo_426292
import Mathlib

open OMA.S_mo_426292
open Matrix

theorem selim {α β : Type} (f f' : α → ℝ) (g g' : β → ℝ) :
    Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
  ⟨fun h => ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩,
    fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_426292.main := by
  intro m n _ A E C _ _ hE b x
  have key : ∀ y : Fin n → ℝ, (Matrix.fromBlocks E (-C) A 0 *ᵥ Sum.elim y x =
      Sum.elim (0 : Fin n → ℝ) b) ↔ (y = E⁻¹ *ᵥ (C *ᵥ x) ∧ A *ᵥ y = b) := by
    intro y
    rw [Matrix.fromBlocks_mulVec, selim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec, Matrix.zero_mulVec,
      add_zero]
    have hy : E *ᵥ y + -(C *ᵥ x) = 0 ↔ y = E⁻¹ *ᵥ (C *ᵥ x) := by
      constructor
      · intro h
        have h' : E *ᵥ y = C *ᵥ x := by
          have := congrArg (fun v => v + C *ᵥ x) h
          simpa using this
        rw [← h', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E hE, Matrix.one_mulVec]
      · intro h
        rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E hE, Matrix.one_mulVec]
        simp
    rw [hy]
  simp only [key]
  constructor
  · intro h
    refine ⟨E⁻¹ *ᵥ (C *ᵥ x), ⟨rfl, ?_⟩, fun y hy => hy.1⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact h
  · rintro ⟨y, ⟨rfl, hb⟩, _⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hb
    exact hb
