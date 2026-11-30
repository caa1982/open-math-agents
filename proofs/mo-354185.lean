import OMAStatements.S_mo_354185
import Mathlib

open OMA.S_mo_354185

/-!
True as stated. Write `m = f x₀`. Always `f** ≤ f`: each term `⟨x, w⟩ - f*(w)` of the supremum is at
most `f x` because `f*(w) ≥ ⟨x, w⟩ - f x`; so the infimum of `f**` is at most `f** x₀ ≤ m`.
Conversely the conjugate at the zero dual element is `f*(0) = sup (- f) = - m` (the minimum is
attained), so every `f** x` is at least `⟨x, 0⟩ - f*(0) = m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := by
  intro U V pair zeroDual f x₀ hz hmin
  have h0 : fenchelConjugate pair f zeroDual = ((-f x₀ : ℝ) : EReal) := by
    unfold fenchelConjugate
    refine le_antisymm (iSup_le fun x => ?_) (le_iSup_of_le x₀ ?_)
    · rw [EReal.coe_le_coe_iff, hz x]
      linarith [hmin x]
    · rw [EReal.coe_le_coe_iff, hz x₀]
      linarith
  have hlow : ∀ x, ((f x₀ : ℝ) : EReal) ≤ fenchelBiconjugate pair f x := by
    intro x
    unfold fenchelBiconjugate
    refine le_iSup_of_le zeroDual ?_
    rw [h0, ← EReal.coe_sub, EReal.coe_le_coe_iff, hz x]
    linarith
  have hup : fenchelBiconjugate pair f x₀ ≤ ((f x₀ : ℝ) : EReal) := by
    unfold fenchelBiconjugate
    refine iSup_le fun w => ?_
    have hc : (((pair x₀ w - f x₀ : ℝ)) : EReal) ≤ fenchelConjugate pair f w := by
      unfold fenchelConjugate
      exact le_iSup_of_le x₀ le_rfl
    calc ((pair x₀ w : ℝ) : EReal) - fenchelConjugate pair f w
        ≤ ((pair x₀ w : ℝ) : EReal) - ((pair x₀ w - f x₀ : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl hc
      _ = ((f x₀ : ℝ) : EReal) := by
          rw [← EReal.coe_sub]
          congr 1
          ring
  exact le_antisymm (iInf_le_of_le x₀ hup) (le_iInf hlow)
