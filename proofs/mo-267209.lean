import OMAStatements.S_mo_267209
import Mathlib

open OMA.S_mo_267209

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  have L : ∀ a b : ℕ, 0 < a → a ≤ b → ((b : ℕ) : ℚ)⁻¹ ≤ ((a : ℕ) : ℚ)⁻¹ := fun a b ha hab =>
    inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast hab)
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr h
  rcases (show p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with rfl | rfl | hp4
  · rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ 6 ≤ q by omega) with rfl | rfl | rfl | rfl | hq6
    · have : (0 : ℚ) ≤ ((r : ℕ) : ℚ)⁻¹ := by positivity
      norm_num at h
      linarith
    · rcases (show r ≤ 6 ∨ 7 ≤ r by omega) with hr | hr
      · interval_cases r <;> norm_num at h
      · have := L 7 r (by omega) hr
        norm_num at h this ⊢
        linarith
    · rcases (show r ≤ 4 ∨ 5 ≤ r by omega) with hr | hr
      · interval_cases r <;> norm_num at h
      · have := L 5 r (by omega) hr
        norm_num at h this ⊢
        linarith
    · have := L 5 r (by omega) hqr
      norm_num at h this ⊢
      linarith
    · have h1 := L 6 q (by omega) hq6
      have h2 := L 6 r (by omega) (by omega)
      norm_num at h h1 h2 ⊢
      linarith
  · rcases (show q = 3 ∨ 4 ≤ q by omega) with rfl | hq4
    · rcases (show r ≤ 3 ∨ 4 ≤ r by omega) with hr | hr
      · interval_cases r <;> norm_num at h
      · have := L 4 r (by omega) hr
        norm_num at h this ⊢
        linarith
    · have h1 := L 4 q (by omega) hq4
      have h2 := L 4 r (by omega) (by omega)
      norm_num at h h1 h2 ⊢
      linarith
  · have h0 := L 4 p (by omega) hp4
    have h1 := L 4 q (by omega) (by omega)
    have h2 := L 4 r (by omega) (by omega)
    norm_num at h h0 h1 h2 ⊢
    linarith
