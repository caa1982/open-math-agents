import OMAStatements.S_mo_132854
import Mathlib

open OMA.S_mo_132854

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη hJ hK
  have nω : ∀ e, 0 ≤ ω e (J e) := by
    intro e
    by_cases he : e = 0
    · simp [he]
    · exact (hω e he).le
  have nη : ∀ f, 0 ≤ η f (K f) := by
    intro f
    by_cases hf : f = 0
    · simp [hf]
    · exact (hη f hf).le
  refine ⟨fun e f h => ?_, fun e₁ e₂ f₁ f₂ => by rw [hJ, hK]⟩
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (hω e h) (nη f)
  · exact add_pos_of_nonneg_of_pos (nω e) (hη f h)
