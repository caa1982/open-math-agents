import OMAStatements.S_mo_409102
import Mathlib

open OMA.S_mo_409102

theorem OMA.solution : type_of% @OMA.S_mo_409102.main := by
  intro c hc x
  have key : ∀ x, (clip c x = x ∧ -c ≤ x ∧ x ≤ c) ∨ (clip c x = c ∧ c ≤ x) ∨
      (clip c x = -c ∧ x ≤ -c) := by
    intro x; unfold clip
    rcases le_total x c with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total (-c) x with h2 | h2
      · left; exact ⟨max_eq_right h2, h2, h1⟩
      · right; right; exact ⟨max_eq_left h2, h2⟩
    · rw [min_eq_left h1, max_eq_right (by linarith)]; right; left; exact ⟨rfl, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases key x with ⟨e, h1, h2⟩ | ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e, abs_le] <;> constructor <;> linarith
  · intro y hy
    rw [abs_le] at hy
    have h3 := abs_nonneg (y - x)
    have h4 := le_abs_self (y - x)
    have h5 := neg_abs_le (y - x)
    rcases key x with ⟨e, h1, h2⟩ | ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e, abs_le] <;> constructor <;> linarith
  · intro z
    have h4 := le_abs_self (x - z)
    have h5 := neg_abs_le (x - z)
    rcases key x with ⟨e, h1, h2⟩ | ⟨e, h1⟩ | ⟨e, h1⟩ <;>
      rcases key z with ⟨f, g1, g2⟩ | ⟨f, g1⟩ | ⟨f, g1⟩ <;> rw [e, f, abs_le] <;> constructor <;> linarith
