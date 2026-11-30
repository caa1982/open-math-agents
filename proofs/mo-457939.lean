import OMAStatements.S_mo_457939
import Mathlib

open OMA.S_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  have key : ∀ d i, f i ≤ 0 → 0 ≤ f (i + d) → ∃ k, i ≤ k ∧ f k = 0 := by
    intro d
    induction d with
    | zero => intro i h1 h2; exact ⟨i, le_rfl, le_antisymm h1 (by simpa using h2)⟩
    | succ d ih =>
      intro i h1 h2
      by_cases h0 : f i = 0
      · exact ⟨i, le_rfl, h0⟩
      · have h3 : f (i + 1) ≤ 0 := by have := step i; omega
        obtain ⟨k, hk, hk0⟩ := ih (i + 1) h3 (by rw [show i + 1 + d = i + (d + 1) by omega]; exact h2)
        exact ⟨k, by omega, hk0⟩
  obtain ⟨i, hi, hfi⟩ := neg N
  obtain ⟨j, hj, hfj⟩ := pos i
  obtain ⟨k, hk, hk0⟩ := key (j - i) i hfi.le (by rw [show i + (j - i) = j by omega]; exact hfj.le)
  exact ⟨k, by omega, hk0⟩
