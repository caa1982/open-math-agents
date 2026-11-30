import OMAStatements.S_mo_393960
import Mathlib

open OMA.S_mo_393960

theorem OMA.solution : type_of% @OMA.S_mo_393960.main := by
  intro s a ε hε hε1 h
  have e : ∀ k : ℤ, (-1:ℂ) ^ (2 * k) = 1 := fun k => by rw [zpow_mul]; norm_num
  have e1 : ∀ k : ℤ, (1:ℂ) ^ (2 * k) = 1 := fun k => one_zpow _
  simp only [e, e1] at h ⊢
  refine ⟨h, ?_⟩
  rw [h, norm_one]
  linarith
