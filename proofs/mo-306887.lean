import OMAStatements.S_mo_306887
import Mathlib

open OMA.S_mo_306887

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  simp only
  have hs : 0 ≤ ∑ i, a i ^ 2 / l i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hg' : 0 < 1 / g := by positivity
  have hR : 0 < (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hR]
  have : g * (1 / g) = 1 := by field_simp
  nlinarith
