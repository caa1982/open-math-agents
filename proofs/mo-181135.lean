import OMAStatements.S_mo_181135
import Mathlib

open OMA.S_mo_181135

theorem OMA.solution : type_of% @OMA.S_mo_181135.main := by
  intro n k a b F hs
  have hop : ∀ X : Matrix (Fin n) (Fin n) ℂ, ∀ i l,
      op a b X i l = X i l * ∑ j, a j i * b j l := by
    intro X i l
    simp only [op, Matrix.sum_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have huniq : ∀ X, op a b X = F → ∀ i l, X i l = F i l / (∑ j, a j i * b j l) := by
    intro X hX i l
    rw [eq_div_iff (hs i l), ← hop, hX]
  refine ⟨⟨Matrix.of fun i l => F i l / (∑ j, a j i * b j l), ?_, ?_⟩, huniq⟩
  · ext i l
    rw [hop]
    simp only [Matrix.of_apply]
    field_simp [hs i l]
  · intro Y hY
    ext i l
    rw [huniq Y hY i l]
    simp
