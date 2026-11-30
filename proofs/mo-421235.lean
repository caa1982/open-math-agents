import OMAStatements.S_mo_421235
import Mathlib

open OMA.S_mo_421235

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  have h0 : sample 0 = 1 := rfl
  have h1 : sample 1 = -1 := rfl
  have h2 : sample 2 = 0 := rfl
  have h3 : sample 3 = 0 := rfl
  have hsq : ∀ w, sample w ^ 2 = 0 ∨ sample w ^ 2 = 1 := by
    intro w; unfold sample; split_ifs <;> norm_num
  refine ⟨?_, ?_, fun n w => ?_⟩
  · rw [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
  · rw [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
  · have hn : ((n:ℝ) + 1) ≠ 0 := by positivity
    have e : (∑ _i : Fin (n+1), (sample w) ^ 2) / ((n:ℝ) + 1) = (sample w) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rw [e]
    rcases hsq w with h | h <;> rw [h] <;> norm_num
