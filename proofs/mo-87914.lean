import OMAStatements.S_mo_87914
import Mathlib

open OMA.S_mo_87914

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  have hs : f - g ^ 2 = h ^ 2 := by linarith
  refine ⟨by rw [hf]; positivity, by nlinarith [sq_nonneg h], ?_⟩
  rw [hs, Real.sqrt_sq_eq_abs]
  rcases abs_choice h with h1 | h1
  · left; rw [h1]
  · right; rw [h1, neg_neg]
