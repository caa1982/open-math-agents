import OMAStatements.S_mo_222682
import Mathlib

open OMA.S_mo_222682

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  by_cases hs : a + d = 0
  · exfalso
    have hd : d = -a := by linear_combination hs
    subst hd
    have : (2 : ℂ) = 0 := by linear_combination -(h1 + h5)
    norm_num at this
  · have hb : b = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hs
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h hs
    subst hb hc
    have ha : (a - 1) * (a + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp ha with h | h
    · left
      have ha1 : a = 1 := by linear_combination h
      subst ha1
      refine ⟨rfl, rfl, rfl, ?_⟩
      linear_combination h5
    · right
      have ha1 : a = -1 := by linear_combination h
      subst ha1
      refine ⟨rfl, rfl, rfl, ?_⟩
      linear_combination -h5
