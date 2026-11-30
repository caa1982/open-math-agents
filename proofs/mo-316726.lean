import OMAStatements.S_mo_316726
import Mathlib

open OMA.S_mo_316726

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨?_, ?_⟩, fun l u v hvu _ hu _ => ?_⟩
  · rintro ⟨u, v, hu, hv, hvu, h⟩
    subst hvu
    exact mul_left_cancel₀ hu (h.trans (mul_comm _ _))
  · rintro rfl
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · subst hvu
    have hm : v * (v - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.1 hm with h | h
    · exact Or.inl ⟨h, h⟩
    · have h1 : v = 1 := by linear_combination h
      exact Or.inr ⟨h1, h1⟩
