import OMAStatements.S_mo_320145
import Mathlib

open OMA.S_mo_320145

theorem OMA.solution : type_of% @OMA.S_mo_320145.main := by
  constructor
  · refine ⟨Polynomial.X ^ 2, Polynomial.natDegree_X_pow 2, {-1, 0, 1}, by decide, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro d ⟨P, hP, S, hS, h⟩
    by_contra hd
    have hd0 : d = 0 := by omega
    subst hd0
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hP
    have hsub : S.val ⊆ P.roots := by
      intro x hx
      have hx' := h x hx
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      push_cast at hx'
      omega
    have := Polynomial.card_le_degree_of_subset_roots hsub
    omega
