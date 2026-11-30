import OMAStatements.S_mo_198156
import Mathlib

open OMA.S_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨fun p q h => ?_, fun x y h => ⟨by rw [neg_sq]; exact h, ?_⟩⟩
  · simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · constructor
    · intro hy
      have hy0 : y = 0 := by linarith
      subst hy0
      refine ⟨?_, rfl⟩
      have hm : (x - 1) * (x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 hm with h1 | h1
      · left; linarith
      · right; linarith
    · rintro ⟨_, rfl⟩
      simp
