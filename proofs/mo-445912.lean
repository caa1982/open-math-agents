import OMAStatements.S_mo_445912
import Mathlib

open OMA.S_mo_445912

theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  have P1 : ∀ (a b : ℝ) (x y : V), T x = a • x - b • y → T y = a • y + b • x →
      (x, y) ≠ (0, 0) → b = 0 := by
    intro a b x y h1 h2 hne
    have h := hT x y
    rw [h1, h2] at h
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h
    have hs : b * (‖x‖ ^ 2 + ‖y‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hs with hb | hs
    · exact hb
    · exfalso
      have hx : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      have hy : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      have hx' : x = 0 := norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx)
      have hy' : y = 0 := norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy)
      exact hne (by rw [hx', hy'])
  refine ⟨P1, fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, hne, h1, h2⟩
    have hb := P1 a b x y h1 h2 hne
    subst hb
    simp only [zero_smul, sub_zero, add_zero] at h1 h2
    refine ⟨rfl, ?_⟩
    by_cases hx : x = 0
    · subst hx
      refine ⟨y, fun hy => hne (by rw [hy]), h2⟩
    · exact ⟨x, hx, h1⟩
  · rintro ⟨rfl, v, hv, h⟩
    refine ⟨v, 0, fun e => hv (Prod.mk.inj e).1, by simp [h], by simp⟩
