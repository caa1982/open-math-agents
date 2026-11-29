import OMAStatements.S_arxiv_2509_03998
import Mathlib

open OMA.S_arxiv_2509_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      refine ⟨rfl, ?_⟩
      have : y ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · exfalso
      have h2 : (2 * y) ^ 2 = x ^ 2 * (2 * (2 * x + 1)) := by linear_combination 2 * h
      have hd : x ∣ 2 * y := by
        rw [← Int.pow_dvd_pow_iff two_ne_zero]
        exact ⟨_, h2⟩
      obtain ⟨k, hk⟩ := hd
      rw [hk] at h2
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have hk2 : k ^ 2 = 2 * (2 * x + 1) := by
        apply mul_left_cancel₀ hx2
        linear_combination h2
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · ring_nf at hk2
        omega
      · ring_nf at hk2
        omega
  · rintro ⟨rfl, rfl⟩
    ring
