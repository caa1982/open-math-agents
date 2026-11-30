import OMAStatements.S_mo_369262
import Mathlib

open OMA.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  intro f x
  have hd : ∀ z : ℝ, deriv f z = 4 * z := by
    intro z
    have h := ((hasDerivAt_pow 2 z).const_mul (2:ℝ)).deriv
    simp only [f]
    rw [h]
    norm_num
    ring
  refine ⟨fun y => ?_, ?_, fun n => ?_, fun C hC => ?_⟩
  · simp only [f]; nlinarith [sq_nonneg y]
  · simp [x]
  · rw [hd]; simp only [x]; ring
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 3/2)
    refine ⟨n, ?_⟩
    have h0 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : (n:ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h0
    have h1 : Real.sqrt ((n:ℝ) + 1) ≤ (n:ℝ) + 1 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h3 : |x n| = 3 ^ n := by simp only [x]; rw [abs_pow]; norm_num
    rw [h3]
    calc C * Real.sqrt ((n:ℝ) + 1) ≤ C * 2 ^ n := by gcongr; linarith
      _ < (3/2) ^ n * 2 ^ n := mul_lt_mul_of_pos_right hn (by positivity)
      _ = 3 ^ n := by rw [← mul_pow]; norm_num
