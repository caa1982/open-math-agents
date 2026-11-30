import OMAStatements.S_mo_220107
import Mathlib

open OMA.S_mo_220107

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h1 h2
  set w := Complex.exp ((Real.log 2 : ℂ) * Complex.I) with hw
  have hw1 : w ≠ 1 := by
    intro h
    rw [hw, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h3 : (Real.log 2 : ℂ) = n * (2 * Real.pi) := by
      have := congrArg (fun z : ℂ => z / Complex.I) hn
      rw [mul_div_assoc, div_self Complex.I_ne_zero, mul_one] at this
      rw [this]
      field_simp
    have h4 : Real.log 2 = n * (2 * Real.pi) := by exact_mod_cast h3
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl1 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; norm_num at this; linarith
    have hpi := Real.pi_gt_three
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith
    · subst hn0; simp at h4; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith
  have hB : B = D := by
    have : (B - D) * (w - 1) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hw1
  refine ⟨?_, hB⟩
  rw [hB] at h1
  linear_combination h1
