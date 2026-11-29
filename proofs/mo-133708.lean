import OMAStatements.S_mo_133708
import Mathlib

open OMA.S_mo_133708

theorem OMA.solution : type_of% @OMA.S_mo_133708.main := by
  intro s hs
  apply summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
  · exact Filter.Eventually.of_forall fun n => by positivity
  · have e : ∀ n : ℕ, ‖(1 : ℝ) / (Nat.factorial (n+1) : ℝ) ^ s‖ / ‖(1 : ℝ) / (Nat.factorial n : ℝ) ^ s‖
        = ((n : ℝ) + 1) ^ (-s) := by
      intro n
      have h1 : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) h1.le, Real.rpow_neg h2.le]
      push_cast
      field_simp
    simp_rw [e]
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop hs).comp ht
