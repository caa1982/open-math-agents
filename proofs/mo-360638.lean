import OMAStatements.S_mo_360638
import Mathlib

open OMA.S_mo_360638

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hs : ∀ y, |step a y| ≤ a * |y| := by
    intro y
    unfold step
    split_ifs
    · simp only [abs_zero]; exact mul_nonneg ha.le (abs_nonneg y)
    · rw [abs_mul, abs_of_pos ha]
  have hb : ∀ n, |orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      calc |orbit a x (n + 1)| = |step a (orbit a x n)| := rfl
        _ ≤ a * |orbit a x n| := hs _
        _ ≤ a * (a ^ n * |x|) := mul_le_mul_of_nonneg_left ih ha.le
        _ = a ^ (n + 1) * |x| := by ring
  refine ⟨hb, ?_⟩
  have ht : Filter.Tendsto (fun n => a ^ n * |x|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) ht
