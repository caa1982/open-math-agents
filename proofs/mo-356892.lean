import OMAStatements.S_mo_356892
import Mathlib

open OMA.S_mo_356892

open Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro c r hr
  have hf : ∀ b, 1 / 3 ≤ factor b ∧ factor b ≤ 1 / 2 := by
    intro b; cases b <;> norm_num [factor]
  have key : ∀ n, 0 ≤ run c r n ∧ run c r n ≤ (1 / 2 : ℝ) ^ n * r := by
    intro n
    induction n with
    | zero => simp [run, hr.1]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hf (c n)
      simp only [run]
      constructor
      · exact mul_nonneg (by linarith) ih.1
      · calc factor (c n) * run c r n ≤ (1 / 2) * run c r n :=
              mul_le_mul_of_nonneg_right h2 ih.1
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * r) := by linarith [ih.2]
          _ = (1 / 2 : ℝ) ^ (n + 1) * r := by ring
  refine ⟨fun n => ⟨(key n).1, ?_⟩, ?_, ?_⟩
  · have := (key n).2
    have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [hr.1, hr.2]
  · have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * r) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (key n).1) (fun n => (key n).2)
  · intro hr0 n
    induction n with
    | zero => simpa [run] using hr0
    | succ n ih =>
      simp only [run]
      exact mul_pos (by linarith [(hf (c n)).1]) ih
