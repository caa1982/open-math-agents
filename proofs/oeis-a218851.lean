import OMAStatements.S_oeis_a218851
import Mathlib

open OMA.S_oeis_a218851

lemma a218851_key (x : ℝ) (hx : 500000 ≤ x) :
    (x + Real.sin x / (2 * Real.sin (1/2))) * Real.log x + 3 ≤
      ((x + 2) + Real.sin (x + 2) / (2 * Real.sin (1/2))) * Real.log (x + 2) := by
  have hs : (0.46:ℝ) < Real.sin (1/2) := by
    have := Real.sin_gt_sub_cube (x := 1/2) (by norm_num)
    norm_num at this ⊢; linarith
  have hc : Real.cos (1/2) ≤ 0.879 := by
    have := Real.cos_bound (x := 1/2) (by rw [abs_of_pos (by norm_num)]; norm_num)
    have h2 := (abs_le.mp this).2
    norm_num at h2 ⊢; linarith
  have hc0 : 0 ≤ Real.cos (1/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hlog : 13 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have e : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have h1 := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 13 ≤ (2.7182818286:ℝ) ^ 13 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 13
      _ ≤ x := by norm_num; linarith
  have hmono : Real.log x ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
  have hdiff : Real.sin (x + 2) - Real.sin x =
      2 * (2 * Real.sin (1/2) * Real.cos (1/2)) * Real.cos (x + 1) := by
    rw [Real.sin_sub_sin, ← Real.sin_two_mul]; ring_nf
  set s := Real.sin (1/2) with hsdef
  set c := Real.cos (1/2) with hcdef
  set A := x + Real.sin x / (2 * s)
  set B := (x + 2) + Real.sin (x + 2) / (2 * s)
  set L := Real.log x
  set L2 := Real.log (x + 2)
  have hBA : B - A = 2 + 2 * c * Real.cos (x + 1) := by
    have hs0 : (2 * s) ≠ 0 := by positivity
    have : Real.sin (x + 2) / (2 * s) - Real.sin x / (2 * s) = 2 * c * Real.cos (x + 1) := by
      rw [← sub_div, hdiff]; field_simp
    simp only [B, A]; linarith
  have hk := Real.neg_one_le_cos (x + 1)
  have hBA' : 0.242 ≤ B - A := by
    rw [hBA]; nlinarith [mul_nonneg hc0 (show 0 ≤ Real.cos (x + 1) + 1 by linarith)]
  have h3 : 3 ≤ (B - A) * L := by nlinarith
  have hS : -2 ≤ Real.sin (x + 2) / (2 * s) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [Real.neg_one_le_sin (x + 2)]
  have hB0 : 0 ≤ B := by simp only [B]; linarith
  have h4 : 0 ≤ B * (L2 - L) := mul_nonneg hB0 (by linarith)
  have e : B * L2 = A * L + (B - A) * L + B * (L2 - L) := by ring
  linarith

lemma a218851_step (n : ℕ) (hn : 500000 ≤ n) : OMA.S_oeis_a218851.sequence n + 6 ≤ OMA.S_oeis_a218851.sequence (n + 2) := by
  unfold OMA.S_oeis_a218851.sequence
  push_cast
  have hk := a218851_key (n : ℝ) (by exact_mod_cast hn)
  have h1 : ⌊((n:ℝ) + Real.sin (n:ℝ) / (2 * Real.sin (1/2))) * Real.log (n:ℝ)⌋ + 3 ≤
      ⌊((n:ℝ) + 2 + Real.sin ((n:ℝ) + 2) / (2 * Real.sin (1/2))) * Real.log ((n:ℝ) + 2)⌋ := by
    rw [Int.le_floor]; push_cast
    linarith [Int.floor_le (((n:ℝ) + Real.sin (n:ℝ) / (2 * Real.sin (1/2))) * Real.log (n:ℝ))]
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a218851.main := by
  intro h
  have hb : StrictMono (![1, 2] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have H := h 2 ![1, 2] (by norm_num) hb (by intro i; fin_cases i <;> simp)
  apply H
  apply (Set.finite_lt_nat 500000).subset
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  by_contra hlt
  push_neg at hlt
  have h2 := hn.2 1
  have h3 := a218851_step n hlt
  simp at h2
  linarith
