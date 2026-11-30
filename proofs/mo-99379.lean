import OMAStatements.S_mo_99379
import Mathlib

open OMA.S_mo_99379

theorem rt1_rf_succ (x : ℂ) (n : ℕ) :
    risingFactorial x (n+1) = risingFactorial x n * (x + n) := by
  unfold risingFactorial
  rw [Fin.prod_univ_castSucc]
  simp

theorem rt1_rf_one (k : ℕ) : risingFactorial 1 k = (Nat.factorial k : ℂ) := by
  induction k with
  | zero => simp [risingFactorial]
  | succ k ih =>
    rw [rt1_rf_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem rt1_rf_neg (m : ℕ) : risingFactorial (-1) (m+2) = 0 := by
  induction m with
  | zero => rw [rt1_rf_succ]; norm_num
  | succ m ih => rw [rt1_rf_succ, ih, zero_mul]

theorem rt1_g1 (k : ℕ) : gaussianCoeff 1 1 1 1 k = 1 := by
  have hf : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [gaussianCoeff, rt1_rf_one, one_pow, mul_one]
  field_simp

theorem rt1_g2 (m : ℕ) : gaussianCoeff (-1) 1 2 1 m =
    if m = 0 then 1 else if m = 1 then -2⁻¹ else 0 := by
  rcases m with _ | _ | m
  · simp [gaussianCoeff, risingFactorial]
  · simp [gaussianCoeff, risingFactorial]
    norm_num
  · simp [gaussianCoeff, rt1_rf_neg]

theorem rt1_part1 (n : ℕ) : productExampleCoeff n = if n = 0 then 1 else (2 : ℂ)⁻¹ := by
  have e : productExampleCoeff n = ∑ m ∈ Finset.range (n+1), gaussianCoeff (-1) 1 2 1 m := by
    unfold productExampleCoeff
    simp only [rt1_g1, one_mul]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    congr 1
    omega
  rw [e]
  clear e
  induction n with
  | zero => simp [rt1_g2]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, rt1_g2]
    rcases n with _ | n
    · norm_num
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  refine ⟨rt1_part1, ?_⟩
  rintro ⟨p, q, a, b, w, h⟩
  have hne : ∀ n, hypergeometricCoeff a b w n ≠ 0 := fun n => by
    rw [h, rt1_part1]
    split_ifs <;> norm_num
  have hN : ∀ n, (∏ i, risingFactorial (a i) n) ≠ 0 := fun n hz =>
    hne n (by simp [hypergeometricCoeff, hz])
  have hD : ∀ n, (∏ j, risingFactorial (b j) n) ≠ 0 := fun n hz =>
    hne n (by simp [hypergeometricCoeff, hz])
  have hw : w ≠ 0 := fun hz => hne 1 (by simp [hypergeometricCoeff, hz])
  have hNs : ∀ n, (∏ i, risingFactorial (a i) (n+1)) =
      (∏ i, risingFactorial (a i) n) * ∏ i, (a i + (n:ℂ)) := by
    intro n
    simp only [rt1_rf_succ, Finset.prod_mul_distrib]
  have hDs : ∀ n, (∏ j, risingFactorial (b j) (n+1)) =
      (∏ j, risingFactorial (b j) n) * ∏ j, (b j + (n:ℂ)) := by
    intro n
    simp only [rt1_rf_succ, Finset.prod_mul_distrib]
  have hP : ∀ n : ℕ, (∏ i, (a i + (n:ℂ))) ≠ 0 := fun n hz => hN (n+1) (by rw [hNs, hz, mul_zero])
  have hQ : ∀ n : ℕ, (∏ j, (b j + (n:ℂ))) ≠ 0 := fun n hz => hD (n+1) (by rw [hDs, hz, mul_zero])
  have step : ∀ n : ℕ, hypergeometricCoeff a b w (n+1) = hypergeometricCoeff a b w n *
      ((∏ i, (a i + (n:ℂ))) * w / ((∏ j, (b j + (n:ℂ))) * ((n:ℂ)+1))) := by
    intro n
    have hf : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hD' := hD n
    have hQ' := hQ n
    simp only [hypergeometricCoeff, hNs, hDs, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have rel : ∀ n : ℕ, 1 ≤ n → (∏ i, (a i + (n:ℂ))) * w = (∏ j, (b j + (n:ℂ))) * ((n:ℂ)+1) := by
    intro n hn
    have hn1 : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e := step n
    rw [h, h, rt1_part1, rt1_part1, if_neg (by omega), if_neg (by omega)] at e
    have e2 : (∏ i, (a i + (n:ℂ))) * w / ((∏ j, (b j + (n:ℂ))) * ((n:ℂ)+1)) = 1 := by
      have := mul_left_cancel₀ (by norm_num : (2:ℂ)⁻¹ ≠ 0) (e.symm.trans (mul_one _).symm)
      exact this
    rwa [div_eq_one_iff_eq (mul_ne_zero (hQ n) hn1)] at e2
  have rel0 : (∏ i, (a i + ((0:ℕ):ℂ))) * w * 2 = (∏ j, (b j + ((0:ℕ):ℂ))) := by
    have e := step 0
    rw [h, h, rt1_part1, rt1_part1, if_pos rfl, if_neg (by omega)] at e
    have hQ' := hQ 0
    rw [one_mul, Nat.cast_zero, zero_add, mul_one] at e
    simp only [Nat.cast_zero] at hQ' ⊢
    rw [eq_div_iff hQ'] at e
    linear_combination (-2) * e
  open Polynomial in
  have poly : (C w * ∏ i, (C (a i) + X) - (X + 1) * ∏ j, (C (b j) + X) : ℂ[X]) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℂ)))
    · rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_mul, eval_C, eval_prod, eval_add,
        eval_X, eval_one]
      have := rel (n+1) (by omega)
      rw [sub_eq_zero]
      linear_combination this
    · exact Set.infinite_range_of_injective (fun x y hxy => by
        have : ((x + 1 : ℕ) : ℂ) = ((y + 1 : ℕ) : ℂ) := hxy
        exact_mod_cast Nat.succ_injective (Nat.cast_injective this))
  have e0 := congrArg (Polynomial.eval 0) poly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at e0
  simp only [Nat.cast_zero] at rel0
  have hP0 := hP 0
  simp only [Nat.cast_zero] at hP0
  have : (∏ i, (a i + 0)) * w = 0 := by linear_combination rel0 - e0
  exact mul_ne_zero hP0 hw this
