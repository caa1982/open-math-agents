import OMAStatements.S_mo_362866
import Mathlib

open OMA.S_mo_362866

open Filter Real

namespace HV18y

lemma S0_ge (q : ℝ) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (q - 1) := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
  have := Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) ^ (q - 1))
    (fun k _ => by positivity) h1
  simpa using this

lemma S1_pos (q : ℝ) (n : ℕ) (hn : 1 ≤ n) : 0 < ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ q := by
  apply Finset.sum_pos (fun k hk => ?_) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
  have : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
  positivity

lemma S1_le (q : ℝ) (hq1 : -1 < q) (hq0 : q < 0) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ q ≤ 2 * (n : ℝ) ^ (1 + q / 2) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpt : ∀ k ∈ Finset.Icc 1 n, (k : ℝ) ^ q ≤
      (if k * k ≤ n then (1:ℝ) else 0) + (n : ℝ) ^ (q / 2) := by
    intro k hk
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    split_ifs with h
    · have : (k:ℝ) ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 hq0.le
      have : 0 ≤ (n : ℝ) ^ (q / 2) := by positivity
      linarith
    · have hlt : (n:ℝ) < (k:ℝ) ^ 2 := by
        have : n < k * k := by omega
        rw [sq]; exact_mod_cast this
      have hsq : Real.sqrt n ≤ k := by
        rw [Real.sqrt_le_left (by positivity)]; linarith
      have : (n : ℝ) ^ (q / 2) = (Real.sqrt n) ^ q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
      rw [this]
      have := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (by linarith)) hsq hq0.le
      linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hc : ∑ k ∈ Finset.Icc 1 n, (if k * k ≤ n then (1:ℝ) else 0) ≤ Real.sqrt n := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.Icc 1 n).filter (fun k => k * k ≤ n) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1.1, Nat.le_sqrt.2 hk.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    calc (((Finset.Icc 1 n).filter (fun k => k * k ≤ n)).card : ℝ) ≤ (Nat.sqrt n : ℝ) := by
          exact_mod_cast (by omega : ((Finset.Icc 1 n).filter (fun k => k * k ≤ n)).card ≤ Nat.sqrt n)
      _ ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have e1 : ((n + 1 - 1 : ℕ) : ℝ) * (n : ℝ) ^ (q / 2) = (n : ℝ) ^ (1 + q / 2) := by
    rw [Nat.add_sub_cancel, Real.rpow_add (by linarith), Real.rpow_one]
  have e2 : Real.sqrt n ≤ (n : ℝ) ^ (1 + q / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  linarith

lemma ratio_ge (q : ℝ) (hq1 : -1 < q) (hq0 : q < 0) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-q / 2) / 2 ≤ (n : ℝ) / lehmer q n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold lehmer
  have h0 := S0_ge q n hn
  have h1 := S1_pos q n hn
  have h2 := S1_le q hq1 hq0 n hn
  rw [div_div_eq_mul_div, le_div_iff₀ h1]
  have e : (n : ℝ) ^ (-q / 2) / 2 * (2 * (n : ℝ) ^ (1 + q / 2)) = n := by
    have h3 : (n:ℝ) ^ (-q / 2) * (n:ℝ) ^ (1 + q / 2) = n := by
      rw [← Real.rpow_add (by linarith)]; ring_nf; exact Real.rpow_one _
    rw [show (n:ℝ) ^ (-q / 2) / 2 * (2 * (n:ℝ) ^ (1 + q / 2)) =
      (n:ℝ) ^ (-q / 2) * (n:ℝ) ^ (1 + q / 2) by ring, h3]
  have hp : 0 ≤ (n : ℝ) ^ (-q / 2) / 2 := by positivity
  calc (n : ℝ) ^ (-q / 2) / 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ q
      ≤ (n : ℝ) ^ (-q / 2) / 2 * (2 * (n : ℝ) ^ (1 + q / 2)) := mul_le_mul_of_nonneg_left h2 hp
    _ = n := e
    _ ≤ n * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (q - 1) := by nlinarith

lemma sigma_le (n : ℕ) : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have : ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
    rw [ArithmeticFunction.sigma_one_apply]
    calc ∑ d ∈ n.divisors, d ≤ ∑ _d ∈ n.divisors, n :=
          Finset.sum_le_sum fun d hd => Nat.divisor_le hd
      _ = n.divisors.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
      _ = n ^ 2 := (sq n).symm
  exact_mod_cast this

end HV18y

open HV18y in
theorem OMA.solution : type_of% @OMA.S_mo_362866.main := by
  intro q hq1 hq0
  set s := -q / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hlo := (isLittleO_log_rpow_atTop hs0).bound (show (0:ℝ) < 1 / 4 by norm_num)
  have hbig := (tendsto_rpow_atTop hs0).eventually_ge_atTop (2 * Real.exp 2)
  have hev := (hlo.and (hbig.and (eventually_ge_atTop (1:ℝ)))).natCast_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := by have := le_max_right N 2; omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  set Y := (n : ℝ) ^ s / 2 with hY
  have hR := ratio_ge q hq1 hq0 n hn1
  rw [← hs] at hR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h3),
    abs_of_nonneg (by positivity)] at h1
  have hYe : Real.exp 2 ≤ Y := by rw [hY]; linarith
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 2) hYe
  have hlogY : 2 ≤ Real.log Y := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hYe
  have hexpY : (n : ℝ) ^ 2 ≤ Real.exp Y := by
    rw [← Real.exp_log hnpos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    rw [hY]; push_cast; linarith
  have hX : Y ≤ (n : ℝ) / lehmer q n := hR
  have hXpos : 0 < (n : ℝ) / lehmer q n := lt_of_lt_of_le hYpos hX
  have hlogX : Real.log Y ≤ Real.log ((n : ℝ) / lehmer q n) := Real.log_le_log hYpos hX
  have hexpX : Real.exp Y ≤ Real.exp ((n : ℝ) / lehmer q n) := Real.exp_le_exp.2 hX
  have hsig := sigma_le n
  have hn2 : (0:ℝ) < (n : ℝ) ^ 2 := by positivity
  calc ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := hsig
    _ < (n : ℝ) ^ 2 * 2 := by linarith
    _ ≤ Real.exp Y * Real.log Y := mul_le_mul hexpY hlogY (by norm_num) (Real.exp_pos _).le
    _ ≤ Real.exp ((n : ℝ) / lehmer q n) * Real.log ((n : ℝ) / lehmer q n) :=
        mul_le_mul hexpX hlogX (by linarith) (Real.exp_pos _).le
