import OMAStatements.S_mo_275775
import Mathlib

open OMA.S_mo_275775
open Real Filter
open scoped Topology

lemma s19d_lt (b : ℝ) (hb : 0 ≤ b) (p q : ℕ) (hq : 0 < q) (h : b ^ q < (4 : ℝ) ^ p) :
    b < (4 : ℝ) ^ ((p : ℝ) / q) := by
  by_contra hc
  push_neg at hc
  have h1 : ((4 : ℝ) ^ ((p : ℝ) / q)) ^ q ≤ b ^ q :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hc q
  have h2 : ((4 : ℝ) ^ ((p : ℝ) / q)) ^ q = (4 : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  linarith

lemma s19d_case (m : ℕ) (hm6 : 6 ≤ m) (c0 : ℝ) (p q : ℕ) (hq : 0 < q)
    (hc : charge m = (p : ℝ) / q)
    (hC : 1 - (3.141592 / ((m : ℝ) + 1)) ^ 2 / 2 + 5 * (3.141592 / ((m : ℝ) + 1)) ^ 4 / 96 ≤ c0)
    (hpow : (4 * c0 ^ 2) ^ q < (4 : ℝ) ^ p) : berahaNext m < power m := by
  have hm : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set x := π / ((m : ℝ) + 1) with hx
  have hx0 : 3.141592 / ((m : ℝ) + 1) < x := div_lt_div_of_pos_right pi_gt_d6 hm1
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hm1]; linarith [pi_lt_d6]
  have hxpos : 0 < x := lt_trans (by positivity) hx0
  have hb := Real.cos_bound (x := x) (by rw [abs_of_pos hxpos]; exact hx1)
  rw [abs_of_pos hxpos] at hb
  have hcu : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
    have := (abs_le.mp hb).2; linarith
  have hcl : 0 ≤ cos x := by
    have := (abs_le.mp hb).1
    have : x ^ 4 ≤ 1 := pow_le_one₀ hxpos.le hx1
    have : x ^ 2 ≤ 1 := pow_le_one₀ hxpos.le hx1
    linarith
  set x0 := 3.141592 / ((m : ℝ) + 1) with hx0d
  have hx0pos : 0 < x0 := by positivity
  have hmono : 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) ≤ 1 - x0 ^ 2 / 2 + 5 * x0 ^ 4 / 96 := by
    have hs : x0 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0pos.le hx0.le 2
    have hs1 : x ^ 2 ≤ 1 := pow_le_one₀ hxpos.le hx1
    have hs0 : x0 ^ 2 ≤ 1 := le_trans hs hs1
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by nlinarith : (0 : ℝ) ≤ 1 / 2 - 5 * (x ^ 2 + x0 ^ 2) / 96)]
  have hcc : cos x ≤ c0 := by linarith
  have hb4 : berahaNext m ≤ 4 * c0 ^ 2 := by
    unfold berahaNext
    rw [← hx]
    have := pow_le_pow_left₀ hcl hcc 2
    linarith
  have hbn : 0 ≤ berahaNext m := by unfold berahaNext; positivity
  unfold power
  rw [hc]
  apply s19d_lt _ hbn p q hq
  calc berahaNext m ^ q ≤ (4 * c0 ^ 2) ^ q := pow_le_pow_left₀ hbn hb4 q
    _ < _ := hpow

lemma s19d_big (m : ℕ) (hm : 11 ≤ m) : berahaNext m < power m := by
  have hmr : (11 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set x := π / ((m : ℝ) + 1) with hx
  have hxpos : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hm1]; linarith [pi_lt_d6]
  have hcos := Real.cos_lt_one_div_sqrt_sq_add_one (x := x) (by linarith [pi_pos])
    (by linarith [pi_gt_d6]) hxpos.ne'
  have hcl : 0 ≤ cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_gt_d6]⟩
  have hsq : cos x ^ 2 < 1 / (x ^ 2 + 1) := by
    have h0 : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have := pow_lt_pow_left₀ hcos hcl two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
  set L := Real.log 4 with hL
  have hL4 : L < 1.3863 := by
    rw [hL, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lt_d9]
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  set N : ℝ := (m : ℝ) * ((m : ℝ) + 1) with hN
  have hNpos : 0 < N := by positivity
  set y := 6 * L / N with hy
  have hpow : power m = 4 * Real.exp (-y) := by
    unfold power charge
    rw [Real.rpow_def_of_pos (by norm_num), ← hL]
    rw [show L * (1 - 6 / ((m : ℝ) * ((m : ℝ) + 1))) = L + -y by rw [hy, hN]; ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  have hexp : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hkey : 1 / (x ^ 2 + 1) ≤ 1 - y := by
    rw [div_le_iff₀ (by positivity)]
    have hpi2 : (9.8696 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_d6]
    have hpi2' : π ^ 2 ≤ (9.8697 : ℝ) := by nlinarith [pi_lt_d6, pi_pos]
    have hxx : x ^ 2 = π ^ 2 / ((m : ℝ) + 1) ^ 2 := by rw [hx, div_pow]
    have hyy : y * (x ^ 2 + 1) ≤ x ^ 2 := by
      rw [hxx, hy, hN]
      rw [show 6 * L / ((m : ℝ) * ((m : ℝ) + 1)) * (π ^ 2 / ((m : ℝ) + 1) ^ 2 + 1) =
        6 * L * (π ^ 2 + ((m : ℝ) + 1) ^ 2) / ((m : ℝ) * ((m : ℝ) + 1) ^ 3) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 6 * L * (π ^ 2 + ((m : ℝ) + 1) ^ 2) ≤ π ^ 2 * ((m : ℝ) * ((m : ℝ) + 1)) := by
        nlinarith [mul_le_mul_of_nonneg_right hL4.le (by positivity : (0 : ℝ) ≤ π ^ 2 + ((m : ℝ) + 1) ^ 2)]
      have hp : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hp.le]
    nlinarith
  unfold berahaNext
  rw [← hx, hpow]
  linarith

lemma s19d_strict (m : ℕ) (hm : 4 ≤ m) : berahaNext m < power m := by
  rcases (by omega : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ 11 ≤ m) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hb : berahaNext 4 = (3 + √5) / 2 := by
      unfold berahaNext
      rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num, cos_pi_div_five]
      ring_nf; rw [h5]; ring
    have hs : √5 ≤ 2.23608 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    unfold power
    rw [hb, show charge 4 = ((7 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) by unfold charge; norm_num]
    apply s19d_lt _ (by positivity) 7 10 (by norm_num)
    calc ((3 + √5) / 2) ^ 10 ≤ (2.61804 : ℝ) ^ 10 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 10
      _ < 4 ^ 7 := by norm_num
  · have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hb : berahaNext 5 = 3 := by
      unfold berahaNext
      rw [show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num, cos_pi_div_six]
      ring_nf; rw [h3]
    unfold power
    rw [hb, show charge 5 = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by unfold charge; norm_num]
    apply s19d_lt _ (by positivity) 4 5 (by norm_num)
    norm_num
  · exact s19d_case 6 (by norm_num) (451 / 500) 6 7 (by norm_num) (by unfold charge; norm_num)
      (by norm_num) (by norm_num)
  · exact s19d_case 7 (by norm_num) (37 / 40) 25 28 (by norm_num) (by unfold charge; norm_num)
      (by norm_num) (by norm_num)
  · exact s19d_case 8 (by norm_num) (47 / 50) 11 12 (by norm_num) (by unfold charge; norm_num)
      (by norm_num) (by norm_num)
  · exact s19d_case 9 (by norm_num) (119 / 125) 14 15 (by norm_num) (by unfold charge; norm_num)
      (by norm_num) (by norm_num)
  · exact s19d_case 10 (by norm_num) (24 / 25) 52 55 (by norm_num) (by unfold charge; norm_num)
      (by norm_num) (by norm_num)
  · exact s19d_big m h

lemma s19d_eq2 : berahaNext 2 = power 2 := by
  unfold berahaNext power charge
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, cos_pi_div_three]
  norm_num

lemma s19d_eq3 : berahaNext 3 = power 3 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold berahaNext power charge
  rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, cos_pi_div_four]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [show (1 : ℝ) - 6 / ((3 : ℕ) * 4) = 1 / 2 by norm_num, h4]
  ring_nf; rw [h2]

lemma s19d_lim : Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (power m - berahaNext m)) atTop
    (𝓝 (4 * (π ^ 2 - 6 * Real.log 4))) := by
  set L := Real.log 4 with hL
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  have hL4 : L < 1.3863 := by
    rw [hL, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_lt_d9]
  -- the three pieces
  set A : ℕ → ℝ := fun m => (m : ℝ) * (m + 1) *
    (Real.exp (-(6 * L / ((m : ℝ) * (m + 1)))) - 1 + 6 * L / ((m : ℝ) * (m + 1))) with hA
  set B : ℕ → ℝ := fun m => ((m : ℝ) + 1) * Real.sin (π / ((m : ℝ) + 1)) with hB
  set C : ℕ → ℝ := fun m => (m : ℝ) / ((m : ℝ) + 1) with hC
  have hNtop : Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hM1top : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hAlim : Tendsto A atTop (𝓝 0) := by
    have hb : Tendsto (fun m : ℕ => 36 * L ^ 2 / ((m : ℝ) * ((m : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hNtop
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm
    set N : ℝ := (m : ℝ) * ((m : ℝ) + 1) with hN
    have hN12 : 12 ≤ N := by nlinarith
    have hNpos : 0 < N := by linarith
    set y := 6 * L / N with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := by rw [hy, div_le_one hNpos]; linarith
    have h := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
    have e : A m = N * (Real.exp (-y) - 1 - -y) := by simp only [hA, hN, hy]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hNpos]
    calc N * |Real.exp (-y) - 1 - -y| ≤ N * (-y) ^ 2 := mul_le_mul_of_nonneg_left h hNpos.le
      _ = 36 * L ^ 2 / N := by rw [hy]; field_simp; ring
  have hBlim : Tendsto B atTop (𝓝 π) := by
    have hlow : Tendsto (fun m : ℕ => π - π ^ 3 / 6 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 π) := by
      have := (tendsto_const_nhds (x := π ^ 3 / 6)).div_atTop hM1top
      simpa using (tendsto_const_nhds (x := π)).sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m => ?_) (fun m => ?_)
    · have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hx : 0 < π / ((m : ℝ) + 1) := by positivity
      have := Real.sin_gt_sub_cube hx
      simp only [hB]
      have e : π - π ^ 3 / 6 / ((m : ℝ) + 1) ^ 2 =
          ((m : ℝ) + 1) * (π / ((m : ℝ) + 1) - (π / ((m : ℝ) + 1)) ^ 3 / 6) := by
        field_simp
      rw [e]
      exact (mul_lt_mul_of_pos_left this hm1).le
    · have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hx : 0 < π / ((m : ℝ) + 1) := by positivity
      have := Real.sin_lt hx
      simp only [hB]
      have e : π = ((m : ℝ) + 1) * (π / ((m : ℝ) + 1)) := by field_simp
      calc ((m : ℝ) + 1) * Real.sin (π / ((m : ℝ) + 1)) ≤ ((m : ℝ) + 1) * (π / ((m : ℝ) + 1)) :=
            (mul_lt_mul_of_pos_left this hm1).le
        _ = π := e.symm
  have hClim : Tendsto C atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have hlim : Tendsto (fun m => 4 * A m - 24 * L + 4 * (C m * B m ^ 2)) atTop
      (𝓝 (4 * 0 - 24 * L + 4 * (1 * π ^ 2))) :=
    ((hAlim.const_mul 4).sub_const _).add ((hClim.mul (hBlim.pow 2)).const_mul 4)
  rw [show 4 * (π ^ 2 - 6 * L) = 4 * 0 - 24 * L + 4 * (1 * π ^ 2) by ring]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm0 : (0 : ℝ) < m := by linarith
  have hpow : power m = 4 * Real.exp (-(6 * L / ((m : ℝ) * (m + 1)))) := by
    unfold power charge
    rw [Real.rpow_def_of_pos (by norm_num), ← hL]
    rw [show L * (1 - 6 / ((m : ℝ) * ((m : ℝ) + 1))) = L + -(6 * L / ((m : ℝ) * (m + 1))) by ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  have hcs := Real.cos_sq_add_sin_sq (π / ((m : ℝ) + 1))
  simp only [hA, hB, hC]
  unfold berahaNext
  rw [hpow]
  have hc2 : Real.cos (π / ((m : ℝ) + 1)) ^ 2 = 1 - Real.sin (π / ((m : ℝ) + 1)) ^ 2 := by linarith
  rw [hc2]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := by
  refine ⟨fun m hm => ?_, s19d_lim⟩
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | h
  · exact ⟨s19d_eq2.le, ⟨fun _ => Or.inl rfl, fun _ => s19d_eq2⟩⟩
  · exact ⟨s19d_eq3.le, ⟨fun _ => Or.inr rfl, fun _ => s19d_eq3⟩⟩
  · have := s19d_strict m h
    refine ⟨this.le, fun he => ?_, fun ho => ?_⟩
    · exact absurd he (ne_of_lt this)
    · omega
