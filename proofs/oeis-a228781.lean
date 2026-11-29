import OMAStatements.S_oeis_a228781
import Mathlib

open OMA.S_oeis_a228781

open Finset

theorem AW_tele (x : ℝ) (M : ℕ) :
    (∑ k ∈ Icc 1 M, 2 * Real.sin (k * x)) * Real.sin (x / 2) =
      Real.cos (x / 2) - Real.cos ((2 * M + 1) * x / 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), add_mul, ih]
    have e := Real.two_mul_sin_mul_sin (((M + 1 : ℕ) : ℝ) * x) (x / 2)
    rw [show ((M + 1 : ℕ) : ℝ) * x - x / 2 = (2 * M + 1) * x / 2 by push_cast; ring,
      show ((M + 1 : ℕ) : ℝ) * x + x / 2 = (2 * ((M + 1 : ℕ) : ℝ) + 1) * x / 2 by push_cast; ring] at e
    linear_combination e

theorem AW_split (f : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ i ∈ range n, f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

theorem AW_reI (j : ℕ) : (Complex.I ^ (2 * j)).re = (-1) ^ j ∧ (Complex.I ^ (2 * j + 1)).re = 0 := by
  have h : Complex.I ^ (2 * j) = ((-1 : ℝ) ^ j : ℝ) := by
    rw [pow_mul, Complex.I_sq]
    push_cast
    ring
  constructor
  · rw [h, Complex.ofReal_re]
  · rw [pow_succ, h, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

theorem AW_root (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ i ∈ range ((p - 1) / 2 + 1),
      ((-1 : ℝ) ^ ((p - 1) / 2 - i) * (p.choose (2 * i + 1) : ℝ)) * S2 p ^ i = 0 := by
  set m := (p - 1) / 2 with hm
  have hpm : p = 2 * m + 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set x : ℝ := Real.pi / p with hx
  set θ : ℝ := x / 2 with hθ
  have hθpos : 0 < θ := by positivity
  have hθlt : θ < Real.pi / 2 := by
    rw [hθ, hx]
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith [Real.pi_pos])
  have hco : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθlt⟩
  set c : ℝ := Real.cos θ / Real.sin θ with hc
  have hc0 : c ≠ 0 := by positivity
  -- the sum of chords
  have hsum : ∑ k ∈ Icc 1 m, 2 * Real.sin (k * Real.pi / p) = c := by
    have e := AW_tele x m
    have e2 : (2 * (m : ℝ) + 1) * x / 2 = Real.pi / 2 := by
      rw [hx]
      have : (2 * (m : ℝ) + 1) = p := by exact_mod_cast hpm.symm
      rw [this]
      field_simp
    rw [e2, Real.cos_pi_div_two, sub_zero] at e
    have e3 : ∑ k ∈ Icc 1 m, 2 * Real.sin (k * Real.pi / p) = ∑ k ∈ Icc 1 m, 2 * Real.sin (k * x) := by
      apply sum_congr rfl
      intro k _
      rw [hx, mul_div_assoc]
    rw [e3, hc, eq_div_iff hs.ne']
    exact e
  have hS2 : S2 p = c ^ 2 := by
    unfold S2
    rw [← hm, hsum]
  -- complex part
  have hz : ((c : ℂ) + Complex.I) * (Real.sin θ : ℂ) = Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_mul, ← Complex.ofReal_mul,
      hc, div_mul_cancel₀ _ hs.ne']
    ring
  have hzp : (((c : ℂ) + Complex.I) ^ p) * (((Real.sin θ) ^ p : ℝ) : ℂ) = Complex.I := by
    rw [Complex.ofReal_pow, ← mul_pow, hz, ← Complex.exp_nat_mul]
    have : (p : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi / 2 : ℝ) * Complex.I := by
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [hθ, hx]
      push_cast
      field_simp
    rw [this]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hre : (((c : ℂ) + Complex.I) ^ p).re = 0 := by
    have := congrArg Complex.re hzp
    rw [Complex.re_mul_ofReal, Complex.I_re] at this
    have hsp : (Real.sin θ) ^ p ≠ 0 := pow_ne_zero _ hs.ne'
    exact (mul_eq_zero.1 this).resolve_right hsp
  rw [add_pow, hpm, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, AW_split, Complex.add_re,
    Complex.re_sum, Complex.re_sum] at hre
  have hev : ∀ i ∈ range (m + 1), ((c : ℂ) ^ (2 * i) * Complex.I ^ (2 * m + 1 - 2 * i) *
      ((2 * m + 1).choose (2 * i) : ℂ)).re = 0 := by
    intro i hi
    simp only [mem_range] at hi
    rw [show 2 * m + 1 - 2 * i = 2 * (m - i) + 1 by omega]
    rw [show ((c : ℂ) ^ (2 * i) * Complex.I ^ (2 * (m - i) + 1) * ((2 * m + 1).choose (2 * i) : ℂ)) =
      (((c ^ (2 * i) * ((2 * m + 1).choose (2 * i) : ℝ)) : ℝ) : ℂ) * Complex.I ^ (2 * (m - i) + 1) by
        push_cast; ring]
    rw [Complex.re_ofReal_mul, (AW_reI (m - i)).2, mul_zero]
  have hod : ∀ i ∈ range (m + 1), ((c : ℂ) ^ (2 * i + 1) * Complex.I ^ (2 * m + 1 - (2 * i + 1)) *
      ((2 * m + 1).choose (2 * i + 1) : ℂ)).re =
      c * (((-1 : ℝ) ^ (m - i) * ((2 * m + 1).choose (2 * i + 1) : ℝ)) * (c ^ 2) ^ i) := by
    intro i hi
    simp only [mem_range] at hi
    rw [show 2 * m + 1 - (2 * i + 1) = 2 * (m - i) by omega]
    rw [show ((c : ℂ) ^ (2 * i + 1) * Complex.I ^ (2 * (m - i)) * ((2 * m + 1).choose (2 * i + 1) : ℂ)) =
      (((c ^ (2 * i + 1) * ((2 * m + 1).choose (2 * i + 1) : ℝ)) : ℝ) : ℂ) * Complex.I ^ (2 * (m - i)) by
        push_cast; ring]
    rw [Complex.re_ofReal_mul, (AW_reI (m - i)).1]
    ring
  rw [sum_congr rfl hev, sum_const_zero, zero_add, sum_congr rfl hod, ← mul_sum] at hre
  have hfin := (mul_eq_zero.1 hre).resolve_left hc0
  rw [hS2, ← hfin]
  rw [hpm]

noncomputable def AWZ (p : ℕ) : Polynomial ℤ :=
  ∑ i ∈ range ((p - 1) / 2 + 1),
    Polynomial.C ((-1 : ℤ) ^ ((p - 1) / 2 - i) * (p.choose (2 * i + 1) : ℤ)) * Polynomial.X ^ i

theorem AW_coeff (p j : ℕ) : (AWZ p).coeff j =
    if j < (p - 1) / 2 + 1 then (-1 : ℤ) ^ ((p - 1) / 2 - j) * (p.choose (2 * j + 1) : ℤ) else 0 := by
  unfold AWZ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a228781.main := by
  intro p hp hp2
  set m := (p - 1) / 2 with hm
  have hpm : p = 2 * m + 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    omega
  have hm1 : 1 ≤ m := by
    have := hp.two_le
    omega
  have hc := AW_coeff p
  rw [← hm] at hc
  have htop : (AWZ p).coeff m = 1 := by
    rw [hc]
    simp [show 2 * m + 1 = p by omega]
  have hdeg : (AWZ p).natDegree = m := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hc]
      have : ¬ j < m + 1 := by
        have : m < j := by exact_mod_cast hj
        omega
      simp [this]
    · rw [htop]
      norm_num
  have hmon : (AWZ p).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).2 hpZ
  have hE : (AWZ p).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      exact hpZ.not_dvd_one
    · intro n hn
      rw [hdeg] at hn
      rw [hc, if_pos (by omega), Ideal.mem_span_singleton]
      apply Dvd.dvd.mul_left
      exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
    · rw [hc, if_pos (by omega), Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      simp only [mul_zero, zero_add, Nat.choose_one_right] at h
      have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
        rcases neg_one_pow_eq_or ℤ (m - 0) with e | e
        · rw [e, one_mul] at h
          exact h
        · rw [e, neg_one_mul, dvd_neg] at h
          exact h
      have h3 : (p : ℤ) * p ∣ p * 1 := by
        rw [mul_one, ← pow_two]
        exact h2
      have h4 := (mul_dvd_mul_iff_left hpZ.ne_zero).1 h3
      exact hpZ.not_dvd_one h4
  have hirr : Irreducible (AWZ p) := hE.irreducible hP hmon.isPrimitive (by omega)
  have hirrQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).1 hirr
  have hmap : (AWZ p).map (Int.castRingHom ℚ) = mustonen p := by
    unfold AWZ mustonen
    rw [Polynomial.map_sum]
    apply sum_congr rfl
    intro i _
    simp
  rw [hmap] at hirrQ
  have hmonQ : (mustonen p).Monic := by
    rw [← hmap]
    exact hmon.map _
  have hroot : Polynomial.aeval (S2 p) (mustonen p) = 0 := by
    have := AW_root p hp hp2
    unfold mustonen
    rw [map_sum]
    rw [← this]
    apply sum_congr rfl
    intro i _
    simp
  exact (minpoly.eq_of_irreducible_of_monic hirrQ hroot hmonQ).symm
