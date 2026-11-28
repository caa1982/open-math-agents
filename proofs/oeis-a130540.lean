import OMAStatements.S_oeis_a130540
import Mathlib

open OMA.S_oeis_a130540

theorem icc_div (n : ℕ) (hn : 1 ≤ n) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 n).filter P, (if k ∣ n then g k else 0) =
      ∑ k ∈ n.divisors.filter P, g k := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨-, -⟩, hP, hk⟩
    exact ⟨⟨hk, by omega⟩, hP⟩
  · rintro ⟨⟨hk, -⟩, hP⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hk (by omega), Nat.le_of_dvd (by omega) hk⟩, hP, hk⟩

theorem even_div (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℤ) :
    ∑ d ∈ n.divisors.filter (fun d => Even d), f d =
      if Even n then ∑ e ∈ (n / 2).divisors, f (2 * e) else 0 := by
  split_ifs with he
  · obtain ⟨m, rfl⟩ := he
    have hm : (m + m) / 2 = m := by omega
    rw [hm]
    have : (m + m).divisors.filter (fun d => Even d) = m.divisors.image (fun e => 2 * e) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd, hne⟩, ⟨e, rfl⟩⟩
        refine ⟨e, ⟨?_, by omega⟩, by ring⟩
        rw [show m + m = 2 * m by ring, show e + e = 2 * e by ring] at hd
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
      · rintro ⟨e, ⟨he, hne⟩, rfl⟩
        refine ⟨⟨?_, by omega⟩, ⟨e, by ring⟩⟩
        rw [show m + m = 2 * m by ring]
        exact Nat.mul_dvd_mul_left 2 he
    rw [this, Finset.sum_image]
    intro x _ y _ h
    simpa using h
  · apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exfalso
    exact he (hd.2.two_dvd.trans hd.1.1 |> even_iff_two_dvd.mpr)

theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), T n k)
        = (if Even n then A007429 (n / 2) else 0) := by
  have h := icc_div n hn (fun k => Even k) (fun k => (sigma (n / k) : ℤ))
  have h2 := even_div n hn (fun k => (sigma (n / k) : ℤ))
  rw [h2] at h
  have : ((∑ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), T n k : ℕ) : ℤ) =
      ((if Even n then A007429 (n / 2) else 0 : ℕ) : ℤ) := by
    push_cast
    unfold T
    rw [show (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), ((if k ∣ n then sigma (n / k) else 0 : ℕ) : ℤ)) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), (if k ∣ n then (sigma (n / k) : ℤ) else 0) from
      Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)]
    rw [h]
    split_ifs with he
    · obtain ⟨m, rfl⟩ := he
      rw [show (m + m) / 2 = m by omega]
      unfold A007429 invMoebius
      push_cast
      conv_rhs => rw [← Nat.sum_div_divisors m]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [show (m + m) / (2 * e) = m / e by
        rw [show m + m = 2 * m by ring, Nat.mul_div_mul_left _ _ (by norm_num)]]
      unfold sigma
      push_cast
      rfl
    · rfl
  exact_mod_cast this

theorem odd_sum (d : ℕ) (hd : 1 ≤ d) :
    (A000593 d : ℤ) = (sigma d : ℤ) - 2 * (if Even d then (sigma (d / 2) : ℤ) else 0) := by
  unfold A000593 sigma
  have hsplit := Finset.sum_filter_add_sum_filter_not d.divisors (fun x => Even x) (fun x => (x : ℤ))
  have he := even_div d hd (fun x => (x : ℤ))
  have hodd : d.divisors.filter (fun x => ¬ Even x) = d.divisors.filter (fun x => Odd x) := by
    ext x; simp [Nat.not_even_iff_odd]
  rw [hodd] at hsplit
  push_cast
  rw [← hsplit, he]
  split_ifs
  · push_cast
    rw [Finset.mul_sum]
    ring_nf
  · ring

theorem part3 (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (T n k : ℤ)) = (A288417 n : ℤ) := by
  have hL : (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (T n k : ℤ)) =
      ∑ k ∈ n.divisors, ((sigma (n / k) : ℤ) - 2 * (if Even k then (sigma (n / k) : ℤ) else 0)) := by
    have h := icc_div n hn (fun _ => True)
      (fun k => (sigma (n / k) : ℤ) - 2 * (if Even k then (sigma (n / k) : ℤ) else 0))
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold T
    split_ifs with h1 h2
    · obtain ⟨j, rfl⟩ := h2
      rw [show j + j + 1 = 2 * j + 1 by ring, pow_succ, pow_mul]
      simp; ring
    · rw [Nat.not_even_iff_odd] at h2
      obtain ⟨j, rfl⟩ := h2
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]
      simp
    · simp
  rw [hL, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, even_div n hn]
  unfold A288417
  push_cast
  rw [Nat.sum_div_divisors n (fun d => (A000593 d : ℤ))]
  rw [Finset.sum_congr rfl (fun d hd => odd_sum d (Nat.pos_of_mem_divisors hd)),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, even_div n hn,
    Nat.sum_div_divisors n (fun d => (sigma d : ℤ))]
  split_ifs with he
  · obtain ⟨m, rfl⟩ := he
    rw [show (m + m) / 2 = m by omega]
    congr 2
    have e1 : ∀ e ∈ m.divisors, (sigma ((m + m) / (2 * e)) : ℤ) = sigma (m / e) := by
      intro e _
      rw [show (m + m) / (2 * e) = m / e by
        rw [show m + m = 2 * m by ring, Nat.mul_div_mul_left _ _ (by norm_num)]]
    have e2 : ∀ e : ℕ, (sigma (2 * e / 2) : ℤ) = sigma e := by
      intro e; rw [show 2 * e / 2 = e by omega]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl (fun e _ => e2 e),
      Nat.sum_div_divisors m (fun d => (sigma d : ℤ))]
  · rfl

theorem icc_divQ (n : ℕ) (hn : 1 ≤ n) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℚ) :
    ∑ k ∈ (Finset.Icc 1 n).filter P, (if k ∣ n then g k else 0) =
      ∑ k ∈ n.divisors.filter P, g k := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨-, -⟩, hP, hk⟩
    exact ⟨⟨hk, by omega⟩, hP⟩
  · rintro ⟨⟨hk, -⟩, hP⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hk (by omega), Nat.le_of_dvd (by omega) hk⟩, hP, hk⟩

theorem geo (k : ℕ) (hk : 1 ≤ k) :
    ((1 : PowerSeries ℚ) - PowerSeries.X ^ (2 * k))⁻¹ =
      PowerSeries.mk (fun i => if 2 * k ∣ i then (1 : ℚ) else 0) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [show 2 * k ≠ 0 by omega])]
  ext i
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk]
  by_cases hi : 2 * k ≤ i
  · rw [if_pos hi, if_neg (show i ≠ 0 by omega)]
    have hiff : (2 * k ∣ i ↔ 2 * k ∣ i - 2 * k) := by
      constructor
      · intro h; exact Nat.dvd_sub h dvd_rfl
      · intro h
        have := Nat.dvd_add h (dvd_refl (2 * k))
        rwa [Nat.sub_add_cancel hi] at this
    by_cases hd : 2 * k ∣ i
    · rw [if_pos hd, if_pos (hiff.mp hd)]; ring
    · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h))]; ring
  · rw [if_neg hi, sub_zero]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [if_neg h0, if_neg]
      intro h
      exact h0 (Nat.eq_zero_of_dvd_of_lt h (by omega))

theorem coeff_gf (n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (gf N) = ∑ k ∈ Finset.Icc 1 n, (sigma k : ℚ) * (if 2 * k ∣ n - k then 1 else 0) := by
  unfold gf
  rw [map_sum]
  have : ∀ k ∈ Finset.Icc 1 N, PowerSeries.coeff n ((sigma k : ℚ) • (PowerSeries.X ^ k *
      ((1 : PowerSeries ℚ) - PowerSeries.X ^ (2 * k))⁻¹)) =
      if k ≤ n then (sigma k : ℚ) * (if 2 * k ∣ n - k then 1 else 0) else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [geo k hk.1, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

theorem part1 (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (hN : n ≤ N) :
    ((∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k), T n k : ℕ) : ℚ) = PowerSeries.coeff n (gf N) := by
  rw [coeff_gf n N hN]
  push_cast
  unfold T
  rw [show (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k), ((if k ∣ n then sigma (n / k) else 0 : ℕ) : ℚ)) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k), (if k ∣ n then (sigma (n / k) : ℚ) else 0) from
      Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)]
  rw [icc_divQ n hn]
  have hR : ∑ k ∈ Finset.Icc 1 n, (sigma k : ℚ) * (if 2 * k ∣ n - k then 1 else 0) =
      ∑ k ∈ Finset.Icc 1 n, (if k ∣ n then (if Odd (n / k) then (sigma k : ℚ) else 0) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have iff : 2 * k ∣ n - k ↔ k ∣ n ∧ Odd (n / k) := by
      constructor
      · rintro ⟨t, ht⟩
        have hn' : n = k * (2 * t + 1) := by
          have : n = n - k + k := by omega
          rw [this, ht]; ring
        refine ⟨⟨2 * t + 1, hn'⟩, ?_⟩
        rw [hn', Nat.mul_div_cancel_left _ (by omega)]
        exact ⟨t, rfl⟩
      · rintro ⟨⟨q, hq⟩, ⟨t, ht⟩⟩
        rw [hq, Nat.mul_div_cancel_left _ (by omega)] at ht
        refine ⟨t, ?_⟩
        rw [hq, ht]
        rw [show k * (2 * t + 1) - k = 2 * k * t by
          rw [mul_add, mul_one, Nat.add_sub_cancel]; ring]
    by_cases h : 2 * k ∣ n - k
    · have h' := iff.mp h
      rw [if_pos h, if_pos h'.1, if_pos h'.2, mul_one]
    · rw [if_neg h, mul_zero]
      split_ifs with h1 h2
      · exact absurd (iff.mpr ⟨h1, h2⟩) h
      · rfl
      · rfl
  rw [hR]
  rw [show (∑ k ∈ Finset.Icc 1 n, (if k ∣ n then (if Odd (n / k) then (sigma k : ℚ) else 0) else 0)) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun _ => True), (if k ∣ n then (if Odd (n / k) then (sigma k : ℚ) else 0) else 0) by
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)]]
  rw [icc_divQ n hn (fun _ => True) (fun k => if Odd (n / k) then (sigma k : ℚ) else 0),
    Finset.filter_true_of_mem (fun _ _ => trivial), Finset.sum_filter]
  rw [← Nat.sum_div_divisors n (fun d => if Odd d then (sigma (n / d) : ℚ) else 0)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a130540.main := by
  intro n hn
  exact ⟨fun N hN => part1 n hn N hN, part2 n hn, part3 n hn⟩
