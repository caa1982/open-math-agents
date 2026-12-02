import FormalConjectures.ErdosProblems.«1109»

open Finset MeasureTheory Complex
open scoped Pointwise ComplexConjugate

namespace OMA.E1109
noncomputable section

private def freq (a : ℕ) : ℂ := a * (2 * Real.pi * I)
private def wave (a : ℕ) (t : ℝ) : ℂ := exp (freq a * t)
private def poly (A : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ := ∑ a ∈ A, c a * wave a t
private lemma wave_cont (a : ℕ) : Continuous (wave a) := by unfold wave; fun_prop
private lemma poly_cont (A : Finset ℕ) (c : ℕ → ℂ) : Continuous (poly A c) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (wave_cont a)

private lemma prime_energy (A : Finset ℕ) (hA : ∀ n ∈ A + A, Squarefree n) {p : ℕ} (hp : p.Prime) :
    (A.card : ℝ) ^ 2 ≤ ∑ j ∈ (range (p ^ 2)).erase 0, ‖poly A (fun _ => 1) ((j : ℝ) / (p ^ 2 : ℕ))‖ ^ 2 := by
  let m := p ^ 2; have hm : 0 < m := pow_pos hp.pos _
  let z := exp (2 * Real.pi * I / m); have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  let F (j : ℕ) := poly A (fun _ => 1) ((j : ℝ) / m)
  have hF j : F j = ∑ a ∈ A, (z ^ a) ^ j := sum_congr rfl fun a _ => by
    simp only [one_mul, z, ← Complex.exp_nat_mul, wave, freq, ofReal_div, ofReal_natCast]; congr 1; ring
  have hsum : ∑ j ∈ range m, F j ^ 2 = 0 := by
    simp_rw [hF, pow_two, sum_mul, mul_sum]; rw [sum_comm]
    refine sum_eq_zero fun a ha => ?_
    rw [sum_comm]; refine sum_eq_zero fun b hb => ?_
    have hn : z ^ (a + b) ≠ 1 := fun h =>
      Nat.squarefree_iff_prime_squarefree.1 (hA _ (add_mem_add ha hb)) p hp
        (by simpa [m, pow_two] using (hz.pow_eq_one_iff_dvd _).1 h)
    have h := geom_sum_mul (z ^ (a + b)) m
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self] at h
    simpa only [← mul_pow, ← pow_add] using (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hn)
  have hs := sum_erase_add (range m) (fun j => F j ^ 2) (mem_range.2 hm)
  rw [hsum, show F 0 = A.card by simp [hF]] at hs
  have h := norm_sum_le ((range m).erase 0) (fun j => F j ^ 2)
  rw [eq_neg_of_add_eq_zero_left hs] at h
  simpa [F, m, norm_pow] using h

private lemma poly_energy (A : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly A c t‖ ^ 2) = ∑ a ∈ A, ‖c a‖ ^ 2 := by
  have orth (a b : ℕ) : (∫ t in (0 : ℝ)..1, conj (wave a t) * wave b t) = if a = b then 1 else 0 := by
    have h t : conj (wave a t) * wave b t = exp ((freq b - freq a) * t) := by
      simp only [wave, ← Complex.exp_conj, map_mul, conj_ofReal, ← Complex.exp_add, freq, map_natCast, map_ofNat, conj_I]
      congr 1; ring
    simp_rw [h]; split_ifs with hab
    · simp [hab]
    · have hn : freq b - freq a ≠ 0 := by
        rw [freq, freq, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast Ne.symm hab))
          (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero)
      rw [integral_exp_mul_complex hn]; simp [Complex.exp_sub, freq, Complex.exp_nat_mul_two_pi_mul_I]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp only [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, poly, map_sum, map_mul, sum_mul, mul_sum]
  simp_rw [show ∀ a b t, conj (c a) * conj (wave a t) * (c b * wave b t) = (conj (c a) * c b) * (conj (wave a t) * wave b t) by intros; ring]
  have hc a b : Continuous (fun t => (conj (c a) * c b) * (conj (wave a t) * wave b t)) :=
    continuous_const.mul ((Complex.continuous_conj.comp (wave_cont a)).mul (wave_cont b))
  rw [intervalIntegral.integral_finsetSum fun a _ => (continuous_finsetSum _ fun b _ => hc b a).intervalIntegrable _ _]
  refine sum_congr rfl fun a ha => ?_
  rw [intervalIntegral.integral_finsetSum fun b _ => (hc b a).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, orth]; simp [mul_ite, ha, eq_comm]

private lemma sample_many {ι : Type*} (s : Finset ι) (t : ι → ℝ) {d : ℝ} (hd : 0 < d)
    (hr : ∀ i ∈ s, 0 ≤ t i ∧ t i + d ≤ 1) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i + d ≤ t j ∨ t j + d ≤ t i)
    (g v : ℝ → ℝ) (hg : Continuous g) (hv : Continuous v) (hg0 : ∀ x, 0 ≤ g x) (hder : ∀ x, HasDerivAt g (v x) x) :
    d * (∑ i ∈ s, g (t i)) ≤ ∫ x in (0 : ℝ)..1, g x + d * |v x| := by
  let J i := Set.Ioc (t i) (t i + d); let f x := g x + d * |v x|
  have hc : Continuous f := hg.add (continuous_const.mul hv.abs)
  have hij : Set.PairwiseDisjoint (↑s) J := fun i hi j hj hne =>
    (hsep i hi j hj hne).elim (fun h => Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge (hx.2.trans h)) hy.1)
      (fun h => Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge (hy.2.trans h)) hx.1)
  have hsub : (⋃ i ∈ s, J i) ⊆ Set.Ioc 0 1 := fun x hx => by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx; exact ⟨(hr i hi).1.trans_lt hx.1, hx.2.trans (hr i hi).2⟩
  have hone (u : ℝ) : d * g u ≤ ∫ x in u..u + d, f x := by
    let L := ∫ x in u..u + d, |v x|
    have hbd x (hx : x ∈ Set.Icc u (u + d)) : g u ≤ g x + L := by
      have h := intervalIntegral.norm_integral_le_integral_norm (f := v) (μ := volume) hx.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y) (hv.intervalIntegrable _ _), Real.norm_eq_abs] at h
      have h' := intervalIntegral.integral_mono_interval (f := fun y => |v y|) (μ := volume)
        le_rfl hx.1 hx.2 (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hv.abs.intervalIntegrable _ _)
      simp only [Real.norm_eq_abs] at h; dsimp [L]; linarith [neg_abs_le (g x - g u)]
    have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ u + d)
      (continuous_const.intervalIntegrable _ _) ((hg.add continuous_const).intervalIntegrable _ _) hbd
    change (∫ _ in u..u + d, g u) ≤ ∫ x in u..u + d, g x + L at h
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const] at h
    rw [show (∫ x in u..u + d, f x) = (∫ x in u..u + d, g x) + d * L by
      dsimp [f, L]; rw [intervalIntegral.integral_add (g := fun x => d * |v x|) (hg.intervalIntegrable _ _) ((continuous_const.mul hv.abs).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]]
    simpa [L] using h
  rw [mul_sum, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc _ ≤ ∑ i ∈ s, ∫ x in J i, f x := sum_le_sum fun i _ => by
        simpa only [intervalIntegral.integral_of_le (show t i ≤ t i + d by linarith), f, J] using hone (t i)
    _ = _ := (integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) hij (fun _ _ => hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).symm
    _ ≤ _ := setIntegral_mono_set (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun x => add_nonneg (hg0 x) (mul_nonneg hd.le (abs_nonneg _))) (Filter.Eventually.of_forall hsub)

private lemma frac_gap {a b m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (h : a * n < b * m) (hN : m * n ≤ N) :
    (a : ℝ) / m + 1 / N ≤ (b : ℝ) / n := by
  have hp : (0 : ℝ) < (m : ℝ) * n := by positivity
  have hle : (m : ℝ) * n ≤ N := by exact_mod_cast hN
  calc _ ≤ (a : ℝ) / m + 1 / ((m : ℝ) * n) := by gcongr
    _ ≤ _ := by
      have h' : (a : ℝ) * n + 1 ≤ (b : ℝ) * m := by exact_mod_cast h
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp; nlinarith

private lemma finite_sieve (A : Finset ℕ) {Q N : ℕ} (hN : Q ^ 4 ≤ N) (hpos : 0 < N)
    (hA : A ⊆ Icc 1 N) (hsq : ∀ n ∈ A + A, Squarefree n) :
    (Q.primeCounting : ℝ) * A.card ≤ (2 + (2 * Real.pi) ^ 2) * N := by
  let samp : Finset (Σ _ : ℕ, ℕ) := Q.primesLE.sigma fun p => (range (p ^ 2)).erase 0
  let nd (u : Σ _ : ℕ, ℕ) : ℝ := (u.2 : ℝ) / (u.1 ^ 2 : ℕ)
  let d : ℝ := 1 / N
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  have hd : 0 < d := by positivity
  let S := poly A (fun _ => 1); let D := poly A freq
  let g x := ‖S x‖ ^ 2; let v x := 2 * inner ℝ (S x) (D x)
  have hSc : Continuous S := poly_cont _ _; have hDc : Continuous D := poly_cont _ _
  have hg : Continuous g := hSc.norm.pow _; have hv : Continuous v := continuous_const.mul (hSc.inner hDc)
  have hder x : HasDerivAt g (v x) x := HasDerivAt.norm_sq <| by
    have hdS : HasDerivAt S (D x) x := HasDerivAt.fun_sum fun a _ => by
      have h := ((Complex.hasDerivAt_exp _).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul (freq a))).comp_ofReal
      simpa [wave, mul_assoc, mul_comm, mul_left_comm, Function.comp_def] using h.const_mul (1 : ℂ)
    exact hdS
  have hr : ∀ u ∈ samp, 0 ≤ nd u ∧ nd u + d ≤ 1 := by
    rintro ⟨p, j⟩ hu; obtain ⟨hp, hj⟩ := mem_sigma.1 hu; obtain ⟨hpQ, hpr⟩ := Nat.mem_primesLE.1 hp
    have hq : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right (by have := hpr.pos; omega) (by decide)
    refine ⟨by dsimp [nd]; positivity, ?_⟩
    simpa [nd, d] using frac_gap (a := j) (b := 1) (n := 1) (pow_pos hpr.pos 2) (by decide)
      (by simpa using mem_range.1 (mem_of_mem_erase hj)) (by simpa using (Nat.pow_le_pow_left hpQ 2).trans (hq.trans hN))
  have hsep : ∀ u ∈ samp, ∀ w ∈ samp, u ≠ w → nd u + d ≤ nd w ∨ nd w + d ≤ nd u := by
    rintro ⟨p, j⟩ hu ⟨q, k⟩ hv hne
    obtain ⟨hpp, hj⟩ := mem_sigma.1 hu; obtain ⟨hqq, hk⟩ := mem_sigma.1 hv
    obtain ⟨hpQ, hp⟩ := Nat.mem_primesLE.1 hpp; obtain ⟨hqQ, hq⟩ := Nat.mem_primesLE.1 hqq
    have hm : p ^ 2 * q ^ 2 ≤ N := ((Nat.mul_le_mul (Nat.pow_le_pow_left hpQ _) (Nat.pow_le_pow_left hqQ _)).trans_eq (by ring)).trans hN
    rcases lt_trichotomy (j * q ^ 2) (k * p ^ 2) with h | h | h
    · exact Or.inl (frac_gap (pow_pos hp.pos _) (pow_pos hq.pos _) h hm)
    · exfalso; by_cases he : p = q
      · subst q; exact hne (by cases Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h; rfl)
      · exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (ne_of_mem_erase hj)) (mem_range.1 (mem_of_mem_erase hj))
          ((((Nat.coprime_primes hp hq).2 he).pow 2 2).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_left _ _))
    · exact Or.inr (frac_gap (pow_pos hq.pos _) (pow_pos hp.pos _) h (by rwa [mul_comm]))
  have hup := (sample_many samp nd hd hr hsep g v hg hv (fun _ => sq_nonneg _) hder).trans <|
    intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (f := fun x => g x + d * |v x|) (g := fun x => 2 * g x + d ^ 2 * ‖D x‖ ^ 2)
      ((hg.add (continuous_const.mul hv.abs)).intervalIntegrable _ _)
      (((continuous_const.mul hg).add (continuous_const.mul (hDc.norm.pow _))).intervalIntegrable _ _)
      fun x _ => by
        dsimp only [g, v]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (S x) (D x)) hd.le, sq_nonneg (‖S x‖ - d * ‖D x‖)]
  rw [intervalIntegral.integral_add (f := fun x => 2 * g x) (g := fun x => d ^ 2 * ‖D x‖ ^ 2)
    ((continuous_const.mul hg).intervalIntegrable _ _) ((continuous_const.mul (hDc.norm.pow _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (∫ x in (0 : ℝ)..1, g x) = A.card by simpa [g, S] using poly_energy A (fun _ => 1),
    show (∫ x in (0 : ℝ)..1, ‖D x‖ ^ 2) = _ from poly_energy A freq] at hup
  have hD : d ^ 2 * ∑ a ∈ A, ‖freq a‖ ^ 2 ≤ (A.card : ℝ) * (2 * Real.pi) ^ 2 := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    have haN : (a : ℝ) ≤ N := by exact_mod_cast (mem_Icc.1 (hA ha)).2
    rw [show ‖freq a‖ = (a : ℝ) * (2 * Real.pi) by simp [freq, abs_of_pos Real.pi_pos], ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haN (by positivity)) hd.le).trans_eq (by dsimp [d]; field_simp)) 2
  have hlo : (Q.primeCounting : ℝ) * (A.card : ℝ) ^ 2 ≤ ∑ u ∈ samp, g (nd u) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← sum_const, sum_sigma]
    exact sum_le_sum fun p hp => prime_energy A hsq (Nat.prime_of_mem_primesLE hp)
  have hall := (mul_le_mul_of_nonneg_left hlo hd.le).trans hup
  have hk : (Q.primeCounting : ℝ) * (A.card : ℝ) ^ 2 ≤ ((2 + (2 * Real.pi) ^ 2) * A.card) * N := by
    apply (div_le_iff₀ hn).1; simp only [d, one_div] at hall hD; rw [div_eq_inv_mul]; nlinarith only [hall, hD]
  rcases eq_or_lt_of_le (Nat.zero_le A.card) with he | he
  · rw [← he]; simp; positivity
  · exact (mul_le_mul_iff_left₀ (show (0 : ℝ) < A.card by exact_mod_cast he)).1 (by nlinarith only [hk])

end
end OMA.E1109

open Finset OMA.E1109 in
theorem OMA.solution : type_of% @Erdos1109.erdos_1109.variants.erdos_sarkozy_upper := by
  let C : ℝ := 2 + (2 * Real.pi) ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (100 ^ 4 : ℕ)] with N hN
  have hn : 0 < N := by omega
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let x := (N : ℝ) ^ ((4 : ℝ)⁻¹); have hx0 : 0 < x := Real.rpow_pos_of_pos hn' _
  have hx4 : x ^ 4 = N := Real.rpow_inv_natCast_pow hn'.le (by decide : (4 : ℕ) ≠ 0)
  have hx : 100 ≤ x := le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hx0.le (by rw [hx4]; exact_mod_cast hN)
  have hf : ⌊x⌋₊ ^ 4 ≤ N := by exact_mod_cast (by rw [← hx4]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx0.le) 4 : (⌊x⌋₊ : ℝ) ^ 4 ≤ N)
  have hcount : x ≤ (⌊x⌋₊.primeCounting : ℝ) * Real.log N := by
    have hx1 : 1 < x := by linarith
    have h := (div_le_iff₀ (Real.log_pos hx1)).1 (Chebyshev.pi_ge' hx1)
    have hlog := Real.log_le_sub_one_of_pos (x := (x + 2) / 4) (by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    have h1 : (0.6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl : x / 4 ≤ (⌊x⌋₊.primeCounting : ℝ) * Real.log x := by nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hx1.le), Real.log_two_lt_d9]
    rw [show Real.log x = (4 : ℝ)⁻¹ * Real.log N from Real.log_rpow hn' _] at hl; linarith
  obtain ⟨A, hA, hsq, hcard⟩ : ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = Erdos1109.f N :=
    Nat.sSup_mem (s := {k : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k})
      ⟨0, ∅, empty_subset _, by simp, rfl⟩ ⟨N, by rintro k ⟨A, hA, -, rfl⟩; simpa using card_le_card hA⟩
  have hs : (⌊x⌋₊.primeCounting : ℝ) * A.card ≤ C * N := finite_sieve A hf hn hA hsq
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hprod : (N : ℝ) ^ ((3 : ℝ) / 4) * x = N := by rw [show x = (N : ℝ) ^ ((4 : ℝ)⁻¹) from rfl, ← Real.rpow_add hn']; norm_num
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (Erdos1109.f N) : (0 : ℝ) ≤ _),
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog)]
  rw [← hcard]; apply (mul_le_mul_iff_right₀ hx0).1
  calc x * (A.card : ℝ) ≤ ((⌊x⌋₊.primeCounting : ℝ) * Real.log N) * A.card := by gcongr
    _ = ((⌊x⌋₊.primeCounting : ℝ) * A.card) * Real.log N := by ring
    _ ≤ (C * N) * Real.log N := mul_le_mul_of_nonneg_right hs hlog
    _ = x * (C * ((N : ℝ) ^ ((3 : ℝ) / 4) * Real.log N)) := by linear_combination -(C * Real.log N) * hprod
