import OMAStatements.S_mo_192093
import Mathlib

open OMA.S_mo_192093
open Filter Topology

namespace HV22M192093

/-- Ramp parameter: on the block 2^k + j (j below 2^k) it is min j k / k divided by 2, minus 1/4. -/
noncomputable def w (n : ℕ) : ℝ :=
  ((min (n - 2 ^ Nat.log 2 n) (Nat.log 2 n) : ℕ) : ℝ) / (Nat.log 2 n : ℝ) / 2 - 1 / 4

/-- The first-column entry of the rank-one product: 1/4 + ramp on even blocks, 3/4 - ramp on odd ones. -/
noncomputable def x (n : ℕ) : ℝ := 1 / 2 + (-1 : ℝ) ^ Nat.log 2 n * w n

noncomputable def s (n : ℕ) : ℝ := max (x (n - 1) - x n) 0 / x (n - 1)

noncomputable def t (n : ℕ) : ℝ := max (x n - x (n - 1)) 0 / (1 - x (n - 1))

noncomputable def R (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 1 - a; a, 1 - a]

noncomputable def M (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if n ≤ 1 then R (x 1) else !![1 - s n, s n; t n, 1 - t n]

lemma log_blk (k j : ℕ) (hj : j < 2 ^ k) : Nat.log 2 (2 ^ k + j) = k :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

lemma w_blk (k j : ℕ) (hj : j < 2 ^ k) :
    w (2 ^ k + j) = ((min j k : ℕ) : ℝ) / (k : ℝ) / 2 - 1 / 4 := by
  unfold w; rw [log_blk k j hj, Nat.add_sub_cancel_left]

lemma x_blk (k j : ℕ) (hj : j < 2 ^ k) :
    x (2 ^ k + j) = 1 / 2 + (-1 : ℝ) ^ k * (((min j k : ℕ) : ℝ) / (k : ℝ) / 2 - 1 / 4) := by
  unfold x; rw [log_blk k j hj, w_blk k j hj]

lemma decomp (n : ℕ) (hn : n ≠ 0) : ∃ k j, j < 2 ^ k ∧ n = 2 ^ k + j ∧ Nat.log 2 n = k := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have h2 := Nat.pow_log_le_self 2 hn
  rw [pow_succ] at h1
  exact ⟨Nat.log 2 n, n - 2 ^ Nat.log 2 n, by omega, by omega, rfl⟩

lemma frac_bd (a b : ℕ) :
    0 ≤ ((min a b : ℕ) : ℝ) / (b : ℝ) ∧ ((min a b : ℕ) : ℝ) / (b : ℝ) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos b with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast min_le_right a b

lemma x_bd (n : ℕ) : 1 / 4 ≤ x n ∧ x n ≤ 3 / 4 := by
  have h := frac_bd (n - 2 ^ Nat.log 2 n) (Nat.log 2 n)
  unfold x w
  rcases neg_one_pow_eq_or ℝ (Nat.log 2 n) with h1 | h1 <;> rw [h1] <;>
    constructor <;> linarith [h.1, h.2]

lemma s_bd (n : ℕ) : 0 ≤ s n ∧ s n ≤ 1 := by
  obtain ⟨a1, a2⟩ := x_bd (n - 1); obtain ⟨b1, b2⟩ := x_bd n
  unfold s
  constructor
  · exact div_nonneg (le_max_right _ _) (by linarith)
  · rw [div_le_one (by linarith)]; exact max_le (by linarith) (by linarith)

lemma t_bd (n : ℕ) : 0 ≤ t n ∧ t n ≤ 1 := by
  obtain ⟨a1, a2⟩ := x_bd (n - 1); obtain ⟨b1, b2⟩ := x_bd n
  unfold t
  constructor
  · exact div_nonneg (le_max_right _ _) (by linarith)
  · rw [div_le_one (by linarith)]; exact max_le (by linarith) (by linarith)

lemma M_trans (n : ℕ) : IsTransition (M n) := by
  unfold M
  split_ifs
  · obtain ⟨b1, b2⟩ := x_bd 1
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [R] <;> linarith
    · fin_cases i <;> simp [R, Fin.sum_univ_two]
  · obtain ⟨a1, a2⟩ := s_bd n; obtain ⟨b1, b2⟩ := t_bd n
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_two]

lemma prod_succ (n : ℕ) : prodUpTo M (n + 1) = prodUpTo M n * M (n + 1) := by
  unfold prodUpTo; rw [List.range_succ, List.map_append, List.prod_append]; simp

lemma R_mul (n : ℕ) (hn : 1 ≤ n) : R (x n) * M (n + 1) = R (x (n + 1)) := by
  have hM : M (n + 1) = !![1 - s (n + 1), s (n + 1); t (n + 1), 1 - t (n + 1)] := by
    unfold M; rw [if_neg (by omega)]
  rw [hM]
  obtain ⟨a1, a2⟩ := x_bd n
  have hx0 : x n ≠ 0 := (by linarith : (0 : ℝ) < x n).ne'
  have hx1 : 1 - x n ≠ 0 := (by linarith : (0 : ℝ) < 1 - x n).ne'
  have hs : x n * s (n + 1) = max (x n - x (n + 1)) 0 := by
    unfold s; simp only [Nat.add_sub_cancel]; field_simp
  have ht : (1 - x n) * t (n + 1) = max (x (n + 1) - x n) 0 := by
    unfold t; simp only [Nat.add_sub_cancel]; field_simp
  have key : x n - x n * s (n + 1) + (1 - x n) * t (n + 1) = x (n + 1) := by
    rw [hs, ht]
    rcases le_total (x n) (x (n + 1)) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination key | linear_combination (-1 : ℝ) * key

lemma P_eq (n : ℕ) (hn : 1 ≤ n) : prodUpTo M n = R (x n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [prod_succ]; simp [prodUpTo, M]
    · rw [prod_succ, ih h, R_mul m h]

lemma dx (n : ℕ) (hn : 4 ≤ n) : |x n - x (n - 1)| ≤ 1 / (2 * (Nat.log 2 n : ℝ)) := by
  obtain ⟨k, j, hj, rfl, hk⟩ := decomp n (by omega)
  rw [hk]
  have hk2 : 2 ≤ k := by
    by_contra h
    have h' : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h'; omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hp2 : m < 2 ^ m := Nat.lt_two_pow_self
    have e : 2 ^ (m + 1) + 0 - 1 = 2 ^ m + (2 ^ m - 1) := by rw [pow_succ]; omega
    have hlt : 2 ^ m - 1 < 2 ^ m := by omega
    have hge : m ≤ 2 ^ m - 1 := by omega
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact (by linarith : (0 : ℝ) < m).ne'
    have hz : x (2 ^ (m + 1) + 0) - x (2 ^ m + (2 ^ m - 1)) = 0 := by
      rw [x_blk (m + 1) 0 (by positivity), x_blk m _ hlt, min_eq_right hge, Nat.zero_min,
        div_self hm0]
      push_cast; ring
    rw [e, hz, abs_zero]; positivity
  · have e : 2 ^ k + j - 1 = 2 ^ k + (j - 1) := by omega
    have key : x (2 ^ k + j) - x (2 ^ k + (j - 1)) =
        (-1 : ℝ) ^ k * ((((min j k : ℕ) : ℝ) - ((min (j - 1) k : ℕ) : ℝ)) / (2 * k)) := by
      rw [x_blk k j hj, x_blk k (j - 1) (by omega)]; ring
    rw [e, key, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * k)]
    apply div_le_div_of_nonneg_right ?_ (by positivity)
    rcases (by omega : min j k = min (j - 1) k ∨ min j k = min (j - 1) k + 1) with h | h <;>
      rw [h] <;> push_cast <;> simp

lemma small (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, 4 * |x n - x (n - 1)| < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨2 ^ K + 4, fun n hn => ?_⟩
  have hpK : 0 < 2 ^ K := by positivity
  have hlog : K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h := dx n (by omega)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hl : (K : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hlog
  have hK' : 2 < ε * K := by rw [div_lt_iff₀ hε] at hK; linarith
  calc 4 * |x n - x (n - 1)| ≤ 4 * (1 / (2 * (Nat.log 2 n : ℝ))) := by linarith
    _ ≤ 4 * (1 / (2 * (K : ℝ))) := by gcongr
    _ = 2 / K := by field_simp; ring
    _ < ε := by rw [div_lt_iff₀ hKpos]; linarith

lemma s_tend : Tendsto s atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := small ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (s_bd n).1]
  have h4 := hN n hn
  obtain ⟨a1, a2⟩ := x_bd (n - 1)
  unfold s
  rw [div_lt_iff₀ (by linarith)]
  have hm : max (x (n - 1) - x n) 0 ≤ |x n - x (n - 1)| :=
    max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
  nlinarith [mul_nonneg hε.le (sub_nonneg.2 a1)]

lemma t_tend : Tendsto t atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := small ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (t_bd n).1]
  have h4 := hN n hn
  obtain ⟨a1, a2⟩ := x_bd (n - 1)
  unfold t
  rw [div_lt_iff₀ (by linarith)]
  have hm : max (x n - x (n - 1)) 0 ≤ |x n - x (n - 1)| :=
    max_le (le_abs_self _) (abs_nonneg _)
  nlinarith [mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ 1 - x (n - 1) - 1 / 4)]

lemma M_tend : Tendsto M atTop (𝓝 1) := by
  have hev : ∀ n ≥ 2, M n = !![1 - s n, s n; t n, 1 - t n] := fun n hn => by
    unfold M; rw [if_neg (by omega)]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have e : ∀ᶠ n in atTop, (!![1 - s n, s n; t n, 1 - t n] : Matrix (Fin 2) (Fin 2) ℝ) i j = M n i j :=
    eventually_atTop.2 ⟨2, fun n hn => by rw [hev n hn]⟩
  refine Tendsto.congr' e ?_
  have h1 : Tendsto (fun n => 1 - s n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub s_tend
  have h2 : Tendsto (fun n => 1 - t n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub t_tend
  fin_cases i <;> fin_cases j
  · simpa using h1
  · simpa using s_tend
  · simpa using t_tend
  · simpa using h2

lemma ces00 (N : ℕ) : cesaro M N 0 0 = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, x n := by
  unfold cesaro
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [P_eq n (Finset.mem_Icc.1 hn).1]; simp [R]

lemma ten_le (k : ℕ) (hk : 6 ≤ k) : 10 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

lemma blk_w (k : ℕ) (hk : 6 ≤ k) :
    (2 : ℝ) ^ k / 5 ≤ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), w n := by
  have hkk : k < 2 ^ k := Nat.lt_two_pow_self
  have h10 : 10 * k ≤ 2 ^ k := ten_le k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ^ k ≤ 2 ^ k + k)
    (by rw [pow_succ]; omega : 2 ^ k + k ≤ 2 ^ (k + 1))]
  have h1 : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ k + k), -(1 / 4 : ℝ) ≤ w n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have e : n = 2 ^ k + (n - 2 ^ k) := by omega
    rw [e, w_blk k _ (by omega)]
    linarith [(frac_bd (n - 2 ^ k) k).1]
  have h2 : ∀ n ∈ Finset.Ico (2 ^ k + k) (2 ^ (k + 1)), w n = 1 / 4 := by
    intro n hn
    rw [Finset.mem_Ico, pow_succ] at hn
    have e : n = 2 ^ k + (n - 2 ^ k) := by omega
    rw [e, w_blk k _ (by omega), min_eq_right (by omega), div_self hkpos.ne']
    norm_num
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  have h3 := Finset.card_nsmul_le_sum _ _ _ h1
  have hc1 : (Finset.Ico (2 ^ k) (2 ^ k + k)).card = k := by rw [Nat.card_Ico]; omega
  have hc2 : (Finset.Ico (2 ^ k + k) (2 ^ (k + 1))).card = 2 ^ k - k := by
    rw [Nat.card_Ico, pow_succ]; omega
  rw [hc1, nsmul_eq_mul] at h3
  rw [hc2, nsmul_eq_mul, Nat.cast_sub hkk.le]
  have h10r : (10 : ℝ) * k ≤ 2 ^ k := by exact_mod_cast h10
  push_cast
  linarith

lemma blk_x (k : ℕ) : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), x n =
    (2 : ℝ) ^ k / 2 + (-1) ^ k * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), w n := by
  have h : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), x n = 1 / 2 + (-1 : ℝ) ^ k * w n := by
    intro n hn; rw [Finset.mem_Ico] at hn
    unfold x; rw [Nat.log_eq_of_pow_le_of_lt_pow hn.1 hn.2]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    ← Finset.mul_sum, nsmul_eq_mul]
  have e : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
  rw [e]; push_cast; ring

lemma not_conv : ¬ ∃ L, Tendsto (cesaro M) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h00 : Tendsto (fun N => cesaro M N 0 0) atTop (𝓝 (L 0 0)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL 0) 0
  set l := L 0 0
  rw [Metric.tendsto_atTop] at h00
  obtain ⟨N0, hN0⟩ := h00 (1 / 100) (by norm_num)
  have hS : ∀ N, 1 ≤ N → N0 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, x n - l * N| ≤ N / 100 := by
    intro N h1 h2
    have h := hN0 N h2
    rw [Real.dist_eq, ces00] at h
    have hNpos : (0 : ℝ) < N := by exact_mod_cast h1
    have e : ∑ n ∈ Finset.Icc 1 N, x n - l * N =
        N * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, x n - l) := by field_simp
    rw [e, abs_mul, abs_of_pos hNpos]
    nlinarith
  have hD : ∀ k, ∑ n ∈ Finset.Icc 1 (2 ^ (k + 1) - 1), x n - ∑ n ∈ Finset.Icc 1 (2 ^ k - 1), x n
      = ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), x n := by
    intro k
    have e1 : ∀ m, 1 ≤ m → Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
      intro m hm; ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e1 _ Nat.one_le_two_pow, e1 _ Nat.one_le_two_pow,
      ← Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow) (by rw [pow_succ]; omega :
        2 ^ k ≤ 2 ^ (k + 1))]
    ring
  have hk : ∀ k, N0 + 1 ≤ k →
      |∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), x n - l * 2 ^ k| ≤ 3 * 2 ^ k / 100 := by
    intro k hk
    have hk1 : k < 2 ^ k := Nat.lt_two_pow_self
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hA := hS (2 ^ (k + 1) - 1) (by omega) (by omega)
    have hB := hS (2 ^ k - 1) (by omega) (by omega)
    rw [← hD k]
    have cA : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = 2 * 2 ^ k - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    have cB : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    rw [cA] at hA; rw [cB] at hB
    rw [abs_le] at hA hB ⊢
    constructor <;> nlinarith
  set k1 := 2 * (N0 + 6)
  have ev : Even k1 := ⟨N0 + 6, by omega⟩
  have od : Odd (k1 + 1) := ⟨N0 + 6, by omega⟩
  have hb1 := blk_w k1 (by omega)
  have hb2 := blk_w (k1 + 1) (by omega)
  have hx1 := blk_x k1
  have hx2 := blk_x (k1 + 1)
  rw [ev.neg_one_pow, one_mul] at hx1
  rw [od.neg_one_pow, neg_one_mul] at hx2
  have hc1 := hk k1 (by omega)
  have hc2 := hk (k1 + 1) (by omega)
  rw [abs_le] at hc1 hc2
  have hP1 : (0 : ℝ) < 2 ^ k1 := by positivity
  have hP2 : (0 : ℝ) < 2 ^ (k1 + 1) := by positivity
  have hl1 : 67 / 100 ≤ l := by
    by_contra h; push Not at h
    nlinarith [mul_lt_mul_of_pos_right h hP1]
  have hl2 : l ≤ 33 / 100 := by
    by_contra h; push Not at h
    nlinarith [mul_lt_mul_of_pos_right h hP2]
  linarith

end HV22M192093

theorem OMA.solution : type_of% @OMA.S_mo_192093.main :=
  ⟨HV22M192093.M, HV22M192093.M_trans, HV22M192093.M_tend, HV22M192093.not_conv⟩
