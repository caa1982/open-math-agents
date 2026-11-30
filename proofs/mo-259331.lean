import OMAStatements.S_mo_259331
import Mathlib

open OMA.S_mo_259331

lemma k_exp (n : ℕ) (c : ℝ) (g : ℕ → ℝ) (k : ℕ) (hk : k ≠ 0) :
    kernel n c g k = up n c k * g (min (k+1) n) + down n c k * g (k-1)
      + (1 - up n c k - down n c k) * g k := by
  simp [kernel, hk]

lemma coef (n : ℕ) (c : ℝ) (k : ℕ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) : 0 ≤ up n c k ∧ 0 ≤ down n c k ∧ 0 ≤ 1 - up n c k - down n c k ∧
      r n c ≤ down n c k - up n c k * r n c := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hu1 : (k:ℝ) / n ≤ 1 := by rw [div_le_one hnr]; exact hkn'
  have hu0 : 0 ≤ (k:ℝ) / n := by positivity
  have hdown : down n c k = c * ((k:ℝ) / n) := by simp only [down]; ring
  have hup : up n c k = (1 - (k:ℝ) / n) * (1 - c) := rfl
  have hr : r n c = (c / n) / 2 := by simp only [r]; field_simp
  have hq : 0 < c / n := by positivity
  have hcu : c * ((k:ℝ) / n) - c / n = c * ((k:ℝ) - 1) / n := by field_simp
  have hcu' : 0 ≤ c * ((k:ℝ) - 1) / n := div_nonneg (mul_nonneg hc0.le (by linarith)) hnr.le
  rw [hdown, hup, hr]
  have hA : 0 ≤ (1 - (k:ℝ) / n) * (1 - c) := mul_nonneg (by linarith) (by linarith)
  have hA1 : (1 - (k:ℝ) / n) * (1 - c) ≤ 1 := by nlinarith
  refine ⟨hA, mul_nonneg hc0.le hu0, ?_, ?_⟩
  · nlinarith [mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 1 - c), mul_nonneg hc0.le (by linarith : (0:ℝ) ≤ 1 - (k:ℝ) / n)]
  · nlinarith [mul_le_mul_of_nonneg_right hA1 (by linarith : (0:ℝ) ≤ c / n / 2)]

theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc0 hc1
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r n c := by simp only [r]; positivity
  have hr1 : r n c < 1 := by
    simp only [r]; rw [div_lt_one (by positivity)]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd : delta n c = (1 - r n c) * r n c ^ n := rfl
  have hpot : ∀ k, potential n c k = 1 - r n c ^ k := fun k => rfl
  set ρ := r n c with hρ
  have hρn0 : 0 < ρ ^ n := pow_pos hr0 n
  have hρn1 : ρ ^ n < 1 := pow_lt_one₀ hr0.le hr1 hn.ne'
  have hd0 : 0 < delta n c := by rw [hd]; exact mul_pos (by linarith) hρn0
  have hd1 : delta n c < 1 := by rw [hd]; nlinarith
  have hpot0 : ∀ k, 0 ≤ potential n c k := fun k => by
    rw [hpot]; linarith [pow_le_one₀ hr0.le hr1.le (n := k)]
  have h3 : ∀ k ≤ n, kernel n c (potential n c) k ≤ (1 - delta n c) * potential n c k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [kernel, hpot]
    obtain ⟨U0, D0, W0, key⟩ := coef n c k hn hc0 hc1 hk1 hk
    rw [k_exp n c _ k (by omega)]
    have hm : potential n c (min (k+1) n) ≤ potential n c (k+1) := by
      rw [hpot, hpot]; linarith [pow_le_pow_of_le_one hr0.le hr1.le (min_le_left (k+1) n)]
    have hmU := mul_le_mul_of_nonneg_left hm U0
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have hy : ρ ^ n ≤ ρ ^ (j+1) := pow_le_pow_of_le_one hr0.le hr1.le hk
    have hx0 : 0 ≤ ρ ^ j := pow_nonneg hr0.le j
    rw [hd]
    simp only [hpot, Nat.add_sub_cancel] at hmU ⊢
    simp only [pow_succ] at hmU hy ⊢
    have kx := mul_le_mul_of_nonneg_left key hx0
    have h1 : ρ ^ n * (1 - ρ ^ j * ρ) - ρ ^ j * (down n c (j+1) - up n c (j+1) * ρ) ≤ 0 := by
      nlinarith [mul_nonneg hρn0.le (mul_nonneg hx0 hr0.le)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - ρ)
    nlinarith
  have h4 : ∀ t k, k ≤ n → (1 - ρ) * survival n c t k ≤ potential n c k * (1 - delta n c) ^ t := by
    intro t
    induction t with
    | zero =>
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [survival, hpot]
      · simp only [survival, if_neg (by omega : k ≠ 0), hpot, pow_zero, mul_one]
        have := pow_le_of_le_one hr0.le hr1.le (by omega : k ≠ 0)
        linarith
    | succ t ih =>
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [survival, kernel, hpot]
      obtain ⟨U0, D0, W0, -⟩ := coef n c k hn hc0 hc1 hk1 hk
      have e : survival n c (t+1) k = kernel n c (survival n c t) k := rfl
      rw [e, k_exp n c _ k (by omega)]
      have b1 := mul_le_mul_of_nonneg_left (ih (min (k+1) n) (min_le_right _ _)) U0
      have b2 := mul_le_mul_of_nonneg_left (ih (k-1) (by omega)) D0
      have b3 := mul_le_mul_of_nonneg_left (ih k hk) W0
      have h := h3 k hk
      rw [k_exp n c _ k (by omega)] at h
      have hP : 0 ≤ (1 - delta n c) ^ t := pow_nonneg (by linarith) t
      have b4 := mul_le_mul_of_nonneg_right h hP
      rw [pow_succ]
      linarith
  refine ⟨hd0, hd1, h3, h4, ?_⟩
  intro T k hk
  have hs : ∀ t ∈ Finset.range T, delta n c * (1 - ρ) * survival n c t k ≤
      potential n c k * (delta n c * (1 - delta n c) ^ t) := by
    intro t _
    have := mul_le_mul_of_nonneg_left (h4 t k hk) hd0.le
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have g := geom_sum_mul (1 - delta n c) T
  have hT : 0 ≤ (1 - delta n c) ^ T := pow_nonneg (by linarith) T
  have : delta n c * ∑ i ∈ Finset.range T, (1 - delta n c) ^ i = 1 - (1 - delta n c) ^ T := by
    linarith
  rw [this]
  nlinarith [hpot0 k]
