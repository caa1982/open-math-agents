import OMAStatements.S_mo_287928
import Mathlib

open OMA.S_mo_287928

theorem hv_err (a b c μ ν : ℝ) (w : Fin 3 → ℝ) :
    errorSq ![a, b, c] μ ν w =
      (a - μ - (ν - μ) * w 0 ^ 2) ^ 2 + (b - μ - (ν - μ) * w 1 ^ 2) ^ 2 +
        (c - μ - (ν - μ) * w 2 ^ 2) ^ 2 + 2 * ((ν - μ) * w 0 * w 1) ^ 2 +
        2 * ((ν - μ) * w 0 * w 2) ^ 2 + 2 * ((ν - μ) * w 1 * w 2) ^ 2 := by
  simp only [errorSq, Fin.sum_univ_three, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  simp
  ring

theorem hv_core (x y z p q t : ℝ) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hr0 : 0 ≤ 1 - p - q)
    (h1 : (x - y) ^ 2 ≤ (x - z) ^ 2) (h2 : (x - y) ^ 2 ≤ (y - z) ^ 2) :
    (x - y) ^ 2 / 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 - 2 * t * (p * x + q * y + (1 - p - q) * z) + t ^ 2 := by
  have e2 : x ^ 2 + y ^ 2 + z ^ 2 - (p * x + q * y + (1 - p - q) * z) ^ 2 ≤
      x ^ 2 + y ^ 2 + z ^ 2 - 2 * t * (p * x + q * y + (1 - p - q) * z) + t ^ 2 := by
    nlinarith [sq_nonneg (t - (p * x + q * y + (1 - p - q) * z))]
  have e3 : (p * x + q * y + (1 - p - q) * z) ^ 2 ≤ p * x ^ 2 + q * y ^ 2 + (1 - p - q) * z ^ 2 := by
    nlinarith [mul_nonneg hp0 (sq_nonneg (x - (p * x + q * y + (1 - p - q) * z))),
      mul_nonneg hq0 (sq_nonneg (y - (p * x + q * y + (1 - p - q) * z))),
      mul_nonneg hr0 (sq_nonneg (z - (p * x + q * y + (1 - p - q) * z)))]
  have L3 : x ^ 2 ≤ z ^ 2 → y ^ 2 ≤ z ^ 2 →
      (x - y) ^ 2 / 2 ≤ (1 - p) * x ^ 2 + (1 - q) * y ^ 2 + (p + q) * z ^ 2 := by
    intro ha hb
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 ha), mul_nonneg hq0 (sub_nonneg.2 hb), sq_nonneg (x + y)]
  have L1 : y ^ 2 ≤ x ^ 2 → z ^ 2 ≤ x ^ 2 →
      (y - z) ^ 2 / 2 ≤ (1 - p) * x ^ 2 + (1 - q) * y ^ 2 + (p + q) * z ^ 2 := by
    intro ha hb
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 ha), mul_nonneg hr0 (sub_nonneg.2 hb), sq_nonneg (y + z)]
  have L2 : x ^ 2 ≤ y ^ 2 → z ^ 2 ≤ y ^ 2 →
      (x - z) ^ 2 / 2 ≤ (1 - p) * x ^ 2 + (1 - q) * y ^ 2 + (p + q) * z ^ 2 := by
    intro ha hb
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 ha), mul_nonneg hr0 (sub_nonneg.2 hb), sq_nonneg (x + z)]
  have e4 : (x - y) ^ 2 / 2 ≤ (1 - p) * x ^ 2 + (1 - q) * y ^ 2 + (p + q) * z ^ 2 := by
    rcases le_total (x ^ 2) (y ^ 2) with hxy | hxy
    · rcases le_total (y ^ 2) (z ^ 2) with hyz | hyz
      · exact L3 (le_trans hxy hyz) hyz
      · linarith [L2 hxy hyz]
    · rcases le_total (x ^ 2) (z ^ 2) with hxz | hxz
      · exact L3 hxz (le_trans hxy hxz)
      · linarith [L1 hxy hxz]
  nlinarith

theorem hv_key (a b c μ t w0 w1 w2 : ℝ) (hw : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 1)
    (h1 : (a - b) ^ 2 ≤ (a - c) ^ 2) (h2 : (a - b) ^ 2 ≤ (b - c) ^ 2) :
    (a - b) ^ 2 / 2 ≤ (a - μ - t * w0 ^ 2) ^ 2 + (b - μ - t * w1 ^ 2) ^ 2 +
        (c - μ - t * w2 ^ 2) ^ 2 + 2 * (t * w0 * w1) ^ 2 +
        2 * (t * w0 * w2) ^ 2 + 2 * (t * w1 * w2) ^ 2 := by
  have hr : w2 ^ 2 = 1 - w0 ^ 2 - w1 ^ 2 := by linarith
  have e : (a - μ - t * w0 ^ 2) ^ 2 + (b - μ - t * w1 ^ 2) ^ 2 +
        (c - μ - t * w2 ^ 2) ^ 2 + 2 * (t * w0 * w1) ^ 2 +
        2 * (t * w0 * w2) ^ 2 + 2 * (t * w1 * w2) ^ 2 =
      (a - μ) ^ 2 + (b - μ) ^ 2 + (c - μ) ^ 2 - 2 * t * (w0 ^ 2 * (a - μ) + w1 ^ 2 * (b - μ) +
        w2 ^ 2 * (c - μ)) + t ^ 2 * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) ^ 2 := by
    ring
  rw [e, hw, one_pow, mul_one, hr]
  have hab : (a - b) ^ 2 = ((a - μ) - (b - μ)) ^ 2 := by ring
  have hac : (a - c) ^ 2 = ((a - μ) - (c - μ)) ^ 2 := by ring
  have hbc : (b - c) ^ 2 = ((b - μ) - (c - μ)) ^ 2 := by ring
  rw [hab] at h1 h2 ⊢
  rw [hac] at h1
  rw [hbc] at h2
  exact hv_core _ _ _ _ _ t (sq_nonneg _) (sq_nonneg _) (by rw [← hr]; exact sq_nonneg _) h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c h1 h2
  refine ⟨?_, ?_⟩
  · rw [hv_err]
    simp
    ring
  · intro μ ν w hw
    rw [hv_err]
    simp only [Fin.sum_univ_three] at hw
    exact hv_key a b c μ (ν - μ) (w 0) (w 1) (w 2) hw h1 h2
