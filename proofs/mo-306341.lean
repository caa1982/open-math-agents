import OMAStatements.S_mo_306341
import Mathlib

open OMA.S_mo_306341

theorem intform (x y r : ℝ) (hr : 0 ≤ r) :
    ∫ t in y..x, t ^ r = (x ^ (r + 1) - y ^ (r + 1)) / (r + 1) :=
  integral_rpow (Or.inl (by linarith))

theorem pair1 (p q x y : ℝ) (hq : 1 ≤ q) (hpq : q ≤ p) (hy : 1 ≤ y) (hxy : y ≤ x) :
    0 ≤ q * (x ^ p - y ^ p) - p * (x ^ q - y ^ q) := by
  have h1 := intform x y (p - 1) (by linarith)
  have h2 := intform x y (q - 1) (by linarith)
  rw [show p - 1 + 1 = p by ring] at h1
  rw [show q - 1 + 1 = q by ring] at h2
  have hmono : ∫ t in y..x, t ^ (q - 1) ≤ ∫ t in y..x, t ^ (p - 1) := by
    apply intervalIntegral.integral_mono_on hxy
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · intro t ht
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith)
  rw [h1, h2] at hmono
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  rw [div_le_div_iff₀ hq0 hp0] at hmono
  nlinarith

theorem pair2 (p q x y : ℝ) (hq : 1 ≤ q) (hpq : q ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ q * (x ^ p - y ^ p) - p * (x ^ q - y ^ q) := by
  have h1 := intform y x (p - 1) (by linarith)
  have h2 := intform y x (q - 1) (by linarith)
  rw [show p - 1 + 1 = p by ring] at h1
  rw [show q - 1 + 1 = q by ring] at h2
  have hmono : ∫ t in x..y, t ^ (p - 1) ≤ ∫ t in x..y, t ^ (q - 1) := by
    apply intervalIntegral.integral_mono_on hxy
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · intro t ht
      exact Real.rpow_le_rpow_of_exponent_ge' (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith) (by linarith)
  rw [h1, h2] at hmono
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  rw [div_le_div_iff₀ hp0 hq0] at hmono
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_306341.main := by
  intro n a α hα h1 ha
  set F : Fin n → Fin n → ℝ := fun i j => α i * (a j ^ α j - a i ^ α j) with hF
  have hG : ∀ i j, 0 ≤ F i j + F j i := by
    have hle : ∀ i j, i ≤ j → 0 ≤ F i j + F j i := by
      intro i j hij
      have e : F i j + F j i = α j * (a i ^ α i - a j ^ α i) - α i * (a i ^ α j - a j ^ α j) := by
        simp only [hF]; ring
      rw [e]
      rcases ha with ⟨hm, hb⟩ | ⟨hm, hb⟩
      · exact pair1 _ _ _ _ (h1 j) (hα hij) (hb j) (hm hij)
      · exact pair2 _ _ _ _ (h1 j) (hα hij) (hb i).1 (hm hij) (hb j).2
    intro i j
    rcases le_total i j with h | h
    · exact hle i j h
    · rw [add_comm]; exact hle j i h
  have hS : 0 ≤ ∑ i, ∑ j, F i j := by
    have h2 : 2 * ∑ i, ∑ j, F i j = ∑ i, ∑ j, (F i j + F j i) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
    have : 0 ≤ ∑ i, ∑ j, (F i j + F j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hG i j
    linarith
  have e : (∑ i, α i) * (∑ i, a i ^ α i) - ∑ i, α i * (∑ j, a i ^ α j) = ∑ i, ∑ j, F i j := by
    rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hF]; ring
  linarith
