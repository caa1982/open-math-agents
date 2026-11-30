import OMAStatements.S_mo_267607
import Mathlib

open OMA.S_mo_267607

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · by_contra hl
    have := h 1 1
    simp only [V] at this
    linarith
  · simp only [V]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  · set s : ℝ := (|M| + 1) / (lam - 2) + 1 with hs
    have hl : 0 < lam - 2 := by linarith
    have hq : (lam - 2) * ((|M| + 1) / (lam - 2)) = |M| + 1 := by field_simp
    have hs1 : 1 ≤ s := by
      have : 0 ≤ (|M| + 1) / (lam - 2) := by positivity
      linarith
    refine ⟨Real.sqrt s, Real.sqrt s, ?_⟩
    have e : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
    have e4 : Real.sqrt s ^ 4 = s ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e]
    simp only [V]
    have : Real.sqrt s ^ 4 + Real.sqrt s ^ 4 - lam * Real.sqrt s ^ 2 * Real.sqrt s ^ 2
        = (2 - lam) * s ^ 2 := by rw [e4, e]; ring
    rw [this]
    have h1 : (2 - lam) * s ^ 2 ≤ (2 - lam) * s := by nlinarith [mul_nonneg hl.le (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 1))]
    have h2 : (2 - lam) * s = -(|M| + 1) - (lam - 2) := by rw [hs]; nlinarith [hq]
    have := neg_abs_le M
    linarith
