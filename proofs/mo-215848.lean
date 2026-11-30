import OMAStatements.S_mo_215848
import Mathlib

open OMA.S_mo_215848

theorem OMA.solution : type_of% @OMA.S_mo_215848.main := by
  have key : ∀ t, total t = 4*Real.sqrt (2+t^2) := by
    intro t
    have h1 : crossSq v0 v1 (middle t) = 2^2*(2+t^2) := by simp [crossSq, v0, v1, middle]; ring
    have h2 : crossSq v1 v2 (middle t) = 2^2*(2+t^2) := by simp [crossSq, v1, v2, middle]; ring
    have h3 : crossSq v2 v3 (middle t) = 2^2*(2+t^2) := by simp [crossSq, v2, v3, middle]; ring
    have h4 : crossSq v3 v0 (middle t) = 2^2*(2+t^2) := by simp [crossSq, v3, v0, middle]; ring
    simp only [total, area, h1, h2, h3, h4, Real.sqrt_mul' _ (by positivity : (0:ℝ) ≤ 2+t^2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    ring
  refine ⟨by simp [v0, v1, v2, v3]; norm_num, key, fun t => ?_⟩
  rw [key, key]
  refine ⟨by have := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t] : (2:ℝ)+0^2 ≤ 2+t^2); linarith, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have h' : Real.sqrt (2+t^2) = Real.sqrt (2+0^2) := by linarith
  rw [Real.sqrt_inj (by positivity) (by positivity)] at h'
  nlinarith [sq_nonneg t]
