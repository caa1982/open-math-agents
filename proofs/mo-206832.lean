import OMAStatements.S_mo_206832
import Mathlib

open OMA.S_mo_206832

theorem OMA.solution : type_of% @OMA.S_mo_206832.main := by
  intro ε hε
  have ht0 : 0 < min (1/2 : ℝ) (ε/10) := lt_min (by norm_num) (by positivity)
  have ht1 : min (1/2 : ℝ) (ε/10) ≤ 1/2 := min_le_left _ _
  have ht2 : min (1/2 : ℝ) (ε/10) ≤ ε/10 := min_le_right _ _
  set t := min (1/2 : ℝ) (ε/10) with ht
  have hb : ∀ x y : ℝ, x^2 + y^2 ≤ (3*t)^2 → Real.sqrt (x^2+y^2) ≤ 3*t := fun x y h => by
    calc Real.sqrt (x^2+y^2) ≤ Real.sqrt ((3*t)^2) := Real.sqrt_le_sqrt h
      _ = 3*t := Real.sqrt_sq (by positivity)
  refine ⟨t, ht0, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have e1 := hb (1-t-(1-t)) (1-t-(1+t)) (by nlinarith)
  have e2 := hb (1-t-(1+t)) (1-t-(1-t)) (by nlinarith)
  have e3 := hb (1-t-(1+t)) (1-t-(1+t)) (by nlinarith)
  simp only [euclid]
  linarith
