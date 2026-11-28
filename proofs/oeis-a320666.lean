import OMAStatements.S_oeis_a320666
import Mathlib

open OMA.S_oeis_a320666 PowerSeries

/-- Barker's g.f. forces the order-7 recurrence only from the index where the numerator
has no more terms; at n = 10 the g.f. gives a(n) minus the recurrence's right side = -1, not 0.
So the g.f. and the recurrence cannot both hold, whatever the sequence is. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320666.main) := by
  rintro ⟨hrec, hgf⟩
  generalize a = f at hrec hgf
  have el : ∀ S : PowerSeries ℤ, S * ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2) = C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-2 : ℤ) * (S * X ^ 3) + C (2 : ℤ) * (S * X ^ 4) + C (1 : ℤ) * (S * X ^ 6) + C (-1 : ℤ) * (S * X ^ 7) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : ((X ^ 2 * (2 + 4 * X + 3 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 8)) : PowerSeries ℤ) = C (2 : ℤ) * X ^ 2 + C (4 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 + C (1 : ℤ) * X ^ 5 + C (1 : ℤ) * X ^ 7 + C (1 : ℤ) * X ^ 8 + C (1 : ℤ) * X ^ 9 + C (-1 : ℤ) * X ^ 10 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := congrArg (PowerSeries.coeff 10) hgf
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_C] at h
  have hr := hrec 10 (by norm_num)
  norm_num at h hr
  linarith

