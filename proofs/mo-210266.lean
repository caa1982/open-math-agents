import OMAStatements.S_mo_210266
import Mathlib

open OMA.S_mo_210266

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg
  obtain ⟨g', rfl⟩ : X ∣ g := PowerSeries.X_dvd_iff.2 hg
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hz : ∀ j, n < j + 1 → coeff n ((X * g') ^ (j + 1)) = 0 := by
    intro j hj
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  have key : ∀ j ∈ Finset.range n,
      coeff n (C (coeff (j + 1) f / ((j + 1).factorial : ℚ)) *
        (X ^ j * ((derivative ℚ)^[j]) ((X * g') ^ (j + 1)))) =
      coeff (j + 1) f * (n.choose j : ℚ) / (j + 1 : ℚ) * coeff n ((X * g') ^ (j + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos hj.le, coeff_iterate_derivative,
      Nat.sub_add_cancel hj.le]
    have h1 := Nat.factorial_mul_ascFactorial (n - j) j
    rw [Nat.sub_add_cancel hj.le] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial hj.le
    have h1' : ((n - j).factorial : ℚ) * ((n - j + 1).ascFactorial j : ℚ) = n.factorial := by
      exact_mod_cast h1
    have h2' : (n.choose j : ℚ) * j.factorial * (n - j).factorial = n.factorial := by
      exact_mod_cast h2
    have h3 : ((j + 1).factorial : ℚ) = (j + 1) * j.factorial := by
      push_cast [Nat.factorial_succ]
      ring
    have hf : ((n - j).factorial : ℚ) ≠ 0 := by positivity
    have e : ((n - j + 1).ascFactorial j : ℚ) = n.choose j * j.factorial := by
      apply mul_left_cancel₀ hf
      rw [h1', ← h2']
      ring
    rw [h3, e]
    have hj' : (j.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hzero : ∀ j ∉ Finset.range n,
      coeff n (C (coeff (j + 1) f / ((j + 1).factorial : ℚ)) *
        (X ^ j * ((derivative ℚ)^[j]) ((X * g') ^ (j + 1)))) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · have : j = n := le_antisymm h hj
      subst this
      rw [Nat.sub_self, coeff_iterate_derivative, show 0 + j = j from Nat.zero_add j, hz j (by omega)]
      simp
    · simp
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hzero
  convert hs using 1
  case e'_3 => rfl
  case e'_6 =>
    unfold krewerasOGF
    rw [map_sub, map_add, coeff_mk, add_sub_cancel_left]
    exact (Finset.sum_congr rfl key).symm
