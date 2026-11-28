import OMAStatements.S_oeis_a115362
import Mathlib

open OMA.S_oeis_a115362

theorem pf_pow (k : ℕ) : powerOfFour (4 ^ k) = 1 := by
  simp [powerOfFour]

theorem pf_not (n : ℕ) (h : n ∉ Set.range (fun k : ℕ => 4 ^ k)) : powerOfFour n = 0 := by
  simp only [powerOfFour]
  rw [if_neg h]

theorem geo (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum powerOfFour s (1 - (4 : ℂ) ^ (-s))⁻¹ := by
  unfold LSeriesHasSum
  have hinj : Function.Injective (fun k : ℕ => 4 ^ k) := Nat.pow_right_injective (by norm_num : 2 ≤ 4)
  rw [← hinj.hasSum_iff]
  · have hn : ‖(4 : ℂ) ^ (-s)‖ < 1 := by
      have := Complex.norm_natCast_cpow_of_pos (n := 4) (by norm_num) (-s)
      push_cast at this
      rw [this, Complex.neg_re]
      apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      linarith
    have e : (LSeries.term powerOfFour s ∘ fun k : ℕ => 4 ^ k) = fun k => ((4 : ℂ) ^ (-s)) ^ k := by
      funext k
      simp only [Function.comp_apply, LSeries.term_of_ne_zero (pow_ne_zero k (by norm_num : (4 : ℕ) ≠ 0)),
        pf_pow]
      push_cast
      have h4 : ((4 : ℂ) ^ k) ^ s = ((4 : ℂ) ^ s) ^ k := by
        rw [← Complex.cpow_nat_mul]
        have := Complex.natCast_cpow_natCast_mul 4 k s
        push_cast at this
        exact this.symm
      rw [Complex.cpow_neg, inv_pow, one_div, h4]
    rw [e]
    exact hasSum_geometric_of_norm_lt_one hn
  · intro n hn
    rcases eq_or_ne n 0 with h | h
    · subst h; simp
    · rw [LSeries.term_of_ne_zero h, pf_not n hn, zero_div]

theorem OMA.solution : type_of% @OMA.S_oeis_a115362.main := by
  intro s hs
  have h1 := LSeriesHasSum_one hs
  have h2 := geo s hs
  have h3 := h1.convolution h2
  have e4 : (4 : ℂ) ^ (-s) = (2 : ℂ) ^ (-2 * s) := by
    rw [show (4 : ℂ) = ((2 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) by norm_num, Complex.natCast_mul_natCast_cpow,
      show -2 * s = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    push_cast; ring
  rw [e4, ← div_eq_mul_inv] at h3
  refine (LSeriesHasSum_congr s _ fun {n} hn => ?_).mp h3
  rw [LSeries.convolution_def]
  simp only [coefficients, Pi.one_apply, one_mul]
  exact (Nat.sum_divisorsAntidiagonal' (fun _ b => powerOfFour b)).trans rfl
