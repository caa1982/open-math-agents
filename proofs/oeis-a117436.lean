import OMAStatements.S_oeis_a117436
import Mathlib

open OMA.S_oeis_a117436

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a117436.main := by
  intro d
  refine ⟨(-1) ^ d * (d.factorial : ℚ) * coeff d sec2, fun k => ?_⟩
  have key : ∀ e : ℕ, (k.factorial : ℚ) * ∏ i ∈ Finset.range e, ((k : ℚ) + 1 + i) =
      ((k + e).factorial : ℚ) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, show k + (e + 1) = (k + e) + 1 by ring,
        Nat.factorial_succ]
      push_cast
      ring
  have hneg : ∏ i ∈ Finset.range d, (-((k : ℚ) + 1) - (i : ℚ)) =
      (-1) ^ d * ∏ i ∈ Finset.range d, ((k : ℚ) + 1 + i) := by
    rw [show ((-1 : ℚ) ^ d) = ∏ _i ∈ Finset.range d, (-1 : ℚ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  unfold T gbinom
  rw [coeff_smul, coeff_X_pow_mul', if_pos (by omega), show k + d - k = d by omega, hneg,
    ← key d]
  have hk : (k.factorial : ℚ) * (k.factorial : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hd : (d.factorial : ℚ) * (d.factorial : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hsq : ((-1 : ℚ) ^ d) * ((-1) ^ d) = 1 := by
    rw [← mul_pow]; norm_num
  rw [smul_eq_mul]
  linear_combination ((∏ i ∈ Finset.range d, ((k : ℚ) + 1 + i)) * coeff d sec2) * hk -
    ((∏ i ∈ Finset.range d, ((k : ℚ) + 1 + i)) * coeff d sec2 *
      ((d.factorial : ℚ) * (d.factorial : ℚ)⁻¹)) * hsq -
    ((∏ i ∈ Finset.range d, ((k : ℚ) + 1 + i)) * coeff d sec2) * hd
