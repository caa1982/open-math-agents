import OMAStatements.S_oeis_a160474
import Mathlib

open OMA.S_oeis_a160474
open Polynomial

noncomputable def OMA.A160474Sg (r : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 r, C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))

theorem OMA.A160474_sg_succ (r : ℕ) : OMA.A160474Sg (r+1) = OMA.A160474Sg r *
    (C (stepScale (r+1)) * (X - C (((r+1 : ℕ) : ℚ)^2))) + C (constantInput (r+1)) := by
  unfold OMA.A160474Sg
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.prod_Ioc_succ_top (by omega)]
    ring
  · simp

theorem OMA.A160474_coeff_step (P : ℚ[X]) (s a c : ℚ) (j : ℕ) :
    (P * (C s * (X - C a)) + C c).coeff (j+1) = s * (P.coeff j - a * P.coeff (j+1)) := by
  have : P * (C s * (X - C a)) + C c = C s * (P * X) - C (s*a) * P + C c := by
    simp only [map_mul]; ring
  rw [this, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X, coeff_C]
  simp
  ring

theorem OMA.A160474_lcm_pos (x y : ℚ) (hx : 0 < x) (hy : 0 < y) : 0 < rationalLcm x y := by
  unfold rationalLcm
  have h1 : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx.ne')
  have h2 : 0 < y.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy.ne')
  apply div_pos
  · exact_mod_cast Nat.lcm_pos (Nat.mul_pos h1 y.den_pos) (Nat.mul_pos h2 x.den_pos)
  · have := x.den_pos; have := y.den_pos; positivity

theorem OMA.A160474_pos : ∀ r, 0 < rowDenominator r
  | 0 => by simp [rowDenominator]
  | 1 => by simp only [rowDenominator]; exact_mod_cast (constantInput 1).den_pos
  | r + 2 => by
    have h := OMA.A160474_pos (r+1)
    rw [rowDenominator]
    exact OMA.A160474_lcm_pos _ _ (by positivity) (by exact_mod_cast (constantInput (r+2)).den_pos)

theorem OMA.A160474_hz (r i : ℕ) : zeta (r+1) (i+1) = rowDenominator r * (OMA.A160474Sg r).coeff i := by
  unfold zeta zetaPolynomial OMA.A160474Sg
  simp only [Nat.add_sub_cancel, coeff_C_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  intro n m hn hm
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n-3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m-2, by omega⟩
  rw [show zeta (s+3) (j+2) = zeta ((s+2)+1) ((j+1)+1) from rfl,
    show s + 3 - 1 = (s+1)+1 from by omega, show j + 2 - 1 = j + 1 from by omega,
    show zeta ((s+1)+1) (j+2) = zeta ((s+1)+1) ((j+1)+1) from rfl,
    OMA.A160474_hz, OMA.A160474_hz, OMA.A160474_hz, OMA.A160474_sg_succ, OMA.A160474_coeff_step]
  have h1 := OMA.A160474_pos (s+1)
  have h2 := OMA.A160474_pos (s+2)
  unfold zl a160476 stepScale
  rw [show s + 3 - 1 = s + 2 from by omega, show 2 * (s+3) - 3 = 2*s+3 from by omega,
    show 2 * (s+3) - 1 = (2*s+3)+1+1 from by omega, show s + 2 - 1 = s + 1 from by omega,
    show 2 * (s+2) - 3 = 2*s+1 from by omega, show 2 * (s+2) - 1 = 2*s+3 from by omega,
    Nat.factorial_succ, Nat.factorial_succ]
  have h3 : (0:ℚ) < ((2*s+3).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp
  ring
