import OMAStatements.S_mo_235777
import Mathlib

open OMA.S_mo_235777

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  refine ⟨by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num, ?_⟩
  simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_one]
  ring
