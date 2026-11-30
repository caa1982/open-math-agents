import OMAStatements.S_mo_219262
import Mathlib

open OMA.S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have hx : (ζ ^ d) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  have h := mul_neg_geom_sum (ζ ^ d) N
  rw [hx, sub_self] at h
  have hne : (1 : ℂ) - ζ ^ d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  have h2 : ∑ k ∈ Finset.range N, (ζ ^ d) ^ k = 0 := (mul_eq_zero.mp h).resolve_left hne
  simpa [pow_mul] using h2
