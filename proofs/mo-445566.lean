import OMAStatements.S_mo_445566
import Mathlib

open OMA.S_mo_445566

theorem OMA.solution : type_of% @OMA.S_mo_445566.main := by
  have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have h1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, h1, h2⟩
    rw [h1] at h2
    simp at h2
  · rw [MvPolynomial.mem_support_iff]
    simp [f, MvPolynomial.coeff_X', MvPolynomial.coeff_one, h0, h1]
  · rw [MvPolynomial.mem_support_iff]
    simp [f, MvPolynomial.coeff_X', MvPolynomial.coeff_one, h0, h1]
  · rw [MvPolynomial.mem_support_iff]
    simp [g, sub_mul, MvPolynomial.coeff_X', MvPolynomial.coeff_one, MvPolynomial.coeff_X_mul', h0, h1]
  · rw [MvPolynomial.mem_support_iff]
    simp [g, sub_mul, MvPolynomial.coeff_X', MvPolynomial.coeff_one, MvPolynomial.coeff_X_mul', h0, h1]
  · simp
