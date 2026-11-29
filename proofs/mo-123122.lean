import OMAStatements.S_mo_123122
import Mathlib

open OMA.S_mo_123122

open Polynomial

theorem key (a b : ℚ[X]) : (a.comp (X ^ 2) + X * b.comp (X ^ 2)) *
    (a.comp (X ^ 2) + X * b.comp (X ^ 2)).comp (-X) = (a ^ 2 - X * b ^ 2).comp (X ^ 2) := by
  have h : ((X : ℚ[X]) ^ 2).comp (-X) = X ^ 2 := by simp
  rw [add_comp, mul_comp, X_comp, comp_assoc, comp_assoc, h, sub_comp, mul_comp, X_comp,
    pow_comp, pow_comp]
  ring

theorem decomp (g : ℚ[X]) :
    g = (contract 2 g).comp (X ^ 2) + X * (contract 2 (divX g)).comp (X ^ 2) := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
  ext n
  rw [coeff_add]
  rcases n with _ | k
  · simp [coeff_expand two_pos, coeff_contract two_ne_zero]
  · rw [coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos, coeff_contract two_ne_zero,
      coeff_contract two_ne_zero, coeff_divX]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [if_neg (by omega), if_pos (by omega), zero_add]
      congr 1; omega
    · rw [if_pos (by omega), if_neg (by omega), add_zero]
      congr 1; omega

theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨contract 2 g, contract 2 (divX g), ?_⟩
    apply expand_injective (R := ℚ) two_pos
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, hg, ← key]
    rw [← decomp g]
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.comp (X ^ 2) + X * b.comp (X ^ 2), (key a b).symm⟩
