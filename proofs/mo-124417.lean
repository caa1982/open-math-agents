import OMAStatements.S_mo_124417
import Mathlib

open OMA.S_mo_124417

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  rintro ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2 : (2 * k : ℚ) = 1 := by rw [hk]; norm_num
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega
