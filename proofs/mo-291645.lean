import OMAStatements.S_mo_291645
import Mathlib

open OMA.S_mo_291645

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba h3 h4
  have h1 : a * (a + b) = (a + b) * a := by rw [mul_add, add_mul, hab, hba]
  have hca : c * a = a * c := by
    calc c * a = c * a * ((a + b) * c) := by rw [h3, mul_one]
      _ = c * (a * (a + b)) * c := by noncomm_ring
      _ = c * ((a + b) * a) * c := by rw [h1]
      _ = (c * (a + b)) * a * c := by noncomm_ring
      _ = a * c := by rw [h4, one_mul]
  have ha : a * a * c = a := by
    calc a * a * c = (a * (a + b)) * c := by rw [mul_add, hab, add_zero]
      _ = a * ((a + b) * c) := by noncomm_ring
      _ = a := by rw [h3, mul_one]
  rw [mul_assoc, hca, ← mul_assoc, ha]
