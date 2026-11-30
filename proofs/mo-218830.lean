import OMAStatements.S_mo_218830
import Mathlib

open OMA.S_mo_218830

theorem OMA.solution : type_of% @OMA.S_mo_218830.main := by
  intro R _ _ x h
  have h3 : (3 : R) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) R) 3,
      show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, map_zero]
  have h2 : (2 : R) * (x * x) = 0 := by
    rw [two_mul]
    nth_rewrite 2 [h]
    simp
  calc x * x = (3 : R) * (x * x) - (2 : R) * (x * x) := by rw [← sub_mul]; norm_num
    _ = 0 := by rw [h3, h2]; simp
