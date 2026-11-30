import OMAStatements.S_mo_256854
import Mathlib

open OMA.S_mo_256854

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  have hz : (3*y)^2 = (((9*x^5 - 54*x^3 + 2*x^2 - 27*x : ℤ)) : ℚ) := by
    push_cast; rw [mul_pow, h]; ring
  have hden : (3*y).den = 1 := by
    have h1 : ((3*y)^2).den = 1 := by rw [hz]; exact Rat.den_intCast _
    rw [Rat.den_pow] at h1
    simpa using h1
  have hn : (3*y) = (((3*y).num : ℤ) : ℚ) := (Rat.coe_int_num_of_den_eq_one hden).symm
  set m := (3*y).num
  rw [hn] at hz
  have hm : m^2 = 9*x^5 - 54*x^3 + 2*x^2 - 27*x := by exact_mod_cast hz
  have h3 : ((m^2 : ℤ) : ZMod 3) = ((9*x^5 - 54*x^3 + 2*x^2 - 27*x : ℤ) : ZMod 3) := by rw [hm]
  push_cast at h3
  have hx : ((x : ZMod 3)) = 0 := by
    generalize (m : ZMod 3) = a at h3
    generalize (x : ZMod 3) = b at h3 ⊢
    revert a b
    decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx
  exact_mod_cast this
