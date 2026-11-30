import OMAStatements.S_mo_330474
import Mathlib

open OMA.S_mo_330474

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hid : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  have sqp : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < x^2+y^2 := by
    intro x y h
    rcases h with h | h
    · have := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg y]
    · have := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg x]
  have hpos := sqp a b hab
  refine ⟨hid, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · rw [hid]
    have := sqp m n hmn
    nlinarith
  · have h := hid m n
    rw [h1, h2] at h
    have h0 : m^2 + n^2 = 0 := by
      rcases mul_eq_zero.mp h.symm with h' | h'
      · omega
      · exact h'
    constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]
