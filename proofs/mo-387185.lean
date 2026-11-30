import OMAStatements.S_mo_387185
import Mathlib

open OMA.S_mo_387185

theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro k x h
  have key : ∀ j, j ≤ k → x j = 2 ^ j * x 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih => intro hj; rw [h j (by omega), ih (by omega)]; ring
  refine ⟨key k le_rfl, fun h0 => ?_⟩
  rw [key k le_rfl, abs_mul, abs_pow, abs_two]
  have : (1:ℤ) ≤ |x 0| := Int.one_le_abs h0
  have hp : (0:ℤ) ≤ 2 ^ k := by positivity
  nlinarith
