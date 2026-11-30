import OMAStatements.S_mo_397280
import Mathlib

open OMA.S_mo_397280

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hx n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n, pow_succ]
    have hs := sq_nonneg (Real.sin (Real.pi * (θ n + x n / 2)))
    have hs1 := Real.sin_sq_le_one (Real.pi * (θ n + x n / 2))
    constructor <;> nlinarith [ih.1, ih.2]
