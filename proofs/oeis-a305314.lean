import OMAStatements.S_oeis_a305314
import Mathlib

open OMA.S_oeis_a305314

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨Nat.fib_pos.mpr (by omega), Nat.fib_mono (by omega), ?_⟩
  induction n with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) + 3 = 2 * k + 5 by ring]
    have a1 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := Nat.fib_add_two
    have a2 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
    have a3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
    have e : (Nat.fib (2 * k + 5) : ℤ) + Nat.fib (2 * k + 1) = 3 * Nat.fib (2 * k + 3) := by
      have : Nat.fib (2 * k + 5) + Nat.fib (2 * k + 1) = 3 * Nat.fib (2 * k + 3) := by omega
      exact_mod_cast this
    have ih' : (1 : ℤ) ^ 2 + (Nat.fib (2 * k + 1) : ℤ) ^ 2 + (Nat.fib (2 * k + 3) : ℤ) ^ 2 =
        3 * 1 * Nat.fib (2 * k + 1) * Nat.fib (2 * k + 3) := by exact_mod_cast ih
    have : (1 : ℤ) ^ 2 + (Nat.fib (2 * k + 3) : ℤ) ^ 2 + (Nat.fib (2 * k + 5) : ℤ) ^ 2 =
        3 * 1 * Nat.fib (2 * k + 3) * Nat.fib (2 * k + 5) := by
      linear_combination ih' + ((Nat.fib (2 * k + 5) : ℤ) - Nat.fib (2 * k + 1)) * e
    exact_mod_cast this
