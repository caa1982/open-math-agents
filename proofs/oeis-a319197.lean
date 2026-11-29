import OMAStatements.S_oeis_a319197
import Mathlib

open OMA.S_oeis_a319197

theorem base (j : ℕ) : 2 ^ (j + 3) ∣ Nat.fib (2 ^ (j + 1) * 3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e : 2 ^ (j + 1 + 1) * 3 = 2 * (2 ^ (j + 1) * 3) := by ring
    rw [e, Nat.fib_two_mul]
    have h2 : 2 ∣ Nat.fib (2 ^ (j + 1) * 3) :=
      (Nat.dvd_trans (by decide : 2 ∣ Nat.fib 3) (Nat.fib_dvd 3 _ (Dvd.intro_left _ rfl)))
    have h3 : 2 ∣ 2 * Nat.fib (2 ^ (j + 1) * 3 + 1) - Nat.fib (2 ^ (j + 1) * 3) :=
      Nat.dvd_sub (Dvd.intro _ rfl) h2
    rw [pow_succ]
    exact Nat.mul_dvd_mul ih h3

theorem OMA.solution : type_of% @OMA.S_oeis_a319197.main := by
  intro n m hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have e : j + 3 - 2 = j + 1 := by omega
  rw [e]
  exact Nat.dvd_trans (base j) (Nat.fib_dvd _ _ (Dvd.intro m rfl))
