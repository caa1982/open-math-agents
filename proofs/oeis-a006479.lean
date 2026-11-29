import OMAStatements.S_oeis_a006479
import Mathlib

open OMA.S_oeis_a006479

noncomputable def R (n : ℕ) : ℤ := -3 - 2 * (u (n + 2) : ℤ) - 3 * (u (n + 1) : ℤ) + 2 * (v n : ℤ) + (Nat.fib (n + 5) : ℤ)

lemma Rrec (n : ℕ) : R (n + 7) = 4 * R (n + 6) - 3 * R (n + 5) - 5 * R (n + 4) + 5 * R (n + 3) + 3 * R (n + 2) - 2 * R (n + 1) - R n := by
  simp only [R, Nat.add_assoc, Nat.reduceAdd]
  have u0 : u (n + 2) = u (n + 1) + u (n) + Nat.fib (n + 1) := rfl
  have u1 : u (n + 3) = u (n + 2) + u (n + 1) + Nat.fib (n + 2) := rfl
  have u2 : u (n + 4) = u (n + 3) + u (n + 2) + Nat.fib (n + 3) := rfl
  have u3 : u (n + 5) = u (n + 4) + u (n + 3) + Nat.fib (n + 4) := rfl
  have u4 : u (n + 6) = u (n + 5) + u (n + 4) + Nat.fib (n + 5) := rfl
  have u5 : u (n + 7) = u (n + 6) + u (n + 5) + Nat.fib (n + 6) := rfl
  have u6 : u (n + 8) = u (n + 7) + u (n + 6) + Nat.fib (n + 7) := rfl
  have u7 : u (n + 9) = u (n + 8) + u (n + 7) + Nat.fib (n + 8) := rfl
  have v0 : v (n + 2) = v (n + 1) + v (n) + u (n + 3) := rfl
  have v1 : v (n + 3) = v (n + 2) + v (n + 1) + u (n + 4) := rfl
  have v2 : v (n + 4) = v (n + 3) + v (n + 2) + u (n + 5) := rfl
  have v3 : v (n + 5) = v (n + 4) + v (n + 3) + u (n + 6) := rfl
  have v4 : v (n + 6) = v (n + 5) + v (n + 4) + u (n + 7) := rfl
  have v5 : v (n + 7) = v (n + 6) + v (n + 5) + u (n + 8) := rfl
  have f0 : Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib (n) := by rw [Nat.fib_add_two, add_comm]
  have f1 : Nat.fib (n + 3) = Nat.fib (n + 2) + Nat.fib (n + 1) := by rw [Nat.fib_add_two, add_comm]
  have f2 : Nat.fib (n + 4) = Nat.fib (n + 3) + Nat.fib (n + 2) := by rw [Nat.fib_add_two, add_comm]
  have f3 : Nat.fib (n + 5) = Nat.fib (n + 4) + Nat.fib (n + 3) := by rw [Nat.fib_add_two, add_comm]
  have f4 : Nat.fib (n + 6) = Nat.fib (n + 5) + Nat.fib (n + 4) := by rw [Nat.fib_add_two, add_comm]
  have f5 : Nat.fib (n + 7) = Nat.fib (n + 6) + Nat.fib (n + 5) := by rw [Nat.fib_add_two, add_comm]
  have f6 : Nat.fib (n + 8) = Nat.fib (n + 7) + Nat.fib (n + 6) := by rw [Nat.fib_add_two, add_comm]
  have f7 : Nat.fib (n + 9) = Nat.fib (n + 8) + Nat.fib (n + 7) := by rw [Nat.fib_add_two, add_comm]
  have f8 : Nat.fib (n + 10) = Nat.fib (n + 9) + Nat.fib (n + 8) := by rw [Nat.fib_add_two, add_comm]
  have f9 : Nat.fib (n + 11) = Nat.fib (n + 10) + Nat.fib (n + 9) := by rw [Nat.fib_add_two, add_comm]
  have f10 : Nat.fib (n + 12) = Nat.fib (n + 11) + Nat.fib (n + 10) := by rw [Nat.fib_add_two, add_comm]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a006479.main := by
  intro n
  show a n = R n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have e : a (m + 7) = 4 * a (m + 6) - 3 * a (m + 5) - 5 * a (m + 4) + 5 * a (m + 3)
          + 3 * a (m + 2) - 2 * a (m + 1) - a m := rfl
      rw [e, ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega), ih (m + 3) (by omega),
        ih (m + 4) (by omega), ih (m + 5) (by omega), ih (m + 6) (by omega), Rrec]
