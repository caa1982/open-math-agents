import OMAStatements.S_mo_301315
import Mathlib

open OMA.S_mo_301315

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  have hd : Nat.divisors 9 = {1, 3, 9} := by decide
  have hp : Nat.primeFactors 9 = {3} := by
    rw [show (9 : ℕ) = 3 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  refine ⟨?_, by decide⟩
  simp [psi, hd, hp]
  norm_num
