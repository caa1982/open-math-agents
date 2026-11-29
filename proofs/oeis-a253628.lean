import OMAStatements.S_oeis_a253628
import Mathlib

open OMA.S_oeis_a253628

theorem OMA.solution : type_of% @OMA.S_oeis_a253628.main := by
  intro p hp
  have h1 : p.primeFactors = {p} := hp.primeFactors
  have h2 : p.factorization p = 1 := hp.factorization_self
  unfold a psi
  rw [h1, Finset.prod_singleton, h2]
  simp only [pow_one, Nat.sub_self, pow_zero]
  rw [Nat.add_mod_left]
  exact Nat.mod_eq_of_lt hp.one_lt
