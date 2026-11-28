import OMAStatements.S_oeis_a027171
import Mathlib

namespace OMA.S_oeis_a027171

lemma ea (m : ℕ) : a m = 2 * ((2 * (m + 1)).choose (m + 1) : ℤ) + ((2 * m).choose m : ℤ) - 4 := by
  unfold a
  have e1 : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    rw [← Nat.choose_symm_of_eq_add (by omega : 2 * m + 1 = m + (m + 1))]
  have e2 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
    have := Nat.choose_succ_succ (2 * m + 1) m
    simpa using this
  have f : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [f, ← e1]
  have : ((2 * m + 2).choose (m + 1) : ℤ) = 2 * ((2 * m + 1).choose m : ℤ) := by exact_mod_cast (by omega)
  linarith

lemma cr (m : ℕ) : ((m : ℤ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℤ) = 2 * (2 * m + 1) * ((2 * m).choose m : ℤ) := by
  have := Nat.succ_mul_centralBinom_succ m
  simp only [Nat.centralBinom, Nat.succ_eq_add_one] at this
  exact_mod_cast this

end OMA.S_oeis_a027171

theorem OMA.solution : type_of% @OMA.S_oeis_a027171.main := by
  intro n
  rw [OMA.S_oeis_a027171.ea (n+2), OMA.S_oeis_a027171.ea (n+1), OMA.S_oeis_a027171.ea n]
  have hy := OMA.S_oeis_a027171.cr n
  have hz := OMA.S_oeis_a027171.cr (n+1)
  have hw := OMA.S_oeis_a027171.cr (n+2)
  push_cast at hy hz hw ⊢
  have e1 : 2 * (n + 1 + 1) = 2 * (n + 1) + 2 := by ring
  have e2 : 2 * (n + 2 + 1) = 2 * (n + 1 + 1) + 2 := by ring
  have e3 : n + 2 = n + 1 + 1 := rfl
  simp only [e3] at *
  linear_combination 4 * hw + 4 * hz + hy
