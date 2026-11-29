import OMAStatements.S_oeis_a262148
import Mathlib

open OMA.S_oeis_a262148

theorem OMA.solution : type_of% @OMA.S_oeis_a262148.main := by
  intro n
  unfold terms
  have h1 : (n + 6) / 6 = n / 6 + 1 := by omega
  have h2 : phase (n + 6) = phase n := by
    apply Fin.ext; show (n + 6) % 6 = n % 6; omega
  rw [h1, h2]
  generalize phase n = p
  generalize n / 6 = k
  simp only [block]
  split_ifs <;> ring
