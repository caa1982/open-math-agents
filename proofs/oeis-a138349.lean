import OMAStatements.S_oeis_a138349
import Mathlib

open OMA.S_oeis_a138349

theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  refine ⟨?_, ?_⟩
  · have h : (2 * n + 1) % 2 = 1 := by omega
    simp [a, h]
  · have h0 : 2 * n % 2 = 0 := by omega
    have h : 2 * n / 2 = n := by omega
    simp only [a, h0, if_true, h, catalan_eq_centralBinom_div]
