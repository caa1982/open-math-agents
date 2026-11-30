import OMAStatements.S_mo_153154
import Mathlib

open OMA.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs : Real.sqrt (n^3) = n * Real.sqrt n := by
    rw [show n^3 = n^2 * n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  rw [hs] at h
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  set s := Real.sqrt n
  have h1 : n / 2 ≤ C * s := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h2 : s / 2 ≤ C := by
    by_contra hc
    push_neg at hc
    nlinarith
  nlinarith
