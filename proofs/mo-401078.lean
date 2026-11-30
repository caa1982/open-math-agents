import OMAStatements.S_mo_401078
import Mathlib

open OMA.S_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hn hp hq hd
  have h := Nat.le_of_dvd (by positivity) hd
  nlinarith
