import OMAStatements.S_mo_76941
import Mathlib

open OMA.S_mo_76941

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have := h (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn, Nat.mod_self] at this
    omega
  · intro he i hi
    rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.1 hi) with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [h, Nat.mod_self]
      omega
