import OMAStatements.S_mo_228713
import Mathlib

open OMA.S_mo_228713

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := by simpa using hf 1
  have h4 : f 4 = f 1 := by
    have := hf 2
    rw [show (2:ZMod 5) * 2 = 4 by decide] at this
    rw [this, h2]
  have h3 : f 3 = f 1 := by
    have := hf 4
    rw [show (2:ZMod 5) * 4 = 3 by decide] at this
    rw [this, h4]
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3
  · exact h4
