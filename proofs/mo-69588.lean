import OMAStatements.S_mo_69588
import Mathlib

open OMA.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 := Real.arctan_strictMono hx
      rw [Real.arctan_zero] at h1
      nlinarith
    · exact hx
    · have h1 := Real.arctan_strictMono hx
      rw [Real.arctan_zero] at h1
      nlinarith
  · rintro rfl
    simp
