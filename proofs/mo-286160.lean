import OMAStatements.S_mo_286160
import Mathlib

open OMA.S_mo_286160

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  rw [abs_lt] at hh
  obtain ⟨h1, h2⟩ := hh
  simp only [clip, clipSlope, min_def, max_def]
  constructor <;> split_ifs <;> linarith
