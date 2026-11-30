import OMAStatements.S_mo_363828
import Mathlib

open OMA.S_mo_363828

theorem OMA.solution : type_of% @OMA.S_mo_363828.main := by
  intro x h
  by_contra hx
  have hpos : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / Complex.normSq x)
  have h1 := h n
  rw [div_lt_iff₀ hpos] at hn
  linarith
