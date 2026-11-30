import OMAStatements.S_mo_301313
import Mathlib

open OMA.S_mo_301313

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf hg
  match k, f, g, hf with
  | 0, f, g, _ => exact ⟨1, by simp⟩
  | 1, f, g, _ =>
    rw [Matrix.det_unique]
    simp only [Matrix.submatrix_apply]
    have e : f default = 0 := Subsingleton.elim _ _
    rw [e]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  | k + 2, f, g, hf =>
    have := hf (Subsingleton.elim (f 0) (f 1))
    simp at this
