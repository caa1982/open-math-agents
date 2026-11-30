import OMAStatements.S_mo_211839
import Mathlib

open OMA.S_mo_211839

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha hb hc
  refine ⟨![0, a, 0, -c], ![0, 0, 1, b / a], fun s t h => ?_, ?_⟩
  · have h1 := h 1
    have h2 := h 2
    simp at h1 h2
    exact ⟨h1.resolve_right ha, h2⟩
  · refine ⟨by simp, by simp, by simp, by simp, ?_, by simp⟩
    simp
    field_simp
