import OMAStatements.S_mo_145016
import Mathlib

open OMA.S_mo_145016 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_145016.main := by
  intro H hH f hf
  have h0 : MemLp (0 : ℝ → ℝ) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := MemLp.zero
  have hc : ∀ g : ℝ → ℝ, conv g 0 = 0 := by
    intro g
    funext x
    simp [conv]
  have e1 := hH 0 0 h0 h0
  have e2 := hH f 0 hf h0
  rw [hc] at e1 e2
  linarith
