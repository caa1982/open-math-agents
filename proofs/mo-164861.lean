import OMAStatements.S_mo_164861
import Mathlib

open OMA.S_mo_164861

theorem OMA.solution : type_of% @OMA.S_mo_164861.main := by
  intro n θ
  refine ⟨fun i => by simp [gram], fun i j => by
    simp only [gram]; rw [← Real.cos_neg, neg_sub], fun i j k => ?_⟩
  have e : ∀ i j, gram θ i j =
      Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) :=
    fun i j => Real.cos_sub _ _
  simp only [e]
  rw [Matrix.det_fin_three]
  simp
  ring
