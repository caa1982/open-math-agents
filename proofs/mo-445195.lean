import OMAStatements.S_mo_445195
import Mathlib

open OMA.S_mo_445195

theorem OMA.solution : type_of% @OMA.S_mo_445195.main := by
  intro a b z h him
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (starRingEnd ℂ) h
    simp only [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, map_zero] at this
    simpa [Complex.star_def] using this
  · intro heq
    apply him
    have := congrArg Complex.im heq
    simp [Complex.star_def] at this
    linarith
  · simp [Complex.star_def]
