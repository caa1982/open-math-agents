import OMAStatements.S_mo_185646
import Mathlib

open OMA.S_mo_185646

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ d n f s t
  classical
  constructor
  · rintro ⟨hst, hf⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
    have hi' : s i - t i ≠ 0 := sub_ne_zero.mpr hi
    refine ⟨Pi.single i (s i - t i)⁻¹, hf, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [hi']
    · intro b _ hb; simp [hb]
    · simp
  · rintro ⟨u, hf, hu⟩
    refine ⟨?_, hf⟩
    rintro rfl
    simp at hu
