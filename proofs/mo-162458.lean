import OMAStatements.S_mo_162458
import Mathlib

open OMA.S_mo_162458

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, rfl, hs, hc⟩
  have hA : A = ∅ := by simpa using hd
  subst hA
  simp only [Set.union_self, Set.empty_union] at hs
  have := measure_mono (μ := volume) hs
  rw [hc, Real.volume_Icc] at this
  norm_num at this
