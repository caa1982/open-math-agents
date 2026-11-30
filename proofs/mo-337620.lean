import OMAStatements.S_mo_337620
import Mathlib

open OMA.S_mo_337620

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  have h0 : transform b d 0 = 0 := by simp [transform]
  refine ⟨fun hd h => ?_, fun h => ?_⟩
  · have h1 : transform b d d = 0 := by
      simp only [transform, h]
      simp
    refine ⟨h1, fun hinj => hd ?_⟩
    exact hinj (h1.trans h0.symm)
  · simp only [transform, h]
    rw [neg_smul, two_smul]
    abel
