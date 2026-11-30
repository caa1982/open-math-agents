import OMAStatements.S_mo_427152
import Mathlib

open OMA.S_mo_427152

theorem OMA.solution : type_of% @OMA.S_mo_427152.main := by
  refine ⟨fun _ => -1, contDiff_const, fun x => rfl, fun x => by simp, by simp⟩
