import OMAStatements.S_mo_460712
import Mathlib

open OMA.S_mo_460712

theorem OMA.solution : type_of% @OMA.S_mo_460712.main := by
  intro G _ _ p hp
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  exact ⟨P, P.isPGroup', P.not_dvd_index⟩
