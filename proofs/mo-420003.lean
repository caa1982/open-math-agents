import OMAStatements.S_mo_420003
import Mathlib

open OMA.S_mo_420003

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) (by simp))
  exact ⟨v, h0, hv⟩
