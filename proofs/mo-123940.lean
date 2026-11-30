import OMAStatements.S_mo_123940
import Mathlib

open OMA.S_mo_123940

theorem OMA.solution : type_of% @OMA.S_mo_123940.main := by
  intro n f hb ha
  exact ⟨LinearEquiv.ofBijective (AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' f ha)) hb,
    fun x => rfl⟩
