import OMAStatements.S_mo_129824
import Mathlib

open OMA.S_mo_129824

open CategoryTheory Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_129824.main := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  simp only [Ext.precomp, Ext.postcomp, AddMonoidHom.mk'_apply, AddMonoidHom.flip_apply]
  exact Ext.comp_assoc _ _ _ h₁ h₁' (by omega)
