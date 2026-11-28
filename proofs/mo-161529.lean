import OMAStatements.S_mo_161529
import Mathlib

open OMA.S_mo_161529
open GromovHausdorff

theorem OMA.solution : type_of% @OMA.S_mo_161529.main := by
  refine ⟨GHSpace, inferInstance, inferInstance, inferInstance,
    fun X _ _ _ => toGHSpace X, ?_, ?_⟩
  · intro y
    exact ⟨y.Rep, inferInstance, inferInstance, inferInstance, GHSpace.toGHSpace_rep y⟩
  · intro X Z _ _ _ _ _ _
    exact ⟨rfl, toGHSpace_eq_toGHSpace_iff_isometryEquiv⟩
