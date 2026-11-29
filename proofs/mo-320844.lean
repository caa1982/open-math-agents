import OMAStatements.S_mo_320844
import Mathlib

open OMA.S_mo_320844

theorem OMA.solution : type_of% @OMA.S_mo_320844.main := by
  refine ⟨Unit, inferInstance, Unit, ∅, inferInstance, inferInstance, ?_, ?_⟩
  · intro U _ hU
    obtain ⟨⟨y, hy⟩, _⟩ := hU
    exact absurd hy (Set.notMem_empty _)
  · intro A _
    refine ⟨fun _ => ∅, fun _ => ⟨isClosed_empty, interior_empty⟩, ?_⟩
    ext x
    exfalso
    obtain ⟨y, hy, _⟩ := x.2
    exact Set.notMem_empty _ hy
