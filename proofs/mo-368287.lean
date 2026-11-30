import OMAStatements.S_mo_368287
import Mathlib

open OMA.S_mo_368287

theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  classical
  intro n N v u c hu
  obtain ⟨s, hs, hmin⟩ := (Finset.univ.filter
      (fun s : Finset (Fin N) => u ∈ Submodule.span ℝ (v '' (s : Set (Fin N))))).exists_min_image
      (fun s => ∑ i ∈ s, c i) ⟨Finset.univ, by simpa [Finset.coe_univ, Set.image_univ] using hu⟩
  rw [Finset.mem_filter] at hs
  exact ⟨s, hs.2, fun t ht => hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
