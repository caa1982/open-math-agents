import OMAStatements.S_mo_47419
import Mathlib

open OMA.S_mo_47419

def famA : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {0, 1, 2, 3, 4, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 6, 7, 8}, {0, 1, 2, 3, 4, 5, 6, 8}, {0, 1, 2, 3, 4, 5, 7, 8}, {0, 1, 2, 3, 4, 6, 7, 8}, {0, 1, 2, 3, 5, 6, 7, 8}, {0, 1, 2, 4, 5, 6, 7, 8}, {0, 1, 3, 4, 5, 6, 7, 8}, {0, 2, 3, 4, 5, 6, 7, 8}, {0, 3, 4, 5, 6, 7, 8}, {0, 3, 5, 6, 7, 8}, {0, 4, 5, 6, 7, 8}, {1, 2, 3, 4, 5, 6, 7, 8}, {1, 3, 4, 5, 6, 7, 8}, {1, 3, 4, 5, 7, 8}, {1, 3, 4, 6, 7, 8}, {2, 3, 4, 5, 6, 7}, {2, 3, 4, 5, 6, 7, 8}, {2, 3, 4, 5, 6, 8}, {3, 4, 5, 6, 7}, {3, 4, 5, 6, 7, 8}, {3, 4, 5, 6, 8}, {3, 4, 5, 7, 8}, {3, 4, 6, 7, 8}, {3, 5, 6, 7, 8}, {4, 5, 6, 7, 8}}

theorem uc : ∀ S ∈ famA, ∀ T ∈ famA, S ∪ T ∈ famA := by
  unfold famA
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_47419.main := by
  intro h
  have hS : ({0, 1, 2} : Finset (Fin 9)) ∈ famA := by unfold famA; decide +kernel
  have hmin : ∀ T ∈ famA, T.Nonempty → ({0, 1, 2} : Finset (Fin 9)).card ≤ T.card := by
    unfold famA; decide +kernel
  obtain ⟨x, hx, hc⟩ := h 9 famA uc _ hS ⟨0, by decide⟩ hmin
  revert x
  unfold famA
  decide +kernel
