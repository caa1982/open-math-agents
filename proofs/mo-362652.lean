import OMAStatements.S_mo_362652
import Mathlib

open OMA.S_mo_362652

theorem OMA.solution : type_of% @OMA.S_mo_362652.main := by
  have hv : ∀ i, turn (vertex i) = vertex (i + 1) := by
    intro i
    fin_cases i <;> simp [turn, vertex] <;> norm_num
  refine ⟨hv, fun i => ?_, fun i j => ⟨j - i, ?_, ?_⟩⟩
  · simp only [edge]
    rw [hv, hv]
  · rw [show i + (j - i) = j by abel]
  · rw [show i + (j - i) = j by abel]
