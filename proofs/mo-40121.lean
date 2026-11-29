import OMAStatements.S_mo_40121
import Mathlib

open OMA.S_mo_40121

theorem mem_elements_iff (a b : ℕ) : a ∈ elements b ↔ a < b := by
  induction b with
  | zero => simp [elements]
  | succ n ih => simp [elements, ih]; omega

theorem OMA.solution : type_of% @OMA.S_mo_40121.main := by
  refine ⟨fun a b c h1 h2 => ?_, fun a => ?_, fun a b h => ?_⟩
  · rw [mem_elements_iff] at *; omega
  · rw [mem_elements_iff]; omega
  · rw [mem_elements_iff] at *; omega
