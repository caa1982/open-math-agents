import OMAStatements.S_mo_280031
import Mathlib

open OMA.S_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  have hS : ∀ j, |a j| ≤ ∑ k : Fin n, |a k| := fun j =>
    Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hS0 : 0 ≤ ∑ k : Fin n, |a k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  by_cases ha : a i1 = 0
  · refine ⟨Pi.single i1 1, ⟨i1, by simp⟩, ?_, ?_⟩
    · simp [Pi.single_apply, ha]
    · intro i
      by_cases hi : i = i1
      · subst hi; simp; linarith
      · simp [Pi.single_apply, hi]; linarith
  · refine ⟨Pi.single i0 (a i1) + Pi.single i1 (-a i0), ⟨i0, by simp [h01, ha]⟩, ?_, ?_⟩
    · simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, h01]
      ring
    · intro i
      have b0 := hS i0
      have b1 := hS i1
      by_cases hi0 : i = i0
      · subst hi0; simp [h01]; linarith
      · by_cases hi1 : i = i1
        · subst hi1; simp [h01.symm]; linarith
        · simp [Pi.single_apply, hi0, hi1]; linarith
