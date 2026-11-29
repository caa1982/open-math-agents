import OMAStatements.S_mo_175738
import Mathlib

open OMA.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h1 : f (2, 0) = f (1, 0) + f (1, 0) := by
    rw [← map_add]
    rfl
  have h2 : f (2, 0) ≠ 0 := by
    intro h
    have := f.injective (h.trans (map_zero f).symm)
    exact absurd this (by decide)
  rw [h1] at h2 ⊢
  generalize f (1, 0) = p at h2 ⊢
  revert p
  decide
