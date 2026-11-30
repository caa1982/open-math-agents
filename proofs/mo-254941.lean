import OMAStatements.S_mo_254941
import Mathlib

open OMA.S_mo_254941

theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro a ha
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have l0 : laguerre a 0 1 = 1 := by
    simp [laguerre]
  have l1 : laguerre a 1 1 = a := by
    simp [laguerre, Finset.sum_range_succ]
  have l2 : laguerre a 2 1 = ((a:ℝ)^2+a-1)/2 := by
    norm_num [laguerre, Finset.sum_range_succ, Nat.cast_choose_two, Nat.factorial]
    ring
  refine ⟨l0, l1, l2, ?_⟩
  rw [l2, l1]
  field_simp
