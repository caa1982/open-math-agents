import OMAStatements.S_mo_332122
import Mathlib

open OMA.S_mo_332122

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  intro f
  refine ⟨fun x y => ?_, fun x y hx hx1 hy hy1 => ?_, ?_⟩
  · simp only [f]
    rw [show x + 1 - (y + 1) - 1 = x - y - 1 by ring]
  · simp only [f]
    rw [max_eq_right (by linarith)]
    norm_num
  · simp only [f]
    norm_num
