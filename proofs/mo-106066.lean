import OMAStatements.S_mo_106066
import Mathlib

open OMA.S_mo_106066

lemma oma106066_one (p x : ℝ) (hx : 0 < x) : qprod p x 1 = x := by
  unfold qprod
  split_ifs with h
  · ring
  · have hp : (1 - p) ≠ 0 := by intro h'; apply h; linarith
    rw [Real.one_rpow, add_sub_cancel_right, one_div, Real.rpow_rpow_inv hx.le hp]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106066.main) := by
  intro h
  obtain ⟨p, hp⟩ := h 0
  have e := hp 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  rw [oma106066_one p 2 (by norm_num)] at e
  have l : qprod 0 2 (1 + 1) = 3 := by
    unfold qprod
    norm_num
  rw [l] at e
  norm_num at e
