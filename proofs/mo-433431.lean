import OMAStatements.S_mo_433431
import Mathlib

open OMA.S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun a b h => by simp only at h; omega, fun x => ?_,
    fun h => absurd (@h 0 1 (by decide)) (by decide)⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl
