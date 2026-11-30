import OMAStatements.S_oeis_a253108
import Mathlib

open OMA.S_oeis_a253108

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  have key : ∀ m, 1 < m → m ∣ P k → m < P k → False := fun m h1 hd hlt => by
    have := Nat.Prime.eq_one_or_self_of_dvd hp m hd
    omega
  have big : 11 < P k := by unfold P; nlinarith
  refine ⟨fun h => key 5 (by norm_num) ?_ (by omega), fun h => key 7 (by norm_num) ?_ (by omega),
    fun h => key 11 (by norm_num) ?_ (by omega)⟩ <;>
  · apply Nat.dvd_of_mod_eq_zero
    simp [P, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
