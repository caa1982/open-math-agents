import OMAStatements.S_mo_513069
import Mathlib

open OMA.S_mo_513069

/-- The primitive triangle triple (2, 3, 4) has no closed three-step orbit at any scale s:
closing would need (4s)(2s) mod 6s = 3s, i.e. 8s mod 6 = 3, which is impossible by parity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513069.main) := by
  intro h
  obtain ⟨s, hs1, _, hall⟩ := h 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := (hall s (by omega) (Nat.ModEq.refl _)).2.2
  unfold advance at hc
  have e1 : s * 4 * (s * 2) = s * (8 * s) := by ring
  have e2 : s * 4 + s * 2 = s * 6 := by ring
  rw [e1, e2, Nat.mul_mod_mul_left] at hc
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) hc
  omega
