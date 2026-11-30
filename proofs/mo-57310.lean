import OMAStatements.S_mo_57310
import Mathlib

open OMA.S_mo_57310

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [sq, a, Equiv.Perm.mul_apply]
  · ext ⟨x, y⟩ <;> simp [pow_succ, b, Equiv.Perm.mul_apply]
  · ext ⟨x, y⟩ <;> simp [pow_succ, a, b, Equiv.Perm.mul_apply] <;> ring
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      ext <;> simp [a, b, sq, Equiv.Perm.mul_apply] <;> ring
