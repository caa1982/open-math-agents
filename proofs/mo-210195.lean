import OMAStatements.S_mo_210195
import Mathlib

open OMA.S_mo_210195

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y; constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := (pow_eq_zero_iff (n := 99) (by norm_num)).1 (by linarith)
    have hy : y = 0 := (pow_eq_zero_iff (n := 99) (by norm_num)).1 (by linarith)
    subst hx hy
    exact ⟨rfl, rfl, by simpa using h1⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num
