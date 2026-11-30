import OMAStatements.S_mo_436772
import Mathlib

open OMA.S_mo_436772

theorem OMA.solution : type_of% @OMA.S_mo_436772.main := by
  intro w p z hw hwp E
  simp only [E]
  have key1 : (1 - (z - p) / w) = (w + p) / w * (1 - z / (w + p)) := by
    field_simp
    ring
  have key2 : (z - p) / w + ((z - p) / w) ^ 2 / 2 =
      (-p / w + p ^ 2 / (2 * w ^ 2)) +
        ((1 / (2 * w ^ 2) - 1 / (2 * (w + p) ^ 2)) * z ^ 2 + (1 / w - p / w ^ 2 - 1 / (w + p)) * z) +
        (z / (w + p) + (z / (w + p)) ^ 2 / 2) := by
    field_simp
    ring
  rw [key1, key2, Complex.exp_add, Complex.exp_add]
  ring
