import OMAStatements.S_mo_205953
import Mathlib

open OMA.S_mo_205953

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  have hmono : StrictMono (fun n : ℕ => 2 * n ^ 3 + 1) := fun a b h => by
    have := Nat.pow_lt_pow_left h (by norm_num : (3:ℕ) ≠ 0)
    show 2 * a ^ 3 + 1 < 2 * b ^ 3 + 1
    omega
  intro t
  refine ⟨?_, fun n => hmono.le_iff_le⟩
  rw [values, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
