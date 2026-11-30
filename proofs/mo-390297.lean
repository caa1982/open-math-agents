import OMAStatements.S_mo_390297
import Mathlib

open OMA.S_mo_390297

/-- The asserted nonexistence is false. Counterexample: the pairs (2,5), (4,7), (3,6)
partition 2..7, and each oriented difference is 2-5 = 4-7 = 3-6 = -3, which is 4 in ZMod 7. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390297.main) := by
  intro h
  exact h ⟨2, 5, 4, 7, 3, 6, by decide, by decide, by decide, by decide⟩
