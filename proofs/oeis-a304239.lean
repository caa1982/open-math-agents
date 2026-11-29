import OMAStatements.S_oeis_a304239
import Mathlib

open OMA.S_oeis_a304239

theorem OMA.solution : type_of% @OMA.S_oeis_a304239.main := fun n => ⟨n + 1, rfl⟩
