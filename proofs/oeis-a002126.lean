import OMAStatements.S_oeis_a002126
import Mathlib

open OMA.S_oeis_a002126

theorem OMA.solution : type_of% @OMA.S_oeis_a002126.main :=
  ⟨_, fun _ => rfl, fun _ hb => funext hb⟩
