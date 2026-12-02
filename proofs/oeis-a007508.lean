import OMAStatements.S_oeis_a007508

open OMA.S_oeis_a007508

theorem OMA.solution : type_of% @OMA.S_oeis_a007508.main :=
  ⟨fun n => TwinPrimePairsBelow n.val, fun _ => rfl, fun _ h => funext h⟩
