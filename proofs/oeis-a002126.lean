import OMAStatements.S_oeis_a002126

theorem OMA.solution : type_of% @OMA.S_oeis_a002126.main := by
  refine ⟨_, fun _ => rfl, fun _ h => funext h⟩
