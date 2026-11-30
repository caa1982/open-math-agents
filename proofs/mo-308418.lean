import OMAStatements.S_mo_308418
import Mathlib

open OMA.S_mo_308418

theorem OMA.solution : type_of% @OMA.S_mo_308418.main := by
  intro S X Y A
  constructor
  · intro h x
    exact h (fun _ => x) ((Set.finite_singleton x).subset (by rintro _ ⟨s, rfl⟩; rfl))
  · intro h g hg
    apply (hg.biUnion fun x _ => h x).subset
    rintro _ ⟨s, rfl⟩
    exact Set.mem_biUnion (Set.mem_range_self s) (Set.mem_range_self s)
