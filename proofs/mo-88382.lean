import OMAStatements.S_mo_88382
import Mathlib

open OMA.S_mo_88382

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro Ω _ count cap N hsum hcap
  rw [← hsum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : count i ≤ ∑ j, count j :=
    Finset.single_le_sum (f := count) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 := hcap i
  omega
