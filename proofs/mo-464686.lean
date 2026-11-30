import OMAStatements.S_mo_464686
import Mathlib

open OMA.S_mo_464686

theorem OMA.solution : type_of% @OMA.S_mo_464686.main := by
  intro n l hl
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (hl p (List.mem_cons_self ..)),
      ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)), List.length_cons, pow_succ]
    exact mul_comm _ _
