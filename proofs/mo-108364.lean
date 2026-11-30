import OMAStatements.S_mo_108364
import Mathlib

open OMA.S_mo_108364

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => simp
  | cons v vs ih =>
    intro h
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hv := h v List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rcases hv with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
