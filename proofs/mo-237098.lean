import OMAStatements.S_mo_237098
import Mathlib

open OMA.S_mo_237098

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hmono : StrictMono ratio := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold ratio
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ n := by positivity
    nlinarith
  refine ⟨fun t => by ring, fun n => ?_, hmono, Set.infinite_range_of_injective hmono.injective⟩
  unfold ratio
  rw [lt_div_iff₀ (by positivity)]
  have : (0 : ℚ) ≤ n := by positivity
  nlinarith
