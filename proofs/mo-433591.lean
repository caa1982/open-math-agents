import OMAStatements.S_mo_433591
import Mathlib

open OMA.S_mo_433591

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp only
  refine ⟨by rw [ZMod.natCast_self], fun i => by push_cast; ring, ?_⟩
  have hb : Function.Bijective (fun i : Fin (n + 3) => ((i.val : ℕ) : ZMod (n + 3))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by simp⟩
    have := (ZMod.natCast_eq_natCast_iff' a.val b.val (n + 3)).mp h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
    exact Fin.ext this
  exact hb
