import OMAStatements.S_mo_171805
import Mathlib

open OMA.S_mo_171805

theorem OMA.solution : type_of% @OMA.S_mo_171805.main := by
  intro p _
  refine ⟨fun N => ?_, ?_⟩
  · rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  · have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h0 : (0 : ℝ) ≤ 1 / p := by positivity
    have h1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_sub 1
    simpa using this
