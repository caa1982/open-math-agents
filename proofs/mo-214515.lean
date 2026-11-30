import OMAStatements.S_mo_214515
import Mathlib

open OMA.S_mo_214515

theorem OMA.solution : type_of% @OMA.S_mo_214515.main := by
  refine ⟨fun a b c ha hb hc => ⟨?_, ?_, ?_⟩, by norm_num⟩
  · rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]
  · rw [div_self ha, div_self hb]
  · rw [div_self hb, div_one]
