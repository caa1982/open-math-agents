import OMAStatements.S_mo_219550
import Mathlib

open OMA.S_mo_219550

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨fun d hd h5 h7 => ?_, by norm_num, by norm_num, by norm_num⟩
  have h3 : d % 3 = 0 := by
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h
    · exact h
    · exfalso
      have := h5.eq_one_or_self_of_dvd 3 (by omega)
      omega
    · exfalso
      have := h7.eq_one_or_self_of_dvd 3 (by omega)
      omega
  obtain ⟨k, hk⟩ := hd
  omega
