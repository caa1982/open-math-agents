import OMAStatements.S_mo_247882
import Mathlib

open OMA.S_mo_247882

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨fun x y u v h1 h2 h3 h4 h5 h6 h7 h8 => by nlinarith, by norm_num⟩
