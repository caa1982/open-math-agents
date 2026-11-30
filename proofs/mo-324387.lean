import OMAStatements.S_mo_324387
import Mathlib

open OMA.S_mo_324387

theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold E W Xcoord Ycoord Ucoord Vcoord
    decide +kernel
  · unfold E W Xcoord Ycoord Ucoord Vcoord
    decide +kernel
