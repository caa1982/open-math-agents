import OMAStatements.S_mo_402181
import Mathlib

open OMA.S_mo_402181

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  refine ⟨?_, ?_⟩
  · have h := ((hw.pow 2).sub_const y).pow 2
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  · nlinarith [mul_nonneg (sq_nonneg (w t)) (sq_nonneg ((w t) ^ 2 - y))]
