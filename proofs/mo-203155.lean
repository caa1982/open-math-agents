import OMAStatements.S_mo_203155
import Mathlib

open OMA.S_mo_203155
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_203155.main := by
  intro X _ _ f L K hL hK
  apply LipschitzWith.uniformEquicontinuous (K := K)
  intro n
  exact ((hL (2 * n + 2)).comp (hL (2 * n + 1))).weaken (hK n)
