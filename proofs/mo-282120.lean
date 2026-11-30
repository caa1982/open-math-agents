import OMAStatements.S_mo_282120
import Mathlib

open OMA.S_mo_282120

theorem OMA.solution : type_of% @OMA.S_mo_282120.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)),
    ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)), by decide⟩⟩
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    revert a b c d e f g h i
    decide
  · rintro ⟨a, b, c⟩
    revert a b c
    decide
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    revert a b c d e f g h i
    decide
  · rintro ⟨a, b, c⟩
    revert a b c
    decide
