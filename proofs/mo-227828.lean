import OMAStatements.S_mo_227828
import Mathlib

open OMA.S_mo_227828

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν _ s hs hμ
  refine ⟨sᶜ, hs.measurableSet.compl, hμ, ?_⟩
  rw [compl_compl]
  exact hs.measure_zero ν
