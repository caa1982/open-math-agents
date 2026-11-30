import OMAStatements.S_mo_403021
import Mathlib

open OMA.S_mo_403021

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C h1 h2
  filter_upwards [MeasureTheory.ae_all_iff.2 h1, h2] with x hx hlim
  exact le_of_tendsto' ((continuous_abs.tendsto (g x)).comp hlim) hx
