import OMAStatements.S_mo_450773
import Mathlib

open OMA.S_mo_450773

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hL hR
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hbx : b x ≠ 0 := (LinearEquiv.map_ne_zero_iff b).2 hx
    exact a.bijective.comp ((hL _ hbx).comp c.bijective)
  · have hcy : c y ≠ 0 := (LinearEquiv.map_ne_zero_iff c).2 hy
    exact a.bijective.comp ((hR _ hcy).comp b.bijective)
