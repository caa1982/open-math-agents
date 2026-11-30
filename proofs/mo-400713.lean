import OMAStatements.S_mo_400713
import Mathlib

open OMA.S_mo_400713

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro M _ a b p q r R hp hq hr
  have key : ∀ x y c : M, dist c x ≤ R → dist c y ≤ R → dist x y ≤ 2 * R := fun x y c h1 h2 => by
    linarith [dist_triangle_left x y c]
  rcases min_le_iff.1 hp with hp | hp <;> rcases min_le_iff.1 hq with hq | hq <;>
    rcases min_le_iff.1 hr with hr | hr
  all_goals first
    | exact (min_le_left _ _).trans (key p q _ hp hq)
    | exact ((min_le_right _ _).trans (min_le_left _ _)).trans (key p r _ hp hr)
    | exact ((min_le_right _ _).trans (min_le_right _ _)).trans (key q r _ hq hr)
