import OMAStatements.S_mo_431078
import Mathlib

open OMA.S_mo_431078

theorem OMA.solution : type_of% @OMA.S_mo_431078.main := by
  intro X Y f
  classical
  constructor
  · intro hf h hh
    funext x
    exact hf (congrFun hh x)
  · intro H a b hab
    by_contra hne
    have := H (fun x => if x = b then a else x) (by
      funext x
      by_cases hx : x = b
      · simp [hx, hab]
      · simp [hx])
    have h2 := congrFun this b
    simp at h2
    exact hne h2
