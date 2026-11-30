import OMAStatements.S_mo_209900
import Mathlib

open OMA.S_mo_209900

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hF hlim hU
  have := hasDerivAt_of_tendstoUniformlyOnFilter hU
    (Filter.Eventually.of_forall (fun n => hF n.1 n.2)) (Filter.Eventually.of_forall hlim)
  exact not_differentiableAt_abs_zero this.differentiableAt
