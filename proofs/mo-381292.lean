import OMAStatements.S_mo_381292
import Mathlib

open OMA.S_mo_381292

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro J _ a b s ha hb hs
  refine ⟨Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (by linarith [hb j]) _),
    Finset.prod_le_prod (fun j _ => (Real.rpow_pos_of_pos (by linarith [hb j]) _).le)
      (fun j _ => Real.rpow_le_rpow_of_nonpos (hb j) (by linarith) (by linarith [ha j]))⟩
