import OMAStatements.S_mo_443967
import Mathlib

open OMA.S_mo_443967

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  exact (MonoidHom.mem_ker).1 (Abelianization.commutator_subset_ker χ hg)
