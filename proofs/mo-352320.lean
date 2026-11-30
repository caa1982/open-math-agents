import OMAStatements.S_mo_352320
import Mathlib

open OMA.S_mo_352320

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  refine ⟨by simp [fiber, Set.pair_eq_singleton], ?_⟩
  intro s hs
  apply Ideal.eq_top_of_isUnit_mem _ (x := C s)
  · have h1 : (X : ℚ[X]) ∈ fiber s := Ideal.subset_span (by simp)
    have h2 : X + C s ∈ fiber s := Ideal.subset_span (by simp)
    have := Ideal.sub_mem _ h2 h1
    simpa using this
  · exact Polynomial.isUnit_C.mpr (IsUnit.mk0 s hs)
