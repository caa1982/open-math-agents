import OMAStatements.S_mo_258427
import Mathlib

open OMA.S_mo_258427
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_258427.main := by
  refine ⟨fun R _ m n k => ⟨fun A B => ?_, fun A B => ?_⟩, fun R _ m n A B => trace_mul_comm A B,
    ⟨Matrix.of fun _ _ => 2, ?_, ?_, ?_⟩⟩
  · refine ⟨fromRows A B, ⟨?_, ?_⟩, ?_⟩
    · ext i j; simp [compose, Fintype.sum_sum_type, Matrix.one_apply]
    · ext i j; simp [compose, Fintype.sum_sum_type, Matrix.one_apply]
    · rintro C ⟨h1, h2⟩
      ext (i | i) j
      · have := congrFun (congrFun h1 i) j
        simp [compose, Fintype.sum_sum_type, Matrix.one_apply] at this
        simpa using this
      · have := congrFun (congrFun h2 i) j
        simp [compose, Fintype.sum_sum_type, Matrix.one_apply] at this
        simpa using this
  · refine ⟨fromCols A B, ⟨?_, ?_⟩, ?_⟩
    · ext i j; simp [compose, Fintype.sum_sum_type, Matrix.one_apply]
    · ext i j; simp [compose, Fintype.sum_sum_type, Matrix.one_apply]
    · rintro C ⟨h1, h2⟩
      ext i (j | j)
      · have := congrFun (congrFun h1 i) j
        simp [compose, Fintype.sum_sum_type, Matrix.one_apply] at this
        simpa using this
      · have := congrFun (congrFun h2 i) j
        simp [compose, Fintype.sum_sum_type, Matrix.one_apply] at this
        simpa using this
  · intro n A B h
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply] at this
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    omega
  · intro n A B h
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply] at this
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    omega
  · rintro ⟨U, hU, -⟩
    have := congrFun (congrFun hU 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq] at this
    omega
