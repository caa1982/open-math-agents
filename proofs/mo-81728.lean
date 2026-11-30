import OMAStatements.S_mo_81728
import Mathlib

open OMA.S_mo_81728

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hdis : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  rw [MeasureTheory.measure_union hdis measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring
