import OMAStatements.S_mo_54588
import Mathlib

open OMA.S_mo_54588

/-- A chain with one absorbing state and a periodic class swapping two states has the
eigenvalue -1, of modulus one, besides the eigenvalue 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54588.main) := by
  intro h
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  obtain ⟨b, hb, hz⟩ := h 3 P
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [P])
    (by intro i; fin_cases i <;> simp [P, Fin.sum_univ_three])
    ⟨0, by simp [P], by intro i hi; fin_cases i <;> simp_all [P]⟩
  have hroot : (-1 : ℂ) ∈ ((P.map Complex.ofReal).charpoly.roots).erase 1 := by
    rw [Multiset.mem_erase_of_ne (by norm_num)]
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    rw [Polynomial.IsRoot, Matrix.charpoly, Matrix.det_fin_three]
    simp [P]
  have := hz _ hroot
  simp at this
  linarith
