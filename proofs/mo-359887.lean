import OMAStatements.S_mo_359887
import Mathlib

open OMA.S_mo_359887

theorem OMA.solution : type_of% @OMA.S_mo_359887.main := by
  intro n a b t x h ht
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (⟨0, Finset.mem_univ 0⟩ : (Finset.univ :
    Finset (Fin (n+1))).Nonempty) (fun i => a i + (x - b i)^2/(4*t))
  have h1 : envelope n a b t (x+h) ≤ a i + (x + h - b i)^2/(4*t) :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have h2 : envelope n a b t (x-h) ≤ a i + (x - h - b i)^2/(4*t) :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have h3 : envelope n a b t x = a i + (x - b i)^2/(4*t) := hi
  rw [h3]
  have : a i + (x + h - b i)^2/(4*t) + (a i + (x - h - b i)^2/(4*t)) -
      2 * (a i + (x - b i)^2/(4*t)) = h^2/(2*t) := by
    field_simp; ring
  linarith
