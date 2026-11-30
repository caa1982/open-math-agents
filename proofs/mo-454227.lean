import OMAStatements.S_mo_454227
import Mathlib

open OMA.S_mo_454227

/-- Disproof at n = 3: two rational nodes cannot integrate all cubics exactly on [-1,1], since the
two-point rule exact to degree three is Gauss-Legendre with nodes plus or minus the square root of 1/3. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := by
  intro h
  obtain ⟨x, w, hw⟩ := h 3 (by norm_num)
  have e0 := hw 0 (by norm_num)
  have e1 := hw 1 (by norm_num)
  have e2 := hw 2 (by norm_num)
  have e3 := hw 3 (by norm_num)
  simp [Fin.sum_univ_succ] at e0 e1 e2 e3
  norm_num [Nat.even_iff] at e2 e3
  have hq : x 0 * x 1 = -1/3 := by
    linear_combination (-1/2 : ℚ) * (e2 - (x 0 + x 1) * e1 + x 0 * x 1 * e0)
  have hs : x 0 + x 1 = 0 := by
    linear_combination (3/2 : ℚ) * (e3 - (x 0 + x 1) * e2 + x 0 * x 1 * e1)
  have h3 : (3 * x 0) ^ 2 = 3 := by
    have : x 1 = - x 0 := by linarith
    rw [this] at hq
    linear_combination (-9 : ℚ) * hq
  have hirr : Irrational (Real.sqrt 3) := Nat.prime_three.irrational_sqrt
  apply hirr
  refine ⟨|3 * x 0|, ?_⟩
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  have := congrArg (fun q : ℚ => (q : ℝ)) h3
  push_cast at this
  exact this
