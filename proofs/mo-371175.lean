import OMAStatements.S_mo_371175
import Mathlib

open OMA.S_mo_371175

theorem OMA.solution : type_of% @OMA.S_mo_371175.main := by
  intro m n p q C
  let e : Fin (n * q) ≃ Fin n × Fin q := finProdFinEquiv.symm
  refine ⟨n * q, fun i => Matrix.of fun r c => C i (e c).1 r (e c).2,
    fun j => Matrix.of fun c s => if (e c).1 = j ∧ (e c).2 = s then (1 : ℝ) else 0, ?_⟩
  intro u v
  ext r s
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single s]
  · simp only [and_true]
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · simp only [if_true]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · intro b _ hb
      rw [if_neg (fun h => hb h.symm)]
      ring
    · simp
  · intro b _ hb
    simp [hb]
  · simp
