import OMAStatements.S_mo_125886
import Mathlib

open OMA.S_mo_125886

theorem quad_eq (u v : ℤ) (x y : ℝ) : quad u v x y = (x - y + u) * (x - y + v) := by
  unfold quad; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_125886.main := by
  intro n u v hpos
  refine ⟨fun i x => ⟨x + u i, by rw [quad_eq]; ring⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hneg : ∀ i, x i - x (i + 1) < 0 := by
    intro i
    have h := hx i
    rw [quad_eq] at h
    have hu : (0 : ℝ) < u i := by exact_mod_cast (hpos i).1
    have hv : (0 : ℝ) < v i := by exact_mod_cast (hpos i).2
    rcases mul_eq_zero.mp h with h | h <;> linarith
  have hsum : ∑ i, (x i - x (i + 1)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) x).symm
  have : ∑ i, (x i - x (i + 1)) < 0 :=
    Finset.sum_neg (fun i _ => hneg i) Finset.univ_nonempty
  linarith
