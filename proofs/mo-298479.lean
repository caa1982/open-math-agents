import OMAStatements.S_mo_298479
import Mathlib

open OMA.S_mo_298479

namespace OMA.S_mo_298479

theorem hv_expect_const {d : ℕ} (n : ℕ) (c : ℝ) (f : (Fin n → Fin d) → ℝ) :
    expect n (fun _ => c) f = c ^ n * ∑ x, f x := by
  unfold expect
  rw [Finset.mul_sum]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem hv_lhs_int :
    (∑ x : Fin 2 → Fin 2, ∑ x' : Fin 2 → Fin 2, ∑ j : Fin 2,
      ((K1 x : ℤ) - (K1 (Function.update x j (x' j)) : ℤ)) ^ 2) = 64 := by
  decide +kernel

theorem hv_rhs_nat :
    (∑ y : Fin 1 → Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      ((if B y i = 0 ∧ 0 < B y j then 1 else 0) + (if B y j = 0 ∧ 0 < B y i then 1 else 0) : ℕ)) = 4 := by
  decide +kernel

end OMA.S_mo_298479

/-- Disproof of the equality quoted from Paninski's Lemma 2, at the smallest nontrivial case:
two bins with the uniform distribution and samples of size two. The left side is 2 and the right
side is 1/2. The asker of the source reports being unable to reproduce the equality; the pairs of
bins with occupancies 0 and 1 contribute 4 on the left but 1 on the right. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298479.main) := by
  intro h
  have hm := h 2 2 (fun _ => 1 / 2) (fun _ => by norm_num)
    (by simp only [Fin.sum_univ_two]; norm_num) (by norm_num)
  have hL : ∀ x : Fin 2 → Fin 2,
      expect 2 (fun _ => (1 / 2 : ℝ)) (fun x' => ∑ j : Fin 2,
        ((K1 x : ℝ) - (K1 (Function.update x j (x' j)) : ℝ)) ^ 2) =
      (1 / 2) ^ 2 * ((∑ x' : Fin 2 → Fin 2, ∑ j : Fin 2,
        ((K1 x : ℤ) - (K1 (Function.update x j (x' j)) : ℤ)) ^ 2 : ℤ) : ℝ) := by
    intro x
    rw [hv_expect_const]
    push_cast
    rfl
  simp only [hL] at hm
  rw [hv_expect_const, hv_expect_const] at hm
  rw [← Finset.mul_sum] at hm
  have e1 : (∑ x : Fin 2 → Fin 2, ((∑ x' : Fin 2 → Fin 2, ∑ j : Fin 2,
      ((K1 x : ℤ) - (K1 (Function.update x j (x' j)) : ℤ)) ^ 2 : ℤ) : ℝ)) = 64 := by
    rw [← Int.cast_sum, hv_lhs_int]
    norm_num
  have e2 : (∑ y : Fin (2 - 1) → Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      (1 / 2 : ℝ) * (1 / 2) *
        ((if B y i = 0 ∧ 0 < B y j then (1 : ℝ) else 0) +
          (if B y j = 0 ∧ 0 < B y i then (1 : ℝ) else 0))) = 1 := by
    have := hv_rhs_nat
    have h4 : ((∑ y : Fin 1 → Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      ((if B y i = 0 ∧ 0 < B y j then 1 else 0) + (if B y j = 0 ∧ 0 < B y i then 1 else 0) : ℕ) : ℕ) : ℝ) = 4 := by
      rw [this]; norm_num
    push_cast at h4
    simp only [← Finset.mul_sum]
    show (1 / 2 : ℝ) * (1 / 2) * (∑ y : Fin 1 → Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        ((if B y i = 0 ∧ 0 < B y j then (1 : ℝ) else 0) +
          (if B y j = 0 ∧ 0 < B y i then (1 : ℝ) else 0))) = 1
    rw [h4]
    norm_num
  rw [e1, e2] at hm
  norm_num at hm
