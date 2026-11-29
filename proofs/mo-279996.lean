import OMAStatements.S_mo_279996
import Mathlib

open OMA.S_mo_279996

theorem OMA.solution : type_of% @OMA.S_mo_279996.main := by
  intro m n c d E t
  constructor
  · rintro ⟨x, y, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hc⟩
    by_contra hne
    push_neg at hne
    have hid : cost c d E x y = ∑ i, ∑ j, x i * y j * (c i + d j + E i j) := by
      unfold cost
      have e1 : ∑ i, c i * x i = ∑ i, ∑ j, x i * y j * c i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hy1]; ring
      have e2 : ∑ j, d j * y j = ∑ i, ∑ j, x i * y j * d j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, hx1]; ring
      rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < x i := by
      by_contra h; push_neg at h
      have := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i); linarith
    obtain ⟨j0, hj0⟩ : ∃ j, 0 < y j := by
      by_contra h; push_neg at h
      have := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) => h j); linarith
    have hw : ∀ i j, 0 ≤ x i * y j * (c i + d j + E i j - t) := fun i j =>
      mul_nonneg (mul_nonneg (hx0 i) (hy0 j)) (by linarith [hne i j])
    have hterm : 0 < x i0 * y j0 * (c i0 + d j0 + E i0 j0 - t) :=
      mul_pos (mul_pos hi0 hj0) (by linarith [hne i0 j0])
    have hpos : 0 < ∑ i, ∑ j, x i * y j * (c i + d j + E i j - t) :=
      lt_of_lt_of_le (lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun j _ => hw i0 j) (Finset.mem_univ j0)))
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hw i j) (Finset.mem_univ i0))
    have ht : ∑ i, ∑ j, x i * y j * t = t := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hy1, mul_one, hx1, one_mul]
    have hsplit : ∑ i, ∑ j, x i * y j * (c i + d j + E i j - t) =
        (∑ i, ∑ j, x i * y j * (c i + d j + E i j)) - ∑ i, ∑ j, x i * y j * t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hid] at hc
    linarith
  · rintro ⟨i, j, h⟩
    refine ⟨Pi.single i 1, Pi.single j 1, ⟨fun k => ?_, by simp⟩, ⟨fun k => ?_, by simp⟩, ?_⟩
    · by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    · by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    · simpa [cost, Pi.single_apply] using h
