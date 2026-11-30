import OMAStatements.S_mo_400713
import Mathlib

open OMA.S_mo_400713

theorem rt1_adj {α : Type*} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) (i j : Fin n) :
    adjacency p t i j ≠ 0 ↔ i ≠ j ∧ t ≤ dist (p i) (p j) := by
  unfold adjacency
  split_ifs with h <;> simp [h]

theorem rt1_tr {α : Type*} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall]
  constructor
  · rintro ⟨i, k, j, h⟩
    have h1 : adjacency p t i j ≠ 0 := fun e => h (by simp [e])
    have h2 : adjacency p t j k ≠ 0 := fun e => h (by simp [e])
    have h3 : adjacency p t k i ≠ 0 := fun e => h (by simp [e])
    rw [rt1_adj] at h1 h2 h3
    exact ⟨i, j, k, h1.1, h2.1, h3.1, le_min h1.2 (le_min h2.2 h3.2)⟩
  · rintro ⟨i, j, k, hij, hjk, hki, ht⟩
    refine ⟨i, k, j, ?_⟩
    have h1 : adjacency p t i j ≠ 0 :=
      (rt1_adj p t i j).2 ⟨hij, ht.trans (min_le_left _ _)⟩
    have h2 : adjacency p t j k ≠ 0 :=
      (rt1_adj p t j k).2 ⟨hjk, ht.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have h3 : adjacency p t k i ≠ 0 :=
      (rt1_adj p t k i).2 ⟨hki, ht.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    exact mul_ne_zero (mul_ne_zero h1 h2) h3

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  intro α _ n p
  refine ⟨fun t => rt1_tr p t, fun hn => ?_⟩
  classical
  let s := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun x => x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1)
  have hs : s.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    simp [s, Fin.ext_iff]
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s (fun x => candidate p x.1 x.2.1 x.2.2) hs
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have key : ∀ t : ℝ, (∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k) ↔
      t ≤ candidate p x.1 x.2.1 x.2.2 := by
    intro t
    constructor
    · rintro ⟨i, j, k, h1, h2, h3, ht⟩
      exact ht.trans (hmax (i, j, k) (by simp [s, h1, h2, h3]))
    · intro ht
      exact ⟨x.1, x.2.1, x.2.2, hx.1, hx.2.1, hx.2.2, ht⟩
  have pair : ∃ i j : Fin n, i ≠ j ∧ candidate p x.1 x.2.1 x.2.2 = dist (p i) (p j) := by
    unfold candidate
    rcases min_choice (dist (p x.1) (p x.2.1)) (min (dist (p x.2.1) (p x.2.2))
      (dist (p x.2.2) (p x.1))) with e | e
    · exact ⟨_, _, hx.1, e⟩
    · rw [e]
      rcases min_choice (dist (p x.2.1) (p x.2.2)) (dist (p x.2.2) (p x.1)) with f | f
      · exact ⟨_, _, hx.2.1, f⟩
      · exact ⟨_, _, hx.2.2, f⟩
  obtain ⟨i, j, hij, hd⟩ := pair
  refine ⟨i, j, hij, fun t => ?_⟩
  exact (rt1_tr p t).trans ((key t).trans (by rw [hd]))
