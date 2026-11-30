import OMAStatements.S_mo_378391
import Mathlib

open OMA.S_mo_378391
/-- Generic counterexample at k = 4 (the quadrilateral case the post mentions): for the points
(0,0), (4,0), (1,3), (3,5) no 5 of the 6 distances determine the configuration. If the pair a b
is not measured, reflect point a across the line through the two other points; the 5 measured
distances are unchanged but the distance between a and b changes (a flip of a triangle). -/
noncomputable def pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

lemma dist_pt (a b c d : ℝ) : dist (pt a b) (pt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
noncomputable def P4 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt (0 : ℝ) (0 : ℝ), pt (4 : ℝ) (0 : ℝ), pt (1 : ℝ) (3 : ℝ), pt (3 : ℝ) (5 : ℝ)]
noncomputable def Q01 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt (-2 : ℝ) (2 : ℝ), pt (4 : ℝ) (0 : ℝ), pt (1 : ℝ) (3 : ℝ), pt (3 : ℝ) (5 : ℝ)]
noncomputable def Q02 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt ((100 : ℝ) / 13) ((20 : ℝ) / 13), pt (4 : ℝ) (0 : ℝ), pt (1 : ℝ) (3 : ℝ), pt (3 : ℝ) (5 : ℝ)]
noncomputable def Q03 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt (4 : ℝ) (4 : ℝ), pt (4 : ℝ) (0 : ℝ), pt (1 : ℝ) (3 : ℝ), pt (3 : ℝ) (5 : ℝ)]
noncomputable def Q12 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt (0 : ℝ) (0 : ℝ), pt ((-32 : ℝ) / 17) ((60 : ℝ) / 17), pt (1 : ℝ) (3 : ℝ), pt (3 : ℝ) (5 : ℝ)]
noncomputable def Q13 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt (0 : ℝ) (0 : ℝ), pt ((-16 : ℝ) / 5) ((12 : ℝ) / 5), pt (1 : ℝ) (3 : ℝ), pt (3 : ℝ) (5 : ℝ)]
noncomputable def Q23 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt (0 : ℝ) (0 : ℝ), pt (4 : ℝ) (0 : ℝ), pt (1 : ℝ) (-3 : ℝ), pt (3 : ℝ) (5 : ℝ)]
lemma case01 (S : Finset (Fin 4 × Fin 4)) (hS1 : ∀ e ∈ S, e.1 < e.2) (hm : ((0, 1) : Fin 4 × Fin 4) ∉ S)
    (h : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ e ∈ S, dist (q e.1) (q e.2) = dist (P4 e.1) (P4 e.2)) →
      ∀ i j, dist (q i) (q j) = dist (P4 i) (P4 j)) : False := by
  have key := h Q01 (by
    rintro ⟨i, j⟩ he
    have hij := hS1 _ he
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact absurd he hm
      | (simp [Q01, P4, dist_pt] <;> norm_num)) 0 1
  simp only [Q01, P4, Matrix.cons_val] at key
  rw [dist_pt, dist_pt] at key
  rw [Real.sqrt_inj (by positivity) (by positivity)] at key
  norm_num at key
lemma case02 (S : Finset (Fin 4 × Fin 4)) (hS1 : ∀ e ∈ S, e.1 < e.2) (hm : ((0, 2) : Fin 4 × Fin 4) ∉ S)
    (h : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ e ∈ S, dist (q e.1) (q e.2) = dist (P4 e.1) (P4 e.2)) →
      ∀ i j, dist (q i) (q j) = dist (P4 i) (P4 j)) : False := by
  have key := h Q02 (by
    rintro ⟨i, j⟩ he
    have hij := hS1 _ he
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact absurd he hm
      | (simp [Q02, P4, dist_pt] <;> norm_num)) 0 2
  simp only [Q02, P4, Matrix.cons_val] at key
  rw [dist_pt, dist_pt] at key
  rw [Real.sqrt_inj (by positivity) (by positivity)] at key
  norm_num at key
lemma case03 (S : Finset (Fin 4 × Fin 4)) (hS1 : ∀ e ∈ S, e.1 < e.2) (hm : ((0, 3) : Fin 4 × Fin 4) ∉ S)
    (h : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ e ∈ S, dist (q e.1) (q e.2) = dist (P4 e.1) (P4 e.2)) →
      ∀ i j, dist (q i) (q j) = dist (P4 i) (P4 j)) : False := by
  have key := h Q03 (by
    rintro ⟨i, j⟩ he
    have hij := hS1 _ he
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact absurd he hm
      | (simp [Q03, P4, dist_pt] <;> norm_num)) 0 3
  simp only [Q03, P4, Matrix.cons_val] at key
  rw [dist_pt, dist_pt] at key
  rw [Real.sqrt_inj (by positivity) (by positivity)] at key
  norm_num at key
lemma case12 (S : Finset (Fin 4 × Fin 4)) (hS1 : ∀ e ∈ S, e.1 < e.2) (hm : ((1, 2) : Fin 4 × Fin 4) ∉ S)
    (h : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ e ∈ S, dist (q e.1) (q e.2) = dist (P4 e.1) (P4 e.2)) →
      ∀ i j, dist (q i) (q j) = dist (P4 i) (P4 j)) : False := by
  have key := h Q12 (by
    rintro ⟨i, j⟩ he
    have hij := hS1 _ he
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact absurd he hm
      | (simp [Q12, P4, dist_pt] <;> norm_num)) 1 2
  simp only [Q12, P4, Matrix.cons_val] at key
  rw [dist_pt, dist_pt] at key
  rw [Real.sqrt_inj (by positivity) (by positivity)] at key
  norm_num at key
lemma case13 (S : Finset (Fin 4 × Fin 4)) (hS1 : ∀ e ∈ S, e.1 < e.2) (hm : ((1, 3) : Fin 4 × Fin 4) ∉ S)
    (h : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ e ∈ S, dist (q e.1) (q e.2) = dist (P4 e.1) (P4 e.2)) →
      ∀ i j, dist (q i) (q j) = dist (P4 i) (P4 j)) : False := by
  have key := h Q13 (by
    rintro ⟨i, j⟩ he
    have hij := hS1 _ he
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact absurd he hm
      | (simp [Q13, P4, dist_pt] <;> norm_num)) 1 3
  simp only [Q13, P4, Matrix.cons_val] at key
  rw [dist_pt, dist_pt] at key
  rw [Real.sqrt_inj (by positivity) (by positivity)] at key
  norm_num at key
lemma case23 (S : Finset (Fin 4 × Fin 4)) (hS1 : ∀ e ∈ S, e.1 < e.2) (hm : ((2, 3) : Fin 4 × Fin 4) ∉ S)
    (h : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ e ∈ S, dist (q e.1) (q e.2) = dist (P4 e.1) (P4 e.2)) →
      ∀ i j, dist (q i) (q j) = dist (P4 i) (P4 j)) : False := by
  have key := h Q23 (by
    rintro ⟨i, j⟩ he
    have hij := hS1 _ he
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact absurd he hm
      | (simp [Q23, P4, dist_pt] <;> norm_num)) 2 3
  simp only [Q23, P4, Matrix.cons_val] at key
  rw [dist_pt, dist_pt] at key
  rw [Real.sqrt_inj (by positivity) (by positivity)] at key
  norm_num at key
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378391.main) := by
  intro h
  obtain ⟨S, hS1, hS2, hS3⟩ := h 4 (by norm_num) P4
  by_cases h01 : ((0, 1) : Fin 4 × Fin 4) ∈ S
  · by_cases h02 : ((0, 2) : Fin 4 × Fin 4) ∈ S
    · by_cases h03 : ((0, 3) : Fin 4 × Fin 4) ∈ S
      · by_cases h12 : ((1, 2) : Fin 4 × Fin 4) ∈ S
        · by_cases h13 : ((1, 3) : Fin 4 × Fin 4) ∈ S
          · by_cases h23 : ((2, 3) : Fin 4 × Fin 4) ∈ S
            · have hsub : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) ⊆ S := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
              have := Finset.card_le_card hsub
              rw [show ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).card = 6 by
                rfl] at this
              omega
            · exact case23 S hS1 h23 hS3
          · exact case13 S hS1 h13 hS3
        · exact case12 S hS1 h12 hS3
      · exact case03 S hS1 h03 hS3
    · exact case02 S hS1 h02 hS3
  · exact case01 S hS1 h01 hS3

