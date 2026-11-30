import OMAStatements.S_mo_98182
import Mathlib

open OMA.S_mo_98182

theorem OMA.solution : type_of% @OMA.S_mo_98182.main := by
  intro m n left right compatible R
  set r := rounds left right compatible with hr
  have hsucc : ∀ i, r (i + 1) = prune left right compatible (r i) := fun i => rfl
  have hsub : ∀ i, r (i + 1) ⊆ r i := fun i => by
    rw [hsucc]; exact Finset.filter_subset _ _
  have hfix : ∀ j, r (j + 1) = r j → ∀ k, r (j + k) = r j := by
    intro j hj k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, hsucc, ih, ← hsucc, hj]
  have hcount : ∀ i, (r i).card + i ≤ m * n ∨ ∃ j < i, r (j + 1) = r j := by
    intro i
    induction i with
    | zero =>
      left
      simp [hr, rounds, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    | succ i ih =>
      rcases ih with h | ⟨j, hj, hj'⟩
      · by_cases he : r (i + 1) = r i
        · exact Or.inr ⟨i, by omega, he⟩
        · left
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub i, he⟩)
          omega
      · exact Or.inr ⟨j, by omega, hj'⟩
  have hR : prune left right compatible (r (m * n)) = r (m * n) := by
    rw [← hsucc]
    rcases hcount (m * n) with h | ⟨j, hj, hj'⟩
    · have h0 : r (m * n) = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [h0]
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      have := hsub _ hp
      rw [h0] at this
      simp at this
    · have h1 := hfix j hj' (m * n + 1 - j)
      have h2 := hfix j hj' (m * n - j)
      rw [show j + (m * n + 1 - j) = m * n + 1 by omega] at h1
      rw [show j + (m * n - j) = m * n by omega] at h2
      rw [h1, h2]
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hab' : (a, b) ∈ prune left right compatible (r (m * n)) := by
      show (a, b) ∈ prune left right compatible (r (m * n))
      rw [hR]; exact hab
    simp only [prune, Finset.mem_filter] at hab'
    exact hab'.2
  · intro S hS
    have : ∀ i, S ⊆ r i := by
      intro i
      induction i with
      | zero => intro p _; simp [hr, rounds]
      | succ i ih =>
        intro p hp
        obtain ⟨a, b⟩ := p
        rw [hsucc]
        simp only [prune, Finset.mem_filter]
        refine ⟨ih hp, (hS a b hp).1, fun c hc => ?_⟩
        obtain ⟨d, hd, hcd⟩ := (hS a b hp).2 c hc
        exact ⟨d, hd, ih hcd⟩
    exact this (m * n)
