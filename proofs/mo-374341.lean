import OMAStatements.S_mo_374341
import Mathlib

open OMA.S_mo_374341

theorem OMA.S_mo_374341.succ_iff {K : ℕ} (x y : Fin K → ℕ) :
    Succ x y ↔ ∃ i, (∀ j, i < j → x j = y j) ∧ y i < x i := by
  constructor
  · rintro ⟨_, i, ⟨_, hub⟩, hlt⟩
    refine ⟨i, fun j hj => ?_, hlt⟩
    by_contra hne
    have := hub hne
    exact absurd hj (not_lt.mpr this)
  · rintro ⟨i, heq, hlt⟩
    refine ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, i, ⟨?_, ?_⟩, hlt⟩
    · exact fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    · intro j hj
      by_contra hji
      push_neg at hji
      exact hj (heq j hji)

theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro x y (h | h) (h' | h')
    · exact h
    · exact h
    · exact h'.symm
    · rw [OMA.S_mo_374341.succ_iff] at h h'
      obtain ⟨i, hi, hlt⟩ := h
      obtain ⟨i', hi', hlt'⟩ := h'
      exfalso
      rcases lt_trichotomy i i' with h1 | h1 | h1
      · rw [hi i' h1] at hlt'; exact lt_irrefl _ hlt'
      · subst h1; exact lt_asymm hlt hlt'
      · rw [hi' i h1] at hlt; exact lt_irrefl _ hlt
  · rintro x y z (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · right
      rw [OMA.S_mo_374341.succ_iff] at h h' ⊢
      obtain ⟨i, hi, hlt⟩ := h
      obtain ⟨j, hj, hlt'⟩ := h'
      rcases lt_trichotomy i j with h1 | h1 | h1
      · refine ⟨j, fun k hk => ?_, ?_⟩
        · rw [hi k (h1.trans hk), hj k hk]
        · rw [hi j h1]; exact hlt'
      · subst h1
        exact ⟨i, fun k hk => by rw [hi k hk, hj k hk], hlt'.trans hlt⟩
      · refine ⟨i, fun k hk => ?_, ?_⟩
        · rw [hi k hk, hj k (h1.trans hk)]
        · rw [← hj i h1]; exact hlt
  · intro x y
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    classical
    have hne : (Finset.univ.filter (fun j => x j ≠ y j)).Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      exact ⟨j, by simp [hj]⟩
    set i := (Finset.univ.filter (fun j => x j ≠ y j)).max' hne with hi
    have hmem : x i ≠ y i := by
      have := Finset.max'_mem _ hne
      rw [← hi] at this
      simpa using this
    have hgt : ∀ j, i < j → x j = y j := by
      intro j hj
      by_contra hne'
      have : j ≤ i := Finset.le_max' _ j (by simp [hne'])
      exact absurd hj (not_lt.mpr this)
    rcases lt_or_gt_of_ne hmem with h | h
    · right; right
      rw [OMA.S_mo_374341.succ_iff]
      exact ⟨i, fun j hj => (hgt j hj).symm, h⟩
    · left; right
      rw [OMA.S_mo_374341.succ_iff]
      exact ⟨i, hgt, h⟩
