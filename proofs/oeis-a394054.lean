import OMAStatements.S_oeis_a394054
import Mathlib

open OMA.S_oeis_a394054

lemma loop_len (r : ℕ → ℕ → Bool) : ∀ (l : List ℕ) (a : ℕ) (g : List ℕ) (gs : List (List ℕ)),
    (List.splitBy.loop r l a g gs).length =
      gs.length + 1 + ((a :: l).zip l).countP (fun p => !r p.1 p.2)
  | [], a, g, gs => by simp [List.splitBy.loop]
  | b :: l, a, g, gs => by
    rw [List.splitBy.loop]
    split <;> rename_i h
    · rw [loop_len r l b _ gs]
      simp [h]
    · rw [loop_len r l b [] _]
      simp [h]
      omega

lemma splitBy_len (r : ℕ → ℕ → Bool) (a : ℕ) (t : List ℕ) :
    ((a :: t).splitBy r).length = 1 + ((a :: t).zip t).countP (fun p => !r p.1 p.2) := by
  simp only [List.splitBy]
  rw [loop_len]
  simp

lemma adj (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    ∀ p ∈ l.zip l.tail, p.1 < p.2 ∧ ∀ z ∈ l, z < p.2 → z ≤ p.1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    intro p hp
    rw [List.pairwise_cons] at hl
    cases t with
    | nil => simp at hp
    | cons b t' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨hl.1 b (by simp), ?_⟩
        intro z hz hzb
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact le_rfl
        · exact absurd hzb (lt_irrefl _)
        · have := List.rel_of_pairwise_cons hl.2 hz
          simp only at hzb
          omega
      · have := ih hl.2 p (by simpa using hp)
        refine ⟨this.1, ?_⟩
        intro z hz hzp
        rcases List.mem_cons.1 hz with rfl | hz
        · have h1 : p.1 ∈ b :: t' := (List.of_mem_zip hp).1
          exact (hl.1 _ h1).le
        · exact this.2 z hz hzp

lemma blocks_len (n : ℕ) (hn : 1 ≤ n) :
    ((n.divisors.sort (· ≤ ·)).splitBy fun x y => decide (y ≤ 2 * x)).length =
      1 + ((n.divisors.sort (· ≤ ·)).zip (n.divisors.sort (· ≤ ·)).tail).countP
        (fun p => decide (Odd p.2 ∧ 2 * p.1 ≤ p.2)) := by
  have hpw : (n.divisors.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ x, x ∈ n.divisors.sort (· ≤ ·) ↔ x ∈ n.divisors := fun x => Finset.mem_sort _
  have hadj := adj _ hpw
  generalize n.divisors.sort (· ≤ ·) = l at hpw hmem hadj ⊢
  obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := by
    cases l with
    | nil =>
      have : 1 ∈ ([] : List ℕ) := (hmem 1).2 (by simp; omega)
      simp at this
    | cons a t => exact ⟨a, t, rfl⟩
  rw [splitBy_len]
  congr 1
  apply List.countP_congr
  intro p hp
  obtain ⟨h1, h2⟩ := hadj p hp
  have hp2 : p.2 ∈ n.divisors := (hmem _).1 (List.mem_cons_of_mem _ (List.of_mem_zip hp).2)
  rw [Nat.mem_divisors] at hp2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_le]
  constructor
  · intro h
    refine ⟨?_, by omega⟩
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨k, hk⟩ := hodd
    have hkd : k ∈ n.divisors := by
      rw [Nat.mem_divisors]
      exact ⟨(Dvd.intro_left 2 (by omega)).trans hp2.1, hp2.2⟩
    have := h2 k ((hmem k).2 hkd) (by omega)
    omega
  · rintro ⟨⟨k, hk⟩, hle⟩
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a394054.main := by
  intro n k _ _ _
  unfold T
  congr 1
  apply Finset.filter_congr
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  have := blocks_len m hm1
  simp only [denseBlocks, symmetricPartCount, sortedDivisors] at this ⊢
  rw [this]
