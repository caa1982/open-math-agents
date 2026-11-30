import OMAStatements.S_mo_485372
import Mathlib

open OMA.S_mo_485372

namespace HV26mo485372

lemma inv (n : ℕ) : ∀ (L : List (Block n)) (used : Block n),
    (∀ A ∈ greedy n used L, A ∈ L ∧ Disjoint A used) ∧
    (∀ A ∈ greedy n used L, ∀ B ∈ greedy n used L, A ≠ B → Disjoint A B) := by
  intro L
  induction L with
  | nil => intro used; simp [greedy]
  | cons A0 rest ih =>
    intro used
    by_cases h : Disjoint A0 used
    · have hg : greedy n used (A0 :: rest) = insert A0 (greedy n (used ∪ A0) rest) := by
        simp [greedy, h]
      obtain ⟨i1, i2⟩ := ih (used ∪ A0)
      rw [hg]
      refine ⟨?_, ?_⟩
      · intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ⟨List.mem_cons_self, h⟩
        · obtain ⟨m, d⟩ := i1 A hA
          exact ⟨List.mem_cons_of_mem _ m, Finset.disjoint_union_right.mp d |>.1⟩
      · intro A hA B hB hAB
        rcases Finset.mem_insert.mp hA with rfl | hA <;>
          rcases Finset.mem_insert.mp hB with rfl | hB
        · exact absurd rfl hAB
        · exact (Finset.disjoint_union_right.mp (i1 B hB).2 |>.2).symm
        · exact Finset.disjoint_union_right.mp (i1 A hA).2 |>.2
        · exact i2 A hA B hB hAB
    · have hg : greedy n used (A0 :: rest) = greedy n used rest := by
        simp [greedy, h]
      obtain ⟨i1, i2⟩ := ih used
      rw [hg]
      exact ⟨fun A hA => ⟨List.mem_cons_of_mem _ (i1 A hA).1, (i1 A hA).2⟩, i2⟩

lemma block (n : ℕ) (f : Block n → ℝ) : ∀ (L : List (Block n)),
    L.Pairwise (fun A B => f B ≤ f A) → (∀ A ∈ L, A.Nonempty) → ∀ used : Block n,
    ∀ B ∈ L, ¬ Disjoint B used ∨ ∃ A ∈ greedy n used L, ¬ Disjoint A B ∧ f B ≤ f A := by
  intro L
  induction L with
  | nil => intro _ _ used B hB; simp at hB
  | cons A0 rest ih =>
    intro hP hne used B hB
    rw [List.pairwise_cons] at hP
    have hne' : ∀ A ∈ rest, A.Nonempty := fun A hA => hne A (List.mem_cons_of_mem _ hA)
    by_cases h : Disjoint A0 used
    · have hg : greedy n used (A0 :: rest) = insert A0 (greedy n (used ∪ A0) rest) := by
        simp [greedy, h]
      rw [hg]
      rcases List.mem_cons.mp hB with rfl | hB
      · right
        refine ⟨B, Finset.mem_insert_self _ _, ?_, le_rfl⟩
        rw [Finset.not_disjoint_iff]
        obtain ⟨x, hx⟩ := hne B List.mem_cons_self
        exact ⟨x, hx, hx⟩
      · rcases ih hP.2 hne' (used ∪ A0) B hB with h1 | ⟨A, hA, h2, h3⟩
        · rw [Finset.disjoint_union_right, not_and_or] at h1
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · right
            exact ⟨A0, Finset.mem_insert_self _ _, fun d => h1 d.symm, hP.1 B hB⟩
        · exact Or.inr ⟨A, Finset.mem_insert_of_mem hA, h2, h3⟩
    · have hg : greedy n used (A0 :: rest) = greedy n used rest := by
        simp [greedy, h]
      rw [hg]
      rcases List.mem_cons.mp hB with rfl | hB
      · exact Or.inl h
      · exact ih hP.2 hne' used B hB

end HV26mo485372

open HV26mo485372 in
theorem OMA.solution : type_of% @OMA.S_mo_485372.main := by
  intro n k f L hk hf hL hP
  set G := greedy n ∅ L with hG
  obtain ⟨i1, i2⟩ := inv n L ∅
  have hne : ∀ A ∈ L, A.Nonempty := fun A hA => ((hL A).mp hA).1
  have hGL : ∀ A ∈ G, A.Nonempty ∧ A.card ≤ k := fun A hA => (hL A).mp (i1 A hA).1
  simp only
  set S := (Finset.univ \ G.biUnion id).image (fun i : Fin n => ({i} : Block n)) with hS
  have hP' : complete n G = G ∪ S := rfl
  rw [hP']
  have hSmem : ∀ A ∈ S, ∃ i, i ∉ G.biUnion id ∧ A = {i} := by
    intro A hA
    rw [hS, Finset.mem_image] at hA
    obtain ⟨i, hi, rfl⟩ := hA
    exact ⟨i, (Finset.mem_sdiff.mp hi).2, rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact hGL A hA
    · obtain ⟨i, _, rfl⟩ := hSmem A hA
      exact ⟨Finset.singleton_nonempty i, by simp; omega⟩
  · intro A hA B hB hAB
    rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hB with hB | hB
    · exact i2 A hA B hB hAB
    · obtain ⟨j, hj, rfl⟩ := hSmem B hB
      rw [Finset.disjoint_singleton_right]
      intro hjA
      exact hj (Finset.mem_biUnion.mpr ⟨A, hA, hjA⟩)
    · obtain ⟨i, hi, rfl⟩ := hSmem A hA
      rw [Finset.disjoint_singleton_left]
      intro hiB
      exact hi (Finset.mem_biUnion.mpr ⟨B, hB, hiB⟩)
    · obtain ⟨i, _, rfl⟩ := hSmem A hA
      obtain ⟨j, _, rfl⟩ := hSmem B hB
      rw [Finset.disjoint_singleton]
      intro e; exact hAB (by rw [e])
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id]
    by_cases hi : i ∈ G.biUnion id
    · obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hi
      exact ⟨A, Finset.mem_union_left _ hA, hiA⟩
    · refine ⟨{i}, Finset.mem_union_right _ ?_, Finset.mem_singleton_self i⟩
      rw [hS, Finset.mem_image]
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
  · intro Q ⟨hQ1, hQ2, _⟩
    have hb := block n f L hP hne ∅
    -- each block of Q is dominated by the greedy blocks meeting it
    have step1 : ∀ B ∈ Q, f B ≤ ∑ A ∈ G.filter (fun A => ¬ Disjoint A B), f A := by
      intro B hBQ
      have hBL : B ∈ L := (hL B).mpr (hQ1 B hBQ)
      rcases hb B hBL with h | ⟨A, hA, h2, h3⟩
      · exact absurd (Finset.disjoint_empty_right B) h
      · exact le_trans h3 (Finset.single_le_sum (f := f) (fun A _ => hf A)
          (Finset.mem_filter.mpr ⟨hA, h2⟩))
    have step2 : ∀ A ∈ G, (Q.filter (fun B => ¬ Disjoint A B)).card ≤ k := by
      intro A hA
      refine le_trans ?_ (hGL A hA).2
      apply Finset.card_le_card_of_forall_subsingleton (fun B x => x ∈ B)
      · intro B hB
        rw [Finset.mem_filter, Finset.not_disjoint_iff] at hB
        obtain ⟨x, hxA, hxB⟩ := hB.2
        exact ⟨x, hxA, hxB⟩
      · intro x _ B1 hB1 B2 hB2
        by_contra hne12
        exact Finset.disjoint_left.mp (hQ2 B1 (Finset.mem_filter.mp hB1.1).1 B2
          (Finset.mem_filter.mp hB2.1).1 hne12) hB1.2 hB2.2
    unfold total
    calc ∑ B ∈ Q, f B ≤ ∑ B ∈ Q, ∑ A ∈ G.filter (fun A => ¬ Disjoint A B), f A :=
          Finset.sum_le_sum step1
      _ = ∑ A ∈ G, ∑ B ∈ Q.filter (fun B => ¬ Disjoint A B), f A := by
          rw [Finset.sum_comm' (t' := G) (s' := fun A => Q.filter (fun B => ¬ Disjoint A B))]
          intro B A
          simp only [Finset.mem_filter]
          tauto
      _ = ∑ A ∈ G, ((Q.filter (fun B => ¬ Disjoint A B)).card : ℝ) * f A := by
          apply Finset.sum_congr rfl
          intro A _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ G, (k : ℝ) * f A := by
          apply Finset.sum_le_sum
          intro A hA
          apply mul_le_mul_of_nonneg_right _ (hf A)
          exact_mod_cast step2 A hA
      _ = (k : ℝ) * ∑ A ∈ G, f A := by rw [Finset.mul_sum]
      _ ≤ (k : ℝ) * ∑ A ∈ G ∪ S, f A := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun A _ _ => hf A)
