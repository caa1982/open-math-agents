import OMAStatements.S_mo_182144
import Mathlib

open OMA.S_mo_182144

lemma oma182144_fiber (T : Set ℝ) (hT : T ⊆ Set.Icc 0 1) (q : ℝ) :
    {t | t ∈ T ∧ t < q ∧ (Set.Ico t q ∩ T).Countable}.Countable := by
  set B := {t | t ∈ T ∧ t < q ∧ (Set.Ico t q ∩ T).Countable} with hB
  rcases B.eq_empty_or_nonempty with he | hne
  · rw [he]; exact Set.countable_empty
  have hbdd : BddBelow B := ⟨0, fun t ht => (hT ht.1).1⟩
  set s := sInf B
  have hex : ∀ n : ℕ, ∃ t ∈ B, t < s + 1 / ((n : ℝ) + 1) := by
    intro n
    apply exists_lt_of_csInf_lt hne
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose u hu hlt using hex
  have hsub : B ⊆ {s} ∪ ⋃ n : ℕ, (Set.Ico (u n) q ∩ T) := by
    intro t ht
    have hst : s ≤ t := csInf_le hbdd ht
    rcases eq_or_lt_of_le hst with h | h
    · left; exact h.symm
    · right
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      refine Set.mem_iUnion.mpr ⟨n, ⟨⟨?_, ht.2.1⟩, ht.1⟩⟩
      have := hlt n
      linarith
  refine Set.Countable.mono hsub ?_
  refine (Set.countable_singleton s).union ?_
  exact Set.countable_iUnion (fun n => (hu n).2.2)

theorem OMA.solution : type_of% @OMA.S_mo_182144.main := by
  intro T hT _
  have hsub : T \ {t | ∀ ε : ℝ, 0 < ε → ¬ (Set.Ico t (t + ε) ∩ T).Countable} ⊆
      ⋃ q : ℚ, {t | t ∈ T ∧ t < (q : ℝ) ∧ (Set.Ico t (q : ℝ) ∩ T).Countable} := by
    intro t ⟨htT, ht⟩
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at ht
    obtain ⟨ε, hε, hc⟩ := ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
    refine Set.mem_iUnion.mpr ⟨q, htT, hq1, ?_⟩
    refine hc.mono ?_
    intro x ⟨⟨hx1, hx2⟩, hx3⟩
    exact ⟨⟨hx1, lt_trans hx2 hq2⟩, hx3⟩
  exact (Set.countable_iUnion (fun q : ℚ => oma182144_fiber T hT q)).mono hsub
