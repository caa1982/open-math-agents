import OMAStatements.S_mo_27015
import Mathlib

open OMA.S_mo_27015
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_27015.main := by
  intro B A R T bP aP bQ aQ usage mask price hu hp budget
  have hfc : ∀ addon : Fin A → ℤ, (∀ a, 0 ≤ addon a ∧ addon a ≤ 1) →
      ∀ r t, 0 ≤ freeCount mask addon r t := by
    intro addon ha r t
    unfold freeCount
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [(ha a).1]
  constructor
  · rintro ⟨base, addon, hc, hb⟩
    refine ⟨base, addon, fun r t => if 0 < freeCount mask addon r t then usage r t else 0,
      directExcess usage mask addon (allowance bQ aQ base addon), hc, ⟨?_, ?_⟩, hb⟩
    · intro r t
      have h0 := hfc addon hc.2.2 r t
      simp only []
      split_ifs with h
      · exact ⟨hu r t, le_rfl, le_mul_of_one_le_right (hu r t) (by omega)⟩
      · have : freeCount mask addon r t = 0 := by omega
        simp [this, hu r t]
    · intro r
      refine ⟨le_max_left _ _, ?_⟩
      unfold directExcess
      have hsplit : (∑ t, usage r t) =
          (∑ t, (if 0 < freeCount mask addon r t then usage r t else 0)) +
          ∑ t, (if 0 < freeCount mask addon r t then 0 else usage r t) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
      have := le_max_right (0:ℤ) ((∑ t, (if 0 < freeCount mask addon r t then 0 else usage r t))
        - allowance bQ aQ base addon r)
      linarith
  · rintro ⟨base, addon, cov, ex, hc, ⟨h1, h2⟩, hb⟩
    refine ⟨base, addon, hc, le_trans ?_ hb⟩
    unfold bill
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (hp r)
    unfold directExcess
    apply max_le (h2 r).1
    have hterm : ∀ t, (if 0 < freeCount mask addon r t then 0 else usage r t) + cov r t ≤
        usage r t := by
      intro t
      have h0 := hfc addon hc.2.2 r t
      obtain ⟨c1, c2, c3⟩ := h1 r t
      split_ifs with h
      · linarith
      · have : freeCount mask addon r t = 0 := by omega
        rw [this, mul_zero] at c3
        linarith
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib] at hs
    linarith [(h2 r).2]
