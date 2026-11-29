import OMAStatements.S_oeis_a322286
import Mathlib

open OMA.S_oeis_a322286

theorem OMA.solution : type_of% @OMA.S_oeis_a322286.main := by
  intro hE r hr
  by_contra hns
  have hfun : (fun n : ℕ => if a n = r then (1 : ℝ) / n else 0) =
      ({n : ℕ | a n = r ∧ 0 < n} : Set ℕ).indicator (fun n : ℕ => (1 : ℝ) / n) := by
    funext n
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    by_cases h : a n = r
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [h, hn]
    · simp [h]
  rw [hfun] at hns
  obtain ⟨m, d, hd, hm⟩ := hE _ hns 4
  have h0 := hm 0 (by norm_num)
  have h1 := hm 1 (by norm_num)
  have h2 := hm 2 (by norm_num)
  have h3 := hm 3 (by norm_num)
  simp only [Set.mem_setOf_eq] at h0 h1 h2 h3
  have hpos : 0 < a (m + 3 * d) := by omega
  have hdef := a.eq_1 (m + 3 * d)
  rw [hdef] at hpos
  have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  rw [← hdef] at hmem
  have key := hmem.2 d ⟨hd, by omega⟩
  apply key
  refine ⟨0, ?_, ?_, ?_⟩
  · rw [show m + 3 * d - 2 * d = m + 1 * d by omega, show m + 3 * d - 3 * d = m + 0 * d by omega]
    omega
  · rw [show m + 3 * d - d = m + 2 * d by omega, show m + 3 * d - 3 * d = m + 0 * d by omega]
    omega
  · rw [show m + 3 * d - 3 * d = m + 0 * d by omega]
    omega
