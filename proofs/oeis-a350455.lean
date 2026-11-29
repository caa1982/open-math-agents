import OMAStatements.S_oeis_a350455
import Mathlib

open OMA.S_oeis_a350455

theorem OMA.solution : type_of% @OMA.S_oeis_a350455.main := by
  intro hG n hn
  obtain ⟨p, q, hp, hq, hpq⟩ := hG (2 * n) (by omega) (even_two_mul n)
  wlog hle : p ≤ q generalizing p q
  · exact this q p hq hp (by omega) (by omega)
  have hp2 := hp.two_le
  have hmem : p ∈ List.range' 2 (n - 1) := by
    rw [List.mem_range'_1]; omega
  intro hrow
  have : p * (2 * n - p) ∈ row n := by
    unfold row
    rw [List.mem_filterMap]
    refine ⟨p, hmem, ?_⟩
    rw [if_pos ⟨hp, by rw [show 2 * n - p = q by omega]; exact hq⟩]
  rw [hrow] at this
  simp at this
