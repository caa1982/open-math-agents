import OMAStatements.S_mse_4499061
import Mathlib

open OMA.S_mse_4499061

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h₂
  dsimp only
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two h₂
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd hp (by norm_num)
    · exact h
  have e1 : (2 * m + 1 - 1) / 2 = m := by omega
  have e2 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [e1, e2]
  have ht : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hev : Even (2 ^ m) := (Nat.even_pow' (by omega)).mpr even_two
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ m = s + 1 := ⟨2 ^ m - 1, by omega⟩
  have p1 : 2 ^ (2 * m + 1) = 2 * (s + 1) * (s + 1) := by rw [pow_succ, pow_mul', hs]; ring
  have p2 : 2 ^ (2 * m) = (s + 1) * (s + 1) := by rw [pow_mul', hs]; ring
  rw [p1, p2, hs]
  have hsodd : Odd s := by
    rw [hs] at hev
    rcases Nat.even_or_odd s with h | h
    · exact absurd hev (by rw [Nat.even_add_one]; exact not_not.mpr h)
    · exact h
  refine ⟨?_, by omega, ?_⟩
  · rw [Nat.add_sub_cancel, Nat.sub_sub,
      show 2 * (s + 1) * (s + 1) = (s + 1 + 1) * s + (1 + (s + 1) * (s + 1)) by ring,
      Nat.add_sub_cancel]
  · rw [Nat.add_sub_cancel, show s + 1 + 1 = 2 + s by ring, Nat.coprime_add_self_left,
      Nat.coprime_two_left]
    exact hsodd
