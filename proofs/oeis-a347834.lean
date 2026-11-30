import OMAStatements.S_oeis_a347834
import Mathlib

open OMA.S_oeis_a347834

namespace OMA.S_oeis_a347834.Pf

theorem A_zero (k : ℕ) : A k 0 = 2 * (k + k / 3) - 1 := by
  simp [A]

theorem A_succ (k n : ℕ) : A k (n + 1) = 4 * A k n + 1 := by
  obtain ⟨t, ht⟩ : 3 ∣ 4 ^ n - 1 := by
    simpa using Nat.sub_one_dvd_pow_sub_one (x := 4) (n := n)
  have hp : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
  unfold A
  rw [h4, ht, mul_assoc]
  set B := 2 * (k + k / 3) - 1
  set P := 4 ^ n
  have hQ : 4 * P - 1 = 3 * (4 * t + 1) := by omega
  rw [hQ]
  rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  ring

theorem A_odd (k n : ℕ) (hk : 1 ≤ k) : A k n % 2 = 1 := by
  induction n with
  | zero => rw [A_zero]; omega
  | succ n ih => rw [A_succ]; omega

theorem A_mod8 (k n : ℕ) (hk : 1 ≤ k) : A k n % 8 = 5 ↔ 1 ≤ n := by
  cases n with
  | zero => rw [A_zero]; omega
  | succ n => have := A_odd k n hk; rw [A_succ]; omega

theorem exists_rep : ∀ N : ℕ, N % 2 = 1 → ∃ k n : ℕ, 1 ≤ k ∧ A k n = N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h5 : N % 8 = 5
    · obtain ⟨k, n, hk, hA⟩ := ih ((N - 1) / 4) (by omega) (by omega)
      exact ⟨k, n + 1, hk, by rw [A_succ, hA]; omega⟩
    · refine ⟨(N + 1) / 2 - (N + 1) / 2 / 4, 0, by omega, ?_⟩
      rw [A_zero]
      omega

theorem A_inj : ∀ n k n' k' : ℕ, 1 ≤ k → 1 ≤ k' → A k n = A k' n' → k = k' ∧ n = n' := by
  intro n
  induction n with
  | zero =>
    intro k n' k' hk hk' h
    cases n' with
    | zero =>
      rw [A_zero, A_zero] at h
      exact ⟨by omega, rfl⟩
    | succ n' =>
      have h1 := (A_mod8 k 0 hk).not.2 (by omega)
      have h2 := (A_mod8 k' (n' + 1) hk').2 (by omega)
      rw [h] at h1
      exact absurd h2 h1
  | succ n ih =>
    intro k n' k' hk hk' h
    cases n' with
    | zero =>
      have h1 := (A_mod8 k (n + 1) hk).2 (by omega)
      have h2 := (A_mod8 k' 0 hk').not.2 (by omega)
      rw [h] at h1
      exact absurd h1 h2
    | succ n' =>
      rw [A_succ, A_succ] at h
      obtain ⟨e1, e2⟩ := ih k n' k' hk hk' (by omega)
      exact ⟨e1, by rw [e2]⟩

end OMA.S_oeis_a347834.Pf

open OMA.S_oeis_a347834.Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a347834.main := by
  intro N hN
  have hN' : N % 2 = 1 := Nat.odd_iff.1 hN
  obtain ⟨k, n, hk, hA⟩ := exists_rep N hN'
  refine ⟨(k, n), ⟨hk, hA⟩, ?_⟩
  rintro ⟨k', n'⟩ ⟨hk', hA'⟩
  obtain ⟨e1, e2⟩ := A_inj n' k' n k hk' hk (hA'.trans hA.symm)
  simp [e1, e2]
