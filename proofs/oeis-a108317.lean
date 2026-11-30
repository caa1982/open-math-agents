import OMAStatements.S_oeis_a108317
import Mathlib

open OMA.S_oeis_a108317

namespace OMA.S14F

open OMA.S_oeis_a108317

theorem rep_succ (n k : ℕ) :
    repeatDigits n (k + 1) = n + 10 ^ (Nat.digits 10 n).length * repeatDigits n k := by
  unfold repeatDigits
  rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, Nat.ofDigits_digits]

theorem rep_ge (n k : ℕ) (hk : 0 < k) : n ≤ repeatDigits n k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [rep_succ]
  omega

theorem rep_mod (n m L : ℕ) (hL : (Nat.digits 10 n).length = L) (h10 : 10 ^ L ≡ 1 [MOD m]) :
    ∀ k, repeatDigits n k ≡ n * k [MOD m] := by
  intro k
  induction k with
  | zero => simp [repeatDigits]; rfl
  | succ k ih =>
    rw [rep_succ, hL]
    have : n + 10 ^ L * repeatDigits n k ≡ n + 1 * (n * k) [MOD m] :=
      Nat.ModEq.add_left _ (Nat.ModEq.mul h10 ih)
    refine this.trans ?_
    rw [one_mul, mul_add, mul_one, add_comm]

theorem not_prime_of (n m L : ℕ) (hL : (Nat.digits 10 n).length = L)
    (h10 : 10 ^ L ≡ 1 [MOD m]) (hm : m ∣ n + 1) (hnm : m < n + 1) (hm1 : 1 < m) :
    ∀ k, 0 < k → ¬ (repeatDigits n k + k).Prime := by
  intro k hk hp
  have h1 : repeatDigits n k + k ≡ n * k + k [MOD m] := Nat.ModEq.add_right _ (rep_mod n m L hL h10 k)
  have h2 : m ∣ n * k + k := by
    rw [show n * k + k = (n + 1) * k by ring]
    exact Dvd.dvd.mul_right hm k
  have h3 : m ∣ repeatDigits n k + k := (Nat.modEq_zero_iff_dvd.mp (h1.trans
    (Nat.modEq_zero_iff_dvd.mpr h2)))
  have h4 := rep_ge n k hk
  rcases hp.eq_one_or_self_of_dvd m h3 with h | h
  · omega
  · omega

end OMA.S14F

open OMA.S14F in
theorem OMA.solution : type_of% @OMA.S_oeis_a108317.main := by
  have t3 : ∀ L, 10 ^ L ≡ 1 [MOD 3] := fun L => by
    have := Nat.ModEq.pow L (show 10 ≡ 1 [MOD 3] by decide)
    simpa using this
  have t11 : 10 ^ 2 ≡ 1 [MOD 11] := by decide
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (apply not_prime_of _ 3 _ rfl (t3 _) <;> norm_num) <;> done
    | (apply not_prime_of _ 11 2 (by norm_num) t11 <;> norm_num) <;> done
