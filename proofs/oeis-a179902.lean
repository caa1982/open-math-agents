import OMAStatements.S_oeis_a179902
import Mathlib

open OMA.S_oeis_a179902

lemma arr2 (r m : ℕ) : arr r (m + 2) = 2 * r + m * (r * r) := by
  unfold arr
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hin : ∑ i ∈ Finset.range (m + 1), u r (i + 1) * w r (m + 2 - (i + 1)) = m * (r * r) := by
    rw [Finset.sum_range_succ]
    have : ∀ i ∈ Finset.range m, u r (i + 1) * w r (m + 2 - (i + 1)) = r * r := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      unfold u w
      simp only [show i + 1 ≠ 0 by omega, show m + 2 - (i + 1) ≠ 0 by omega,
        show m + 2 - (i + 1) ≠ 1 by omega, if_false]
    rw [Finset.sum_congr rfl this]
    simp [u, w, show m + 2 - (m + 1) = 1 by omega]
  rw [hin]
  simp [u, w]
  ring

lemma arrmod (r j : ℕ) : arr r j % 2 = (if j = 0 then 1 else j * r) % 2 := by
  rcases j with _ | _ | m
  · simp [arr, u, w]
  · simp [arr, u, w, Finset.sum_range_succ]
  · rw [arr2]
    simp only [show m + 1 + 1 ≠ 0 by omega, if_false]
    have : (m + 1 + 1) * r = m * r + 2 * r := by ring
    rw [this]
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have e : 2 * (t + t) + m * ((t + t) * (t + t)) = 2 * (2 * t + m * (2 * t * t)) := by ring
      have e2 : m * (t + t) + 2 * (t + t) = 2 * (m * t + 2 * t) := by ring
      rw [e, e2]; simp
    · have e : 2 * (2 * t + 1) + m * ((2 * t + 1) * (2 * t + 1)) =
          m + 2 * (2 * t + 1 + m * (2 * t * t + 2 * t)) := by ring
      have e2 : m * (2 * t + 1) + 2 * (2 * t + 1) = m + 2 * (m * t + 2 * t + 1) := by ring
      rw [e, e2]; omega

def S (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, k * (n - k)
def G (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, k

lemma Sstep (n : ℕ) : S (n + 1) = S n + G (n + 1) := by
  unfold S G
  have h0 : ∑ k ∈ Finset.range (n + 1), k * (n - k) = ∑ k ∈ Finset.range n, k * (n - k) := by
    rw [Finset.sum_range_succ]; simp
  rw [← h0, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.1 hk
  rw [show n + 1 - k = (n - k) + 1 by omega]
  ring

lemma par : ∀ n : ℕ, G n % 2 = (if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0) ∧
    S n % 2 = (if n % 4 = 2 then 1 else 0)
  | 0 => by decide
  | n + 1 => by
    obtain ⟨h1, h2⟩ := par n
    have hG : G (n + 1) = G n + n := by unfold G; rw [Finset.sum_range_succ]
    rw [Sstep, hG]
    constructor <;> split_ifs at h1 h2 ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a179902.main := by
  intro n hn
  unfold a
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun k _ => arrmod (n - k) k), ← Finset.sum_nat_mod]
  have e : ∑ k ∈ Finset.range n, (if k = 0 then 1 else k * (n - k)) = 1 + S n := by
    unfold S
    rw [add_comm]
    have : ∀ k ∈ Finset.range n, (if k = 0 then 1 else k * (n - k)) =
        k * (n - k) + (if k = 0 then 1 else 0) := by
      intro k _; split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [Finset.mem_range, show 0 < n by omega]
  rw [e]
  have := (par n).2
  split_ifs at this ⊢ <;> omega
