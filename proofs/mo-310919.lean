import OMAStatements.S_mo_310919
import Mathlib

open OMA.S_mo_310919
open ArithmeticFunction

theorem geo (p : ℕ) (hp : p % 8 = 1 ∨ p % 8 = 5) (j : ℕ) :
    (∑ i ∈ Finset.range (2 * j), p ^ i) % 8 = (j * (1 + p)) % 8 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsq : p ^ 2 % 8 = 1 := by
      rcases hp with h | h <;> rw [Nat.pow_mod, h]
    have h2 : p ^ (2 * j) % 8 = 1 := by
      rw [pow_mul, Nat.pow_mod, hsq, one_pow]; rfl
    have h3 : p ^ (2 * j + 1) % 8 = p % 8 := by
      rw [pow_succ, Nat.mul_mod, h2, one_mul, Nat.mod_mod]
    have e : (j + 1) * (1 + p) = j * (1 + p) + (1 + p) := by ring
    rw [e]
    omega

theorem key0 : ∀ a b c : Fin 8, b.val % 4 = 1 → a.val % 2 = 1 →
    (a.val * (1 + b.val) % 8 * c.val) % 8 = 2 →
    ((c.val % 4 = 1 ↔ b.val = (2 * a.val + 7) % 8) ∧ (c.val % 4 = 3 ↔ b.val = (2 * a.val + 3) % 8)) := by
  decide

theorem key (a : ℕ) (ha : a < 8) (b : ℕ) (hb : b < 8) (c : ℕ) (hc : c < 8) : b % 4 = 1 → a % 2 = 1 →
    (a * (1 + b) % 8 * c) % 8 = 2 →
    ((c % 4 = 1 ↔ b = (2 * a + 7) % 8) ∧ (c % 4 = 3 ↔ b = (2 * a + 3) % 8)) :=
  key0 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

theorem OMA.solution : type_of% @OMA.S_mo_310919.main := by
  intro p k m hp hp4 hk4 hcop hodd hperf
  have hcop' : Nat.Coprime (p ^ k) (m ^ 2) := Nat.Coprime.pow k 2 hcop
  have hmul : sigma 1 (p ^ k * m ^ 2) = sigma 1 (p ^ k) * sigma 1 (m ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime hcop'
  rw [sigma_one_apply_prime_pow hp] at hmul
  obtain ⟨j, hj⟩ : ∃ j, k + 1 = 2 * j := ⟨(k + 1) / 2, by omega⟩
  rw [hj] at hmul
  have hS8 := geo p (by omega) j
  set S := ∑ i ∈ Finset.range (2 * j), p ^ i
  set T := sigma 1 (m ^ 2)
  have hm : Odd m := by
    have := (Nat.odd_mul.mp hodd).2
    rw [sq] at this
    exact (Nat.odd_mul.mp this).1
  have hm4 : m ^ 2 % 4 = 1 := by
    have : m % 4 = 1 ∨ m % 4 = 3 := by obtain ⟨r, hr⟩ := hm; omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have hp4k : p ^ k % 4 = 1 := by rw [Nat.pow_mod, hp4, one_pow]; rfl
  have hN4 : (p ^ k * m ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hp4k, hm4]
  have hST : S * T = 2 * (p ^ k * m ^ 2) := by rw [← hmul, hperf]
  have h8 : (S % 8 * (T % 8)) % 8 = 2 := by
    rw [← Nat.mul_mod, hST]; omega
  have hS8' : S % 8 = (j % 8) * (1 + p % 8) % 8 := by
    rw [hS8, Nat.mul_mod, show (1 + p) % 8 = 1 + p % 8 by omega]
  rw [hS8'] at h8
  have K := key (j % 8) (by omega) (p % 8) (by omega) (T % 8) (by omega) (by omega) (by omega) h8
  have e1 : T % 8 % 4 = T % 4 := by omega
  have e2 : k % 8 = (2 * (j % 8) + 7) % 8 := by omega
  have e3 : (k + 4) % 8 = (2 * (j % 8) + 3) % 8 := by omega
  rw [e1] at K
  rw [e2, e3]
  exact K
