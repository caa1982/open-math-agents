import OMAStatements.S_mo_150048
import Mathlib

open OMA.S_mo_150048

lemma key (x y : ℕ) (hx : 0 < x) (hxy : x < y) (n : ℕ) (hn : y < 2 ^ n) :
    ((Finset.range (3 * n)).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).card ≤ n := by
  set d := y - x with hd
  have hd0 : d ≠ 0 := by omega
  have hsub : ((Finset.range (3 * n)).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).image (Nat.nth Nat.Prime)
        ⊆ d.primeFactors := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨i, ⟨_, hi⟩, rfl⟩ := hp
    have hpr : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    rw [Nat.mem_primeFactors]
    refine ⟨hpr, ?_, hd0⟩
    exact (Nat.modEq_iff_dvd' hxy.le).1 hi
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime)] at hcard
  have h2 : 2 ^ d.primeFactors.card ≤ d := by
    calc 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
          apply Finset.pow_card_le_prod
          intro p hp
          exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ d := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)
  have h3 : d < 2 ^ n := by omega
  have h4 : d.primeFactors.card < n := by
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h
    omega
  omega

lemma key2 (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    ((Finset.range (3 * max (Nat.log 2 x + 1) (Nat.log 2 y + 1))).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).card ≤
      max (Nat.log 2 x + 1) (Nat.log 2 y + 1) := by
  set n := max (Nat.log 2 x + 1) (Nat.log 2 y + 1)
  have hxn : x < 2 ^ n := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) x)
    (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hyn : y < 2 ^ n := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) y)
    (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y hx h n hyn
  · have := key y x hy h n hxn
    have he : ((Finset.range (3 * n)).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)) =
        ((Finset.range (3 * n)).filter
        (fun i => y % Nat.nth Nat.Prime i = x % Nat.nth Nat.Prime i)) := by
      apply Finset.filter_congr
      intro i _
      exact eq_comm
    rw [he]; exact this

theorem OMA.solution : type_of% @OMA.S_mo_150048.main := by
  intro x y hx hy hxy
  have hk := key2 x y hx hy hxy
  set n := max (Nat.log 2 x + 1) (Nat.log 2 y + 1)
  have hn : 1 ≤ n := le_trans (by omega) (le_max_left _ _)
  have hnq : (0 : ℚ) < ((3 * n : ℕ) : ℚ) := by positivity
  rw [div_le_iff₀ hnq]
  push_cast
  have : (((Finset.range (3 * n)).filter
        (fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i)).card : ℚ) ≤ n := by
    exact_mod_cast hk
  linarith
