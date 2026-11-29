import OMAStatements.S_mo_343590
import Mathlib

open OMA.S_mo_343590

theorem OMA.solution : type_of% @OMA.S_mo_343590.main := by
  have hc : ∀ n k : ℕ, k ≤ n → n.choose k = n.factorial / (k.factorial * (n - k).factorial) :=
    fun n k h => Nat.choose_eq_factorial_div_factorial h
  have hcat : ∀ n : ℕ, catalan n = (2 * n).factorial / (n.factorial * n.factorial) / (n + 1) := by
    intro n
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, hc _ _ (by omega)]
    have : 2 * n - n = n := by omega
    rw [this]
  refine ⟨fun n => by rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose], ?_, ?_⟩
  · have key : ∀ n ∈ Finset.Icc 1 12, ∀ k ∈ Finset.Icc 1 n,
        n ∣ n.factorial / (k.factorial * (n - k).factorial) *
          (n.factorial / ((k - 1).factorial * (n - (k - 1)).factorial)) := by
      decide +kernel
    intro n hn k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    rw [hc n k hk', hc n (k - 1) (by omega)]
    exact key n hn k hk
  · have key : ∀ n ∈ Finset.Icc 1 12, ∑ k ∈ Finset.Icc 1 n,
        n.factorial / (k.factorial * (n - k).factorial) *
          (n.factorial / ((k - 1).factorial * (n - (k - 1)).factorial)) / n =
        (2 * n).factorial / (n.factorial * n.factorial) / (n + 1) := by
      decide +kernel
    intro n hn
    rw [hcat, ← key n hn]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    rw [hc n k hk', hc n (k - 1) (by omega)]
