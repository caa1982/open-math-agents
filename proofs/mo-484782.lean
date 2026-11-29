import OMAStatements.S_mo_484782
import Mathlib

open OMA.S_mo_484782

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => (Fin.castSucc_lt_last i).ne
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [neighbor] at hij
    have h1 := mul_right_cancel hij
    have h2 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) h1
    simp only [Equiv.swap_apply_right] at h2
    exact Fin.castSucc_injective n h2
  · intro i
    refine ⟨?_, ?_⟩
    · intro h
      simp only [neighbor] at h
      have h1 : Equiv.swap i.castSucc (Fin.last n) = 1 := by
        have := congrArg (· * g⁻¹) h
        simpa using this
      have h2 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) h1
      simp only [Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at h2
      exact hne i h2
    · simp only [neighbor]
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · simp only [lap, parity, neighbor, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (hne _)]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
