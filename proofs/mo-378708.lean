import OMAStatements.S_mo_378708
import Mathlib

open OMA.S_mo_378708

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  have hneg : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    rw [hs] at hv ⊢
    have e : p * (-v.1) ^ 2 + q * (-v.1) * (-v.2) + r * (-v.2) ^ 2 + u =
        p * v.1 ^ 2 + q * v.1 * v.2 + r * v.2 ^ 2 + u := by ring
    show p * (-v.1) ^ 2 + q * (-v.1) * (-v.2) + r * (-v.2) ^ 2 + u = 0
    rw [e]; exact hv
  have key : ∑ v ∈ s, (α * v.1 + β * v.2) = ∑ v ∈ s, (α * (-v).1 + β * (-v).2) := by
    apply Finset.sum_nbij' (fun v => -v) (fun v => -v) hneg hneg
      (fun v _ => neg_neg v) (fun v _ => neg_neg v)
    intro v _
    simp
  simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, Finset.sum_neg_distrib] at key
  linarith
