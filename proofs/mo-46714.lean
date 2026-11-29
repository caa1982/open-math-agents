import OMAStatements.S_mo_46714
import Mathlib

open OMA.S_mo_46714

theorem OMA.solution : type_of% @OMA.S_mo_46714.main := by
  intro G _ p hp
  constructor
  · intro h N hN hfi
    obtain ⟨P, -, ⟨k, hk⟩, hPN⟩ := h N hN hfi
    have hdvd : N.index ∣ p ^ k := hk ▸ Subgroup.index_dvd_of_le hPN
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨m, hm⟩
  · intro h N hN hfi
    exact ⟨N, hN, h N hN hfi, le_rfl⟩
