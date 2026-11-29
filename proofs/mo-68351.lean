import OMAStatements.S_mo_68351
import Mathlib

open OMA.S_mo_68351

set_option maxRecDepth 10000 in
/-- Each of the 86 integers starting at `11909319841073624` has a prime factor at most `43`. -/
lemma mo68351_cover : ∀ i < 86, ∃ p < 44, 2 ≤ p ∧ (11909319841073624 + i) % p = 0 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68351.main) := by
  intro h
  obtain ⟨i, hi, hm⟩ := h 43 (by norm_num) 11909319841073624 (by norm_num)
  obtain ⟨p, hp, hp2, hd⟩ := mo68351_cover i (by omega)
  have hle : Nat.minFac (11909319841073624 + i) ≤ p :=
    Nat.minFac_le_of_dvd hp2 (Nat.dvd_of_mod_eq_zero hd)
  omega
