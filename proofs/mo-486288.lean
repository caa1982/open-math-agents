import OMAStatements.S_mo_486288
import Mathlib

open OMA.S_mo_486288

lemma mo486288_dvd_pow (m : ℕ) : ∀ n : ℕ, 0 < n → (∀ r : ℕ, r.Prime → r ∣ n → r ∣ m) →
    n ∣ m ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hr
    by_cases h1 : n = 1
    · subst h1; simp
    · obtain ⟨r, hrp, hrn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨n', rfl⟩ := hrn
      have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
      have hlt : n' < r * n' := by
        have := hrp.two_le
        nlinarith
      have ih' := ih n' hlt hn' (fun s hs hsd => hr s hs (dvd_mul_of_dvd_right hsd r))
      have hrm : r ∣ m := hr r hrp (dvd_mul_right r n')
      have h2 : r * n' ∣ m ^ (n' + 1) := by
        rw [pow_succ, mul_comm r n']
        exact Nat.mul_dvd_mul ih' hrm
      have hle : n' + 1 ≤ r * n' := by omega
      by_cases hm : m = 0
      · subst hm
        rw [zero_pow (by omega)]
        exact dvd_zero _
      · exact h2.trans (Nat.pow_dvd_pow m hle)

lemma mo486288_prime_mem (p : ℕ) (hp : p.Prime) (k : ℕ) (hpk : p < k) (hk : k.Prime) :
    ¬ k ∣ (p.factorial) ^ k + (k.factorial) ^ p := by
  intro h
  have hp0 : 0 < p := hp.pos
  have h2 : k ∣ (k.factorial) ^ p :=
    (Nat.dvd_factorial hk.pos le_rfl).trans (dvd_pow_self _ (by omega))
  have h3 : k ∣ (p.factorial) ^ k := (Nat.dvd_add_left h2).mp h
  have h4 : k ∣ p.factorial := hk.dvd_of_dvd_pow h3
  have := (Nat.Prime.dvd_factorial hk).mp h4
  omega

lemma mo486288_comp (p j : ℕ) (hp : p.Prime) (hpj : p < j) (hj : ¬ j.Prime)
    (hnd : ¬ j ∣ (p.factorial) ^ j + (j.factorial) ^ p) :
    ∃ r, p < r ∧ r < j ∧ r.Prime := by
  by_contra hcon
  apply hnd
  have hj0 : 0 < j := by omega
  have h1 : j ∣ (p.factorial) ^ j := by
    apply mo486288_dvd_pow _ j hj0
    intro r hr hrj
    have hrle : r ≤ j := Nat.le_of_dvd hj0 hrj
    have hrne : r ≠ j := fun e => hj (e ▸ hr)
    have hrp : r ≤ p := by
      by_contra hc
      exact hcon ⟨r, by omega, by omega, hr⟩
    exact Nat.dvd_factorial hr.pos hrp
  have h2 : j ∣ (j.factorial) ^ p :=
    (Nat.dvd_factorial hj0 le_rfl).trans (dvd_pow_self _ hp.pos.ne')
  exact dvd_add h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_486288.main := by
  intro p k hp
  constructor
  · rintro ⟨⟨hpk, hk⟩, hmin⟩
    by_cases hkp : k.Prime
    · refine ⟨⟨hpk, hkp⟩, ?_⟩
      rintro j ⟨hpj, hj⟩
      exact hmin ⟨hpj, mo486288_prime_mem p hp j hpj hj⟩
    · exfalso
      obtain ⟨r, hpr, hrk, hr⟩ := mo486288_comp p k hp hpk hkp hk
      have := hmin ⟨hpr, mo486288_prime_mem p hp r hpr hr⟩
      omega
  · rintro ⟨⟨hpk, hk⟩, hmin⟩
    refine ⟨⟨hpk, mo486288_prime_mem p hp k hpk hk⟩, ?_⟩
    rintro j ⟨hpj, hj⟩
    by_cases hjp : j.Prime
    · exact hmin ⟨hpj, hjp⟩
    · obtain ⟨r, hpr, hrj, hr⟩ := mo486288_comp p j hp hpj hjp hj
      have := hmin ⟨hpr, hr⟩
      omega
