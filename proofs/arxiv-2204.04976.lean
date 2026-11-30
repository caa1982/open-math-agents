import OMAStatements.S_arxiv_2204_04976
import Mathlib

open OMA.S_arxiv_2204_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976.main := by
  intro c m₁ m₂ a₁ a₂ hc h1 h2 hco1 hco2 hle h
  have par : Even (m₁ + m₂) := by
    have hz := congrArg (fun z : ℤ => Even z) h
    simp only [Int.even_sub, Int.even_mul, Int.even_coe_nat] at hz
    have e2 : Even (2 : ℤ) := even_two
    rcases Nat.even_or_odd m₁ with hm1 | hm1 <;> rcases Nat.even_or_odd m₂ with hm2 | hm2
    · exact hm1.add hm2
    · exfalso
      have ha1 : ¬ Even a₁ := fun ha => Nat.not_coprime_of_dvd_of_dvd (by norm_num)
        (even_iff_two_dvd.mp hm1) (even_iff_two_dvd.mp ha) hco1
      simp_all [Nat.not_even_iff_odd]
      exact (Nat.not_even_iff_odd.mpr hm2) hz
    · exfalso
      have ha2 : ¬ Even a₂ := fun ha => Nat.not_coprime_of_dvd_of_dvd (by norm_num)
        (even_iff_two_dvd.mp hm2) (even_iff_two_dvd.mp ha) hco2
      simp_all [Nat.not_even_iff_odd]
      exact (Nat.not_even_iff_odd.mpr hm1) hz
    · exact hm1.add_odd hm2
  refine ⟨par, ?_, ?_, ?_⟩
  · rintro rfl rfl
    rcases h1 with ⟨_, rfl⟩ | ⟨h, _⟩ <;> rcases h2 with ⟨_, rfl⟩ | ⟨h', _⟩ <;> push_cast at h <;> omega
  · rintro rfl hm2
    rcases h1 with ⟨_, rfl⟩ | ⟨h, _⟩
    · rcases h2 with ⟨h, _⟩ | ⟨_, ha2, ha2'⟩
      · omega
      · have hc2 : c = 2 := by
          rcases Nat.lt_or_ge c 3 with hc3 | hc3
          · interval_cases c
            · push_cast at h; omega
            · rfl
          · exfalso
            have : (3 : ℤ) * m₂ ≤ c * m₂ := by exact_mod_cast Nat.mul_le_mul_right m₂ hc3
            push_cast at h; nlinarith
        subst hc2
        refine ⟨rfl, ?_⟩
        have ha : a₂ + 2 = m₂ := by push_cast at h; omega
        rcases Nat.even_or_odd m₂ with ⟨k, hk⟩ | ⟨k, hk⟩
        · exfalso
          have : Even a₂ := ⟨k - 1, by omega⟩
          exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) (even_iff_two_dvd.mp ⟨k, hk⟩)
            (even_iff_two_dvd.mp this) hco2
        · exact ⟨k, by omega, hk, by omega⟩
    · omega
  · intro hm1
    rcases h1 with ⟨h, _⟩ | ⟨_, ha1, ha1'⟩
    · omega
    rcases h2 with ⟨h', _⟩ | ⟨_, ha2, ha2'⟩
    · omega
    rcases Nat.lt_or_ge c 2 with hc2 | hc2
    · omega
    · exfalso
      have h3 : (2 : ℤ) * m₁ * m₂ ≤ c * m₁ * m₂ := by
        have := Nat.mul_le_mul_right (m₁ * m₂) hc2
        push_cast; nlinarith [this]
      have i1 : (a₁ : ℤ) + 1 ≤ m₁ := by exact_mod_cast ha1'
      have i2 : (a₂ : ℤ) + 1 ≤ m₂ := by exact_mod_cast ha2'
      have p1 : (0:ℤ) ≤ m₁ := by positivity
      have p2 : (0:ℤ) ≤ m₂ := by positivity
      have q1 : (2:ℤ) ≤ m₁ := by exact_mod_cast hm1
      have q2 : (2:ℤ) ≤ m₂ := by exact_mod_cast (le_trans hm1 hle)
      nlinarith [mul_le_mul_of_nonneg_left i2 p1, mul_le_mul_of_nonneg_left i1 p2]
