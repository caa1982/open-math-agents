import OMAStatements.S_mo_347262
import Mathlib

open OMA.S_mo_347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  constructor
  · rintro ⟨a, b, c⟩
    constructor
    · rintro ⟨hbal, hne, hat⟩
      simp only [OMA.S_mo_347262.Balanced] at hbal
      simp only [generators, Finset.mem_image, Finset.mem_range]
      rcases Nat.lt_or_ge c 2 with hc | hc
      · interval_cases c
        · exfalso
          apply hne
          have : a = 0 ∧ b = 0 := by simp at hbal; omega
          rw [this.1, this.2]; rfl
        · have hb : M - a = b := by omega
          exact ⟨a, by omega, by rw [hb]⟩
      · exfalso
        set P := M * c with hP
        have hP2 : M * 2 ≤ P := Nat.mul_le_mul_left M hc
        have hPm : M * (c - 1) = P - M := by rw [Nat.mul_sub_one]
        have h := hat (min a M, M - min a M, 1) (a - min a M, b - (M - min a M), c - 1)
          (by simp only [OMA.S_mo_347262.Balanced]; omega) (by simp only [OMA.S_mo_347262.Balanced]; rw [hPm]; omega)
          (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
        rcases h with h | h
        · simp [Prod.ext_iff] at h
        · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
          omega
    · intro hx
      simp only [generators, Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi, hx⟩ := hx
      rw [← hx]
      refine ⟨by simp only [OMA.S_mo_347262.Balanced]; omega, by simp [Prod.ext_iff], ?_⟩
      rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv huv
      simp only [OMA.S_mo_347262.Balanced] at hu hv
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv
      rcases Nat.eq_zero_or_pos u3 with h | h
      · left
        rw [h, mul_zero] at hu
        have : u1 = 0 ∧ u2 = 0 := by omega
        rw [this.1, this.2, h]; rfl
      · right
        have hv3 : v3 = 0 := by omega
        rw [hv3, mul_zero] at hv
        have : v1 = 0 ∧ v2 = 0 := by omega
        rw [this.1, this.2, hv3]; rfl
  · unfold generators
    rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), Finset.card_range]
