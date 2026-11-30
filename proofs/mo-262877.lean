import OMAStatements.S_mo_262877
import Mathlib

open OMA.S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  have smem : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := by
    intro c x hx
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  set D := T - star T with hD
  have hDa : ∀ a ∈ 𝒜, D * a ∈ K := fun a ha => (hT a ha).2.2
  have haD : ∀ a ∈ 𝒜, a * D ∈ K := by
    intro a ha
    have h1 := hK _ (hDa (star a) (h𝒜 a ha))
    rw [star_mul, star_star, hD, star_sub, star_star] at h1
    have : a * D = -(a * (star T - T)) := by rw [hD]; noncomm_ring
    rw [this]
    exact K.neg_mem h1
  have hF : (1 / 2 : ℂ) • (T + star T) = T - (1 / 2 : ℂ) • D := by
    rw [hD]; module
  have hstarF : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    rw [hF]
    refine ⟨?_, ?_, ?_⟩
    · have e : (T - (1 / 2 : ℂ) • D) * a - ε a • (a * (T - (1 / 2 : ℂ) • D)) =
          (T * a - ε a • (a * T)) - (1 / 2 : ℂ) • (D * a) + (ε a * (1 / 2 : ℂ)) • (a * D) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
        module
      rw [e]
      exact K.add_mem (K.sub_mem h1 (smem _ _ h3)) (smem _ _ (haD a ha))
    · have e : ((T - (1 / 2 : ℂ) • D) * (T - (1 / 2 : ℂ) • D) - 1) * a =
          (T * T - 1) * a - (1 / 2 : ℂ) • (T * (D * a))
            - (1 / 2 : ℂ) • (D * (T * a - ε a • (a * T)))
            - ((1 / 2 : ℂ) * ε a) • ((D * a) * T) + (1 / 4 : ℂ) • (D * (D * a)) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
        module
      rw [e]
      refine K.add_mem (K.sub_mem (K.sub_mem (K.sub_mem h2 (smem _ _ (K.mul_mem_left _ _ h3)))
        (smem _ _ (K.mul_mem_left _ _ h1))) (smem _ _ (K.mul_mem_right _ _ h3)))
        (smem _ _ (K.mul_mem_left _ _ h3))
    · rw [← hF, hstarF, sub_self, zero_mul]
      exact K.zero_mem
  · intro a ha
    have e : (T - (1 / 2 : ℂ) • (T + star T)) * a = (1 / 2 : ℂ) • (D * a) := by
      rw [hD, show T - (1 / 2 : ℂ) • (T + star T) = (1 / 2 : ℂ) • (T - star T) by module,
        smul_mul_assoc]
    rw [e]
    exact smem _ _ (hDa a ha)
  · intro γ hγ hsγ hγT
    have hs : γ * star T * γ = -star T := by
      have := congrArg star hγT
      rw [star_mul, star_mul, hsγ, star_neg] at this
      rw [← this, mul_assoc]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hγT, hs]
    module
