import OMAStatements.S_mo_488521
import Mathlib

open OMA.S_mo_488521
open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_488521.main := by
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · show ConnectedSpace (PrimeSpectrum (Polynomial ℂ))
    infer_instance
  · intro h
    have h1 : (Polynomial.X : Polynomial ℂ) ∈ (point 0).asIdeal := by
      simp [point, RingHom.mem_ker]
    rw [h] at h1
    simp [point, RingHom.mem_ker] at h1
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := Polynomial ℂ) (point 0)).mpr
      (RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩))
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := Polynomial ℂ) (point 1)).mpr
      (RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩))
  · rintro ⟨U, p, -, hU, u₀, u₁, -, -, t, ht, h0, h1⟩
    have hval : ∀ x : U, U.Γevaluation x t = 0 ∨ U.Γevaluation x t = 1 := by
      intro x
      have e : (U.Γevaluation x t) ^ 2 = U.Γevaluation x t := by rw [← map_pow, ht]
      have : U.Γevaluation x t * (U.Γevaluation x t - 1) = 0 := by
        rw [mul_sub, mul_one, ← pow_two, e, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hcompl : ((U.basicOpen t : Set U))ᶜ = (U.basicOpen (1 - t) : Set U) := by
      ext x
      simp only [Set.mem_compl_iff, SetLike.mem_coe]
      rw [← U.evaluation_ne_zero_iff_mem_basicOpen x (show x ∈ (⊤ : U.Opens) from trivial),
        ← U.evaluation_ne_zero_iff_mem_basicOpen x (show x ∈ (⊤ : U.Opens) from trivial), not_not]
      change U.Γevaluation x t = 0 ↔ U.Γevaluation x (1 - t) ≠ 0
      rw [map_sub, map_one]
      rcases hval x with h | h <;> simp [h]
    have hA : IsClopen (U.basicOpen t : Set U) :=
      ⟨isOpen_compl_iff.mp (hcompl ▸ (U.basicOpen (1 - t)).isOpen), (U.basicOpen t).isOpen⟩
    have m1 : u₁ ∈ (U.basicOpen t : Set U) := by
      rw [SetLike.mem_coe, ← U.evaluation_ne_zero_iff_mem_basicOpen u₁ (show u₁ ∈ (⊤ : U.Opens) from trivial)]
      change U.Γevaluation u₁ t ≠ 0
      rw [h1]; exact one_ne_zero
    have m0 : u₀ ∉ (U.basicOpen t : Set U) := by
      rw [SetLike.mem_coe, ← U.evaluation_ne_zero_iff_mem_basicOpen u₀ (show u₀ ∈ (⊤ : U.Opens) from trivial), not_not]
      exact h0
    rcases isClopen_iff.mp hA with h | h
    · rw [h] at m1; exact m1
    · rw [h] at m0; exact m0 (Set.mem_univ _)
