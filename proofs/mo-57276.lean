import OMAStatements.S_mo_57276
import Mathlib

open OMA.S_mo_57276

namespace OMA.S14H

open OMA.S_mo_57276 Equiv

theorem emb_zero {n : ℕ} (τ : Perm (Fin n)) : emb τ 0 = 0 := by
  simp [emb, Equiv.Perm.decomposeFin_symm_apply_zero]

theorem emb_succ {n : ℕ} (τ : Perm (Fin n)) (y : Fin n) : emb τ y.succ = (τ y).succ := by
  simp [emb, Equiv.Perm.decomposeFin_symm_apply_succ]

theorem rep_emb {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    rep p * emb τ = Equiv.Perm.decomposeFin.symm (p, τ) := by
  ext x
  induction x using Fin.cases with
  | zero => simp [rep, emb_zero, Equiv.Perm.decomposeFin_symm_apply_zero]
  | succ y => simp [rep, emb_succ, Equiv.Perm.decomposeFin_symm_apply_succ]

theorem emb_mul {n : ℕ} (a b : Perm (Fin n)) : emb (a * b) = emb a * emb b := by
  ext x
  induction x using Fin.cases with
  | zero => simp [emb_zero]
  | succ y => simp [emb_succ]

theorem emb_one {n : ℕ} : emb (1 : Perm (Fin n)) = 1 := by
  ext x
  induction x using Fin.cases with
  | zero => simp [emb_zero]
  | succ y => simp [emb_succ]

theorem emb_inv {n : ℕ} (a : Perm (Fin n)) : emb a⁻¹ = (emb a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← emb_mul, inv_mul_cancel, emb_one]

theorem part2 (n : ℕ) (g h : Perm (Fin (n + 1)) → ℂ) (k : Fin (n + 1)) (τ : Perm (Fin n)) :
    slice (conv g h) k τ = ∑ j : Fin (n + 1), conv (biSlice g k j) (slice h j) τ := by
  set π := rep k * emb τ with hπ
  show ∑ ρ : Perm (Fin (n + 1)), g ρ * h (ρ⁻¹ * π) = _
  let e1 : Perm (Fin (n + 1)) ≃ Perm (Fin (n + 1)) := (Equiv.inv _).trans (Equiv.mulLeft π)
  rw [← e1.sum_comp]
  have he1 : ∀ x, e1 x = π * x⁻¹ := fun x => rfl
  simp_rw [he1]
  rw [← (Equiv.Perm.decomposeFin (n := n)).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  unfold conv biSlice slice
  let e2 : Perm (Fin n) ≃ Perm (Fin n) := (Equiv.inv _).trans (Equiv.mulLeft τ)
  rw [← e2.sum_comp (fun σ => g (rep k * emb σ * (rep j)⁻¹) * h (rep j * emb (σ⁻¹ * τ)))]
  apply Finset.sum_congr rfl
  intro σ _
  have he2 : e2 σ = τ * σ⁻¹ := rfl
  rw [he2, ← rep_emb]
  congr 2 <;> simp only [hπ, emb_mul, emb_inv, mul_inv_rev, inv_inv] <;> group

theorem fourier_conv {n d : ℕ} (r : Perm (Fin n) →* Matrix (Fin d) (Fin d) ℂ)
    (a b : Perm (Fin n) → ℂ) : OMA.S_mo_57276.fourier r (conv a b) = OMA.S_mo_57276.fourier r a * OMA.S_mo_57276.fourier r b := by
  unfold OMA.S_mo_57276.fourier conv
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  let e : Perm (Fin n) ≃ Perm (Fin n) := Equiv.mulLeft ρ
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  have : e σ = ρ * σ := rfl
  rw [this, ← mul_assoc, inv_mul_cancel, one_mul, map_mul, smul_mul_smul, mul_smul]

end OMA.S14H

open OMA.S14H in
theorem OMA.solution : type_of% @OMA.S_mo_57276.main := by
  refine ⟨?_, part2, ?_⟩
  · intro n π
    refine ⟨Equiv.Perm.decomposeFin π, ?_, ?_⟩
    · simp only [rep_emb]
      simp
    · intro pt hpt
      simp only [rep_emb] at hpt
      rw [← hpt]
      simp
  · intro n d r g h k
    have : slice (conv g h) k = ∑ j : Fin (n + 1), conv (biSlice g k j) (slice h j) := by
      funext τ
      rw [part2, Finset.sum_apply]
    rw [this]
    unfold OMA.S_mo_57276.fourier
    simp_rw [Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact fourier_conv r _ _
