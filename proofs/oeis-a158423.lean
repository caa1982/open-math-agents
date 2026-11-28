import OMAStatements.S_oeis_a158423
import Mathlib

open OMA.S_oeis_a158423
open Equiv

def rc {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) := (Fin.revPerm.trans π).trans Fin.revPerm

theorem rc_apply {n : ℕ} (π : Perm (Fin n)) (i : Fin n) : rc π i = Fin.rev (π (Fin.rev i)) := rfl

theorem contains_rc {n k : ℕ} (π : Perm (Fin n)) (σ : Perm (Fin k)) (h : Contains π σ) :
    Contains (rc π) (rc σ) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨OrderEmbedding.ofStrictMono (fun i => Fin.rev (f (Fin.rev i))) ?_, ?_⟩
  · intro i j hij
    simp only [Fin.rev_lt_rev]
    exact f.strictMono (Fin.rev_lt_rev.mpr hij)
  · intro i j
    show Fin.rev (π (Fin.rev (Fin.rev (f (Fin.rev i))))) <
        Fin.rev (π (Fin.rev (Fin.rev (f (Fin.rev j))))) ↔ Fin.rev (σ (Fin.rev i)) < Fin.rev (σ (Fin.rev j))
    simp only [Fin.rev_rev, Fin.rev_lt_rev]
    exact hf (Fin.rev j) (Fin.rev i)

theorem contains_inv {n k : ℕ} (π : Perm (Fin n)) (σ : Perm (Fin k)) (h : Contains π σ) :
    Contains π⁻¹ σ⁻¹ := by
  obtain ⟨f, hf⟩ := h
  have hsm : StrictMono (fun i => π (f (σ⁻¹ i))) := by
    intro i j hij
    show π (f (σ⁻¹ i)) < π (f (σ⁻¹ j))
    rw [hf]
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
      mul_inv_cancel, Equiv.Perm.one_apply]
    exact hij
  refine ⟨OrderEmbedding.ofStrictMono (fun i => π (f (σ⁻¹ i))) hsm, ?_⟩
  intro i j
  show π⁻¹ (π (f (σ⁻¹ i))) < π⁻¹ (π (f (σ⁻¹ j))) ↔ σ⁻¹ i < σ⁻¹ j
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
    inv_mul_cancel, Equiv.Perm.one_apply]
  exact f.lt_iff_lt

def Φ {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) := rc π⁻¹

theorem ΦΦ {n : ℕ} (π : Perm (Fin n)) : Φ (Φ π) = π := by
  ext i
  simp only [Φ, rc]
  rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def]
  simp

theorem Φp1 : Φ pat23145 = pat12453 := by decide

theorem Φp2 : Φ pat12453 = pat23145 := by decide

theorem cΦ {n k : ℕ} (π : Perm (Fin n)) (σ : Perm (Fin k)) (h : Contains π σ) :
    Contains (Φ π) (Φ σ) := contains_rc _ _ (contains_inv _ _ h)

theorem OMA.solution : type_of% @OMA.S_oeis_a158423.main := by
  intro n _
  classical
  have hab : a n = (Finset.univ.filter fun π : Perm (Fin n) => Contains π pat12453).card := by
    unfold a
    convert Finset.card_nbij' (s := Finset.univ.filter fun π : Perm (Fin n) => Contains π pat23145)
      (t := Finset.univ.filter fun π : Perm (Fin n) => Contains π pat12453) Φ Φ ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
      rw [← Φp1]; exact cΦ _ _ hπ
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
      rw [← Φp2]; exact cΦ _ _ hπ
    · intro π _; exact ΦΦ π
    · intro π _; exact ΦΦ π
  rw [hab]
  unfold b
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
