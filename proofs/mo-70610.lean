import OMAStatements.S_mo_70610
import Mathlib

open OMA.S_mo_70610

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_70610.main := by
  intro n k hkn ι _ _ H
  have hn : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set A : Fin n → Finset ι := fun j => Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)
    with hA
  have hsum : ∑ j, (A j).card = ∑ i, (Finset.image (H i) Finset.univ).card := by
    simp only [hA, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hle : ∑ i, (Finset.image (H i) Finset.univ).card ≤ ∑ _i : ι, k := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact (Finset.card_image_le).trans (by simp)
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin n)), n * (A j).card ≤ k * Fintype.card ι := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [← Finset.mul_sum, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle ⊢
    calc n * ∑ i, (Finset.image (H i) Finset.univ).card ≤ n * (Fintype.card ι * k) :=
          Nat.mul_le_mul_left _ hle
      _ = n * (k * Fintype.card ι) := by ring
  refine ⟨j, fun C hC => ?_⟩
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hip : ∀ i, ip (bucketVec (H i)) (coord j C) = bucketVec (H i) j * C := by
    intro i
    simp only [ip, coord, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j]
    simp
  have hsub : Finset.univ.filter (fun i => aboveMean H (coord j C) i) ⊆ A j := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, aboveMean, meanIp, hip] at hi
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hni
    have hb : bucketVec (H i) j = -1 := by simp [bucketVec, hni]
    have hge : ∀ i', -C ≤ bucketVec (H i') j * C := by
      intro i'
      unfold bucketVec
      split_ifs <;> linarith
    have hm : -C ≤ (∑ i', bucketVec (H i') j * C) / (Fintype.card ι : ℝ) := by
      rw [le_div_iff₀ hcard]
      have := Finset.sum_le_sum (fun i' (_ : i' ∈ Finset.univ) => hge i')
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    rw [hb] at hi
    linarith
  unfold fracAbove
  rw [div_le_div_iff₀ hcard (by exact_mod_cast hn)]
  have h1 : ((Finset.univ.filter (fun i => aboveMean H (coord j C) i)).card : ℝ) ≤ (A j).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (n : ℝ) * (A j).card ≤ k * Fintype.card ι := by exact_mod_cast hj
  nlinarith
