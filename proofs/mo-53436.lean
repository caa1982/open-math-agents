import OMAStatements.S_mo_53436
import Mathlib

open OMA.S_mo_53436

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_53436.main := by
  intro a b σ A B α hα ha hb ha0 hb0 hA hB hAl hBl hd0
  obtain ⟨d, hd, hhits⟩ := hd0
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨(1/2) * (1/2) ^ α / d, 2, by positivity, by norm_num, ?_⟩
  have hev1 : ∀ᶠ L : ℝ in atTop, (A L : ℝ) ≤ 2 * L ^ α := by
    have := hAl.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
    filter_upwards [this, eventually_gt_atTop 0] with L hL hL0
    have hp : 0 < L ^ α := Real.rpow_pos_of_pos hL0 α
    rw [div_lt_iff₀ hp] at hL
    linarith
  have htend2 : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
  have hA2 := (hAl.comp htend2).eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
  have hB2 := (hBl.comp htend2).eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
  filter_upwards [hev1, hA2, hB2, eventually_gt_atTop 0] with L h1 h2 h3 hL0
  simp only [Function.comp] at h2 h3
  have hp2 : 0 < (L / 2) ^ α := Real.rpow_pos_of_pos (by linarith) α
  rw [lt_div_iff₀ hp2] at h2 h3
  have hupper : sumCount a b σ A L ≤ A L := by
    unfold sumCount
    calc _ ≤ ((Finset.range (A L)).filter (fun i => a i + b (σ i) < L)).card := Finset.card_image_le
      _ ≤ (Finset.range (A L)).card := Finset.card_filter_le _ _
      _ = A L := Finset.card_range _
  have hupper' : (sumCount a b σ A L : ℝ) ≤ A L := by exact_mod_cast hupper
  refine ⟨?_, by linarith⟩
  set n := min (A (L / 2)) (B (L / 2)) with hn
  have hnge : (1/2) * (L / 2) ^ α ≤ (n : ℝ) := by
    rcases min_choice (A (L / 2)) (B (L / 2)) with h | h <;> rw [hn, h] <;> linarith
  have hrw : (L / 2) ^ α = (1/2) ^ α * L ^ α := by
    rw [div_eq_mul_inv, Real.mul_rpow hL0.le (by norm_num), one_div, mul_comm]
  have key : (hits σ n).card ≤ sumCount a b σ A L := by
    unfold sumCount
    have hsub : (hits σ n).image (fun i => a i + b (σ i)) ⊆
        ((Finset.range (A L)).filter (fun i => a i + b (σ i) < L)).image
          (fun i => a i + b (σ i)) := by
      apply Finset.image_subset_image
      intro i hi
      simp only [hits, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hin, hfix⟩ := hi
      have hiA : i < A (L / 2) := lt_of_lt_of_le hin (min_le_left _ _)
      have hiB : i < B (L / 2) := lt_of_lt_of_le hin (min_le_right _ _)
      have h1' := (hA (L / 2) i).2 hiA
      have h2' := (hB (L / 2) i).2 hiB
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨(hA L i).1 (by linarith), ?_⟩
      rw [hfix]
      linarith
    calc (hits σ n).card = ((hits σ n).image (fun i => a i + b (σ i))).card := by
          rw [Finset.card_image_of_injOn]
          intro i hi j hj hij
          have hi' := Finset.mem_coe.1 hi
          have hj' := Finset.mem_coe.1 hj
          simp only [hits, Finset.mem_filter] at hi' hj'
          simp only [hi'.2, hj'.2] at hij
          exact (ha.add hb).injective hij
      _ ≤ _ := Finset.card_le_card hsub
  have hh : (n : ℝ) ≤ d * (hits σ n).card := by exact_mod_cast hhits n
  have hk : ((hits σ n).card : ℝ) ≤ sumCount a b σ A L := by exact_mod_cast key
  have hk2 : (d : ℝ) * (hits σ n).card ≤ d * sumCount a b σ A L :=
    mul_le_mul_of_nonneg_left hk hdpos.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
  have : (1/2) * (1/2) ^ α * L ^ α = (1/2) * (L / 2) ^ α := by rw [hrw]; ring
  rw [this]
  linarith
