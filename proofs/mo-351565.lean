import OMAStatements.S_mo_351565
import Mathlib

open OMA.S_mo_351565
open MeasureTheory Set
open scoped ENNReal

/-!
False. Counterexample with `T = 1`: let `U` be the union over all rationals `q` of the open
intervals of radius `r q = 2 ^ (-encode q) / 8` around `q`. It is open and dense with measure at
most `1/2`, so `D = (0, 1] \ U` has positive measure. Let `f` be the indicator of the complement
of `U` (measurable). At every `t ∈ D` the property fails for `ε = 1/2`: any left interval
`(t - δ, t]` contains a rational `q < t`, and a nondegenerate interval just below `q` lies in `U`
and in `[0, 1]`, where `f = 0` while `f t = 1`; such an interval is not null. So the exceptional
set `A` would have to contain `D`, which is not null.
-/

namespace OMA.S_mo_351565

noncomputable def rad (q : ℚ) : ℝ := (1 / 8) * (1 / 2) ^ (Encodable.encode q)

lemma rad_pos (q : ℚ) : 0 < rad q := by unfold rad; positivity

noncomputable def bigU : Set ℝ := ⋃ q : ℚ, Ioo ((q : ℝ) - rad q) ((q : ℝ) + rad q)

lemma bigU_open : IsOpen bigU := isOpen_iUnion fun _ => isOpen_Ioo

lemma bigU_vol : volume bigU ≤ ENNReal.ofReal (1 / 2) := by
  calc volume bigU ≤ ∑' q : ℚ, volume (Ioo ((q : ℝ) - rad q) ((q : ℝ) + rad q)) :=
        measure_iUnion_le _
    _ = ∑' q : ℚ, (fun n : ℕ => ENNReal.ofReal (1 / 4) * (2⁻¹ : ℝ≥0∞) ^ n)
          (Encodable.encode q) := by
        refine tsum_congr fun q => ?_
        rw [Real.volume_Ioo]
        simp only [rad]
        rw [show (q : ℝ) + 1 / 8 * (1 / 2) ^ Encodable.encode q -
            ((q : ℝ) - 1 / 8 * (1 / 2) ^ Encodable.encode q) =
            1 / 4 * (1 / 2) ^ Encodable.encode q by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
        congr 2
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 / 4) * (2⁻¹ : ℝ≥0∞) ^ n :=
        ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective _
    _ = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

end OMA.S_mo_351565

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351565.main) := by
  intro h
  have hmeas : Measurable ((bigUᶜ).indicator fun _ : ℝ => (1 : ℝ)) :=
    measurable_const.indicator bigU_open.measurableSet.compl
  obtain ⟨A, hA0, hA⟩ := h 1 one_pos _ hmeas
  set D : Set ℝ := Ioc 0 1 \ bigU with hD
  have hDA : D ⊆ A ∩ Icc 0 1 := by
    intro t ht
    refine ⟨?_, Ioc_subset_Icc_self ht.1⟩
    by_contra htA
    obtain ⟨δ, hδ, N, hN, hs⟩ := hA t (Ioc_subset_Icc_self ht.1) htA (1 / 2) (by norm_num)
    have ha : max (t - δ) 0 < t := max_lt (by linarith) ht.1.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
    set lo := max (max (t - δ) 0) ((q : ℝ) - rad q) with hlo
    have hlo_lt : lo < q := max_lt hq1 (by linarith [rad_pos q])
    have hsub : Ioo lo (q : ℝ) ⊆ N ∩ Icc 0 1 := by
      intro s hs'
      have h1 : max (t - δ) 0 < s := lt_of_le_of_lt (le_max_left _ _) hs'.1
      have h2 : (q : ℝ) - rad q < s := lt_of_le_of_lt (le_max_right _ _) hs'.1
      have hs0 : 0 < s := lt_of_le_of_lt (le_max_right _ _) h1
      have hsd : t - δ < s := lt_of_le_of_lt (le_max_left _ _) h1
      have hst : s < t := hs'.2.trans hq2
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, by linarith [ht.1.2]⟩
      refine ⟨?_, hsI⟩
      by_contra hsN
      have key := hs s hsI hsd hst.le hsN
      have hsU : s ∈ bigU := mem_iUnion.2 ⟨q, h2, by linarith [rad_pos q, hs'.2]⟩
      rw [indicator_of_mem (show t ∈ bigUᶜ from ht.2), indicator_of_notMem (by simpa using hsU)] at key
      norm_num at key
    have hvol := measure_mono (μ := volume) hsub
    rw [hN, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol
    linarith
  have hD0 : volume D = 0 := le_antisymm ((measure_mono hDA).trans hA0.le) bot_le
  have hlow : volume (Ioc (0 : ℝ) 1) - volume bigU ≤ volume D := le_measure_sdiff
  rw [hD0, Real.volume_Ioc, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at hlow
  have := hlow.trans bigU_vol
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
