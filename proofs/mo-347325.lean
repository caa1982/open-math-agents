import OMAStatements.S_mo_347325
import Mathlib

open OMA.S_mo_347325
open scoped ENNReal

def hvR : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
def hvS : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

lemma hv_energyR (a : ℝ) : energy hvR ![a, 0] = a ^ 2 := by
  simp [energy, weight, hvR, Fin.sum_univ_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_347325.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ E hE
    refine ⟨ENNReal.iSup_eq_zero, ?_⟩
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have : (⨆ g, E g) = 0 := ENNReal.iSup_eq_zero.mpr hc
      rw [this] at h
      exact ENNReal.zero_ne_top h
    · rintro ⟨g, hg⟩
      have hn : ∀ n : ℕ, (n : ℝ≥0∞) * E g ≤ ⨆ g, E g := by
        intro n
        have h1 : (n : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; simp
          · have : (1 : ℝ) ≤ n := by exact_mod_cast h
            nlinarith
        calc (n : ℝ≥0∞) * E g ≤ ENNReal.ofReal ((n : ℝ) ^ 2) * E g := by gcongr
          _ = E ((n : ℝ) • g) := (hE (n : ℝ) g).symm
          _ ≤ ⨆ g, E g := le_iSup E _
      have h2 : (⨆ n : ℕ, (n : ℝ≥0∞) * E g) ≤ ⨆ g, E g := iSup_le hn
      rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hg] at h2
      exact top_le_iff.mp h2
  · refine ⟨hvR, hvS, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x y => by fin_cases x <;> fin_cases y <;> simp [hvR], fun x => ?_⟩
      fin_cases x <;> simp [hvR, Fin.sum_univ_two]
    · refine ⟨fun x y => by fin_cases x <;> fin_cases y <;> simp [hvS], fun x => ?_⟩
      fin_cases x <;> simp [hvS, Fin.sum_univ_two]
    · simp [total, weight, hvR, Fin.sum_univ_two]; norm_num
    · simp [total, weight, hvS, Fin.sum_univ_two]; norm_num
    · apply ENNReal.eq_top_of_forall_nnreal_le
      intro q
      have hq : (0 : ℝ) ≤ q := q.2
      calc (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal (energy hvR ![(q : ℝ) + 1, 0]) := by
          rw [hv_energyR]
          apply ENNReal.ofReal_le_ofReal
          nlinarith
        _ ≤ eta hvR := le_iSup (fun g => ENNReal.ofReal (energy hvR g)) _
    · simp [eta, energy, weight, hvS, Fin.sum_univ_two]
