import OMAStatements.S_mo_79854
import Mathlib

open OMA.S_mo_79854
open MeasureTheory Filter
open scoped Topology

namespace HV22M79854

lemma entry_bd {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ c) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ (k + 1)) i j ∧ (M ^ (k + 1)) i j ≤ (N : ℝ) ^ k * c ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro i j; simp only [zero_add, pow_one, pow_zero, one_mul]; exact ⟨h0 i j, h1 i j⟩
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l).1 (h0 l j))
    · calc ∑ l, (M ^ (k + 1)) i l * M l j ≤ ∑ _l : Fin N, (N : ℝ) ^ k * c ^ (k + 1) * c :=
            Finset.sum_le_sum (fun l _ => mul_le_mul (ih i l).2 (h1 l j) (h0 l j) (by positivity))
        _ = (N : ℝ) ^ (k + 1) * c ^ (k + 1 + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma tr_bd {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a b : X, dist a b ≤ D) (n p : ℕ) :
    0 ≤ ((scaled x (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ) ∧
      ((scaled x (n + 1)) ^ (p + 1)).trace / (n + 1 : ℕ) ≤ D ^ (p + 1) / (n + 1 : ℕ) := by
  set N := n + 1 with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have h0 : ∀ i j, 0 ≤ scaled x N i j := fun i j => div_nonneg dist_nonneg hNpos.le
  have h1 : ∀ i j, scaled x N i j ≤ D / N := fun i j =>
    div_le_div_of_nonneg_right (diam _ _) hNpos.le
  have hb := entry_bd (scaled x N) (D / N) (div_nonneg hD hNpos.le) h0 h1 p
  have tl : 0 ≤ ((scaled x N) ^ (p + 1)).trace :=
    Finset.sum_nonneg (fun i _ => (hb i i).1)
  have tu : ((scaled x N) ^ (p + 1)).trace ≤ D ^ (p + 1) := by
    calc ((scaled x N) ^ (p + 1)).trace
        ≤ ∑ _i : Fin N, (N : ℝ) ^ p * (D / N) ^ (p + 1) :=
          Finset.sum_le_sum (fun i _ => (hb i i).2)
      _ = D ^ (p + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [div_pow, ← mul_assoc, ← pow_succ', mul_div_cancel₀ _ (pow_ne_zero _ hNpos.ne')]
  exact ⟨div_nonneg tl hNpos.le, div_le_div_of_nonneg_right tu hNpos.le⟩

end HV22M79854

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p hint
  have hlim : Tendsto (fun n : ℕ => D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (D ^ (p + 1))).comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    exact integral_nonneg (fun ω => (HV22M79854.tr_bd (sample ω) hD diam n p).1)
  · intro n
    have h := integral_mono (hint n) (integrable_const (D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)))
      (fun ω => (HV22M79854.tr_bd (sample ω) hD diam n p).2)
    simpa using h
