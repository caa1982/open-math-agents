import OMAStatements.S_oeis_a301718
import Mathlib

open OMA.S_oeis_a301718
open Filter Topology

lemma per : ∀ n : ℕ, shell (n + 6) = shell (n + 1) + 28
  | 0 => by decide
  | n + 1 => by
    have ih := per n
    have e : shell (n + 7) = shell (n + 6) + shell (n + 2) - shell (n + 1) := rfl
    rw [show n + 1 + 6 = n + 7 by ring, show n + 1 + 1 = n + 2 by ring, e, ih]
    omega

lemma bnd : ∀ n : ℕ, |5 * (shell n : ℤ) - 28 * n| ≤ 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have := ih (m + 1) (by omega)
      rw [per m]
      push_cast at this ⊢
      have e : 5 * ((shell (m + 1) : ℤ) + 28) - 28 * ((m : ℤ) + 6) =
          5 * (shell (m + 1) : ℤ) - 28 * ((m : ℤ) + 1) := by ring
      rw [e]; exact this

theorem OMA.solution : type_of% @OMA.S_oeis_a301718.main := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (5 / 28))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : |5 * (shell n : ℝ) - 28 * n| ≤ 5 := by exact_mod_cast bnd n
  rw [Real.norm_eq_abs]
  have e : (shell n : ℝ) / (28 * (n : ℝ) / 5) - 1 = (5 * (shell n : ℝ) - 28 * n) / (28 * n) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 28 * n), div_le_div_iff₀ (by positivity) hn']
  nlinarith
