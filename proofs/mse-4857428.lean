import OMAStatements.S_mse_4857428
import Mathlib

open OMA.S_mse_4857428
open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mse_4857428.main := by
  intro z θ hz hw w
  have h := (Complex.GammaSeq_tendsto_Gamma w).div (Complex.GammaSeq_tendsto_Gamma z)
    (Complex.Gamma_ne_zero hz)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpz : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ h => hz j (by linear_combination h)
  have hpw : (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ h => hw j (by linear_combination h)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnz : (n : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _
  have hf : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [Pi.div_apply]
  unfold Complex.GammaSeq
  field_simp
