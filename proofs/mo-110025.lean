import OMAStatements.S_mo_110025
import Mathlib

open OMA.S_mo_110025

/-- The first unit vector of `c₀`. -/
noncomputable def oma110025Delta : ZeroAtInftyContinuousMap ℕ ℝ where
  toFun n := if n = 0 then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : n ≠ 0 := by omega
    simp [this]

theorem OMA.solution : type_of% @OMA.S_mo_110025.main := by
  refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
  rintro ⟨σ, hσ⟩
  have h := hσ oma110025Delta 0
  have h1 : (LinearIsometryEquiv.neg ℝ (E := ZeroAtInftyContinuousMap ℕ ℝ)) oma110025Delta 0
      = -1 := by
    show -(oma110025Delta 0) = -1
    simp [oma110025Delta]
  rw [h1] at h
  have h2 : oma110025Delta (σ 0) = if σ 0 = 0 then 1 else 0 := rfl
  rw [h2] at h
  split_ifs at h <;> norm_num at h
