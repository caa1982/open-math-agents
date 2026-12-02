import OMAStatements.S_mo_206987

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ estimate score herr hprod hid K hK bound
  apply (div_le_iff₀ hK).mpr
  calc
    1 = ∫ ω, (estimate ω - θ) * score ω ∂μ := hid.symm
    _ ≤ ∫ ω, |estimate ω - θ| * K ∂μ := by
      apply integral_mono_ae hprod (herr.abs.mul_const K)
      filter_upwards [bound] with ω hω
      exact (le_abs_self _).trans ((abs_mul ..).le.trans
        (mul_le_mul_of_nonneg_left hω (abs_nonneg _)))
    _ = _ := integral_mul_const _ _
