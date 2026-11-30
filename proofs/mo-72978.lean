import OMAStatements.S_mo_72978
import Mathlib

open OMA.S_mo_72978
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_72978.main := by
  intro G _ _ _ _ _ _ _ P _ hL hR
  have hf : Measurable (fun p : G × G => p.1⁻¹ * p.2) := measurable_fst.inv.mul measurable_snd
  let κ : Kernel G G :=
    Kernel.map ((Kernel.deterministic id measurable_id) ×ₖ (Kernel.const G P))
      (fun p : G × G => p.1⁻¹ * p.2)
  have hκ : ∀ x, κ x = leftTranslate G P x := by
    intro x
    simp only [κ]
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  refine ⟨fun p => (Kernel.rnDeriv κ (Kernel.const G P) p.1 p.2).toReal,
    fun p => ENNReal.toReal_nonneg, (Kernel.measurable_rnDeriv _ _).ennreal_toReal, fun x => ?_⟩
  have := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := Kernel.const G P) (a := x)
  rw [Kernel.const_apply, hκ x] at this
  filter_upwards [this] with y hy
  simp only [hy]
