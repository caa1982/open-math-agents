import OMAStatements.S_mo_458817
import Mathlib

open OMA.S_mo_458817

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have h0 : F 0 = 1 := by simp [F]
  have h1 : ∀ t, t ≠ 0 → F t = 0 := fun t ht => by simp [F, ht]
  refine ⟨h0, fun hc => ?_⟩
  have hc' := hc.tendsto
  rw [h0] at hc'
  have hev : F =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => 0 :=
    eventually_nhdsWithin_of_forall fun t ht => h1 t ht
  have := (hc'.mono_left nhdsWithin_le_nhds).congr' hev
  have hne : (nhdsWithin (0 : ℝ) {0}ᶜ).NeBot := by
    simpa using (inferInstance : (nhdsWithin (0 : ℝ) {0}ᶜ).NeBot)
  exact one_ne_zero (tendsto_nhds_unique this tendsto_const_nhds)
