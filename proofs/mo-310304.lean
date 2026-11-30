import OMAStatements.S_mo_310304
import Mathlib

open OMA.S_mo_310304

theorem OMA.solution : type_of% @OMA.S_mo_310304.main := by
  intro Ω _ μ K f hf h0; haveI : Fact ((1:ENNReal) ≤ 2) := ⟨by norm_num⟩; exact ⟨fun u hu => hf.comp_memLp h0 hu, hf.lipschitzWith_compLp h0⟩
