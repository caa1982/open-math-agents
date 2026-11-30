import OMAStatements.S_mo_336187
import Mathlib

open OMA.S_mo_336187

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M B bracket
  constructor
  · rintro ⟨hs, ha⟩
    have e1 := hs ![1,0] ![0,1]
    have e2 := ha ![1,0] ![0,1] ![1,0]
    have e3 := ha ![1,0] ![0,1] ![0,1]
    simp [B, bracket] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (e1 + e2) / 2
    · linear_combination (e2 - e1) / 2
    · linear_combination e3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩
    · simp only [B, h1, h2, h3]; ring
    · simp [B, bracket, h1, h2, h3]
