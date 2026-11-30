import OMAStatements.S_mo_114867
import Mathlib

open OMA.S_mo_114867

theorem OMA.solution : type_of% @OMA.S_mo_114867.main := by
  intro X _ A
  have h := (isPreirreducible_iff_isClosed_union_isClosed (s := A))
  constructor
  · intro hA U V hU hV hAU hAV
    have : IsPreirreducible A := h.2 (fun z₁ z₂ h₁ h₂ h₃ => hA z₁ z₂ h₁ h₂ h₃)
    have k := this U V hU hV hAU hAV
    simpa [Set.inter_assoc] using k
  · intro hA F₁ F₂ h₁ h₂ h₃
    have : IsPreirreducible A := fun U V hU hV hAU hAV => by
      have k := hA U V hU hV hAU hAV
      simpa [Set.inter_assoc] using k
    exact h.1 this F₁ F₂ h₁ h₂ h₃
