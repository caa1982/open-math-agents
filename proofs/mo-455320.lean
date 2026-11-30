import OMAStatements.S_mo_455320
import Mathlib

open OMA.S_mo_455320

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_455320.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ A B R hR
    have hs : Function.Surjective (unitPull R) := (epi_iff_surjective _).1 hR
    constructor
    intro C f g hfg
    change (fun a => R a >>= f) = (fun a => R a >>= g) at hfg
    funext b
    have hb : b ∈ Set.range (unitPull R) := hs b
    rw [unitPull, Types.range_pullbackSnd] at hb
    obtain ⟨a, ha⟩ := hb
    have h1 := congrFun hfg a
    have ha' : R a = pure b := ha
    calc f b = (pure b >>= f : T _) := (LawfulMonad.pure_bind (m := T) b f).symm
      _ = R a >>= f := by rw [ha']; rfl
      _ = R a >>= g := h1
      _ = (pure b >>= g : T _) := by rw [ha']; rfl
      _ = g b := LawfulMonad.pure_bind (m := T) b g
  · refine ⟨Unit, Unit, fun _ => [(), ()], ?_, ?_⟩
    · constructor
      intro C f g hfg
      change (fun a => [(), ()] >>= f) = (fun a => [(), ()] >>= g) at hfg
      funext u
      have h1 := congrFun hfg ()
      have key : ∀ (D : Type) (f g : Unit → List D),
          ([(), ()] >>= f) = ([(), ()] >>= g) → f () = g () := by
        intro D f g h
        have h2 : f () ++ f () = g () ++ g () := by simpa using h
        have hl : (f ()).length = (g ()).length := by
          have := congrArg List.length h2
          simp only [List.length_append] at this
          omega
        exact (List.append_inj h2 hl).1
      exact key C f g h1
    · rw [epi_iff_surjective]
      intro hs
      have hb : () ∈ Set.range (unitPull (fun _ : Unit => [(), ()])) := hs ()
      rw [unitPull, Types.range_pullbackSnd] at hb
      obtain ⟨a, ha⟩ := hb
      simp at ha
