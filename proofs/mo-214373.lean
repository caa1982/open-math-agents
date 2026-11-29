import OMAStatements.S_mo_214373
import Mathlib

open OMA.S_mo_214373

theorem OMA.solution : type_of% @OMA.S_mo_214373.main := by
  intro n
  let e : Fin (2 ^ n) ≃ (Fin n → Fin 2) := finFunctionFinEquiv.symm
  let c : Fin 2 → ZMod 3 := fun b => ((b : ℕ) : ZMod 3)
  have key : ∀ a b d : Fin 2, c a + c a = c b + c d → b = a ∧ d = a := by decide
  have cinj : Function.Injective c := by decide
  refine ⟨fun i m => c (e i m), ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    funext m
    exact cinj (congrFun h m)
  · intro i m
    have : ∀ a : Fin 2, c a = 0 ∨ c a = 1 := by decide
    exact this _
  · intro i j k hne h
    apply hne
    have hb : ∀ m, e j m = e i m ∧ e k m = e i m := fun m => key _ _ _ (congrFun h m)
    have h1 : j = i := e.injective (funext fun m => (hb m).1)
    have h2 : k = i := e.injective (funext fun m => (hb m).2)
    exact ⟨h1.symm, h1.trans h2.symm⟩
