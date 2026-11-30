import OMAStatements.S_mo_360516
import Mathlib

open OMA.S_mo_360516

theorem OMA.solution : type_of% @OMA.S_mo_360516.main := by
  intro F _ _ n A B
  classical
  have : Fintype F := Fintype.ofFinite F
  set M := A * B with hM
  set E := Module.End.eigenspace (Matrix.toLin' M) 1 with hE
  have hmem : ∀ v : Fin n → F, v ∈ E ↔ Matrix.mulVec M v = v := by
    intro v
    rw [hE, Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply]
  let e : {C : Matrix (Fin n) (Fin n) F // M * C = C} ≃ (Fin n → E) :=
    { toFun := fun C j => ⟨fun i => C.1 i j, by
        rw [hmem]
        funext i
        have := congrFun (congrFun C.2 i) j
        rw [Matrix.mul_apply] at this
        simpa [Matrix.mulVec, dotProduct] using this⟩
      invFun := fun v => ⟨Matrix.of fun i j => (v j : Fin n → F) i, by
        ext i j
        have := congrFun ((hmem _).mp (v j).2) i
        simp only [Matrix.mulVec, dotProduct] at this
        simpa [Matrix.mul_apply] using this⟩
      left_inv := fun C => by
        apply Subtype.ext
        ext i j
        rfl
      right_inv := fun v => by
        funext j
        apply Subtype.ext
        funext i
        rfl }
  rw [Nat.card_congr e, Nat.card_fun, Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_fin,
    ← pow_mul, mul_comm]
