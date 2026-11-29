import OMAStatements.S_mo_283449
import Mathlib

open OMA.S_mo_283449

def m4 (x y : Fin 4) : Fin 4 := if x = 0 then y else if y = 0 then x else if x = 1 then y else x

def sg4 : Semigroup (Fin 4) where
  mul := m4
  mul_assoc := by unfold m4; decide

def csg3 : CommSemigroup (Fin 3) where
  mul := min
  mul_assoc := min_assoc
  mul_comm := min_comm

def rz2 : Semigroup (Fin 2) where
  mul := fun _ y => y
  mul_assoc := by intros; rfl

def lz2 : Semigroup (Fin 2) where
  mul := fun x _ => x
  mul_assoc := by intros; rfl

theorem OMA.solution : type_of% @OMA.S_mo_283449.main := by
  refine ⟨⟨Fin 3, csg3, fun x => decide (x.val < 2), ?_⟩, ⟨Fin 4, sg4, fun x => decide (x ≠ 0), ?_⟩,
    ⟨Fin 2, rz2, fun x => decide (x = 0), ?_⟩, ⟨Fin 2, lz2, fun x => decide (x = 0), ?_⟩,
    ⟨Fin 4, sg4, fun x => decide (x ≠ 0), ?_⟩⟩
  · unfold idealMonoid idealGroup leftIdeal rightIdeal identityOn
    show (_ : Prop) ∧ _
    simp only [HMul.hMul, Mul.mul, csg3]
    decide
  · unfold idealMonoid idealGroup leftIdeal rightIdeal identityOn
    simp only [HMul.hMul, Mul.mul, sg4, m4]
    decide
  · unfold leftIdeal rightIdeal identityOn
    simp only [HMul.hMul, Mul.mul, rz2]
    decide
  · unfold leftIdeal rightIdeal identityOn
    simp only [HMul.hMul, Mul.mul, lz2]
    decide
  · unfold idealMonoid idealGroup leftIdeal rightIdeal identityOn
    simp only [HMul.hMul, Mul.mul, sg4, m4]
    decide
