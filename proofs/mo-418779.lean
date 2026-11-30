import OMAStatements.S_mo_418779
import Mathlib

open OMA.S_mo_418779

open CategoryTheory Matrix Set

namespace HV18p

abbrev G2 := Multiplicative (ZMod 2)

def arrA : Fin 2 ≃ ArrowIndex (SingleObj G2) where
  toFun i := ⟨SingleObj.star G2, SingleObj.star G2, Multiplicative.ofAdd (i : ZMod 2)⟩
  invFun p := (Multiplicative.toAdd p.2.2 : ZMod 2)
  left_inv i := rfl
  right_inv p := by
    obtain ⟨x, y, g⟩ := p
    cases x; cases y; rfl

def arrB : Fin 2 ≃ ArrowIndex (Discrete (Fin 2)) where
  toFun i := ⟨⟨i⟩, ⟨i⟩, 𝟙 _⟩
  invFun p := p.1.as
  left_inv i := rfl
  right_inv p := by
    obtain ⟨⟨x⟩, ⟨y⟩, ⟨⟨h⟩⟩⟩ := p
    simp only at h
    subst h
    rfl

def A : TwoArrowGroupoid := ⟨SingleObj G2, arrA⟩
def B : TwoArrowGroupoid := ⟨Discrete (Fin 2), arrB⟩

lemma regA (f : Fin 2 → ℂ) : regular A f = !![f 0, f 1; f 1, f 0] := by
  ext i j
  unfold regular
  fin_cases i <;> fin_cases j <;> split_ifs with h
  all_goals first | exact absurd rfl h | (obtain rfl : h = rfl := rfl; exact congrArg f (by decide))

lemma regB (f : Fin 2 → ℂ) : regular B f = !![f 0, 0; 0, f 1] := by
  ext i j
  unfold regular
  fin_cases i <;> fin_cases j <;> split_ifs with h <;> first | rfl | exact absurd rfl h |
    (exact absurd (congrArg Discrete.as h) (by decide))

lemma not_equiv : ¬ Nonempty (A.Obj ≌ B.Obj) := by
  rintro ⟨e⟩
  have i0 := e.counitIso.app (⟨0⟩ : Discrete (Fin 2))
  have i1 := e.counitIso.app (⟨1⟩ : Discrete (Fin 2))
  have hx : e.inverse.obj (⟨0⟩ : Discrete (Fin 2)) = e.inverse.obj (⟨1⟩ : Discrete (Fin 2)) := by
    cases e.inverse.obj (⟨0⟩ : Discrete (Fin 2)); cases e.inverse.obj (⟨1⟩ : Discrete (Fin 2)); rfl
  have hom : (⟨0⟩ : Discrete (Fin 2)) ⟶ ⟨1⟩ :=
    i0.inv ≫ eqToHom (congrArg e.functor.obj hx) ≫ i1.hom
  have := Discrete.eq_of_hom hom
  exact absurd this (by decide)

end HV18p

open HV18p in
theorem OMA.solution : type_of% @OMA.S_mo_418779.main := by
  refine ⟨A, B, not_equiv, ?_⟩
  set s : ℝ := (Real.sqrt 2)⁻¹ with hs
  have hss : (s : ℂ) * (s : ℂ) = 1 / 2 := by
    have : s * s = 1 / 2 := by
      rw [hs, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) this
    push_cast at h2
    exact h2
  have hsq : (s : ℂ) ^ 2 = 1 / 2 := by rw [sq]; exact hss
  have hstar : star (s : ℂ) = s := Complex.conj_ofReal s
  set U : Matrix (Fin 2) (Fin 2) ℂ := !![(s : ℂ), s; s, -s] with hU
  have hUs : star U = U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hU, Matrix.star_apply, hstar]
  have hconj : ∀ x y : ℂ, U * !![x, y; y, x] * star U = !![x + y, 0; 0, x - y] := by
    intro x y
    rw [hUs]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp only [hsq] <;> ring
  refine ⟨U, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, hUs]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp only [hsq] <;> ring
  · ext M
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      refine ⟨![f 0 + f 1, f 0 - f 1], ?_⟩
      simp only
      rw [regA, regB, hconj]
      rfl
    · rintro ⟨g, rfl⟩
      refine ⟨regular A ![(g 0 + g 1) / 2, (g 0 - g 1) / 2], ⟨_, rfl⟩, ?_⟩
      simp only
      rw [regA, regB, hconj]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
