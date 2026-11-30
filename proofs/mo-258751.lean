import OMAStatements.S_mo_258751
import Mathlib

open OMA.S_mo_258751

/-! Disproof. The asker (MO 258751) asks how general the construction psi = phi o iota is, with iota the
standard embedding of a binary polyhedral group into SU(2); the answer is that it does not give every
homomorphism. Counterexample here: the one-dimensional sign character of Q_8 that sends the generator
a 1 (the quaternion i) to -1 and xa 0 (the quaternion j) to +1, a nontrivial and non-faithful
homomorphism Q_8 to SU(2). If psi = phi o iota, then phi(A) = -1 and phi(X) = 1; but A and X are
conjugate in SU(2) (P A = X P for P = [[a, a], [-conj a, conj a]], a = (1+i)/2), so their images
are conjugate, which is impossible. Continuity of phi is not even needed. -/

namespace HV26mo258751

/-- the central element -1 of SU(2) -/
def m1 : SU2 :=
  ⟨!![-1, 0; 0, -1], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

/-- a conjugator with P A = X P -/
noncomputable def P : SU2 :=
  ⟨!![⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩; ⟨-1 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2⟩], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;> norm_num
    · simp [Matrix.det_fin_two, Complex.ext_iff] <;> norm_num⟩

/-- the sign character of Q_8 with i to -1 and j to +1 -/
def chiF : QuaternionGroup 2 → ℤˣ
  | QuaternionGroup.a k => (-1) ^ k.val
  | QuaternionGroup.xa k => (-1) ^ k.val

def chi : QuaternionGroup 2 →* ℤˣ where
  toFun := chiF
  map_one' := by decide
  map_mul' := by decide

def sgn : ℤˣ →* SU2 where
  toFun u := if u = 1 then 1 else m1
  map_one' := by simp
  map_mul' := by
    intro u v
    have hm : m1 * m1 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [m1]
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hm]

end HV26mo258751

open HV26mo258751 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258751.main) := by
  intro h
  obtain ⟨φ, _, hφ⟩ := h (sgn.comp chi)
  have h1 := hφ (QuaternionGroup.a 1)
  have h2 := hφ (QuaternionGroup.xa 0)
  have hA : iota (QuaternionGroup.a 1) = A := by
    show A ^ (1 : ZMod (2 * 2)).val = A
    rw [show (1 : ZMod (2 * 2)).val = 1 from rfl, pow_one]
  have hX : iota (QuaternionGroup.xa 0) = X := by
    show X * A ^ (0 : ZMod (2 * 2)).val = X
    rw [show (0 : ZMod (2 * 2)).val = 0 from rfl, pow_zero, mul_one]
  have c1 : chi (QuaternionGroup.a 1) = -1 := by decide
  have c2 : chi (QuaternionGroup.xa 0) = 1 := by decide
  have hneg : ¬ ((-1 : ℤˣ) = 1) := by decide
  have s1 : (sgn.comp chi) (QuaternionGroup.a 1) = m1 := by
    rw [MonoidHom.comp_apply, c1]
    show (if (-1 : ℤˣ) = 1 then 1 else m1) = m1
    rw [if_neg hneg]
  have s2 : (sgn.comp chi) (QuaternionGroup.xa 0) = 1 := by
    rw [MonoidHom.comp_apply, c2, map_one]
  rw [hA, s1] at h1
  rw [hX, s2] at h2
  have hPA : P * A = X * P := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, A, X, Complex.ext_iff] <;> norm_num
  have e := congrArg φ hPA
  rw [map_mul, map_mul, ← h1, ← h2, one_mul] at e
  have e2 : m1 = 1 := by
    have := congrArg (fun z => (φ P)⁻¹ * z) e
    simpa using this
  have e3 := congrArg (fun M : SU2 => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) e2
  simp [m1] at e3
  norm_num at e3
