import OMAStatements.S_mo_503305
import Mathlib

open OMA.S_mo_503305

open Matrix

/-! Disproof. The acyclic quiver algebra with vertices 0, 1, 2 and Cartan matrix
U = [[1,2,2],[0,1,2],[0,0,1]] (the quiver with two arrows from 0 to 1, two from 1 to 2 and two
from 0 to 2, modulo the square of the arrow ideal) is a generic, non-hereditary example. Its Coxeter matrix C_A has C_A^2 = 1, but the form M has rank one,
M = l l^T with l = (1, -1, 1), and s_0 s_1 acts as x ↦ x + 2 l(x) (e_0 + e_1), an element of
infinite order. So G_A is infinite while C_A has finite order. -/

namespace HV19mo503305

def U : Matrix (Fin 3) (Fin 3) ℕ := !![1, 2, 2; 0, 1, 2; 0, 0, 1]

noncomputable def Ui : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 2; 0, 1, -2; 0, 0, 1]

lemma hU : IsCartanOfAcyclic U := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> simp_all [U] <;> omega

lemma hinv : (cartan U)⁻¹ = Ui := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartan, U, Ui, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma hcox : coxeterMatrix U ^ 2 = 1 := by
  unfold coxeterMatrix
  rw [hinv, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartan, U, Ui, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

def L (x : Fin 3 → ℝ) : ℝ := x 0 - x 1 + x 2

lemma sp0 (x : Fin 3 → ℝ) : scalarProd U x (stdVec 0) = L x := by
  simp [scalarProd, OMA.S_mo_503305.gram, hinv, Ui, stdVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, L]
  ring

lemma sp1 (x : Fin 3 → ℝ) : scalarProd U x (stdVec 1) = - L x := by
  simp [scalarProd, OMA.S_mo_503305.gram, hinv, Ui, stdVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, L]
  ring

lemma s0 (x : Fin 3 → ℝ) : sRefl U 0 x = fun k => x k - (if k = 0 then 2 * L x else 0) := by
  funext k
  unfold sRefl
  rw [sp0]
  simp only [Pi.sub_apply, Pi.smul_apply, stdVec, smul_eq_mul]
  fin_cases k <;> simp

lemma s1 (x : Fin 3 → ℝ) : sRefl U 1 x = fun k => x k + (if k = 1 then 2 * L x else 0) := by
  funext k
  unfold sRefl
  rw [sp1]
  simp only [Pi.sub_apply, Pi.smul_apply, stdVec, smul_eq_mul]
  fin_cases k <;> simp

lemma inv0 : Function.Involutive (sRefl U 0) := by
  intro x
  rw [s0, s0]
  funext k
  fin_cases k <;> simp [L] <;> ring

lemma inv1 : Function.Involutive (sRefl U 1) := by
  intro x
  rw [s1, s1]
  funext k
  fin_cases k <;> simp [L] <;> ring

lemma tform (x : Fin 3 → ℝ) :
    sRefl U 0 (sRefl U 1 x) = fun k => x k + (if k = 2 then 0 else 2 * L x) := by
  rw [s1, s0]
  funext k
  fin_cases k <;> simp [L] <;> ring

lemma tL (x : Fin 3 → ℝ) : L (sRefl U 0 (sRefl U 1 x)) = L x := by
  rw [tform]; simp [L]

end HV19mo503305

open HV19mo503305 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503305.main) := by
  intro h
  have hiff := h 3 U hU
  have hfin : Finite (reflGroup U) :=
    hiff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hcox⟩)
  let σ0 : Equiv.Perm (Fin 3 → ℝ) := Function.Involutive.toPerm _ inv0
  let σ1 : Equiv.Perm (Fin 3 → ℝ) := Function.Involutive.toPerm _ inv1
  have m0 : σ0 ∈ reflGroup U := Subgroup.subset_closure ⟨0, rfl⟩
  have m1 : σ1 ∈ reflGroup U := Subgroup.subset_closure ⟨1, rfl⟩
  let t : reflGroup U := ⟨σ0 * σ1, Subgroup.mul_mem _ m0 m1⟩
  have tap : ∀ x, (σ0 * σ1) x = sRefl U 0 (sRefl U 1 x) := fun x => rfl
  have hpow : ∀ (k : ℕ) (x : Fin 3 → ℝ),
      ((σ0 * σ1) ^ k) x = fun j => x j + (if j = 2 then 0 else 2 * k * L x) := by
    intro k
    induction k with
    | zero => intro x; funext j; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih, tap, tL, tform]
      funext j
      fin_cases j <;> simp <;> ring
  obtain ⟨n, hn, hpn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite t)
  have hc : ((σ0 * σ1) ^ n) = 1 := by
    have := congrArg Subtype.val hpn
    simpa [t] using this
  have h1 := congrFun (hpow n (stdVec 0)) 1
  rw [hc] at h1
  simp [stdVec, L] at h1
  omega
