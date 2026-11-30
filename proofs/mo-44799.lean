import OMAStatements.S_mo_44799
import Mathlib

open OMA.S_mo_44799

namespace HV18z

lemma prod_swap {R : Type*} [Monoid R] : ∀ (m : ℕ) (g : Fin m → R) (a : ℕ) (h : a + 1 < m),
    Commute (g ⟨a, by omega⟩) (g ⟨a + 1, h⟩) →
    (List.ofFn (fun j => g (Equiv.swap (⟨a, by omega⟩ : Fin m) ⟨a + 1, h⟩ j))).prod =
      (List.ofFn g).prod
  | 0, _, _, h, _ => absurd h (by omega)
  | m + 1, g, 0, h, hc => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    have e0 : Equiv.swap (⟨0, by omega⟩ : Fin (m' + 2)) ⟨0 + 1, h⟩ 0 = 1 := by
      rw [show (⟨0, by omega⟩ : Fin (m' + 2)) = 0 from rfl]; exact Equiv.swap_apply_left _ _
    have e1 : Equiv.swap (⟨0, by omega⟩ : Fin (m' + 2)) ⟨0 + 1, h⟩ (Fin.succ 0) = 0 := by
      rw [show (⟨0, by omega⟩ : Fin (m' + 2)) = 0 from rfl]; exact Equiv.swap_apply_right _ _
    have e2 : ∀ j : Fin m', Equiv.swap (⟨0, by omega⟩ : Fin (m' + 2)) ⟨0 + 1, h⟩ j.succ.succ =
        j.succ.succ := by
      intro j
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h'; have := congrArg Fin.val h'; simp at this
      · intro h'; have := congrArg Fin.val h'; simp at this
    simp only [List.prod_cons, e0, e1, e2]
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) hc.eq.symm
  | m + 1, g, a + 1, h, hc => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have e0 : Equiv.swap (⟨a + 1, by omega⟩ : Fin (m + 1)) ⟨a + 1 + 1, h⟩ 0 = 0 := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h'; have := congrArg Fin.val h'; simp at this
      · intro h'; have := congrArg Fin.val h'; simp at this
    have e1 : ∀ j : Fin m, Equiv.swap (⟨a + 1, by omega⟩ : Fin (m + 1)) ⟨a + 1 + 1, h⟩ j.succ =
        (Equiv.swap (⟨a, by omega⟩ : Fin m) ⟨a + 1, by omega⟩ j).succ := by
      intro j
      exact (Fin.succ_injective m).swap_apply (⟨a, by omega⟩ : Fin m) ⟨a + 1, by omega⟩ j
    rw [e0]
    congr 1
    simp only [e1]
    exact prod_swap m (fun j => g j.succ) a (by omega) hc

lemma sign_mul_swap {r : ℕ} (σ : Equiv.Perm (Fin r)) {p q : Fin r} (h : p ≠ q) :
    ((Equiv.Perm.sign (σ * Equiv.swap p q) : ℤˣ) : ℤ) = -((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]; simp

lemma vanish {R : Type*} [Ring R] (r : ℕ) (hr : Even r) (y : Fin r → R) (i : Fin r)
    (hi : y i = 1) : stdPoly y = 0 := by
  obtain ⟨t, rfl⟩ := hr
  let pt : Fin (t + t) → Fin (t + t) := fun p =>
    if h : p.val % 2 = 0 then ⟨p.val + 1, by have := p.isLt; omega⟩
    else ⟨p.val - 1, by have := p.isLt; omega⟩
  have hval : ∀ p, (pt p).val = if p.val % 2 = 0 then p.val + 1 else p.val - 1 := by
    intro p; simp only [pt]; split_ifs <;> rfl
  have pt_ne : ∀ p, p ≠ pt p := by
    intro p h; have := congrArg Fin.val h; rw [hval] at this; split_ifs at this <;> omega
  have pt_pt : ∀ p, pt (pt p) = p := by
    intro p; apply Fin.ext; rw [hval, hval]; split_ifs <;> omega
  let τ : Equiv.Perm (Fin (t + t)) → Equiv.Perm (Fin (t + t)) := fun σ =>
    σ * Equiv.swap (σ.symm i) (pt (σ.symm i))
  have τ_symm : ∀ σ, (τ σ).symm i = pt (σ.symm i) := by
    intro σ; simp only [τ, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    exact Equiv.swap_apply_left _ _
  have hprod : ∀ σ, (List.ofFn fun j => y (τ σ j)).prod = (List.ofFn fun j => y (σ j)).prod := by
    intro σ
    set p := σ.symm i with hp
    have hyp : y (σ p) = 1 := by rw [hp, Equiv.apply_symm_apply, hi]
    simp only [τ, Equiv.Perm.mul_apply]
    by_cases hpar : p.val % 2 = 0
    · have hq : pt p = ⟨p.val + 1, by omega⟩ := by simp only [pt, dif_pos hpar]
      rw [← hp, hq]
      exact prod_swap (t + t) (fun j => y (σ j)) p.val (by omega)
        (by rw [Fin.eta, hyp]; exact Commute.one_left _)
    · have hq : pt p = ⟨p.val - 1, by omega⟩ := by simp only [pt, dif_neg hpar]
      rw [← hp, hq, Equiv.swap_comm]
      have hp' : p = ⟨p.val - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      have := prod_swap (t + t) (fun j => y (σ j)) (p.val - 1) (by omega)
        (by rw [← hp', hyp]; exact Commute.one_right _)
      rw [← hp'] at this
      exact this
  unfold stdPoly
  refine Finset.sum_involution (fun σ _ => τ σ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro σ _
    rw [hprod σ]
    simp only [τ]
    rw [sign_mul_swap σ (pt_ne _)]
    simp
  · intro σ _ _ h
    have := congrArg (fun π : Equiv.Perm (Fin (t + t)) => π.symm i) h
    simp only [τ_symm] at this
    exact pt_ne _ this.symm
  · intro σ _
    show τ (τ σ) = σ
    have h1 := τ_symm σ
    simp only [τ] at h1 ⊢
    rw [h1, pt_pt, Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]

noncomputable def F (k : Type) [Field k] (n r : ℕ) :
    MultilinearMap k (fun _ : Fin r => Matrix (Fin n) (Fin n) k) (Matrix (Fin n) (Fin n) k) :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
    (MultilinearMap.mkPiAlgebraFin k r (Matrix (Fin n) (Fin n) k)).domDomCongr σ

lemma F_eq (k : Type) [Field k] (n r : ℕ) (x : Fin r → Matrix (Fin n) (Fin n) k) :
    F k n r x = stdPoly x := by
  simp [F, stdPoly, MultilinearMap.domDomCongr_apply,
    MultilinearMap.mkPiAlgebraFin_apply]

end HV18z

open HV18z in
theorem OMA.solution : type_of% @OMA.S_mo_44799.main := by
  intro k _ n r hr A α
  rw [← F_eq, ← F_eq]
  have key : ∀ s : Finset (Fin r),
      F k n r (fun i => if i ∈ s then A i + α i • (1 : Matrix (Fin n) (Fin n) k) else A i) =
        F k n r A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have e : (fun i => if i ∈ insert j s then A i + α i • (1 : Matrix (Fin n) (Fin n) k)
          else A i) = Function.update (fun i => if i ∈ s then A i + α i • 1 else A i) j
            (A j + α j • 1) := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      have e2 : Function.update (fun i => if i ∈ s then A i + α i •
          (1 : Matrix (Fin n) (Fin n) k) else A i) j (A j) =
            (fun i => if i ∈ s then A i + α i • 1 else A i) := by
        funext i
        by_cases h : i = j
        · subst h; simp [hj]
        · simp [Function.update_of_ne h]
      rw [e, MultilinearMap.map_update_add, MultilinearMap.map_update_smul, e2, ih,
        F_eq k n r (Function.update _ j 1), vanish r hr _ j (by simp)]
      simp
  simpa using key Finset.univ
