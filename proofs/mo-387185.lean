import OMAStatements.S_mo_387185
import Mathlib

open OMA.S_mo_387185

theorem rt1_row (m : ℕ) (v : Fin (m+1) → ℤ) (i : Fin m) :
    (A m).mulVec v i = v i.succ - 2 * v i.castSucc := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  simp only [Matrix.mulVec, dotProduct, A]
  rw [Fintype.sum_eq_add i.castSucc i.succ hne]
  · simp [hne.symm]
    ring
  · rintro x ⟨h1, h2⟩
    simp [h1, h2]

theorem rt1_ker (m : ℕ) (v : Fin (m+1) → ℤ) (hv : (A m).mulVec v = 0) :
    ∃ c : ℤ, v = c • g m := by
  have hr : ∀ i : Fin m, v i.succ = 2 * v i.castSucc := fun i => by
    have := congrFun hv i
    rw [rt1_row, Pi.zero_apply] at this
    linarith
  have hk : ∀ k (hk : k < m+1), v ⟨k, hk⟩ = 2^k * v 0 := by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero, one_mul]; rfl
    | succ k ih =>
      intro h
      have := hr ⟨k, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      rw [this, ih (by omega)]
      ring
  refine ⟨v 0, funext fun i => ?_⟩
  have := hk i.val i.isLt
  simp only [Fin.eta] at this
  simp only [Pi.smul_apply, smul_eq_mul, g]
  rw [this]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  refine ⟨fun i => ?_, fun j => ?_, rt1_ker m, fun v hv hne => ?_, ?_⟩
  · calc (Finset.univ.filter (fun j : Fin (m+1) => A m i j ≠ 0)).card
        ≤ ({i.castSucc, i.succ} : Finset (Fin (m+1))).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push Not at h
          apply hj
          simp [A, h.1, h.2]
      _ ≤ 2 := Finset.card_le_two
  · calc (Finset.univ.filter (fun i : Fin m => A m i j ≠ 0)).card
        ≤ ((Finset.univ.filter (fun i : Fin m => i.val = j.val)) ∪
            (Finset.univ.filter (fun i : Fin m => i.val + 1 = j.val))).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra h
          push Not at h
          apply hi
          have h1 : j ≠ i.castSucc := fun e => h.1 (by rw [e]; rfl)
          have h2 : j ≠ i.succ := fun e => h.2 (by rw [e, Fin.val_succ])
          simp [A, h1, h2]
      _ ≤ 1 + 1 := by
          refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_) <;>
          · apply Finset.card_le_one.mpr
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega)
      _ = 2 := rfl
  · obtain ⟨c, rfl⟩ := rt1_ker m v hv
    have hc : c ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    have h1 : (c • g m) (Fin.last m) ^ 2 ≤ ∑ i, (c • g m) i ^ 2 :=
      Finset.single_le_sum (f := fun i => (c • g m) i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ _)
    simp only [Pi.smul_apply, smul_eq_mul, g, Fin.val_last] at h1 ⊢
    have e : (c * 2 ^ m) ^ 2 = c ^ 2 * 4 ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have hc2 : 1 ≤ c ^ 2 := by
      have := Int.one_le_abs hc
      nlinarith [sq_abs c]
    have h4 : (0:ℤ) < 4 ^ m := by positivity
    nlinarith
  · funext i
    rw [rt1_row]
    simp only [g, Fin.val_succ, Fin.val_castSucc, pow_succ, Pi.zero_apply]
    ring
