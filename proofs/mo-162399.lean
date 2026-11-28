import OMAStatements.S_mo_162399
import Mathlib

open OMA.S_mo_162399

theorem tr_ent (t : ℂ) : transfer t 0 0 = t ∧ transfer t 0 1 = -1 ∧ transfer t 1 0 = 1 ∧ transfer t 1 1 = 0 := by
  simp [transfer]

theorem growth (t a b : ℂ) (ht : 2 < ‖t‖) (h : ‖b‖ + 1 ≤ ‖a‖) : ‖a‖ + 1 ≤ ‖t * a + b‖ := by
  have h1 : ‖t * a‖ ≤ ‖t * a + b‖ + ‖b‖ := by
    have := norm_sub_le (t * a + b) b
    simpa using this
  rw [norm_mul] at h1
  have ha : 0 ≤ ‖a‖ := norm_nonneg _
  have hb : 0 ≤ ‖b‖ := norm_nonneg _
  nlinarith

theorem invR (s : List ℂ) (hs : ∀ t ∈ s, 2 < ‖t‖) :
    ‖transferProduct s 0 1‖ + 1 ≤ ‖transferProduct s 0 0‖ := by
  induction s using List.reverseRecOn with
  | nil => simp [transferProduct]
  | append_singleton s t ih =>
    have ih' := ih (fun x hx => hs x (List.mem_append_left _ hx))
    have ht := hs t (by simp)
    have e : transferProduct (s ++ [t]) = transferProduct s * transfer t := by
      simp [transferProduct]
    rw [e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, (tr_ent t).1, (tr_ent t).2.1, (tr_ent t).2.2.1,
      (tr_ent t).2.2.2]
    have := growth t (transferProduct s 0 0) (transferProduct s 0 1) ht ih'
    simp only [mul_zero, add_zero, mul_one, mul_neg, norm_neg]
    rw [mul_comm] at this
    linarith

theorem invL (s : List ℂ) (hs : ∀ t ∈ s, 2 < ‖t‖) :
    ‖transferProduct s 1 0‖ + 1 ≤ ‖transferProduct s 0 0‖ := by
  induction s with
  | nil => simp [transferProduct]
  | cons t s ih =>
    have ih' := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    have ht := hs t (by simp)
    have e : transferProduct (t :: s) = transfer t * transferProduct s := by
      simp [transferProduct]
    rw [e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, (tr_ent t).1, (tr_ent t).2.1, (tr_ent t).2.2.1,
      (tr_ent t).2.2.2]
    have := growth t (transferProduct s 0 0) (-transferProduct s 1 0) ht (by rw [norm_neg]; exact ih')
    simp only [one_mul, zero_mul, add_zero, neg_one_mul]
    simpa [sub_eq_add_neg] using this

theorem OMA.solution : type_of% @OMA.S_mo_162399.main := by
  refine ⟨fun t => by simp [transfer, Matrix.det_fin_two], ?_⟩
  intro ts hne hts
  obtain ⟨t, s, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ht := hts t (by simp)
  have hs : ∀ x ∈ s, 2 < ‖x‖ := fun x hx => hts x (List.mem_cons_of_mem _ hx)
  have hR := invR s hs
  have hL := invL s hs
  have e : transferProduct (t :: s) = transfer t * transferProduct s := by
    simp [transferProduct]
  rw [e, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, (tr_ent t).1, (tr_ent t).2.1, (tr_ent t).2.2.1,
    (tr_ent t).2.2.2]
  set a := transferProduct s 0 0
  set b := transferProduct s 0 1
  set c := transferProduct s 1 0
  have h1 : ‖t * a‖ ≤ ‖t * a + -1 * c + (1 * b + 0 * transferProduct s 1 1)‖ + ‖c‖ + ‖b‖ := by
    have e2 : t * a = (t * a + -1 * c + (1 * b + 0 * transferProduct s 1 1)) + c + (-b) := by ring
    calc ‖t * a‖ = ‖(t * a + -1 * c + (1 * b + 0 * transferProduct s 1 1)) + c + (-b)‖ := by rw [← e2]
      _ ≤ ‖(t * a + -1 * c + (1 * b + 0 * transferProduct s 1 1)) + c‖ + ‖-b‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_neg]; gcongr; exact norm_add_le _ _
  rw [norm_mul] at h1
  have hb : 0 ≤ ‖b‖ := norm_nonneg _
  have hc : 0 ≤ ‖c‖ := norm_nonneg _
  nlinarith
