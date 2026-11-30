import OMAStatements.S_mo_397650
import Mathlib

open OMA.S_mo_397650

theorem hv_key {n k m score : ℕ} (s : Fin n → Profile k) (C : Profile k → ℕ)
    (P : ∀ f : Profile k → ℕ, ∑ x, f (s x) = ∑ p, C p * f p) :
    ((∀ d, attendance s d = m) ∧ meetingCount s = score) ↔
    ((∑ p, C p) = n ∧ (∀ d, countAttendance C d = m) ∧ countMeetings C = score) := by
  have hn : (∑ p, C p) = n := by
    have := P (fun _ => 1); simpa using this.symm
  have hA : ∀ d, attendance s d = countAttendance C d := by
    intro d
    unfold attendance countAttendance
    rw [P (fun p => if p d then 1 else 0)]
    simp
  have hM : meetingCount s = countMeetings C := by
    unfold meetingCount countMeetings
    have h1 : ∀ x : Fin n, (∑ y : Fin n, if x = y then 0 else meets (s x) (s y)) +
        meets (s x) (s x) = ∑ y, meets (s x) (s y) := by
      intro x
      have h2 : (∑ y : Fin n, if x = y then meets (s x) (s y) else 0) = meets (s x) (s x) := by
        simp
      rw [← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    have hT : (∑ x : Fin n, ∑ y : Fin n, meets (s x) (s y)) =
        ∑ p, ∑ q, C p * C q * meets p q := by
      have : ∀ x : Fin n, (∑ y : Fin n, meets (s x) (s y)) = ∑ q, C q * meets (s x) q :=
        fun x => P (meets (s x))
      simp only [this]
      rw [P (fun p => ∑ q, C q * meets p q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have hD : (∑ x : Fin n, meets (s x) (s x)) = ∑ p, C p * meets p p :=
      P (fun p => meets p p)
    rw [← hT, ← hD, ← Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib]
    simp
  simp only [hA, hM, hn, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_397650.main := by
  intro n k m score
  constructor
  · rintro ⟨s, hs⟩
    classical
    refine ⟨fun p => (Finset.univ.filter fun x => s x = p).card, ?_⟩
    refine (hv_key s _ ?_).1 hs
    intro f
    rw [← Finset.sum_fiberwise Finset.univ s (fun x => f (s x))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f p) (fun x hx => by
      rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, smul_eq_mul]
  · rintro ⟨C, hC⟩
    have hcard : Fintype.card (Σ p : Profile k, Fin (C p)) = n := by
      rw [Fintype.card_sigma]; simpa using hC.1
    let e : Fin n ≃ (Σ p : Profile k, Fin (C p)) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun x => (e x).1, (hv_key (fun x => (e x).1) C ?_).2 hC⟩
    intro f
    rw [Equiv.sum_comp e (fun z => f z.1), Fintype.sum_sigma]
    simp
