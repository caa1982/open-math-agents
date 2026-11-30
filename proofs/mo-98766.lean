import OMAStatements.S_mo_98766
import Mathlib

open OMA.S_mo_98766

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_98766.main := by
  intro p q r s hp hq hr hs ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hr.ne_zero, hs.ne_zero] at hk
  have e := congrArg (fun n => cardFactors n) hk
  rw [cardFactors_mul hr.ne_zero hs.ne_zero, cardFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hk0,
    cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp, cardFactors_apply_prime hq,
    cardFactors_apply_prime hr, cardFactors_apply_prime hs] at e
  have : cardFactors k = 0 := by omega
  rcases cardFactors_eq_zero_iff_eq_zero_or_one.1 this with h | h
  · exact absurd h hk0
  · rw [hk, h, mul_one]
