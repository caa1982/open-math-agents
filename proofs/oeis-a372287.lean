import OMAStatements.S_oeis_a372287
import Mathlib

open OMA.S_oeis_a372287

namespace OMA.Aux372287

lemma oddPart_even {x : ℕ} (h0 : 0 < x) (h2 : x % 2 = 0) : oddPart x = oddPart (x / 2) := by
  rw [oddPart]; simp [h0, h2]

lemma oddPart_odd {x : ℕ} (h2 : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]; simp [show x % 2 ≠ 0 by omega]

lemma oddPart_spec : ∀ x : ℕ, 0 < x → 0 < oddPart x ∧ oddPart x % 2 = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [oddPart_even hx h]
      exact ih (x / 2) (by omega) (by omega)
    · rw [oddPart_odd h]; exact ⟨hx, h⟩

/-- Halving reaches the odd part. -/
lemma reach_oddPart : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = oddPart x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, oddPart_even hx h]
      have : collatzStep x = x / 2 := by simp [collatzStep, h]
      rw [this, hj]
    · exact ⟨0, by rw [oddPart_odd h]; rfl⟩

lemma reach_reduced {y : ℕ} (h2 : y % 2 = 1) : ∃ j, collatzStep^[j] y = reduced y := by
  obtain ⟨j, hj⟩ := reach_oddPart (3 * y + 1) (by omega)
  refine ⟨j + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have : collatzStep y = 3 * y + 1 := by simp [collatzStep, show y % 2 ≠ 0 by omega]
  rw [this, hj]; rfl

lemma reach_iter : ∀ n y, 0 < y → y % 2 = 1 → ∃ j, collatzStep^[j] y = reduced^[n] y := by
  intro n
  induction n with
  | zero => intro y _ _; exact ⟨0, rfl⟩
  | succ n ih =>
    intro y hy h2
    obtain ⟨j0, hj0⟩ := reach_reduced h2
    have hr := oddPart_spec (3 * y + 1) (by omega)
    obtain ⟨j1, hj1⟩ := ih (reduced y) hr.1 hr.2
    refine ⟨j1 + j0, ?_⟩
    rw [Function.iterate_add_apply, hj0, hj1, Function.iterate_succ_apply]

lemma reduced_one : reduced 1 = 1 := by
  show oddPart 4 = 1
  rw [oddPart_even (by norm_num) (by norm_num), oddPart_even (by norm_num) (by norm_num)]
  exact oddPart_odd (by norm_num)

lemma forward : ∀ t x, 0 < x → collatzStep^[t] x = 1 →
    ∃ n, 0 < n ∧ reduced^[n] (oddPart x) = 1 := by
  intro t
  induction t with
  | zero =>
    intro x _ h
    simp only [Function.iterate_zero, id_eq] at h
    subst h
    exact ⟨1, by norm_num, by rw [oddPart_odd (by norm_num)]; exact reduced_one⟩
  | succ t ih =>
    intro x hx h
    rw [Function.iterate_succ_apply] at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · have e : collatzStep x = x / 2 := by simp [collatzStep, h2]
      rw [e] at h
      obtain ⟨n, hn, hn'⟩ := ih (x / 2) (by omega) h
      exact ⟨n, hn, by rw [oddPart_even hx h2]; exact hn'⟩
    · have e : collatzStep x = 3 * x + 1 := by simp [collatzStep, show x % 2 ≠ 0 by omega]
      rw [e] at h
      obtain ⟨n, hn, hn'⟩ := ih (3 * x + 1) (by omega) h
      refine ⟨n + 1, by omega, ?_⟩
      rw [oddPart_odd h2, Function.iterate_succ_apply]
      exact hn'

lemma small (r : ℕ) (h1 : 1 ≤ r) (h6 : r ≤ 6) : ∃ j, collatzStep^[j] r = 1 := by
  interval_cases r
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩

end OMA.Aux372287

open OMA.Aux372287 in
/-- Forward: induction on the Collatz stopping time, following the odd part (an odd x goes to
3 x + 1, whose odd part is reduced x). Backward: the odd part of x is 2 k - 1; the column
condition gives reduced^[n] (2 k - 1) in [1, 6], which the Collatz map reaches from 2 k - 1,
and every number in [1, 6] reaches 1. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  constructor
  · intro hC k hk
    obtain ⟨t, ht⟩ := hC (2 * k - 1) (by omega)
    obtain ⟨n, hn, hn'⟩ := forward t (2 * k - 1) (by omega) ht
    rw [oddPart_odd (by omega)] at hn'
    refine ⟨n, hn, ?_⟩
    unfold entry
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply' reduced m, hn']
  · intro hK x hx
    obtain ⟨hp, ho⟩ := oddPart_spec x hx
    obtain ⟨j1, hj1⟩ := reach_oddPart x hx
    obtain ⟨n, hn, hn'⟩ := hK ((oddPart x + 1) / 2) (by omega)
    have hk : 2 * ((oddPart x + 1) / 2) - 1 = oddPart x := by omega
    unfold entry at hn'
    rw [hk] at hn'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply' reduced m] at hn'
    simp only [Nat.succ_eq_add_one] at hn'
    obtain ⟨j2, hj2⟩ := reach_iter (m + 1) (oddPart x) hp ho
    obtain ⟨j3, hj3⟩ := small (reduced^[m + 1] (oddPart x)) (by omega) (by omega)
    refine ⟨j3 + (j2 + j1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hj1, hj2, hj3]
