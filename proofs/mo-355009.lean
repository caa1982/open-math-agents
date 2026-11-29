import OMAStatements.S_mo_355009
import Mathlib

open OMA.S_mo_355009

def Good (m : ℕ) (p b i : Fin m → ℕ) : Prop :=
  (∀ k, (p k).Prime) ∧ Function.Injective p ∧
    (∀ k, (b k).Prime) ∧ Function.Injective b ∧ (∀ k, i k = 1 ∨ i k = 2) ∧
    ∑ k, (-1 : ℤ) ^ (i k) * (b k : ℤ) * (p k : ℤ) = 1

theorem step (m : ℕ) (h : ∃ p b i : Fin m → ℕ, Good m p b i) :
    ∃ p b i : Fin (m + 2) → ℕ, Good (m + 2) p b i := by
  obtain ⟨p, b, i, hp, hpi, hb, hbi, hi, hs⟩ := h
  set N := ∑ k, (p k + b k) with hN
  have hle : ∀ k, p k ≤ N ∧ b k ≤ N := by
    intro k
    have := Finset.single_le_sum (f := fun k => p k + b k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    constructor <;> omega
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨r, hrq, hr⟩ := Nat.exists_infinite_primes (q + 1)
  refine ⟨Fin.cons q (Fin.cons r p), Fin.cons r (Fin.cons q b), Fin.cons 2 (Fin.cons 1 i),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.cases hq (fun k => ?_) k
    refine Fin.cases hr (fun k => ?_) k
    simpa using hp k
  · rw [Fin.cons_injective_iff, Fin.cons_injective_iff]
    refine ⟨?_, ?_, hpi⟩
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.cases (fun h => ?_) (fun k h => ?_) k
      · simp at h; omega
      · simp at h; have := (hle k).1; omega
    · rintro ⟨k, hk⟩; have := (hle k).1; omega
  · intro k
    refine Fin.cases hr (fun k => ?_) k
    refine Fin.cases hq (fun k => ?_) k
    simpa using hb k
  · rw [Fin.cons_injective_iff, Fin.cons_injective_iff]
    refine ⟨?_, ?_, hbi⟩
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.cases (fun h => ?_) (fun k h => ?_) k
      · simp at h; omega
      · simp at h; have := (hle k).2; omega
    · rintro ⟨k, hk⟩; have := (hle k).2; omega
  · intro k
    refine Fin.cases (Or.inr rfl) (fun k => ?_) k
    refine Fin.cases (Or.inl rfl) (fun k => ?_) k
    simpa using hi k
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hs]
    ring

theorem base (m : ℕ) (hm : 2 ≤ m) : ∃ p b i : Fin m → ℕ, Good m p b i := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with h | h | h
    · subst h
      refine ⟨![5, 3], ![2, 3], ![2, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; fin_cases k <;> norm_num
      · decide
      · intro k; fin_cases k <;> norm_num
      · decide
      · decide
      · simp [Fin.sum_univ_two]
    · subst h
      refine ⟨![2, 3, 5], ![3, 5, 2], ![2, 1, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; fin_cases k <;> norm_num
      · decide
      · intro k; fin_cases k <;> norm_num
      · decide
      · decide
      · simp [Fin.sum_univ_three]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      exact step m' (ih m' (by omega) (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_355009.main := by
  intro m hm
  exact base m hm
