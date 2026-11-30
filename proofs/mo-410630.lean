import OMAStatements.S_mo_410630
import Mathlib

open OMA.S_mo_410630

/-- Grade operators on the ring of integers given by multiplication with fixed integers. -/
def g410630 (c : ℕ → ℤ) (r : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (c r)

/-- Question 2 model: grade parts 1, 1, -1 times the element (the parts of 1 can be
regrouped as 1 + 0 + 0, so the decomposition is not unique). -/
def cQ410630 (r : ℕ) : ℤ := if r = 0 then 1 else if r = 1 then 1 else if r = 2 then -1 else 0

/-- Questions 3 and 4 model: every integer is a 1-vector and there are no nonzero scalars. -/
def cP410630 (r : ℕ) : ℤ := if r = 1 then 1 else 0

lemma A6_410630 (c : ℕ → ℤ) (h3 : ∀ r, 3 ≤ r → c r = 0) (hs : c 0 + c 1 + c 2 = 1) :
    A6 ℤ (g410630 c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ⟨3, fun r hr => by simp [g410630, h3 r hr]⟩
  · intro A N hN
    by_cases hA : A = 0
    · subst hA; simp
    have hc : ∀ r, N ≤ r → c r = 0 := by
      intro r hr
      have := hN r hr
      simp only [g410630, AddMonoidHom.coe_mulLeft, mul_eq_zero] at this
      tauto
    simp only [g410630, AddMonoidHom.coe_mulLeft]
    rw [← Finset.sum_mul]
    suffices hsum : ∑ r ∈ Finset.range N, c r = 1 by rw [hsum, one_mul]
    rcases lt_or_ge N 3 with h | h
    · interval_cases N
      · have := hc 0 le_rfl; have := hc 1 (by norm_num); have := hc 2 (by norm_num)
        simp; linarith
      · have := hc 1 le_rfl; have := hc 2 (by norm_num)
        simp; linarith
      · have := hc 2 le_rfl
        simp [Finset.sum_range_succ]; linarith
    · obtain ⟨k, rfl⟩ : ∃ k, N = 3 + k := ⟨N - 3, by omega⟩
      rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range k)
        (fun r _ => h3 (3 + r) (by omega))]
      simp [Finset.sum_range_succ]; linarith
  · intro lam _ A r
    simp only [g410630, AddMonoidHom.coe_mulLeft]
    constructor <;> ring

lemma not_unique_410630 : ¬ Unique ℤ (g410630 cQ410630) := by
  intro h
  have := h 1 3 (fun r => if r = 0 then 1 else 0) (by
    intro r
    by_cases hr : r = 0
    · subst hr; exact ⟨1, by simp [g410630, cQ410630]⟩
    · exact ⟨0, by simp [hr]⟩) (by simp [Finset.sum_range_succ]) 1 (by norm_num)
  simp [g410630, cQ410630] at this

lemma unique_410630 : Unique ℤ (g410630 cP410630) := by
  intro A N B hB hA r hr
  have hB0 : ∀ s, s ≠ 1 → B s = 0 := by
    intro s hs
    obtain ⟨x, hx⟩ := hB s
    simp [g410630, cP410630, hs] at hx
    exact hx.symm
  by_cases h1 : r = 1
  · subst h1
    have hsum : ∑ s ∈ Finset.range N, B s = B 1 :=
      Finset.sum_eq_single 1 (fun s _ hs => hB0 s hs) (fun h => absurd (Finset.mem_range.mpr hr) h)
    simp [g410630, cP410630, hA, hsum]
  · simp [g410630, cP410630, h1, hB0 r h1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  have hQ : A6 ℤ (g410630 cQ410630) :=
    A6_410630 _ (fun r hr => by simp [cQ410630]; omega) (by simp [cQ410630])
  have hP : A6 ℤ (g410630 cP410630) :=
    A6_410630 _ (fun r hr => by simp [cP410630]; omega) (by simp [cP410630])
  rintro (h | h | h)
  · exact not_unique_410630 (h ℤ _ hQ)
  · obtain ⟨x, hx⟩ := h ℤ _ hP unique_410630
    simp [g410630, cP410630] at hx
  · have := h ℤ _ hP unique_410630 1 one_ne_zero 1 ⟨1, by simp [g410630, cP410630]⟩
      (fun A s => by simp only [g410630, AddMonoidHom.coe_mulLeft]; constructor <;> ring)
    exact one_ne_zero this
