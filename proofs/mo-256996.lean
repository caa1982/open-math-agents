import OMAStatements.S_mo_256996
import Mathlib

open OMA.S_mo_256996

namespace HV26mo256996

/-- partial correlation sums -/
def S (e : ℕ → ℤ) (d k : ℕ) : ℤ := ∑ i ∈ Finset.range k, e i * e (i + d)

lemma scan_spec (e : ℕ → ℤ) (d : ℕ) : ∀ k,
    (scan e d k).1 = S e d k ∧
    (∀ j ≤ k, (scan e d k).2.1 ≤ S e d j) ∧ (∃ j ≤ k, (scan e d k).2.1 = S e d j) ∧
    (∀ j ≤ k, S e d j ≤ (scan e d k).2.2) ∧ (∃ j ≤ k, (scan e d k).2.2 = S e d j) := by
  intro k
  induction k with
  | zero =>
    have h0 : S e d 0 = 0 := by simp [S]
    refine ⟨by simp [scan, h0], ?_, ⟨0, le_rfl, by simp [scan, h0]⟩, ?_, ⟨0, le_rfl, by simp [scan, h0]⟩⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp [scan, h0]
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp [scan, h0]
  | succ k ih =>
    obtain ⟨h1, h2, ⟨a, ha, ha'⟩, h4, ⟨b, hb, hb'⟩⟩ := ih
    rcases hs : scan e d k with ⟨s, lo, hi⟩
    rw [hs] at h1 h2 ha' h4 hb'
    simp only at h1 h2 ha' h4 hb'
    have hS : S e d (k + 1) = S e d k + e k * e (k + d) := by
      simp [S, Finset.sum_range_succ]
    have hsc : scan e d (k + 1) =
        (s + e k * e (k + d), min lo (s + e k * e (k + d)), max hi (s + e k * e (k + d))) := by
      simp only [scan, hs]
    rw [hsc]
    simp only
    rw [h1] at hsc ⊢
    rw [← hS]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact le_trans (min_le_left _ _) (h2 j (by omega))
      · obtain rfl : j = k + 1 := by omega
        exact min_le_right _ _
    · rcases le_total lo (S e d (k + 1)) with h | h
      · exact ⟨a, by omega, by rw [min_eq_left h, ha']⟩
      · exact ⟨k + 1, le_rfl, min_eq_right h⟩
    · intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact le_trans (h4 j (by omega)) (le_max_left _ _)
      · obtain rfl : j = k + 1 := by omega
        exact le_max_right _ _
    · rcases le_total hi (S e d (k + 1)) with h | h
      · exact ⟨k + 1, le_rfl, max_eq_right h⟩
      · exact ⟨b, by omega, by rw [max_eq_left h, hb']⟩

lemma window (e : ℕ → ℤ) (d d1 m : ℕ) :
    ∑ i ∈ Finset.range m, e (i + d1) * e (i + (d1 + d)) = S e d (d1 + m) - S e d d1 := by
  simp only [S]
  rw [Finset.sum_range_add]
  have : ∀ i, e (d1 + i) * e (d1 + i + d) = e (i + d1) * e (i + (d1 + d)) := by
    intro i
    rw [show d1 + i = i + d1 by omega, show i + d1 + d = i + (d1 + d) by omega]
  simp only [this]
  ring

lemma fast_term (N : ℕ) (e : ℕ → ℤ) (j : ℕ) :
    (let d := j + 1
     let (_, lo, hi) := scan e d (N - d)
     (hi - lo).toNat) =
    ((scan e (j + 1) (N - (j + 1))).2.2 - (scan e (j + 1) (N - (j + 1))).2.1).toNat := by
  rfl

end HV26mo256996

open HV26mo256996 in
theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  apply le_antisymm
  · -- brute ≤ fast
    apply Finset.sup_le
    intro d2 hd2
    apply Finset.sup_le
    intro d1 hd1
    apply Finset.sup_le
    intro m hm
    simp only [Finset.mem_range] at hd2 hd1 hm
    obtain ⟨d, rfl⟩ : ∃ d, d2 = d1 + d := ⟨d2 - d1, by omega⟩
    rw [window]
    obtain ⟨_, h2, _, h4, _⟩ := scan_spec e d (N - d)
    have hd : 1 ≤ d := by omega
    have hj : d - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun j =>
      (let d := j + 1
       let (_, lo, hi) := scan e d (N - d)
       (hi - lo).toNat)) hj)
    rw [fast_term]
    rw [show d - 1 + 1 = d by omega]
    have a1 := h2 (d1 + m) (by omega)
    have a2 := h2 d1 (by omega)
    have a3 := h4 (d1 + m) (by omega)
    have a4 := h4 d1 (by omega)
    omega
  · -- fast ≤ brute
    apply Finset.sup_le
    intro j hj
    change ((scan e (j + 1) (N - (j + 1))).2.2 - (scan e (j + 1) (N - (j + 1))).2.1).toNat ≤ _
    simp only [Finset.mem_range] at hj
    obtain ⟨_, _, ⟨a, ha, ha'⟩, _, ⟨b, hb, hb'⟩⟩ := scan_spec e (j + 1) (N - (j + 1))
    rw [ha', hb']
    rcases le_or_gt (S e (j + 1) b - S e (j + 1) a) 0 with h | h
    · rw [Int.toNat_of_nonpos h]
      exact Nat.zero_le _
    · -- pick x = min a b, y = max a b
      have hab : a ≠ b := by
        intro hab; subst hab; simp at h
      set x := min a b with hx
      set y := max a b with hy
      have hxy : x < y := by omega
      have key : (S e (j + 1) b - S e (j + 1) a).toNat ≤
          (S e (j + 1) (x + (y - x)) - S e (j + 1) x).natAbs := by
        rw [show x + (y - x) = y by omega]
        rcases le_total a b with h' | h'
        · rw [show x = a by omega, show y = b by omega]
          omega
        · rw [show x = b by omega, show y = a by omega]
          omega
      refine le_trans key ?_
      rw [← window]
      have m1 : x + (j + 1) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have m2 : x ∈ Finset.range (x + (j + 1)) := Finset.mem_range.mpr (by omega)
      have m3 : y - x ∈ Finset.range (N - (x + (j + 1)) + 1) := Finset.mem_range.mpr (by omega)
      refine le_trans ?_ (Finset.le_sup m1)
      refine le_trans ?_ (Finset.le_sup m2)
      exact Finset.le_sup
        (f := fun m => ((Finset.range m).sum (fun i => e (i + x) * e (i + (x + (j + 1))))).natAbs) m3
