import OMAStatements.S_oeis_a047947
import Mathlib

open OMA.S_oeis_a047947

namespace OMA.S14B

open OMA.S_oeis_a047947

theorem adm (s : ℕ) : IsAdmissible ((Finset.range s).image (fun j => j * s.factorial)) := by
  intro p hp
  by_cases hps : p ≤ s
  · refine ⟨1, hp.one_lt, ?_⟩
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    have hd : p ∣ j * s.factorial :=
      Dvd.dvd.mul_left (Nat.dvd_factorial hp.pos hps) j
    rw [Nat.mod_eq_zero_of_dvd hd]
    omega
  · push Not at hps
    have hc : Finset.card (((Finset.range s).image (fun j => j * s.factorial)).image (· % p)) <
        (Finset.range p).card := by
      calc _ ≤ ((Finset.range s).image (fun j => j * s.factorial)).card := Finset.card_image_le
        _ ≤ (Finset.range s).card := Finset.card_image_le
        _ < (Finset.range p).card := by simpa using hps
    obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine ⟨r, Finset.mem_range.mp hr, ?_⟩
    intro a ha h
    exact hr' (Finset.mem_image.mpr ⟨a, ha, h⟩)

theorem big (s k : ℕ) (hs : 1 ≤ s) (hk : s * s.factorial ≤ k) : s ≤ widthMaximum k := by
  classical
  have hcard : ((Finset.range s).image (fun j => j * s.factorial)).card = s := by
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ (Nat.factorial_ne_zero s))]
    simp
  unfold widthMaximum
  calc s = ((Finset.range s).image (fun j => j * s.factorial)).card := hcard.symm
    _ ≤ _ := by
      apply Finset.le_sup
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, adm s⟩
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range] at hj ⊢
        have : j * s.factorial < s * s.factorial :=
          Nat.mul_lt_mul_of_pos_right hj (Nat.factorial_pos s)
        omega
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hs, by simp⟩

theorem fin (n : ℕ) : (widthsWithMaximum n).Finite := by
  apply (Finset.range ((n + 1) * (n + 1).factorial)).finite_toSet.subset
  intro k hk
  simp only [widthsWithMaximum, Set.mem_setOf_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  have := big (n + 1) k (by omega) (by omega)
  omega

end OMA.S14B

open OMA.S14B in
theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  refine ⟨fun n => (fin n.1).toFinset.card, fun n => ⟨fin n.1, rfl⟩, ?_⟩
  intro a ha
  funext n
  obtain ⟨h, h'⟩ := ha n
  exact h'
