import OMAStatements.S_mo_415671
import Mathlib

open OMA.S_mo_415671

def g54 (d : ℕ) : ℕ :=
  if d = 6 then 1 else if d = 18 then 5 else if d = 54 then 7 else if d = 2 then 3 else
  if d = 3 then 2 else if d = 9 then 4 else if d = 27 then 8 else 6

theorem d54 : Nat.divisors 54 = {1, 2, 3, 6, 9, 18, 27, 54} := by decide

theorem d36 : Nat.divisors 36 = {1, 2, 3, 4, 6, 9, 12, 18, 36} := by decide

theorem cop6 : ∀ v ∈ Finset.Icc 1 9, Nat.Coprime 6 v → v = 1 ∨ v = 5 ∨ v = 7 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_415671.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hb, hc⟩
    rw [d36] at hb hc
    have hcard : (({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ)).card = 9 := by decide
    rw [hcard] at hb
    have key : ∀ d ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ), 6 ∣ d →
        f d = 1 ∨ f d = 5 ∨ f d = 7 := by
      intro d hd h6
      apply cop6
      · exact hb.mapsTo (Finset.mem_coe.2 hd)
      · exact Nat.Coprime.coprime_dvd_left h6 (hc d hd)
    have m6 : (6 : ℕ) ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) := by decide
    have m12 : (12 : ℕ) ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) := by decide
    have m18 : (18 : ℕ) ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) := by decide
    have m36 : (36 : ℕ) ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) := by decide
    have i1 : f 6 ≠ f 12 := fun h =>
      absurd (hb.injOn (Finset.mem_coe.2 m6) (Finset.mem_coe.2 m12) h) (by norm_num)
    have i2 : f 6 ≠ f 18 := fun h =>
      absurd (hb.injOn (Finset.mem_coe.2 m6) (Finset.mem_coe.2 m18) h) (by norm_num)
    have i3 : f 6 ≠ f 36 := fun h =>
      absurd (hb.injOn (Finset.mem_coe.2 m6) (Finset.mem_coe.2 m36) h) (by norm_num)
    have i4 : f 12 ≠ f 18 := fun h =>
      absurd (hb.injOn (Finset.mem_coe.2 m12) (Finset.mem_coe.2 m18) h) (by norm_num)
    have i5 : f 12 ≠ f 36 := fun h =>
      absurd (hb.injOn (Finset.mem_coe.2 m12) (Finset.mem_coe.2 m36) h) (by norm_num)
    have i6 : f 18 ≠ f 36 := fun h =>
      absurd (hb.injOn (Finset.mem_coe.2 m18) (Finset.mem_coe.2 m36) h) (by norm_num)
    have k1 := key 6 m6 (by norm_num)
    have k2 := key 12 m12 (by norm_num)
    have k3 := key 18 m18 (by norm_num)
    have k4 := key 36 m36 (by norm_num)
    omega
  · refine ⟨g54, ?_, ?_⟩
    · rw [d54]
      have hcard : (({1, 2, 3, 6, 9, 18, 27, 54} : Finset ℕ)).card = 8 := by decide
      rw [hcard]
      have hm : ∀ x ∈ ({1, 2, 3, 6, 9, 18, 27, 54} : Finset ℕ), g54 x ∈ Finset.Icc 1 8 := by decide
      have hi : ∀ x ∈ ({1, 2, 3, 6, 9, 18, 27, 54} : Finset ℕ),
          ∀ y ∈ ({1, 2, 3, 6, 9, 18, 27, 54} : Finset ℕ), g54 x = g54 y → x = y := by decide
      have hs : ∀ y ∈ Finset.Icc 1 8, ∃ x ∈ ({1, 2, 3, 6, 9, 18, 27, 54} : Finset ℕ), g54 x = y := by
        decide
      refine ⟨fun x hx => hm x hx, fun x hx y hy h => hi x hx y hy h, fun y hy => ?_⟩
      obtain ⟨x, hx, h⟩ := hs y hy
      exact ⟨x, hx, h⟩
    · rw [d54]
      decide
