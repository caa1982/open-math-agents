import OMAStatements.S_oeis_a363415
import Mathlib

open OMA.S_oeis_a363415

namespace A363415D

abbrev F := ZMod 139

def st (k : ℕ) (x : F × F) : F × F := (x.1 - 5 * (k : F) * x.2, x.2 + (k : F) * x.1)

def s : ℕ → F × F
  | 0 => (1, 0)
  | n + 1 => st (n + 1) (s n)

lemma val_succ (n : ℕ) : value ℤ (n + 1) = value ℤ n * factor ℤ ((n + 1 : ℕ) : ℤ) := by
  simp only [value, Finset.prod_range_succ]

lemma link (n : ℕ) : ((A n : ℤ) : F) = (s n).1 ∧ ((B n : ℤ) : F) = (s n).2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [A, B] at ih ⊢
    rw [val_succ]
    simp only [s, st, factor, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ← ih.1, ← ih.2]
    push_cast
    constructor <;> ring

lemma st_two (k : ℕ) (x : F × F) : st k ((2 : F) * x.1, (2 : F) * x.2) = ((2 : F) * (st k x).1, (2 : F) * (st k x).2) := by
  simp only [st, Prod.mk.injEq]
  constructor <;> ring

lemma s139 : s 139 = (2, 0) := by decide +kernel

lemma period (n : ℕ) : s (n + 139) = ((2 : F) * (s n).1, (2 : F) * (s n).2) := by
  induction n with
  | zero => rw [s139]; rfl
  | succ n ih =>
    have e : n + 1 + 139 = (n + 139) + 1 := by omega
    rw [e]
    show st (n + 139 + 1) (s (n + 139)) = _
    rw [ih, st_two]
    have h : ((n + 139 + 1 : ℕ) : F) = ((n + 1 : ℕ) : F) := by
      push_cast
      have : ((139 : ℕ) : F) = 0 := ZMod.natCast_self 139
      push_cast at this
      rw [this]; ring
    simp only [st, s, h]

lemma small : ∀ n < 139, (s n).1 ≠ 0 := by decide +kernel

lemma ne (n : ℕ) : (s n).1 ≠ 0 := by
  have : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 139 with h | h
    · exact small n h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 139 := ⟨n - 139, by omega⟩
      rw [period]
      exact mul_ne_zero (by decide) (ih m (by omega))

lemma typeOne : TypeOne 139 := by
  intro n hd
  have h0 : ((A n : ℤ) : F) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (A n) 139).mpr (by exact_mod_cast hd)
  exact ne n ((link n).1 ▸ h0)

end A363415D

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363415.main) := by
  intro h
  have h1 := (h 139 (by norm_num) (by norm_num)).mp A363415D.typeOne
  exact absurd h1 (by decide)
