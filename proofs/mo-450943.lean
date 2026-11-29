import OMAStatements.S_mo_450943
import Mathlib

open OMA.S_mo_450943

theorem OMA.solution : type_of% @OMA.S_mo_450943.main := by
  let u : ℕ → ℤ := fun v => 64 * (v : ℤ) + 13
  let f : ℕ → ℤ × ℤ := fun v => (9 * u v ^ 4 + 8 * u v, 27 * u v ^ 6 + 36 * u v ^ 3 + 8)
  have hu : ∀ v, 13 ≤ u v := fun v => by simp only [u]; omega
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro a b hab
    have h1 : 9 * u a ^ 4 + 8 * u a = 9 * u b ^ 4 + 8 * u b := congrArg Prod.fst hab
    have ha := hu a
    have hb := hu b
    have key : u a = u b := by
      rcases lt_trichotomy (u a) (u b) with h | h | h
      · exfalso
        have : u a ^ 4 < u b ^ 4 := pow_lt_pow_left₀ h (by omega) (by norm_num)
        omega
      · exact h
      · exfalso
        have : u b ^ 4 < u a ^ 4 := pow_lt_pow_left₀ h (by omega) (by norm_num)
        omega
    simp only [u] at key
    exact_mod_cast (by omega : (a : ℤ) = b)
  · intro v
    have h13 := hu v
    refine ⟨?_, -9 * (12288 * (v : ℤ) ^ 3 + 7488 * (v : ℤ) ^ 2 + 1521 * v + 103), ?_, ?_⟩
    · show 27 * u v ^ 6 + 36 * u v ^ 3 + 8 ≠ -1
      have h6 : 0 < u v ^ 6 := by positivity
      have h3 : 0 < u v ^ 3 := by positivity
      omega
    · have : (0 : ℤ) ≤ v := by positivity
      nlinarith [pow_nonneg this 2, pow_nonneg this 3]
    · show -9 * (12288 * (v : ℤ) ^ 3 + 7488 * (v : ℤ) ^ 2 + 1521 * v + 103) *
        ((9 * u v ^ 4 + 8 * u v) ^ 3 - (27 * u v ^ 6 + 36 * u v ^ 3 + 8) ^ 2) =
        27 * u v ^ 6 + 36 * u v ^ 3 + 8 + 1
      simp only [u]
      ring
