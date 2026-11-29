import OMAStatements.S_mo_453387
import Mathlib

open OMA.S_mo_453387

theorem mo453387_pow (a : ℕ) (f : ℕ → ℕ) (hf : ∀ n, 0 < n → 0 < f n ∧ f (f n) = a * n) :
    ∀ m n, 0 < n → f (a ^ m * n) = a ^ m * f n := by
  intro m
  induction m with
  | zero => intro n _; simp
  | succ m ih =>
    intro n hn
    have h1 : f (a * n) = a * f n := by
      rw [← (hf n hn).2, (hf (f n) (hf n hn).1).2]
    rw [pow_succ, mul_assoc, ih (a * n) ?_, h1, mul_assoc]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp at h1
      have := (hf n hn).2
      have := (hf (f n) (hf n hn).1).1
      simp_all
    · exact Nat.mul_pos ha hn

theorem OMA.solution : type_of% @OMA.S_mo_453387.main := by
  intro a ha f
  constructor
  · intro hf
    have hp := mo453387_pow a f hf
    have h1 : ∀ n, 0 < n → f (a * n) = a * f n := fun n hn => by simpa using hp 1 n hn
    refine ⟨{y | ¬ a ∣ y ∧ ¬ a ∣ f y}, f, fun x hx => hx.1, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      refine ⟨hx.2, ?_⟩
      intro hm
      apply hm.2
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hx.1 (h ▸ dvd_zero a))
      rw [(hf x hx0).2]
      exact dvd_mul_right a x
    · intro x hx y hy hxy
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hx.1 (h ▸ dvd_zero a))
      have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => hy.1 (h ▸ dvd_zero a))
      have := congrArg f hxy
      rw [(hf x hx0).2, (hf y hy0).2] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro y hy
      obtain ⟨hy1, hy2⟩ := hy
      have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => hy1 (h ▸ dvd_zero a))
      have hdy : a ∣ f y := by
        by_contra h
        exact hy2 ⟨hy1, h⟩
      obtain ⟨z, hz⟩ := hdy
      have hfy := (hf y hy0)
      have hz0 : 0 < z := by
        rcases Nat.eq_zero_or_pos z with h | h
        · rw [h, mul_zero] at hz; omega
        · exact h
      have hfz : f z = y := by
        have := hfy.2
        rw [hz, h1 z hz0] at this
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hza : ¬ a ∣ z := by
        rintro ⟨w, rfl⟩
        have hw0 : 0 < w := Nat.pos_of_mul_pos_left hz0
        rw [h1 w hw0] at hfz
        exact hy1 ⟨f w, hfz.symm⟩
      exact ⟨z, ⟨hza, by rw [hfz]; exact hy1⟩, hfz⟩
    · intro m x hx
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hx.1 (h ▸ dvd_zero a))
      refine ⟨hp m x hx0, ?_⟩
      rw [hp m (f x) (hf x hx0).1, (hf x hx0).2, pow_succ, mul_assoc]
  · rintro ⟨M, u, hM, hbij, hfe⟩
    intro n hn
    obtain ⟨m, y, hy, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.1 hn) a
      (by omega)
    have hapos : 0 < a ^ m := pow_pos (by omega) m
    by_cases hyM : y ∈ M
    · have hu := hbij.mapsTo hyM
      have hu0 : 0 < u y := Nat.pos_of_ne_zero (fun h => hu.1 (h ▸ dvd_zero a))
      refine ⟨by rw [(hfe m y hyM).1]; exact Nat.mul_pos hapos hu0, ?_⟩
      rw [(hfe m y hyM).1, (hfe m y hyM).2, pow_succ]; ring
    · obtain ⟨x, hxM, rfl⟩ := hbij.surjOn ⟨hy, hyM⟩
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hM x hxM (h ▸ dvd_zero a))
      refine ⟨by rw [(hfe m x hxM).2]; exact Nat.mul_pos (pow_pos (by omega) _) hx0, ?_⟩
      rw [(hfe m x hxM).2, (hfe (m + 1) x hxM).1, pow_succ]; ring
