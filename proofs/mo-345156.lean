import OMAStatements.S_mo_345156
import Mathlib

open OMA.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hd : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x ∧
      HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y := by
    intro x y
    constructor
    · have h := ((hasDerivAt_pow 2 x).add_const (y^2)).pow 2
      exact h.congr_deriv (by simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]; ring)
    · have h := ((hasDerivAt_pow 2 y).const_add (x^2)).pow 2
      exact h.congr_deriv (by simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]; ring)
  refine ⟨?_, hd, ?_, ?_, ?_, ?_⟩
  · unfold f
    fun_prop
  · intro x y
    simp only [f]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · constructor
      · intro h
        have h2 : x^2 + y^2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl, rfl⟩
        norm_num
    · intro h
      have h0 : 0 ≤ x^2 + y^2 := by positivity
      nlinarith
    · intro h
      rw [h]
      norm_num
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      have hpos : 0 < x^2 + y^2 := by
        rcases not_and_or.mp hne with h | h
        · have := sq_pos_of_ne_zero h
          nlinarith [sq_nonneg y]
        · have := sq_pos_of_ne_zero h
          nlinarith [sq_nonneg x]
      apply hne
      constructor
      · have : 4 * x = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · exact h
          · linarith
        linarith
      · have : 4 * y = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · exact h
          · linarith
        linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  · have h1 : (fun x => deriv (fun t => f (t,0)) x) = fun x => 4*x*(x^2+0^2) :=
      funext fun x => (hd x 0).1.deriv
    rw [h1]
    have h2 : HasDerivAt (fun x : ℝ => 4*x*(x^2+0^2)) 0 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul 4).mul (((hasDerivAt_pow 2 (0:ℝ)).add_const (0^2)))
      exact this.congr_deriv (by norm_num)
    rw [h2.deriv]
  · have h1 : (fun y => deriv (fun t => f (0,t)) y) = fun y => 4*y*(0^2+y^2) :=
      funext fun y => (hd 0 y).2.deriv
    rw [h1]
    have h2 : HasDerivAt (fun y : ℝ => 4*y*(0^2+y^2)) 0 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul 4).mul (((hasDerivAt_pow 2 (0:ℝ)).const_add (0^2)))
      exact this.congr_deriv (by norm_num)
    rw [h2.deriv]
