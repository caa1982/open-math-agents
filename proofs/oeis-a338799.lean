import OMAStatements.S_oeis_a338799
import Mathlib

open OMA.S_oeis_a338799

theorem OMA.solution : type_of% @OMA.S_oeis_a338799.main := by
  intro hL n hn
  have key : ∀ v p q, Represents n v p → Represents n v q → p = q := by
    rintro v ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hab, hp⟩ ⟨hc, hcd, hq⟩
    simp only at ha hab hp hc hcd hq
    have hn0 : n ≠ 0 := by omega
    have inj : ∀ x y : ℕ, x ^ n = y ^ n → x = y := fun x y h => Nat.pow_left_injective hn0 h
    by_contra hne
    have hac : a ≠ c := by
      intro h; subst h
      have := inj b d (by omega)
      exact hne (by rw [this])
    have had : a ≠ d := by
      intro h; subst h
      have := inj b c (by omega)
      apply hne; ext <;> simp <;> omega
    have hbc : b ≠ c := by
      intro h; subst h
      have := inj a d (by omega)
      apply hne; ext <;> simp <;> omega
    have hbd : b ≠ d := by
      intro h; subst h
      have := inj a c (by omega)
      exact hac this
    have := hL n 2 2 ![a, b] ![c, d] (by omega) (by norm_num) (by norm_num)
      (by intro i; fin_cases i <;> simp <;> omega)
      (by intro j; fin_cases j <;> simp <;> omega)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> assumption)
      (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    omega
  refine ⟨fun v p hp q hq => key v p q hp hq, ?_⟩
  unfold a
  rw [dif_neg]
  rintro ⟨_, v, p, q, hp, hq, -, -, -, -, hne⟩
  exact hne (key v p q hp hq)
