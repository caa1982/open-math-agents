import OMAStatements.S_mo_177761
import Mathlib

open OMA.S_mo_177761

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  set P : Polynomial K := Polynomial.X ^ Fintype.card K - Polynomial.X with hPdef
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hPdeg : P.natDegree = Fintype.card K := FiniteField.X_pow_card_sub_X_natDegree_eq K hq
  have hProots : P.roots.card = Fintype.card K := by
    rw [hPdef, FiniteField.roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ]
  constructor
  · rintro ⟨a, ha⟩
    have h1 : Polynomial.X - Polynomial.C a ∣ f := Polynomial.dvd_iff_isRoot.2 ha
    have h2 : Polynomial.X - Polynomial.C a ∣ P := by
      apply Polynomial.dvd_iff_isRoot.2
      simp [hPdef, FiniteField.pow_card]
    have h3 := dvd_gcd h1 h2
    have hg : gcd f P ≠ 0 := fun h => hP (zero_dvd_iff.1 (h ▸ gcd_dvd_right f P))
    have := Polynomial.natDegree_le_of_dvd h3 hg
    rw [Polynomial.natDegree_X_sub_C] at this
    omega
  · intro hpos
    have hdl := gcd_dvd_left f P
    have hdr := gcd_dvd_right f P
    generalize gcd f P = g at hpos hdl hdr
    obtain ⟨h, hh⟩ := hdr
    have hgh : g * h ≠ 0 := hh ▸ hP
    have hg : g ≠ 0 := left_ne_zero_of_mul hgh
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hgh
    have e1 : P.roots = g.roots + h.roots := by rw [hh]; exact Polynomial.roots_mul hgh
    have e2 : P.natDegree = g.natDegree + h.natDegree := by
      rw [hh]; exact Polynomial.natDegree_mul hg hh0
    have c1 := Polynomial.card_roots' g
    have c2 := Polynomial.card_roots' h
    have e3 := congrArg Multiset.card e1
    rw [Multiset.card_add] at e3
    have hpos' : 0 < g.roots.card := by omega
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 hpos'
    have hroot : g.IsRoot a := (Polynomial.mem_roots hg).1 ha
    obtain ⟨k, hk⟩ := hdl
    refine ⟨a, ?_⟩
    rw [hk, Polynomial.eval_mul, hroot.eq_zero, zero_mul]
