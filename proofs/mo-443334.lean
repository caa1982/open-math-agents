import OMAStatements.S_mo_443334
import Mathlib

open OMA.S_mo_443334

lemma mo443334_nonsq : ¬ IsSquare (-5 : ℤ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

lemma mo443334_no12 (x y : ℤ) (h : x * x - (-5) * y * y = 12) : False := by
  have hy : y * y ≤ 2 := by nlinarith [mul_self_nonneg x]
  have hy1 : -1 ≤ y := by nlinarith
  have hy2 : y ≤ 1 := by nlinarith
  have hx : x * x ≤ 12 := by nlinarith [mul_self_nonneg y]
  have hx1 : -3 ≤ x := by nlinarith
  have hx2 : x ≤ 3 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443334.main) := by
  intro h
  have hP := h (-5) mo443334_nonsq 2 ⟨1, 1⟩
  obtain ⟨g, hg⟩ := hP.principal
  have hgI : g ∈ Ideal.span ({(2 : Zsqrtd (-5))} : Set (Zsqrtd (-5))) ⊓
      Ideal.span ({(⟨1, 1⟩ : Zsqrtd (-5))} : Set (Zsqrtd (-5))) := by
    rw [hg]; exact Submodule.mem_span_singleton_self g
  have h6 : (6 : Zsqrtd (-5)) ∈ Ideal.span ({(2 : Zsqrtd (-5))} : Set (Zsqrtd (-5))) ⊓
      Ideal.span ({(⟨1, 1⟩ : Zsqrtd (-5))} : Set (Zsqrtd (-5))) := by
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨3, by decide⟩,
      Ideal.mem_span_singleton'.mpr ⟨⟨1, -1⟩, by decide⟩⟩
  have h24 : (⟨2, 2⟩ : Zsqrtd (-5)) ∈ Ideal.span ({(2 : Zsqrtd (-5))} : Set (Zsqrtd (-5))) ⊓
      Ideal.span ({(⟨1, 1⟩ : Zsqrtd (-5))} : Set (Zsqrtd (-5))) := by
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨⟨1, 1⟩, by decide⟩,
      Ideal.mem_span_singleton'.mpr ⟨2, by decide⟩⟩
  rw [hg] at h6 h24
  obtain ⟨c3, hc3⟩ := (Ideal.mem_span_singleton'.mp h6)
  obtain ⟨c4, hc4⟩ := (Ideal.mem_span_singleton'.mp h24)
  obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton'.mp hgI.1
  obtain ⟨c2, hc2⟩ := Ideal.mem_span_singleton'.mp hgI.2
  have n1 := congrArg Zsqrtd.norm hc1
  have n2 := congrArg Zsqrtd.norm hc2
  have n3 := congrArg Zsqrtd.norm hc3
  have n4 := congrArg Zsqrtd.norm hc4
  rw [Zsqrtd.norm_mul] at n1 n2 n3 n4
  have e2 : (2 : Zsqrtd (-5)).norm = 4 := by decide
  have eb : (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 := by decide
  have e6 : (6 : Zsqrtd (-5)).norm = 36 := by decide
  have e24 : (⟨2, 2⟩ : Zsqrtd (-5)).norm = 24 := by decide
  rw [e2] at n1
  rw [eb] at n2
  rw [e6] at n3
  rw [e24] at n4
  have hd : (-5 : ℤ) ≤ 0 := by norm_num
  have p3 := Zsqrtd.norm_nonneg hd c3
  have p4 := Zsqrtd.norm_nonneg hd c4
  have pg := Zsqrtd.norm_nonneg hd g
  have q4 : 1 ≤ c4.norm := by
    by_contra hc
    have hz : c4.norm = 0 := by omega
    rw [hz] at n4
    simp at n4
  have hN : g.norm ≤ 24 := by nlinarith
  have hN12 : g.norm = 12 := by
    have : g.norm = 12 ∨ g.norm = 24 ∨ g.norm = 0 := by omega
    rcases this with e | e | e
    · exact e
    · rw [e] at n3; omega
    · rw [e] at n3; omega
  exact mo443334_no12 g.re g.im (by rw [← hN12, Zsqrtd.norm_def])
