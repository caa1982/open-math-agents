import OMAStatements.S_mo_227711
import Mathlib

open OMA.S_mo_227711

lemma hv21_card_signs (n : ℕ) : (signs n).card = 2 ^ n := by
  unfold signs
  rw [Fintype.card_piFinset]
  simp

lemma hv21_ent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hinj : ∀ v ∈ signs n, ∀ w ∈ signs n, M.mulVec v = M.mulVec w → v = w) :
    entropy M = n := by
  have hprob : ∀ y ∈ (signs n).image M.mulVec, prob M y = 1 / 2 ^ n := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have : (signs n).filter (fun w => M.mulVec w = M.mulVec v) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, h⟩
        exact hinj w hw v hv h
      · rintro rfl
        exact ⟨hv, rfl⟩
    unfold prob
    rw [this, Finset.card_singleton]
    simp
  have hcard : ((signs n).image M.mulVec).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn, hv21_card_signs]
    intro v hv w hw h
    exact hinj v hv w hw h
  unfold entropy
  rw [Finset.sum_congr rfl (fun y hy => by rw [hprob y hy])]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have h2 : Real.logb 2 (1 / 2 ^ n) = -(n : ℝ) := by
    rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  rw [h2]
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp

/-- The singular sign matrix: rows 0 to 3 are orthogonal to (1,1,1,1,2), row 4 repeats row 0.
Its kernel is spanned by (1,1,1,1,2), which contains no nonzero vector with entries in {-2,0,2},
so v maps to M v injectively on sign vectors although det M = 0. -/
def hv21M : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 1, -1, -1; 1, 1, -1, 1, -1; 1, -1, 1, 1, -1; -1, 1, 1, 1, -1; 1, 1, 1, -1, -1]

lemma hv21_inj : ∀ v ∈ signs 5, ∀ w ∈ signs 5, hv21M.mulVec v = hv21M.mulVec w → v = w := by
  intro v hv w hw h
  simp only [signs, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at hv hw
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp [hv21M, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at e0 e1 e2 e3
  have a0 := hv 0; have a1 := hv 1; have a2 := hv 2; have a3 := hv 3; have a4 := hv 4
  have b0 := hw 0; have b1 := hw 1; have b2 := hw 2; have b3 := hw 3; have b4 := hw 4
  funext i
  fin_cases i <;> simp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  refine ⟨?_, ?_⟩
  · intro n M _ hdet
    apply hv21_ent
    intro v _ w _ h
    have h0 : M.mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  · refine ⟨hv21M, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hv21M]
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 4) (by decide) (by
        funext k; fin_cases k <;> rfl)
    · rw [hv21_ent hv21M hv21_inj]
      norm_num
