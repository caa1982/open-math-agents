import OMAStatements.S_mo_333932
import Mathlib

open OMA.S_mo_333932

lemma key333 (lo hi z a b : ℝ) (h : lo ≤ hi) :
    relu (a * clip lo hi z + b) =
      clip (min (relu (a * lo + b)) (relu (a * hi + b)))
        (max (relu (a * lo + b)) (relu (a * hi + b))) (a * z + b) := by
  rcases le_total 0 a with ha | ha
  · have e1 : a * lo ≤ a * hi := mul_le_mul_of_nonneg_left h ha
    rcases le_total z lo with hz | hz
    · have e2 : a * z ≤ a * lo := mul_le_mul_of_nonneg_left hz ha
      have c : clip lo hi z = lo := by
        simp only [clip, max_def, min_def]; split_ifs <;> linarith
      rw [c]; simp only [clip, relu, max_def, min_def]; split_ifs <;> linarith
    · rcases le_total z hi with hz' | hz'
      · have e2 : a * lo ≤ a * z := mul_le_mul_of_nonneg_left hz ha
        have e3 : a * z ≤ a * hi := mul_le_mul_of_nonneg_left hz' ha
        have c : clip lo hi z = z := by
          simp only [clip, max_def, min_def]; split_ifs <;> linarith
        rw [c]; simp only [clip, relu, max_def, min_def]; split_ifs <;> linarith
      · have e3 : a * hi ≤ a * z := mul_le_mul_of_nonneg_left hz' ha
        have c : clip lo hi z = hi := by
          simp only [clip, max_def, min_def]; split_ifs <;> linarith
        rw [c]; simp only [clip, relu, max_def, min_def]; split_ifs <;> linarith
  · have e1 : a * hi ≤ a * lo := mul_le_mul_of_nonpos_left h ha
    rcases le_total z lo with hz | hz
    · have e2 : a * lo ≤ a * z := mul_le_mul_of_nonpos_left hz ha
      have c : clip lo hi z = lo := by
        simp only [clip, max_def, min_def]; split_ifs <;> linarith
      rw [c]; simp only [clip, relu, max_def, min_def]; split_ifs <;> linarith
    · rcases le_total z hi with hz' | hz'
      · have e2 : a * z ≤ a * lo := mul_le_mul_of_nonpos_left hz ha
        have e3 : a * hi ≤ a * z := mul_le_mul_of_nonpos_left hz' ha
        have c : clip lo hi z = z := by
          simp only [clip, max_def, min_def]; split_ifs <;> linarith
        rw [c]; simp only [clip, relu, max_def, min_def]; split_ifs <;> linarith
      · have e3 : a * z ≤ a * hi := mul_le_mul_of_nonpos_left hz' ha
        have c : clip lo hi z = hi := by
          simp only [clip, max_def, min_def]; split_ifs <;> linarith
        rw [c]; simp only [clip, relu, max_def, min_def]; split_ifs <;> linarith

lemma fold333 (x : ℝ) : ∀ (layers : List (ℝ × ℝ)) (y : ℝ) (s : State), s.lo ≤ s.hi →
    y = s.value x →
    layers.foldl (fun y p => relu (p.1 * y + p.2)) y = (layers.foldl State.step s).value x := by
  intro layers
  induction layers with
  | nil => intro y s _ hy; simpa using hy
  | cons p rest ih =>
    intro y s hs hy
    simp only [List.foldl_cons]
    apply ih
    · simp only [State.step]; exact min_le_max
    · rw [hy]
      simp only [State.value, State.step]
      rw [key333 _ _ _ _ _ hs]
      congr 1
      ring

lemma arc333 (t : ℝ) (ht : 0 < t) : Real.arctan (2 * t) < 2 * Real.arctan t := by
  have hxy : t * (t / (1 + 2 * t ^ 2)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by positivity)]; nlinarith
  have hadd := Real.arctan_add hxy
  have e : (t + t / (1 + 2 * t ^ 2)) / (1 - t * (t / (1 + 2 * t ^ 2))) = 2 * t := by
    have h3 : (1 + t ^ 2) ≠ 0 := by positivity
    have h4 : (1 + 2 * t ^ 2) ≠ 0 := by positivity
    rw [div_eq_iff (by linarith)]
    field_simp
    ring
  rw [e] at hadd
  have hlt : t / (1 + 2 * t ^ 2) < t := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos ht (pow_pos ht 2)]
  have := Real.arctan_strictMono hlt
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_333932.main := by
  refine ⟨fun l r x layers hl hr => ?_, fun s hs => ?_⟩
  · apply fold333 x layers x (initial l r) (by simp only [initial]; linarith)
    simp only [State.value, initial, clip]
    rw [one_mul, add_zero, min_eq_right hr, max_eq_right hl]
  · simp only [oneLayerMean]
    have h1 := arc333 (1 / s) (by positivity)
    rw [show 2 * (1 / s) = 2 / s by ring] at h1
    have hpi := Real.pi_pos
    rw [add_lt_add_iff_left, div_lt_div_iff_of_pos_right hpi]
    simp only [zero_div, Real.arctan_zero, sub_zero]
    linarith
