import OMAStatements.S_mo_336543
import Mathlib

open OMA.S_mo_336543

/-- Six points in the plane: `±e₁`, `±e₂`, `±(e₁ + e₂)`. -/
def mo336543_x : Fin 6 → Fin 2 → ℝ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]]

theorem mo336543_relu (t : ℝ) : max 0 t - max 0 (-t) = t := by
  rcases le_total 0 t with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem mo336543_nopos : NoPositiveMultiple mo336543_x := by
  intro i j hij α hα h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [mo336543_x] at hij h0 h1 <;> linarith

/-- ReLU fails: `relu(t) - relu(-t) = t`, so with the six points `±e₁, ±e₂, ±(e₁ + e₂)`
(no point is a positive multiple of another) the functions satisfy
`f₁ - f₂ + f₃ - f₄ - f₅ + f₆ = w₁ + w₂ - (w₁ + w₂) = 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336543.main) := by
  rintro ⟨-, hrelu, -⟩
  have hli := hrelu 6 2 mo336543_x mo336543_nopos
  rw [Fintype.linearIndependent_iff] at hli
  have := hli ![1, -1, 1, -1, -1, 1] (by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, mo336543_x]
    simp
    have h1 := mo336543_relu (w 0)
    have h2 := mo336543_relu (w 1)
    have h3 := mo336543_relu (w 0 + w 1)
    rw [neg_add] at h3
    linarith) 0
  simp at this
