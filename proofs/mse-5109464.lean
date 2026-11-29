import OMAStatements.S_mse_5109464
import Mathlib

open OMA.S_mse_5109464

theorem OMA.key5109464 (P D X W : ℚ) (hD : D ≠ 0) (hW : W ≠ 0) :
    sextic (X / W) (P / D) =
      (X ^ 2 * D ^ 2 + 2 * P * X * W * D - (P ^ 2 + 4 * D ^ 2) * W ^ 2) *
        (P ^ 2 * X ^ 2 - 2 * P * X * W * D + (2 * D ^ 2 - P ^ 2) * W ^ 2) *
        ((2 * D ^ 2 - P ^ 2) * X ^ 2 + 4 * P * X * W * D - 8 * D ^ 2 * W ^ 2) /
        (W ^ 6 * D ^ 6) := by
  unfold sextic
  field_simp

theorem OMA.solution : type_of% @OMA.S_mse_5109464.main := by
  intro t
  have h1 : t ^ 2 + 1 ≠ 0 := by positivity
  have h1' : 1 + t ^ 2 ≠ 0 := by positivity
  have hp : param t = (t ^ 2 + 2 * t - 1) / (t ^ 2 + 1) := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · have hW : 2 * (t ^ 2 + 1) * (t ^ 2 + 2 * t - 1) ≠ 0 := by positivity
    have hx : x₁ t = ((t ^ 2 + 2 * t + 3) * (3 * t ^ 2 - 2 * t + 1)) /
        (2 * (t ^ 2 + 1) * (t ^ 2 + 2 * t - 1)) := rfl
    rw [hx, hp, OMA.key5109464 _ _ _ _ h1 hW]
    unfold y₁
    rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
    ring
  · have h2 : t - 1 ≠ 0 := sub_ne_zero.mpr h
    have hW : 2 * (t - 1) ≠ 0 := by positivity
    have hx : x₂ t = (t ^ 2 - 2 * t + 3) / (2 * (t - 1)) := rfl
    rw [hx, hp, OMA.key5109464 _ _ _ _ h1 hW]
    unfold y₂
    rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
    ring
  · have h3 : t + 1 ≠ 0 := fun e => h' (by linarith)
    have h3' : 1 + t ≠ 0 := fun e => h' (by linarith)
    have hW : 2 * t * (t + 1) ≠ 0 := by positivity
    have hx : x₃ t = (3 * t ^ 2 + 2 * t + 1) / (2 * t * (t + 1)) := rfl
    rw [hx, hp, OMA.key5109464 _ _ _ _ h1 hW]
    unfold y₃
    rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
    ring
