import OMAStatements.S_arxiv_2209_06667
import Mathlib

open OMA.S_arxiv_2209_06667

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667.main := by
  intro V κ K s q hV hκ hK hs hq hV4 heq
  by_contra h
  push_neg at h
  have h1 : s / (K + s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hV4' : 4 ≤ V * (1 + 2 * κ) := by
    rw [div_le_iff₀ (by linarith)] at hV4; linarith
  have h2 : (s / (K + s)) / V ≤ (1 + 2 * κ) / 4 := by
    rw [div_le_iff₀ hV]; nlinarith
  have h3 : 1 / 3 < q / (1 + q) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have h4 : κ / 2 ≤ 2 * κ * q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/4 ≤ q ^ 2 by nlinarith) hκ]
  linarith
