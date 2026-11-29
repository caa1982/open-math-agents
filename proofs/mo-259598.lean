import OMAStatements.S_mo_259598
import Mathlib

open OMA.S_mo_259598

/-!
Counterexample: the two-point space `Bool` with `p₀ = p₁` uniform (both masses `1/2` everywhere),
statistic `T true = 1`, `T false = 0`, cutoff `k = 1`. The likelihood ratio is constantly `1`, hence
nondecreasing in `T`. A separating `c` would need `c ≤ 1` (at `true`, where `T = 1 ≥ k`) and
`1 < c` (at `false`, where `T = 0 < k`), which is impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259598.main) := by
  intro h
  have hp : IsProbabilityMass (fun _ : Bool => (1 / 2 : ℝ)) := by
    refine ⟨fun _ => by norm_num, ?_⟩
    simp only [Fintype.sum_bool]
    norm_num
  obtain ⟨c, h1, h2⟩ := h Bool (fun _ => 1 / 2) (fun _ => 1 / 2)
    (fun b => if b then 1 else 0) 1 hp hp (fun _ => by norm_num)
    (fun _ _ _ => le_refl _)
  have a := h1 true (by simp)
  have b := h2 false (by simp)
  norm_num at a b
  linarith
