import OMAStatements.S_mo_307081
import Mathlib

open OMA.S_mo_307081

/-!
True. `P = genPoly X - genPoly Y` has coefficient `[j ∈ X] - [j ∈ Y]` at `j < p`, so `P ≠ 0` as
`X ≠ Y`, and `P(1) = |X| - |Y| = 0`, so `1` is a root: multiplicity at least `1`. The multiplicity
of a root of a nonzero polynomial is at most its degree, which is at most `p - 1 < p`.
-/

namespace OMA.S_mo_307081

lemma coeff_gen (p : ℕ) (s : Finset (Fin p)) (j : Fin p) :
    (genPoly p s).coeff j.val = if j ∈ s then 1 else 0 := by
  simp [genPoly, Polynomial.coeff_X_pow, Fin.val_inj]

lemma eval_gen (p : ℕ) (s : Finset (Fin p)) : (genPoly p s).eval 1 = s.card := by
  simp [genPoly, Polynomial.eval_finsetSum]

lemma deg_gen (p : ℕ) (s : Finset (Fin p)) : (genPoly p s).natDegree ≤ p - 1 := by
  unfold genPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [Polynomial.natDegree_X_pow]
  have := i.isLt
  omega

end OMA.S_mo_307081

theorem OMA.solution : type_of% @OMA.S_mo_307081.main := by
  intro p n hp _ X Y hX hY hXY
  set P := genPoly p X - genPoly p Y with hPdef
  have hP0 : P ≠ 0 := by
    intro h0
    apply hXY
    ext j
    have hc := congrArg (fun q => Polynomial.coeff q j.val) h0
    simp only [hPdef, Polynomial.coeff_sub, coeff_gen, Polynomial.coeff_zero] at hc
    by_cases h1 : j ∈ X <;> by_cases h2 : j ∈ Y <;> simp [h1, h2] at hc ⊢
  have hroot : P.IsRoot 1 := by
    simp [Polynomial.IsRoot, hPdef, eval_gen, hX, hY]
  refine ⟨(Polynomial.rootMultiplicity_pos hP0).2 hroot, ?_⟩
  have h1 : Polynomial.rootMultiplicity 1 P ≤ P.natDegree := by
    rw [← Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' P)
  have h2 : P.natDegree ≤ p - 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (deg_gen p X) (deg_gen p Y))
  have := hp.two_le
  omega
