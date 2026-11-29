import OMAStatements.S_mo_60418
import Mathlib

open OMA.S_mo_60418

/-- Counterexample in the generic case: S = Bool with P true = 9/10, P false = 1/10, one sample,
threshold t = 1/2. Under P the sample is false with probability 1/10 and then the missing mass is
9/10 > 1/2; under the uniform law the missing mass after one sample is always exactly 1/2. So the
left side is 1/10 and the right side is 0: the uniform law does not stochastically dominate. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60418.main) := by
  intro h
  have := h Bool (fun b => if b then 9 / 10 else 1 / 10)
    (by intro s; split_ifs <;> norm_num) (by simp; norm_num) 1 (1 / 2)
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at this
  simp [Equiv.funUnique] at this
  norm_num at this
