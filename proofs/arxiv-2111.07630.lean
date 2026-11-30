import OMAStatements.S_arxiv_2111_07630
import Mathlib

open OMA.S_arxiv_2111_07630

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630.main := by
  intro u a b hu hb
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.sub_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_succ] at hu hb ⊢
  constructor
  · linear_combination (-(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) * hu + (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
  · linear_combination (-(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) * hu + (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
