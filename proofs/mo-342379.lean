import OMAStatements.S_mo_342379
import Mathlib

open OMA.S_mo_342379

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d h0 h1 e1 e2 e3 e4
  have hp : (a*d)*(b*c) ≤ ε*ε := by
    calc (a*d)*(b*c) ≤ |(a * d) * (b * c)| := le_abs_self _
      _ = |a * d| * |b * c| := abs_mul _ _
      _ ≤ ε*ε := mul_le_mul e2 e3 (abs_nonneg _) h0
  have hac : 1/2 < a*c := by have := (abs_le.mp e1).2; linarith
  have hbd : 1/2 < b*d := by have := (abs_le.mp e4).2; linarith
  have hm := mul_lt_mul'' hac hbd (by norm_num) (by norm_num)
  nlinarith
