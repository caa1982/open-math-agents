import OMAStatements.S_mo_416846
import Mathlib

open OMA.S_mo_416846

theorem OMA.solution : type_of% @OMA.S_mo_416846.main := by
  refine ⟨fun ε l μ ν h1 h2 h3 => ⟨by linarith, by linarith, by linarith⟩,
    ⟨1 / 100, 1, 1 / 10, 1 / 10, by norm_num⟩⟩
