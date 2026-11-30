import OMAStatements.S_mo_63949
import Mathlib

open OMA.S_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x h
  have hev : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds h] with z hz
    have e : (fun z : ℝ => |z - p|) =ᶠ[nhds z] fun z => z - p := by
      filter_upwards [lt_mem_nhds hz] with w hw
      exact abs_of_pos (by linarith)
    rw [e.deriv_eq]
    simp
  refine ⟨hev.eq_of_nhds, ?_⟩
  rw [hev.deriv_eq]
  simp
