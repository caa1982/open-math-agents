import OMAStatements.S_mo_385743
import Mathlib

open OMA.S_mo_385743

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  let F : DihedralGroup 0 → DihedralGroup 0
    | DihedralGroup.r z => DihedralGroup.r (m * z)
    | DihedralGroup.sr z => DihedralGroup.sr (m * z)
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := F
      map_one' := by
        show DihedralGroup.r (m * 0) = DihedralGroup.r 0
        rw [mul_zero]
      map_mul' := by
        rintro (a | a) (b | b)
        · show DihedralGroup.r (m * (a + b)) = DihedralGroup.r (m * a) * DihedralGroup.r (m * b)
          rw [DihedralGroup.r_mul_r, mul_add]
        · show DihedralGroup.sr (m * (b - a)) = DihedralGroup.r (m * a) * DihedralGroup.sr (m * b)
          rw [DihedralGroup.r_mul_sr, mul_sub]
        · show DihedralGroup.sr (m * (a + b)) = DihedralGroup.sr (m * a) * DihedralGroup.r (m * b)
          rw [DihedralGroup.sr_mul_r, mul_add]
        · show DihedralGroup.r (m * (b - a)) = DihedralGroup.sr (m * a) * DihedralGroup.sr (m * b)
          rw [DihedralGroup.sr_mul_sr, mul_sub] }
  refine ⟨φ, ?_, fun z => rfl, fun z => rfl⟩
  rintro (a | a) (b | b) h
  · have h' : m * a = m * b := DihedralGroup.r.inj h
    rw [mul_left_cancel₀ hm h']
  · exact absurd h (by simp [φ, F])
  · exact absurd h (by simp [φ, F])
  · have h' : m * a = m * b := DihedralGroup.sr.inj h
    rw [mul_left_cancel₀ hm h']
