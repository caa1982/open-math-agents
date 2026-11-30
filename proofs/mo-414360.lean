import OMAStatements.S_mo_414360
import Mathlib

open OMA.S_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hu
  have hneg : (-1 : R) = 1 := by
    have := hu (-1 : Rˣ)
    have h2 := congrArg (fun u : Rˣ => (u : R)) this
    simpa using h2
  refine ⟨CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_, ?_⟩
  · have : (2 : R) = 1 - (-1) := by rw [sub_neg_eq_add, one_add_one_eq_two]
    rw [this, hneg, sub_self]
  · rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    obtain ⟨z, hz⟩ := (Ideal.mem_jacobson_iff.mp hx) 1
    rw [Ideal.mem_bot, mul_one] at hz
    have hz1 : z * (x + 1) = 1 := by rw [mul_add, mul_one]; exact sub_eq_zero.mp hz
    have hzm : z - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
      have : z - 1 = -(z * x) := by
        have : z * x + z = 1 := by rw [← hz1, mul_add, mul_one]
        rw [← this]; abel
      rw [this]
      exact neg_mem (Ideal.mul_mem_left _ z hx)
    obtain ⟨w, hw⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson z hzm
    rw [Ideal.mem_bot] at hw
    have hw1 : w * z = 1 := sub_eq_zero.mp hw
    have hwx : w = x + 1 := by
      calc w = w * (z * (x + 1)) := by rw [hz1, mul_one]
        _ = (w * z) * (x + 1) := by rw [mul_assoc]
        _ = x + 1 := by rw [hw1, one_mul]
    have hunit : IsUnit (x + 1) := ⟨⟨x + 1, z, by rw [← hwx, hw1], hz1⟩, rfl⟩
    obtain ⟨u, hu'⟩ := hunit
    have := hu u
    rw [this] at hu'
    have : x + 1 = 1 := by rw [← hu']; rfl
    simpa using this
