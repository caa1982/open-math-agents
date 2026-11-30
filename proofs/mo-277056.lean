import OMAStatements.S_mo_277056
import Mathlib

open OMA.S_mo_277056
open Filter
open scoped BigOperators Topology

namespace HV277056

noncomputable def W {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ x : Bits n, character S x * (if x i = true then (1 : ℝ) else 0)

theorem char_eq {n : ℕ} (S : Finset (Fin n)) (x : Bits n) :
    character S x = ∏ j, (if j ∈ S ∧ x j = true then (-1 : ℝ) else 1) := by
  rw [character, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2
  ext j
  simp

theorem W_eq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    W S i = ∏ j, (if j = i then (if i ∈ S then (-1 : ℝ) else 1)
      else (if j ∈ S then 0 else 2)) := by
  have hprod : ∀ x : Bits n, character S x * (if x i = true then (1 : ℝ) else 0) =
      ∏ j, ((if j ∈ S ∧ x j = true then (-1 : ℝ) else 1) *
        (if j = i then (if x j = true then 1 else 0) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, char_eq, Finset.prod_ite_eq' Finset.univ i]
    simp
  unfold W
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j (b : Bool) => (if j ∈ S ∧ b = true then (-1 : ℝ) else 1) *
        (if j = i then (if b = true then 1 else 0) else 1))]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  by_cases hj : j = i
  · subst hj; by_cases hs : j ∈ S <;> simp [hs]
  · by_cases hs : j ∈ S <;> simp [hj, hs] <;> norm_num

theorem W_zero {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hj : j ∈ S) (hji : j ≠ i) :
    W S i = 0 := by
  rw [W_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hj])

theorem W_single {n : ℕ} (i : Fin n) : W {i} i = -(2 : ℝ) ^ (n - 1) := by
  rw [W_eq, Fintype.prod_eq_mul_prod_compl i]
  simp only [if_true, Finset.mem_singleton]
  rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)) (fun j hj => by
    rw [Finset.mem_compl, Finset.mem_singleton] at hj
    simp [hj])]
  rw [Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  ring

theorem meas_eq {n : ℕ} (S : Finset (Fin n)) :
    measurement S = (∑ i : Fin n, (2 : ℝ) ^ i.val * W S i) / ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
  unfold measurement ramp
  congr 1
  have hidx : ∀ x : Bits n, (index x : ℝ) =
      ∑ i : Fin n, (2 : ℝ) ^ i.val * (if x i = true then (1 : ℝ) else 0) := by
    intro x
    unfold index
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  simp_rw [hidx, mul_div_assoc', ← Finset.sum_div]
  congr 1
  unfold W
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

end HV277056

open HV277056 in
theorem OMA.solution : type_of% @OMA.S_mo_277056.main := by
  have part1 : ∀ (n : ℕ) (i : Fin n),
      measurement ({i} : Finset (Fin n)) = -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) := by
    intro n i
    rw [meas_eq, Fintype.sum_eq_single i (fun j hj => by
      rw [W_zero {i} j i (Finset.mem_singleton_self i) (Ne.symm hj), mul_zero]), W_single]
    have hn : n = (n - 1) + 1 := by have := i.isLt; omega
    have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [hn, pow_succ]; simp; ring
    have hd : (2 : ℝ) ^ n - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ 2 ^ n := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [h2]
    have h3 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp
  have part2 : ∀ (n : ℕ) (S : Finset (Fin n)), 2 ≤ S.card → measurement S = 0 := by
    intro n S hS
    rw [meas_eq]
    have : ∀ i : Fin n, W S i = 0 := by
      intro i
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ S, j ≠ i := by
        by_contra hc
        push_neg at hc
        have : S ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (hc j hj)
        have := Finset.card_le_card this
        simp at this
        omega
      exact W_zero S i j hj hji
    simp [this]
  have hpos : ∀ n : ℕ, 0 < n → (0 : ℝ) < 2 ^ n - 1 := by
    intro n hn
    have : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  have part3 : ∀ n : ℕ, 0 < n → zeroFraction n = 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1) := by
    intro n hn
    classical
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) =>
        S.Nonempty ∧ measurement S = 0) = Finset.univ.filter fun S => 2 ≤ S.card := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hm⟩
        by_contra hc
        have h1 : S.card = 1 := by
          have := Finset.card_pos.mpr hne
          omega
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        rw [part1] at hm
        have := hpos n hn
        have : (0 : ℝ) < 2 ^ i.val := by positivity
        have : -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        linarith
      · intro h
        exact ⟨Finset.card_pos.mp (by omega), part2 n S h⟩
    have hcard : (Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card).card + (n + 1) =
        2 ^ n := by
      have e := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Finset (Fin n)))) (fun S => 2 ≤ S.card)
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at e
      have hsmall : (Finset.univ.filter fun S : Finset (Fin n) => ¬ 2 ≤ S.card) =
          Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_powersetCard, Finset.subset_univ]
        omega
      rw [hsmall, Finset.card_union_of_disjoint, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at e
      · simp at e
        omega
      · rw [Finset.disjoint_left]
        intro S h1 h2
        rw [Finset.mem_powersetCard] at h1 h2
        omega
    unfold zeroFraction
    rw [hfilt]
    have hc : ((Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card).card : ℝ) =
        (2 : ℝ) ^ n - 1 - n := by
      have : ((Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card).card : ℝ) + (n + 1) =
          (2 : ℝ) ^ n := by exact_mod_cast hcard
      linarith
    rw [hc]
    have := hpos n hn
    field_simp
  refine ⟨part1, part2, part3, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) / ((2 : ℝ) ^ n - 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).const_mul 2
    rw [mul_zero] at h0
    have hnn : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) / ((2 : ℝ) ^ n - 1) :=
      Eventually.of_forall (fun n => by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp
        · exact div_nonneg (by positivity) (hpos n h).le)
    have hle : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((2 : ℝ) ^ n - 1) ≤ 2 * ((n : ℝ) ^ 1 / 2 ^ n) := by
      rw [eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      have h1 := hpos n hn
      have h2 : (2 : ℝ) ^ n ≤ 2 * ((2 : ℝ) ^ n - 1) := by
        have : (2 : ℝ) ≤ 2 ^ n := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
        linarith
      rw [pow_one, div_le_iff₀ h1]
      calc (n : ℝ) = 2 * ((n : ℝ) / 2 ^ n) * (2 ^ n / 2) := by field_simp
        _ ≤ 2 * ((n : ℝ) / 2 ^ n) * ((2 : ℝ) ^ n - 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact squeeze_zero' hnn hle h0
  have h1 := hlim.const_sub 1
  rw [sub_zero] at h1
  apply h1.congr'
  rw [EventuallyEq, eventually_atTop]
  exact ⟨1, fun n hn => (part3 n hn).symm⟩
