import OMAStatements.S_mo_491604
import Mathlib

open OMA.S_mo_491604

lemma mo491604_cantor : Uncountable (ℕ → Bool) := by
  rw [← not_countable_iff, ← Cardinal.mk_le_aleph0_iff, ← Cardinal.power_def, Cardinal.mk_bool,
    Cardinal.mk_nat]
  exact not_le.mpr (Cardinal.cantor _)

lemma mo491604_countable : Countable (Polynomial ℤ) :=
  @Function.Injective.countable (Polynomial ℤ) (ℕ →₀ ℤ) inferInstance
    (fun q => q.toFinsupp.coeff)
    (fun _ _ h => Polynomial.toFinsupp_injective (AddMonoidAlgebra.coeff_injective h))

lemma mo491604_uncountable : Uncountable ℤ_[2] := by
  have hperf : Perfect (Set.univ : Set ℤ_[2]) := by
    refine ⟨isClosed_univ, ?_⟩
    intro x _
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨x + (2 : ℤ_[2]) ^ n, ⟨hball ?_, Set.mem_univ _⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
      have : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
        have := PadicInt.norm_p (p := 2)
        exact_mod_cast this
      rw [this]; exact hn
    · intro e
      have : (2 : ℤ_[2]) ^ n = 0 := by
        have := congrArg (fun y => y - x) e
        simp at this
      exact pow_ne_zero n two_ne_zero this
  obtain ⟨f, -, -, hf⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty
  have := mo491604_cantor
  exact hf.uncountable

theorem OMA.solution : type_of% @OMA.S_mo_491604.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro I hI
    obtain ⟨n, rfl⟩ := PadicInt.ideal_eq_span_pow_p hI
    rw [← PadicInt.ker_toZModPow]
    have e := RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective (PadicInt.toZModPow n : ℤ_[2] →+* ZMod (2 ^ n)))
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
    exact Finite.of_equiv _ e.toEquiv.symm
  · classical
    by_contra hcon
    push Not at hcon
    have hsub : (Set.univ : Set ℤ_[2]) ⊆
        ⋃ q : Polynomial ℤ, {y | y ∈ q.aroots ℤ_[2]} := by
      intro y _
      have hy : IsAlgebraic ℤ y := by
        by_contra h
        exact hcon y h
      obtain ⟨q, hq0, hq⟩ := hy
      exact Set.mem_iUnion.mpr ⟨q, Polynomial.mem_aroots.mpr ⟨hq0, hq⟩⟩
    have := mo491604_countable
    have hc : (⋃ q : Polynomial ℤ, {y | y ∈ q.aroots ℤ_[2]}).Countable := by
      apply Set.countable_iUnion
      intro q
      exact (q.aroots ℤ_[2]).toFinset.finite_toSet.countable.mono (fun y hy => by simpa using hy)
    have := mo491604_uncountable
    exact Set.not_countable_univ (hc.mono hsub)
