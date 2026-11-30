import OMAStatements.S_mo_326711
import Mathlib

open OMA.S_mo_326711

lemma stab326711 {G : Type*} [Group G] {ι : Type*} (H : ι → Subgroup G) (x : ι → G) :
    MulAction.stabilizer G (tuplePoint H x) = commonStabilizer H x := by
  ext g
  rw [MulAction.mem_stabilizer_iff, commonStabilizer, Subgroup.mem_iInf, funext_iff]
  apply forall_congr'
  intro i
  rw [Subgroup.mem_comap]
  simp only [tuplePoint, Pi.smul_apply, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_symm_apply]
  rw [← inv_mem_iff]
  constructor <;> intro h <;> convert h using 1 <;> group

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ ι H x
    let e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)) :=
      (Subgroup.quotientEquivOfEq (stab326711 H x).symm).trans
        (MulAction.orbitEquivQuotientStabilizer G (tuplePoint H x)).symm
    have he : ∀ g : G, (e (QuotientGroup.mk g)).val = g • tuplePoint H x := by
      intro g
      rfl
    refine ⟨e, ?_, ?_, ?_⟩
    · apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      have : (fun g : G => ((e (QuotientGroup.mk g)).val i)) =
          fun g => (QuotientGroup.mk (g * x i) : G ⧸ H i) := by
        funext g; rw [he]; rfl
      change Continuous (fun g : G => ((e (QuotientGroup.mk g)).val i))
      rw [this]
      exact QuotientGroup.continuous_mk.comp (continuous_mul_right (x i))
    · intro g i
      rw [he]; rfl
    · intro g z
      induction z using QuotientGroup.induction_on with
      | H a =>
        rw [MulAction.Quotient.smul_mk, he, he, smul_eq_mul, mul_smul]
  · intro G _ H K
    constructor
    · intro h g
      obtain ⟨c, hc⟩ := h ((QuotientGroup.mk 1 : G ⧸ H), (QuotientGroup.mk g : G ⧸ K))
      simp only [identityPair, Prod.smul_mk, MulAction.Quotient.smul_mk, mul_one,
        Prod.mk.injEq, QuotientGroup.eq, smul_eq_mul] at hc
      refine ⟨c, ?_, c⁻¹ * g, hc.2, by group⟩
      have := hc.1
      simpa using this
    · intro h y
      induction y using Prod.rec with
      | mk p q =>
      induction p using QuotientGroup.induction_on with
      | H a =>
      induction q using QuotientGroup.induction_on with
      | H b =>
      obtain ⟨u, hu, k, hk, huk⟩ := h (a⁻¹ * b)
      refine ⟨a * u, ?_⟩
      simp only [identityPair, Prod.smul_mk, MulAction.Quotient.smul_mk, mul_one,
        Prod.mk.injEq, QuotientGroup.eq, smul_eq_mul]
      constructor
      · simpa using hu
      · have : (a * u)⁻¹ * b = k := by
          calc (a * u)⁻¹ * b = u⁻¹ * (a⁻¹ * b) := by group
            _ = k := by rw [← huk]; group
        rw [this]; exact hk
