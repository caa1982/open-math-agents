import OMAStatements.S_mo_466107
import Mathlib

open OMA.S_mo_466107

lemma mo466107_coords {N : ℕ} (s : Finset (Fin N)) :
    ∀ V : Submodule (ZMod 2) (Fin N → ZMod 2), (∀ v ∈ V, ∀ i, i ∉ s → v i = 0) →
      ∃ J : Finset (Fin N), J.card ≤ Module.finrank (ZMod 2) V ∧
        ∀ v ∈ V, (∀ j ∈ J, v j = 0) → v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    refine ⟨∅, by simp, fun v hv _ => funext fun i => hV v hv i (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    intro V hV
    by_cases hA : ∀ v ∈ V, v i = 0
    · apply ih V
      intro v hv j hj
      by_cases hji : j = i
      · subst hji; exact hA v hv
      · exact hV v hv j (by simp [hji, hj])
    · push Not at hA
      obtain ⟨u, huV, hui⟩ := hA
      set V0 : Submodule (ZMod 2) (Fin N → ZMod 2) :=
        V ⊓ LinearMap.ker (LinearMap.proj i : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) with hV0
      have hV0s : ∀ v ∈ V0, ∀ j, j ∉ s → v j = 0 := by
        intro v hv j hj
        have hv' := Submodule.mem_inf.mp hv
        by_cases hji : j = i
        · subst hji; simpa using hv'.2
        · exact hV v hv'.1 j (by simp [hji, hj])
      obtain ⟨J0, hJ0, hinj⟩ := ih V0 hV0s
      have hlt : V0 < V := by
        refine lt_of_le_of_ne inf_le_left (fun e => hui ?_)
        have : u ∈ V0 := e ▸ huV
        simpa using (Submodule.mem_inf.mp this).2
      have hrank := Submodule.finrank_lt_finrank_of_lt hlt
      refine ⟨insert i J0, ?_, ?_⟩
      · calc (insert i J0).card ≤ J0.card + 1 := Finset.card_insert_le _ _
          _ ≤ Module.finrank (ZMod 2) V0 + 1 := by omega
          _ ≤ Module.finrank (ZMod 2) V := hrank
      · intro v hv hvJ
        have hvi : v i = 0 := hvJ i (Finset.mem_insert_self i J0)
        have hv0 : v ∈ V0 := Submodule.mem_inf.mpr ⟨hv, by simpa using hvi⟩
        exact hinj v hv0 (fun j hj => hvJ j (Finset.mem_insert_of_mem hj))

lemma mo466107_card3 {J : Type} [Fintype J] [DecidableEq J] :
    Fintype.card {p : (J → ZMod 2) × (J → ZMod 2) // ∀ j, p.1 j = 0 ∨ p.2 j = 0} =
      3 ^ Fintype.card J := by
  have e : {p : (J → ZMod 2) × (J → ZMod 2) // ∀ j, p.1 j = 0 ∨ p.2 j = 0} ≃
      (J → {q : ZMod 2 × ZMod 2 // q.1 = 0 ∨ q.2 = 0}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), p.2 j⟩
      invFun := fun f => ⟨(fun j => (f j).1.1, fun j => (f j).1.2), fun j => (f j).2⟩
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun]
  congr 1

lemma mo466107_pairs {N : ℕ} (V : Submodule (ZMod 2) (Fin N → ZMod 2)) :
    ∃ P : Finset ((Fin N → ZMod 2) × (Fin N → ZMod 2)),
      (∀ a ∈ V, ∀ b ∈ V, (∀ i, a i = 0 ∨ b i = 0) → (a, b) ∈ P) ∧
      P.card ≤ 3 ^ Module.finrank (ZMod 2) V := by
  classical
  obtain ⟨J, hJ, hinj⟩ := mo466107_coords Finset.univ V (fun v _ i hi => absurd (Finset.mem_univ i) hi)
  set P := ((Finset.univ.filter (· ∈ V)) ×ˢ (Finset.univ.filter (· ∈ V))).filter
    (fun p : (Fin N → ZMod 2) × (Fin N → ZMod 2) => ∀ i, p.1 i = 0 ∨ p.2 i = 0) with hP
  refine ⟨P, fun a ha b hb hab => by simp [hP, ha, hb, hab], ?_⟩
  set D := (Finset.univ : Finset ((J → ZMod 2) × (J → ZMod 2))).filter
    (fun p => ∀ j, p.1 j = 0 ∨ p.2 j = 0) with hD
  have hDcard : D.card = 3 ^ J.card := by
    rw [hD, ← Fintype.card_subtype, mo466107_card3, Fintype.card_coe]
  let r : (Fin N → ZMod 2) × (Fin N → ZMod 2) → (J → ZMod 2) × (J → ZMod 2) :=
    fun p => (fun j => p.1 j, fun j => p.2 j)
  have hmaps : ∀ p ∈ P, r p ∈ D := by
    intro p hp
    simp only [hP, Finset.mem_filter] at hp
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j; exact hp.2 j
  have hinjOn : Set.InjOn r P := by
    intro p hp q hq e
    simp only [hP, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have e1 : ∀ j ∈ J, p.1 j = q.1 j := fun j hj => congrFun (congrArg Prod.fst e) ⟨j, hj⟩
    have e2 : ∀ j ∈ J, p.2 j = q.2 j := fun j hj => congrFun (congrArg Prod.snd e) ⟨j, hj⟩
    have h1 : p.1 - q.1 = 0 := hinj _ (V.sub_mem hp.1.1 hq.1.1) (fun j hj => by
      simp [e1 j hj])
    have h2 : p.2 - q.2 = 0 := hinj _ (V.sub_mem hp.1.2 hq.1.2) (fun j hj => by
      simp [e2 j hj])
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  calc P.card ≤ D.card := Finset.card_le_card_of_injOn r hmaps hinjOn
    _ = 3 ^ J.card := hDcard
    _ ≤ 3 ^ Module.finrank (ZMod 2) V := Nat.pow_le_pow_right (by norm_num) hJ

theorem OMA.solution : type_of% @OMA.S_mo_466107.main := by
  classical
  intro n S _
  set V := Submodule.span (ZMod 2) (S : Set (Fin (3 * n) → ZMod 2)) with hV
  set d := Module.finrank (ZMod 2) V with hd
  obtain ⟨P, hPmem, hPcard⟩ := mo466107_pairs V
  set M := ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ∀ i, p.1 i = 0 ∨ p.2 i = 0)).card with hM
  have hMP : M ≤ P.card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact hPmem p.1 (Submodule.subset_span hp.1.1) p.2 (Submodule.subset_span hp.1.2) hp.2.2
  have hcardV : Nat.card V = 2 ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card]
  have hdle : d ≤ 3 * n := by
    have := Submodule.finrank_le V
    simpa using this
  rw [hcardV]
  have hM3 : (M : ℝ) ≤ 3 ^ d := by exact_mod_cast hMP.trans hPcard
  have hpow : (2 / 3 : ℝ) ^ (3 * n) ≤ (2 / 3 : ℝ) ^ d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hdle
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (3 * n) := by positivity
  calc (M : ℝ) / 2 * (2 / 3) ^ (3 * n) ≤ (M : ℝ) * (2 / 3) ^ (3 * n) := by nlinarith
    _ ≤ 3 ^ d * (2 / 3) ^ d := by
        apply mul_le_mul hM3 hpow hp0 (by positivity)
    _ = 2 ^ d := by rw [← mul_pow]; norm_num
    _ = ((2 ^ d : ℕ) : ℝ) := by push_cast; ring
