import OMAStatements.S_mo_297417
import Mathlib

open OMA.S_mo_297417

theorem hv_vec3 {X : Type*} (v : Fin 3 → X) : v = ![v 0, v 1, v 2] := by
  ext i; fin_cases i <;> rfl

theorem hv_ds {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : Form R V) (g : Form R W) (x y z : V × W) :
    directSumForm f g ![x, y, z] = f ![x.1, y.1, z.1] + g ![x.2, y.2, z.2] := by
  simp only [directSumForm, AlternatingMap.add_apply, AlternatingMap.compLinearMap_apply]
  congr 2 <;> ext i <;> fin_cases i <;> rfl

theorem hv_rad {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : Form R V) (g : Form R W) :
    radical (directSumForm f g) = radical f ×ˢ radical g := by
  ext ⟨x, w⟩
  simp only [radical, Set.mem_setOf_eq, Set.mem_prod, hv_ds]
  constructor
  · intro h
    constructor
    · intro y z
      have := h (y, 0) (z, 0)
      have h0 : g ![w, 0, 0] = 0 := g.map_coord_zero 1 (by simp)
      simpa [h0] using this
    · intro y z
      have := h (0, y) (0, z)
      have h0 : f ![x, 0, 0] = 0 := f.map_coord_zero 1 (by simp)
      simpa [h0] using this
  · rintro ⟨h1, h2⟩ y z
    simp [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_297417.main := by
  intro R V W _ _ _ _ _ _ _ f g
  have hcard : ∀ (f : Form R V), Nat.card (radical (directSumForm f g)) =
      Nat.card (radical f) * Nat.card (radical g) := by
    intro f
    rw [hv_rad, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]
  refine ⟨hcard f, fun e he => ?_⟩
  have hmem : ∀ x, x ∈ radical (directSumForm f g) ↔ e x ∈ radical (directSumForm 0 g) := by
    intro x
    simp only [radical, Set.mem_setOf_eq]
    constructor
    · intro h y z
      have := h (e.symm y) (e.symm z)
      rw [he] at this
      have hc : (⇑e) ∘ ![x, e.symm y, e.symm z] = ![e x, y, z] := by
        funext i; fin_cases i <;> simp
      rwa [hc] at this
    · intro h y z
      rw [he]
      have hc : (⇑e) ∘ ![x, y, z] = ![e x, e y, e z] := by
        funext i; fin_cases i <;> simp
      rw [hc]; exact h _ _
  have h1 : Nat.card (radical (directSumForm f g)) = Nat.card (radical (directSumForm 0 g)) :=
    Nat.card_congr (e.toEquiv.subtypeEquiv hmem)
  rw [hcard, hcard] at h1
  have h0 : radical (0 : Form R V) = Set.univ := by
    ext x; simp [radical]
  have hg : 0 < Nat.card (radical g) := by
    have : Nonempty (radical g) := ⟨⟨0, fun y z => g.map_coord_zero 0 (by simp)⟩⟩
    exact Nat.card_pos
  rw [h0, Nat.card_congr (Equiv.Set.univ V)] at h1
  have h2 : Nat.card (radical f) = Nat.card V := Nat.eq_of_mul_eq_mul_right hg h1
  have h3 : radical f = Set.univ := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ] at h2
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h2.ge Set.finite_univ
  ext v
  rw [hv_vec3 v]
  have : v 0 ∈ radical f := by rw [h3]; trivial
  simpa using this (v 1) (v 2)
