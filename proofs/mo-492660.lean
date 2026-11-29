import OMAStatements.S_mo_492660
import Mathlib

open OMA.S_mo_492660

lemma mo492660_irrefl {n : ℕ} (x : Fin n → ZMod 2) : ¬ LexLt x x := by
  rintro ⟨i, h0, h1, -⟩
  rw [h0] at h1
  exact absurd h1 (by decide)

lemma mo492660_trans {n : ℕ} {x y z : Fin n → ZMod 2} (hxy : LexLt x y) (hyz : LexLt y z) :
    LexLt x z := by
  obtain ⟨i, hx0, hy1, hi⟩ := hxy
  obtain ⟨j, hy0, hz1, hj⟩ := hyz
  rcases lt_trichotomy i j with h | h | h
  · refine ⟨j, ?_, hz1, fun k hk => (hi k (h.trans hk)).trans (hj k hk)⟩
    rw [hi j h, hy0]
  · subst h; rw [hy1] at hy0; exact absurd hy0 (by decide)
  · refine ⟨i, hx0, ?_, fun k hk => (hi k hk).trans (hj k (h.trans hk))⟩
    rw [← hj i h, hy1]

lemma mo492660_total {n : ℕ} {x y : Fin n → ZMod 2} (hne : x ≠ y) : LexLt x y ∨ LexLt y x := by
  classical
  have hS : (Finset.univ.filter (fun i => x i ≠ y i)).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    exact hne (funext fun i => by simpa using hc (Finset.mem_univ i))
  set i := (Finset.univ.filter (fun i => x i ≠ y i)).max' hS with hi
  have hmem := Finset.max'_mem _ hS
  rw [← hi, Finset.mem_filter] at hmem
  have hgt : ∀ j, i < j → x j = y j := by
    intro j hj
    by_contra hc
    have : j ∈ Finset.univ.filter (fun i => x i ≠ y i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have := Finset.le_max' _ j this
    rw [← hi] at this
    exact absurd hj (not_lt.mpr this)
  have key : ∀ a b : ZMod 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) := by decide
  rcases key _ _ hmem.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨i, h0, h1, hgt⟩
  · exact Or.inr ⟨i, h0, h1, fun j hj => (hgt j hj).symm⟩

lemma mo492660_down {n : ℕ} {a : ℕ} {T : Set (Fin n → ZMod 2)} {x y : Fin n → ZMod 2}
    (hx : x ∈ IS a T) (hy : y ∈ T) (hyx : LexLt y x) : y ∈ IS a T := by
  refine ⟨hy, lt_of_le_of_lt ?_ hx.2⟩
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro z ⟨hz, hzy⟩
  exact ⟨hz, mo492660_trans hzy hyx⟩

lemma mo492660_seg {n : ℕ} {K D : Set (Fin n → ZMod 2)} (hDK : D ⊆ K)
    (hdown : ∀ x ∈ D, ∀ y ∈ K, LexLt y x → y ∈ D) : IS D.ncard K = D := by
  ext x
  constructor
  · rintro ⟨hxK, hlt⟩
    by_contra hxD
    have hsub : D ⊆ {y | y ∈ K ∧ LexLt y x} := by
      intro d hd
      refine ⟨hDK hd, ?_⟩
      have hne : d ≠ x := fun e => hxD (e ▸ hd)
      rcases mo492660_total hne with h | h
      · exact h
      · exact absurd (hdown d hd x hxK h) hxD
    exact absurd (Set.ncard_le_ncard hsub) (not_le.mpr hlt)
  · intro hxD
    refine ⟨hDK hxD, ?_⟩
    refine Set.ncard_lt_ncard ⟨fun y hy => hdown x hxD y hy.1 hy.2, fun h => ?_⟩ (Set.toFinite _)
    exact mo492660_irrefl x (h hxD).2

theorem OMA.solution : type_of% @OMA.S_mo_492660.main := by
  intro n I J A hJI hI x
  have hKT : coset J x ⊆ coset I x := fun y hy i hi => hy i (fun h => hi (hJI h))
  have hB := hI x
  apply mo492660_seg Set.inter_subset_right
  rintro d ⟨hdA, hdK⟩ y hyK hyd
  have hdB : d ∈ IS (A ∩ coset I x).ncard (coset I x) := by
    rw [hB]; exact ⟨hdA, hKT hdK⟩
  have hyB := mo492660_down hdB (hKT hyK) hyd
  rw [hB] at hyB
  exact ⟨hyB.1, hyK⟩
