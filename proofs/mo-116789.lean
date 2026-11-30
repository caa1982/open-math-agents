import OMAStatements.S_mo_116789
import Mathlib

open OMA.S_mo_116789

theorem OMA.S_mo_116789.zo_aux (u : Multiset ℤ) (h : ∀ x ∈ u, x = 0 ∨ x = 1) :
    u.sum = (Multiset.count 1 u : ℤ) ∧
      Multiset.card u = Multiset.count 0 u + Multiset.count 1 u := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    have h' : ∀ y ∈ u, y = 0 ∨ y = 1 := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨ih1, ih2⟩ := ih h'
    rcases h x (Multiset.mem_cons_self x u) with rfl | rfl
    · simp [Multiset.count_cons, ih1, ih2]
      omega
    · simp [Multiset.count_cons, ih1, ih2]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  constructor
  · refine ⟨by omega, ?_⟩
    intro s hs
    classical
    obtain ⟨t, hts, htc, htd⟩ :=
      Int.erdos_ginzburg_ziv (n := n) (s := s.toEnumFinset) (fun p => p.1 0) (by simp [hs])
    refine ⟨t.1.map Prod.fst, Multiset.map_fst_le_of_subset_toEnumFinset hts, by simpa using htc, ?_⟩
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have : (t.1.map Prod.fst).sum = ∑ p ∈ t, p.1 := (Finset.sum_map_val t Prod.fst)
    rw [this, Finset.sum_apply]
    exact htd
  · rintro m ⟨hm0, hm⟩
    by_contra hlt
    push_neg at hlt
    set a := min m (n - 1) with ha
    set b := m - a with hb
    have hab : b ≤ n - 1 := by omega
    have haa : a ≤ n - 1 := by omega
    let s : Multiset (Fin 1 → ℤ) :=
      Multiset.replicate a (fun _ => 0) + Multiset.replicate b (fun _ => 1)
    have hs : Multiset.card s = m := by simp [s]; omega
    obtain ⟨t, hts, htc, htd⟩ := hm s hs
    let u : Multiset ℤ := t.map (fun f => f 0)
    have hu : u ≤ Multiset.replicate a 0 + Multiset.replicate b 1 := by
      have := Multiset.map_le_map (f := fun f : Fin 1 → ℤ => f 0) hts
      simpa [s, Multiset.map_add, Multiset.map_replicate] using this
    have hmem : ∀ x ∈ u, x = 0 ∨ x = 1 := by
      intro x hx
      have := Multiset.mem_of_le hu hx
      rcases Multiset.mem_add.mp this with h | h
      · exact Or.inl (Multiset.eq_of_mem_replicate h)
      · exact Or.inr (Multiset.eq_of_mem_replicate h)
    obtain ⟨h1, h2⟩ := OMA.S_mo_116789.zo_aux u hmem
    have c0 : Multiset.count 0 u ≤ a := by
      have := Multiset.count_le_of_le 0 hu
      simpa [Multiset.count_replicate] using this
    have c1 : Multiset.count 1 u ≤ b := by
      have := Multiset.count_le_of_le 1 hu
      simpa [Multiset.count_replicate] using this
    have hcu : Multiset.card u = n := by simp [u, htc]
    have key : ∀ w : Multiset (Fin 1 → ℤ), (w.map (fun f => f 0)).sum = w.sum 0 := by
      intro w
      induction w using Multiset.induction_on with
      | empty => simp
      | cons x w ih => simp [ih]
    have hsum : u.sum = t.sum 0 := key t
    have hd := htd 0
    rw [← hsum, h1] at hd
    obtain ⟨k, hk⟩ := hd
    have hk' : (Multiset.count 1 u : ℤ) = n * k := hk
    have : 0 < Multiset.count 1 u := by omega
    have : Multiset.count 1 u < n := by omega
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · nlinarith
    · subst hk0; simp at hk'; omega
    · nlinarith
