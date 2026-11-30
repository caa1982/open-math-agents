import OMAStatements.S_mo_364816
import Mathlib

open OMA.S_mo_364816

lemma mem_tuples {α : Type} (values : List α) :
    ∀ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ values) → f ∈ tuples values n
  | 0, f, _ => by
    simp only [tuples, List.mem_singleton]
    funext i; exact i.elim0
  | n+1, f, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, h 0, Fin.tail f, mem_tuples values n _ (fun i => h _), Fin.cons_self_tail f⟩

lemma iso_refl {n : ℕ} (R : Relation n) (d : Bool) (t : Table n) : Isomorphic R d t t :=
  ⟨1, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

lemma iso_symm {n : ℕ} {R : Relation n} {d : Bool} {t u : Table n} (h : Isomorphic R d t u) :
    Isomorphic R d u t := by
  obtain ⟨σ, h1, h2⟩ := h
  refine ⟨σ⁻¹, fun a b => ?_, fun hd a b j m => ?_⟩
  · rw [h1]; simp
  · rw [h2 hd (σ⁻¹ a) (σ⁻¹ b) (σ⁻¹ j) (σ⁻¹ m)]; simp

lemma iso_trans {n : ℕ} {R : Relation n} {d : Bool} {t u v : Table n} (h : Isomorphic R d t u)
    (h' : Isomorphic R d u v) : Isomorphic R d t v := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h3, h4⟩ := h'
  exact ⟨τ * σ, fun a b => by rw [h1, h3]; rfl, fun hd a b j m => by rw [h2 hd, h4 hd]; rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R d
  dsimp only
  have key : ∀ t u : Table n, Isomorphic R d t u →
      (fun w => decide (Isomorphic R d t w)) = (fun w => decide (Isomorphic R d u w)) := by
    intro t u h; funext w
    exact decide_eq_decide.mpr ⟨fun h' => iso_trans (iso_symm h) h', fun h' => iso_trans h h'⟩
  have mem_rep : ∀ t, t ∈ enumerate R d ↔ t ∈ candidates R ∧
      (candidates R).find? (fun u => decide (Isomorphic R d t u)) = some t := by
    intro t; simp only [enumerate, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  have mem_cand : ∀ t, t ∈ candidates R ↔ Valid R t := by
    intro t; simp only [candidates, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨mem_tuples _ n t (fun i => mem_tuples _ n (t i) (fun j => ?_)), h⟩⟩
    rcases Bool.eq_false_or_eq_true (t i j) with h | h <;> simp [h]
  refine ⟨List.nodup_dedup _, fun t ht => (mem_cand t).1 ((mem_rep t).1 ht).1, ?_, ?_⟩
  · intro t ht
    have hc := (mem_cand t).2 ht
    obtain ⟨u, hu⟩ : ∃ u, (candidates R).find? (fun w => decide (Isomorphic R d t w)) = some u := by
      rcases h : (candidates R).find? (fun w => decide (Isomorphic R d t w)) with _ | u
      · exfalso; rw [List.find?_eq_none] at h; exact (h t hc) (by simpa using iso_refl R d t)
      · exact ⟨u, rfl⟩
    have hiso : Isomorphic R d t u := by simpa using List.find?_some hu
    have huc : u ∈ candidates R := List.mem_of_find?_eq_some hu
    refine ⟨u, (mem_rep u).2 ⟨huc, ?_⟩, hiso⟩
    rw [← key t u hiso]; exact hu
  · intro t ht u hu h
    have e1 := ((mem_rep t).1 ht).2
    have e2 := ((mem_rep u).1 hu).2
    rw [key t u h] at e1
    rw [e1] at e2; exact Option.some.inj e2
