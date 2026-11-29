import OMAStatements.S_mo_51765
import Mathlib

open OMA.S_mo_51765

/- TRUE. Acceptance of a power w^k only depends on the state transformation T w of w, since
evalFrom s (w^k) is the k-th iterate of T w at s. Every word has a word of length below
card (σ → σ) with the same transformation (cut out a factor between two prefixes with equal
transformations), and the orbit of the start state under one map takes all its values at
exponents 1 .. card σ. -/

lemma hv_evalFrom_rep {α : Type*} {σ : Type*} (M : DFA α σ) (w : List α) :
    ∀ (k : ℕ) (s : σ), M.evalFrom s (repeatWord w k) = (fun t => M.evalFrom t w)^[k] s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    have h : repeatWord w (k + 1) = w ++ repeatWord w k := by
      simp [repeatWord, List.replicate_succ]
    rw [h, DFA.evalFrom_of_append, ih, Function.iterate_succ_apply]

lemma hv_short {α : Type*} {σ : Type*} [Fintype σ] [DecidableEq σ] (M : DFA α σ) :
    ∀ (n : ℕ) (w : List α), w.length = n → ∃ w' : List α,
      w'.length < Fintype.card (σ → σ) ∧ ∀ s, M.evalFrom s w' = M.evalFrom s w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases hlt : w.length < Fintype.card (σ → σ)
    · exact ⟨w, hlt, fun _ => rfl⟩
    · have hc : Fintype.card (σ → σ) < Fintype.card (Fin (w.length + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (w.length + 1) => fun s => M.evalFrom s (w.take i.val)) hc
      have key : ∀ a b : Fin (w.length + 1), a.val < b.val →
          (fun s => M.evalFrom s (w.take a.val)) = (fun s => M.evalFrom s (w.take b.val)) →
          ∃ w' : List α, w'.length < Fintype.card (σ → σ) ∧
            ∀ s, M.evalFrom s w' = M.evalFrom s w := by
        intro a b hab hfg
        have ha := a.isLt
        have hb := b.isLt
        set u := w.take a.val ++ w.drop b.val with hu
        have hul : u.length < n := by
          rw [hu, List.length_append, List.length_take, List.length_drop]; omega
        obtain ⟨w', h1, h2⟩ := ih u.length hul u rfl
        refine ⟨w', h1, fun s => ?_⟩
        rw [h2 s, hu, DFA.evalFrom_of_append]
        have e1 := congrFun hfg s
        rw [e1, ← DFA.evalFrom_of_append, List.take_append_drop]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact key i j h hg
      · exact key j i h hg.symm

lemma hv_orbit {σ : Type*} [Fintype σ] (f : σ → σ) (s : σ) :
    ∀ k : ℕ, 0 < k → ∃ k' : ℕ, 0 < k' ∧ k' ≤ Fintype.card σ ∧ f^[k'] s = f^[k] s := by
  have hc : Fintype.card σ < Fintype.card (Fin (Fintype.card σ + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card σ + 1) => f^[i.val] s) hc
  have per : ∀ i j : ℕ, i < j → j ≤ Fintype.card σ → f^[i] s = f^[j] s →
      ∀ k : ℕ, 0 < k → ∃ k' : ℕ, 0 < k' ∧ k' ≤ Fintype.card σ ∧ f^[k'] s = f^[k] s := by
    intro i j hij hj hfij k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hkc : k ≤ Fintype.card σ
      · exact ⟨k, hk, hkc, rfl⟩
      · obtain ⟨k', h1, h2, h3⟩ := ih (k - j + i) (by omega) (by omega)
        refine ⟨k', h1, h2, ?_⟩
        rw [h3, Function.iterate_add_apply, hfij, ← Function.iterate_add_apply]
        congr 1
        omega
  have ha := a.isLt
  have hb := b.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact per a.val b.val h (by omega) hfab
  · exact per b.val a.val h (by omega) hfab.symm

theorem OMA.solution : type_of% @OMA.S_mo_51765.main := by
  intro α σ _ _ _ _ M _
  unfold circularDecision
  rw [@decide_eq_true_iff _ (smallCheckDecidable M)]
  constructor
  · intro hS w hw k hk
    obtain ⟨w', hl, hT⟩ := hv_short M w.length w rfl
    have hT' : (fun t => M.evalFrom t w') = (fun t => M.evalFrom t w) := funext hT
    obtain ⟨k', hk1, hk2, hk3⟩ := hv_orbit (fun t => M.evalFrom t w) M.start k hk
    have hw' : M.eval w' ∈ M.accept := by
      have : M.eval w' = M.eval w := hT M.start
      rw [this]; exact hw
    have := hS ⟨w'.length, hl⟩ ⟨w', rfl⟩ hw' ⟨k' - 1, by omega⟩
    simp only at this
    have e : k' - 1 + 1 = k' := by omega
    rw [e] at this
    unfold DFA.eval at this ⊢
    rw [hv_evalFrom_rep, hT', hk3, ← hv_evalFrom_rep] at this
    exact this
  · intro hC n w hw k
    exact hC w.1 hw (k.val + 1) (by omega)
