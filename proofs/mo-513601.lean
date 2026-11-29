import OMAStatements.S_mo_513601
import Mathlib

open OMA.S_mo_513601

/-- The left regular representation embeds a group of order `q` into `𝔖_q`. -/
lemma mo513601_regular (q : ℕ) (hq : 0 < q) : ∀ (G : Type) [Group G], Nat.card G = q →
    ∃ φ : G →* Equiv.Perm (Fin q), Function.Injective φ := by
  intro G _ hG
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let e : G ≃ Fin q := Finite.equivFinOfCardEq hG
  refine ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G), ?_⟩
  refine (e.permCongrHom.injective).comp ?_
  intro a b h
  have := congrArg (fun σ : Equiv.Perm G => σ 1) h
  simpa [MulAction.toPermHom] using this

/-- A permutation of `Fin m` of order `p^n` forces `p^n ≤ m`. -/
lemma mo513601_order_le (p n m : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin m))
    (hσ : orderOf σ = p ^ n) : p ^ n ≤ m := by
  by_contra hlt
  push Not at hlt
  have hall : ∀ b ∈ σ.cycleType, b ∣ p ^ (n - 1) := by
    intro b hb
    have hdvd : b ∣ p ^ n := hσ ▸ Equiv.Perm.dvd_of_mem_cycleType hb
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hle : p ^ k ≤ m := by
      have h1 := Multiset.le_sum_of_mem hb
      have h2 := Equiv.Perm.sum_cycleType_le σ
      simp only [Fintype.card_fin] at h2
      omega
    have hkn : k ≠ n := by rintro rfl; omega
    exact pow_dvd_pow p (by omega)
  have h1 : σ.cycleType.lcm ∣ p ^ (n - 1) := Multiset.lcm_dvd.2 hall
  rw [Equiv.Perm.lcm_cycleType, hσ] at h1
  have h2 : p ^ n ≤ p ^ (n - 1) := Nat.le_of_dvd (pow_pos hp.pos _) h1
  have h3 : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_513601.main := by
  refine ⟨2, fun p n hp hN => ?_⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hN
    · exact h
  have hq : 0 < p ^ n := pow_pos hp.pos _
  unfold f
  apply le_antisymm
  · exact Nat.sInf_le (mo513601_regular _ hq)
  · refine le_csInf ⟨p ^ n, mo513601_regular _ hq⟩ ?_
    intro m hm
    have : NeZero (p ^ n) := ⟨hq.ne'⟩
    obtain ⟨φ, hφ⟩ := hm (Multiplicative (ZMod (p ^ n))) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    have hord : orderOf (φ (Multiplicative.ofAdd 1)) = p ^ n := by
      rw [orderOf_injective φ hφ, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact mo513601_order_le p n m hp hn _ hord
