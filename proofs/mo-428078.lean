import OMAStatements.S_mo_428078
import Mathlib

open OMA.S_mo_428078

namespace OMA.S_mo_428078

theorem hv_sq_le (p a N : ℕ) (ha : 2 ≤ a) (h : p ^ a ≤ N) : (p : ℝ) ≤ Real.sqrt N := by
  have h2 : p ^ 2 ≤ N := by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp
    · exact le_trans (Nat.pow_le_pow_right hp ha) h
  have h3 : ((p : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h2
  calc (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p)).symm
    _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h3

theorem hv_cover (n : ℕ) (hno : ∀ r, ¬ IsPrimalityRadius n r) :
    {r : ℕ | IsGaloisRadius n r} ⊆
      (fun x : ℕ × ℕ => n - x.1 ^ x.2) ''
          {(p, i) : ℕ × ℕ | p.Prime ∧ 1 ≤ i ∧ p ^ i ≤ n ∧ (p : ℝ) ≤ Real.sqrt n} ∪
      (fun x : ℕ × ℕ => x.1 ^ x.2 - n) ''
          {(p, i) : ℕ × ℕ |
            p.Prime ∧ 1 ≤ i ∧ n ≤ p ^ i ∧ p ^ i ≤ 2 * n ∧ (p : ℝ) ≤ Real.sqrt (2 * n)} := by
  intro r hr
  obtain ⟨a, b, ha, hb, hr0, p, q, hp, hq, h1, h2⟩ := hr
  have hPa : ((p ^ a : ℕ) : ℤ) = n - r := by push_cast; exact h1.symm
  have hQb : ((q ^ b : ℕ) : ℤ) = n + r := by push_cast; exact h2.symm
  have hp2 : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  by_cases ha2 : 2 ≤ a
  · left
    have hle : p ^ a ≤ n := by
      generalize p ^ a = P at hPa hp2 ⊢
      omega
    refine ⟨(p, a), ⟨hp, ha, hle, hv_sq_le p a n ha2 hle⟩, ?_⟩
    show n - p ^ a = r
    generalize p ^ a = P at hPa hp2 hle ⊢
    omega
  · by_cases hb2 : 2 ≤ b
    · right
      have hle1 : n ≤ q ^ b := by
        generalize q ^ b = Q at hQb ⊢
        omega
      have hle2 : q ^ b ≤ 2 * n := by
        generalize q ^ b = Q at hQb ⊢
        generalize p ^ a = P at hPa hp2
        omega
      refine ⟨(q, b), ⟨hq, hb, hle1, hle2, ?_⟩, ?_⟩
      · have := hv_sq_le q b (2 * n) hb2 hle2
        push_cast at this
        exact this
      · show q ^ b - n = r
        generalize q ^ b = Q at hQb ⊢
        omega
    · exfalso
      have ea : a = 1 := by omega
      have eb : b = 1 := by omega
      subst ea eb
      exact hno r ⟨hr0, p, q, hp, hq, h1, h2⟩

end OMA.S_mo_428078

theorem OMA.solution : type_of% @OMA.S_mo_428078.main := by
  intro n hlt
  by_contra hno
  have hno' : ∀ r, ¬ IsPrimalityRadius n r := fun r hr => hno ⟨r, hr⟩
  have hsub := OMA.S_mo_428078.hv_cover n hno'
  have hle : NGal n ≤ f n + g n := by
    unfold NGal f g
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ _ := add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)
  exact absurd hlt (not_lt.2 hle)
