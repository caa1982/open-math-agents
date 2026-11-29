import OMAStatements.S_oeis_a398792
import Mathlib

open OMA.S_oeis_a398792

theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  classical
  have oc_succ : ∀ n r, oddCount (n + 1) r =
      (if r % 2 = 1 then 1 else 0) + oddCount n (collatz r) := by
    intro n r
    unfold oddCount
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    exact add_comm _ _
  have oc_succ' : ∀ n r, oddCount (n + 1) r =
      oddCount n r + (if (collatz^[n] r) % 2 = 1 then 1 else 0) := by
    intro n r
    unfold oddCount
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
  have L : ∀ n r m, collatz^[n] (r + 2 ^ n * m) = collatz^[n] r + 3 ^ (oddCount n r) * m ∧
      oddCount n (r + 2 ^ n * m) = oddCount n r := by
    intro n
    induction n with
    | zero => intro r m; simp [oddCount]
    | succ n ih =>
      intro r m
      have e2 : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by ring
      have hpar : (r + 2 ^ (n + 1) * m) % 2 = r % 2 := by
        rw [e2]; omega
      have hc : collatz (r + 2 ^ (n + 1) * m) =
          collatz r + 2 ^ n * (if r % 2 = 1 then 3 * m else m) := by
        unfold collatz
        rw [hpar, e2]
        have e3 : 2 ^ n * (3 * m) = 3 * (2 ^ n * m) := by ring
        by_cases h1 : r % 2 = 0
        · rw [if_pos h1, if_pos h1, if_neg (by omega)]
          generalize 2 ^ n * m = t
          omega
        · rw [if_neg h1, if_neg h1, if_pos (by omega), e3]
          generalize 2 ^ n * m = t
          omega
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hc, oc_succ, oc_succ, hpar, hc]
      obtain ⟨h1, h2⟩ := ih (collatz r) (if r % 2 = 1 then 3 * m else m)
      rw [h1, h2]
      refine ⟨?_, rfl⟩
      split_ifs <;> ring
  intro n
  unfold a
  set S := (Finset.range (2 ^ n)).filter (fun r =>
    (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1)) with hS
  have step : ∀ x y, collatz^[n] x = collatz^[n] y → oddCount n x = oddCount n y →
      collatz^[n + 1] x = collatz^[n + 1] y ∧ oddCount (n + 1) x = oddCount (n + 1) y := by
    intro x y h1 h2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, oc_succ', oc_succ', h1, h2]
    exact ⟨rfl, rfl⟩
  have hsub : S ∪ S.image (fun r => r + 2 ^ n) ⊆ (Finset.range (2 ^ (n + 1))).filter (fun r =>
      (collatz^[n + 1]) r = (collatz^[n + 1]) (r + 1) ∧
        oddCount (n + 1) r = oddCount (n + 1) (r + 1)) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image] at hx
    rw [Finset.mem_filter, Finset.mem_range, pow_succ]
    rcases hx with hx | ⟨r, hr, rfl⟩
    · rw [hS, Finset.mem_filter, Finset.mem_range] at hx
      exact ⟨by omega, step _ _ hx.2.1 hx.2.2⟩
    · rw [hS, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨by omega, ?_⟩
      obtain ⟨a1, a2⟩ := L n r 1
      obtain ⟨b1, b2⟩ := L n (r + 1) 1
      rw [mul_one] at a1 a2 b1 b2
      rw [show r + 2 ^ n + 1 = r + 1 + 2 ^ n by ring]
      apply step
      · rw [a1, b1, hr.2.1, hr.2.2]
      · rw [a2, b2, hr.2.2]
  have hdisj : Disjoint S (S.image (fun r => r + 2 ^ n)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx'
    obtain ⟨r, _, rfl⟩ := hx'
    rw [hS, Finset.mem_filter, Finset.mem_range] at hx
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hcard
  omega
