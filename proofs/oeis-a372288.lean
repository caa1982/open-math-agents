import OMAStatements.S_oeis_a372288
import Mathlib

open OMA.S_oeis_a372288

namespace OMA.Aux372288

def op (x : ℕ) : ℕ :=
  if h : 0 < x ∧ x % 2 = 0 then op (x / 2) else x
termination_by x
decreasing_by omega

/-- The Syracuse map: odd part of 3 x + 1. -/
def S (x : ℕ) : ℕ := op (3 * x + 1)

lemma op_even {x : ℕ} (h0 : 0 < x) (h2 : x % 2 = 0) : op x = op (x / 2) := by
  rw [op]; simp [h0, h2]

lemma op_odd {x : ℕ} (h2 : x % 2 = 1) : op x = x := by
  rw [op]; simp [show x % 2 ≠ 0 by omega]

lemma op_four {w : ℕ} (hw : 0 < w) : op (4 * w) = op w := by
  rw [op_even (by omega) (by omega), show 4 * w / 2 = 2 * w by omega,
    op_even (by omega) (by omega), show 2 * w / 2 = w by omega]

lemma op_spec : ∀ x : ℕ, 0 < x → 0 < op x ∧ op x % 2 = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [op_even hx h]; exact ih (x / 2) (by omega) (by omega)
    · rw [op_odd h]; exact ⟨hx, h⟩

lemma reach_op : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = op x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, op_even hx h]
      have : collatzStep x = x / 2 := by simp [collatzStep, h]
      rw [this, hj]
    · exact ⟨0, by rw [op_odd h]; rfl⟩

lemma reach_S {y : ℕ} (h2 : y % 2 = 1) : ∃ j, collatzStep^[j] y = S y := by
  obtain ⟨j, hj⟩ := reach_op (3 * y + 1) (by omega)
  refine ⟨j + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have : collatzStep y = 3 * y + 1 := by simp [collatzStep, show y % 2 ≠ 0 by omega]
  rw [this, hj]; rfl

lemma reach_iter : ∀ n y, 0 < y → y % 2 = 1 → ∃ j, collatzStep^[j] y = S^[n] y := by
  intro n
  induction n with
  | zero => intro y _ _; exact ⟨0, rfl⟩
  | succ n ih =>
    intro y hy h2
    obtain ⟨j0, hj0⟩ := reach_S h2
    have hr := op_spec (3 * y + 1) (by omega)
    obtain ⟨j1, hj1⟩ := ih (S y) hr.1 hr.2
    refine ⟨j1 + j0, ?_⟩
    rw [Function.iterate_add_apply, hj0, hj1, Function.iterate_succ_apply]

lemma S_one : S 1 = 1 := by
  show op 4 = 1
  rw [show (4 : ℕ) = 4 * 1 by rfl, op_four (by norm_num)]
  exact op_odd (by norm_num)

lemma forward : ∀ t x, 0 < x → collatzStep^[t] x = 1 → ∃ n, S^[n] (op x) = 1 := by
  intro t
  induction t with
  | zero =>
    intro x _ h
    simp only [Function.iterate_zero, id_eq] at h
    subst h
    exact ⟨0, by rw [op_odd (by norm_num)]; rfl⟩
  | succ t ih =>
    intro x hx h
    rw [Function.iterate_succ_apply] at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · have e : collatzStep x = x / 2 := by simp [collatzStep, h2]
      rw [e] at h
      obtain ⟨n, hn'⟩ := ih (x / 2) (by omega) h
      exact ⟨n, by rw [op_even hx h2]; exact hn'⟩
    · have e : collatzStep x = 3 * x + 1 := by simp [collatzStep, show x % 2 ≠ 0 by omega]
      rw [e] at h
      obtain ⟨n, hn'⟩ := ih (3 * x + 1) (by omega) h
      refine ⟨n + 1, ?_⟩
      rw [op_odd h2, Function.iterate_succ_apply]
      exact hn'

lemma eB_odd {y : ℕ} (h2 : y % 2 = 1) : expandBits y = y := by
  rw [expandBits]; simp [show y % 2 ≠ 0 by omega]

lemma eB_even {y : ℕ} (h0 : 0 < y) (h2 : y % 2 = 0) : expandBits y = 4 * expandBits (y / 2) + 1 := by
  rw [expandBits]; simp [h0, h2]

/-- Facts about expandBits: oddness, the Syracuse value, and the power-of-four case. -/
lemma eB_spec : ∀ y : ℕ, 0 < y →
    expandBits y % 2 = 1 ∧ op (3 * expandBits y + 1) = op (3 * op y + 1) ∧
    (y % 2 = 0 → expandBits y % 4 = 1) ∧
    (op y = 1 → ∃ k, 1 ≤ k ∧ 3 * expandBits y + 1 = 4 ^ k) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · obtain ⟨i1, i2, -, i4⟩ := ih (y / 2) (by omega) (by omega)
      rw [eB_even hy h, op_even hy h]
      refine ⟨by omega, ?_, fun _ => by omega, ?_⟩
      · rw [show 3 * (4 * expandBits (y / 2) + 1) + 1 = 4 * (3 * expandBits (y / 2) + 1) by ring,
          op_four (by omega), i2]
      · intro h1
        obtain ⟨k, hk, hk'⟩ := i4 h1
        exact ⟨k + 1, by omega, by rw [pow_succ]; omega⟩
    · rw [eB_odd h, op_odd h]
      refine ⟨h, rfl, fun h' => by omega, ?_⟩
      intro h1
      subst h1
      exact ⟨1, le_rfl, by norm_num⟩

lemma S_inflated (z : ℕ) : S (inflated z) = S (S z) := by
  show op (3 * expandBits (3 * z + 1) + 1) = op (3 * op (3 * z + 1) + 1)
  exact (eB_spec (3 * z + 1) (by omega)).2.1

lemma S_iter (x : ℕ) : ∀ n, S (inflated^[n] x) = S^[n + 1] x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', S_inflated, ih, ← Function.iterate_succ_apply' S]

lemma jac : ∀ n, 3 * jacobsthal (2 * n) + 1 = 4 ^ n ∧ 3 * jacobsthal (2 * n + 1) = 2 * 4 ^ n + 1 := by
  intro n
  induction n with
  | zero => simp [jacobsthal]
  | succ n ih =>
    have e1 : jacobsthal (2 * (n + 1)) = jacobsthal (2 * n + 1) + 2 * jacobsthal (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring]; rfl
    have e2 : jacobsthal (2 * (n + 1) + 1) =
        jacobsthal (2 * (n + 1)) + 2 * jacobsthal (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring]; rfl
    rw [pow_succ]
    constructor <;> omega

lemma gc0 {r : ℕ} (h : GreedyCount r 0) : r = 0 := by
  cases h; rfl

lemma gc1 {r : ℕ} (h : GreedyCount r 1) : ∃ j, 0 < jacobsthal j ∧ r = jacobsthal j := by
  cases h with
  | add pos _ rest => exact ⟨_, pos, by rw [gc0 rest, Nat.add_zero]⟩

lemma gc1' {j : ℕ} (pos : 0 < jacobsthal j) : GreedyCount (jacobsthal j) 1 := by
  have := GreedyCount.add (rem := 0) (cnt := 0) pos (fun i hi => by simpa using hi) GreedyCount.zero
  simpa using this

lemma infl_spec (z : ℕ) : inflated z % 2 = 1 ∧ (z % 2 = 1 → inflated z % 4 = 1) := by
  have h := eB_spec (3 * z + 1) (by omega)
  exact ⟨h.1, fun hz => h.2.2.1 (by omega)⟩

lemma iter_odd (x : ℕ) (hx : x % 2 = 1) : ∀ n, (inflated^[n] x) % 2 = 1 := by
  intro n
  induction n with
  | zero => exact hx
  | succ n _ => rw [Function.iterate_succ_apply']; exact (infl_spec _).1

end OMA.Aux372288

open OMA.Aux372288 in
/-- With S the Syracuse map (odd part of 3 x + 1), the column entries satisfy
S (inflated^[n] x) = S^[n+1] x, and for n >= 1 the entry inflated^[n] x is 1 mod 4 and is a
positive Jacobsthal number exactly when S^[n] x = 1 (then 3 * entry + 1 is a power of 4;
Jacobsthal numbers of odd index at least 3 are 3 mod 4). A GreedyCount of 1 means a positive
Jacobsthal number. So the column condition says every odd start reaches 1 under S, which is
the Collatz conjecture (halving reaches the odd part). -/
theorem OMA.solution : type_of% @OMA.S_oeis_a372288.main := by
  constructor
  · intro hC k hk
    set x := 2 * k - 1 with hxdef
    have hxo : x % 2 = 1 := by omega
    obtain ⟨t, ht⟩ := hC x (by omega)
    obtain ⟨n0, hn0⟩ := forward t x (by omega) ht
    rw [op_odd hxo] at hn0
    refine ⟨n0 + 2, by omega, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, Function.iterate_succ_apply']
    -- S of the previous entry is S^[m+1] x = 1
    have hS1 : S (inflated^[m] x) = 1 := by
      rw [S_iter, show m + 1 = (m + 1 - n0) + n0 by omega, Function.iterate_add_apply, hn0]
      clear hn
      induction (m + 1 - n0) with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, S_one]
    obtain ⟨kk, hkk, hkk'⟩ := (eB_spec (3 * (inflated^[m] x) + 1) (by omega)).2.2.2 hS1
    have hj := (jac kk).1
    have heq : inflated (inflated^[m] x) = jacobsthal (2 * kk) := by
      show expandBits (3 * (inflated^[m] x) + 1) = jacobsthal (2 * kk)
      omega
    rw [heq]
    apply gc1'
    have : 4 ≤ 4 ^ kk := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ kk := Nat.pow_le_pow_right (by norm_num) hkk
    omega
  · intro hK x hx
    obtain ⟨hp, ho⟩ := op_spec x hx
    obtain ⟨j1, hj1⟩ := reach_op x hx
    obtain ⟨N, hN1, hN⟩ := hK ((op x + 1) / 2) (by omega)
    have hk : 2 * ((op x + 1) / 2) - 1 = op x := by omega
    have hg := hN N le_rfl
    rw [hk] at hg
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega] at hg
    obtain ⟨j, hjpos, hjeq⟩ := gc1 hg
    -- the entry is 1 mod 4
    have h4 : (inflated^[m + 1] (op x)) % 4 = 1 := by
      rw [Function.iterate_succ_apply']
      exact (infl_spec _).2 (iter_odd _ ho m)
    -- hence S of it is 1
    have hS : S (inflated^[m + 1] (op x)) = 1 := by
      rw [hjeq] at h4 ⊢
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
      · have := (jac i).1
        show op (3 * jacobsthal (2 * i) + 1) = 1
        rw [this]
        clear this h4 hjeq hjpos
        induction i with
        | zero => exact op_odd (by norm_num)
        | succ i ih =>
          rw [pow_succ, mul_comm, op_four (by positivity), ih]
      · have := (jac i).2
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          have : jacobsthal (2 * 0 + 1) = 1 := rfl
          rw [this]; exact S_one
        · exfalso
          have h8 : (2 * 4 ^ i + 1) % 8 = 1 := by
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rw [pow_succ]; omega
          omega
    rw [S_iter] at hS
    obtain ⟨j2, hj2⟩ := reach_iter (m + 1 + 1) (op x) hp ho
    refine ⟨j2 + j1, ?_⟩
    rw [Function.iterate_add_apply, hj1, hj2, hS]
