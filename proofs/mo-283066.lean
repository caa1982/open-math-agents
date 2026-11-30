import OMAStatements.S_mo_283066
import Mathlib

open OMA.S_mo_283066

/- TRUE. If ab = cd, write g = gcd(a, c), a = g s, c = g t with s, t coprime; then b = t h and
d = s h. Distinct pairs force s different from t and g different from h. With s > t (else swap the
pairs) and m = n / s we get g, h at most m, so U = (s t)(g h) is at most s (s - 1) m (m - 1) =
score s m, which is at most largest n (use p = s when s is at most sqrt n, else p = m and
n / m at least s). The bound is attained by pq * (p-1)(q-1) = p(q-1) * (p-1)q with q = n / p. -/

lemma hv_qq (q q' : ℕ) (h : q ≤ q') : q * (q - 1) ≤ q' * (q' - 1) :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

lemma hv_le_largest (n p : ℕ) (h2 : 2 ≤ p) (hs : p ≤ n.sqrt) : score p (n / p) ≤ largest n := by
  unfold largest
  exact Finset.le_sup (f := fun p => score p (n / p)) (Finset.mem_Icc.2 ⟨h2, hs⟩)

lemma hv_score_le (n s m : ℕ) (hs : 2 ≤ s) (hm : 2 ≤ m) (hsm : s * m ≤ n) :
    score s m ≤ largest n := by
  by_cases hsq : s ≤ n.sqrt
  · refine le_trans ?_ (hv_le_largest n s hs hsq)
    unfold score
    exact Nat.mul_le_mul_left _ (hv_qq _ _ ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith)))
  · have hsq' : n.sqrt + 1 ≤ s := by omega
    have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
    have hmq : m ≤ n.sqrt := by
      by_contra hc
      have : (n.sqrt + 1) * (n.sqrt + 1) ≤ s * m := Nat.mul_le_mul hsq' (by omega)
      omega
    refine le_trans ?_ (hv_le_largest n m hm hmq)
    have : score s m = score m s := by unfold score; ring
    rw [this]
    unfold score
    exact Nat.mul_le_mul_left _ (hv_qq _ _ ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith)))

lemma hv_bound (n g s t h : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) (ht : 1 ≤ t) (hst : t < s)
    (hgh : g ≠ h) (h1 : g * s ≤ n) (h2 : s * h ≤ n) : g * s * (t * h) ≤ largest n := by
  set m := n / s with hm
  have hs0 : 0 < s := by omega
  have hgm : g ≤ m := (Nat.le_div_iff_mul_le hs0).2 (by linarith)
  have hhm : h ≤ m := (Nat.le_div_iff_mul_le hs0).2 (by linarith)
  have hm2 : 2 ≤ m := by omega
  have hsm : s * m ≤ n := by rw [hm, mul_comm]; exact Nat.div_mul_le_self n s
  have hgh' : g * h ≤ m * (m - 1) := by
    rcases lt_or_gt_of_ne hgh with hlt | hlt
    · rw [mul_comm m]; exact Nat.mul_le_mul (by omega) hhm
    · exact Nat.mul_le_mul hgm (by omega)
  have hst' : s * t ≤ s * (s - 1) := Nat.mul_le_mul_left _ (by omega)
  have e : g * s * (t * h) = (s * t) * (g * h) := by ring
  rw [e]
  exact le_trans (Nat.mul_le_mul hst' hgh') (hv_score_le n s m (by omega) hm2 hsm)

lemma hv_upper (n a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha' : a ≤ n) (hb' : b ≤ n) (hc' : c ≤ n) (hd' : d ≤ n) (he : a * b = c * d)
    (h1 : (a, b) ≠ (c, d)) (h2 : (a, b) ≠ (d, c)) : a * b ≤ largest n := by
  set g := Nat.gcd a c with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left c ha
  obtain ⟨s, hs⟩ : g ∣ a := Nat.gcd_dvd_left a c
  obtain ⟨t, ht⟩ : g ∣ c := Nat.gcd_dvd_right a c
  have hcop : Nat.Coprime s t := by
    have := Nat.coprime_div_gcd_div_gcd (m := a) (n := c) hg0
    rw [← hgdef] at this
    have e1 : a / g = s := by rw [hs]; exact Nat.mul_div_cancel_left s hg0
    have e2 : c / g = t := by rw [ht]; exact Nat.mul_div_cancel_left t hg0
    rwa [e1, e2] at this
  have hsb : s * b = t * d := by
    have : g * (s * b) = g * (t * d) := by
      calc g * (s * b) = a * b := by rw [hs]; ring
        _ = c * d := he
        _ = g * (t * d) := by rw [ht]; ring
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hsd : s ∣ d := hcop.dvd_of_dvd_mul_left ⟨b, by rw [← hsb]⟩
  obtain ⟨k, hk⟩ := hsd
  have hs0 : 0 < s := by rcases Nat.eq_zero_or_pos s with h0 | h0 <;> [simp [h0] at hs; exact h0] <;> omega
  have hbk : b = t * k := by
    have : s * b = s * (t * k) := by rw [hsb, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hs0 this
  have ht0 : 0 < t := by rcases Nat.eq_zero_or_pos t with h0 | h0 <;> [simp [h0] at ht; exact h0] <;> omega
  have hk0 : 0 < k := by rcases Nat.eq_zero_or_pos k with h0 | h0 <;> [simp [h0] at hk; exact h0] <;> omega
  have hst : s ≠ t := by
    intro hst
    rw [← hst] at hcop
    have : s = 1 := by simpa using hcop
    apply h1
    rw [hs, ht, hbk, hk, ← hst, this]
  have hgk : g ≠ k := by
    intro hgk
    apply h2
    rw [hs, ht, hbk, hk, ← hgk]
    simp only [Prod.mk.injEq]
    constructor <;> ring
  rcases lt_or_gt_of_ne hst with hlt | hlt
  · have := hv_bound n g t s k (by omega) (by omega) (by omega) hlt hgk (by rw [← ht]; exact hc')
      (by rw [← hbk]; exact hb')
    calc a * b = g * t * (s * k) := by rw [hs, hbk]; ring
      _ ≤ largest n := this
  · have := hv_bound n g s t k (by omega) (by omega) (by omega) hlt hgk (by rw [← hs]; exact ha')
      (by rw [← hk]; exact hd')
    calc a * b = g * s * (t * k) := by rw [hs, hbk]
      _ ≤ largest n := this

theorem OMA.solution : type_of% @OMA.S_mo_283066.main := by
  intro n
  constructor
  · by_cases h0 : largest n = 0
    · rw [h0]; exact Set.mem_insert _ _
    · right
      have hne : (Finset.Icc 2 n.sqrt).Nonempty := by
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty] at hc
        apply h0
        unfold largest
        rw [hc, Finset.sup_empty]
        rfl
      obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne (fun p => score p (n / p))
      rw [Finset.mem_Icc] at hp
      have hl : largest n = score p (n / p) := hpe
      set q := n / p with hq
      have hpq : p ≤ q := by
        rw [hq]; apply (Nat.le_div_iff_mul_le (by omega)).2
        exact Nat.le_sqrt.1 hp.2
      have hpqn : p * q ≤ n := by rw [hq]; exact Nat.mul_div_le n p
      show HasTwoFactorPairs n (largest n)
      rw [hl]
      refine ⟨p * q, (p - 1) * (q - 1), p * (q - 1), (p - 1) * q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · exact Nat.mul_pos (by omega) (by omega)
      · exact Nat.mul_pos (by omega) (by omega)
      · exact Nat.mul_pos (by omega) (by omega)
      · exact hpqn
      · exact le_trans (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)) hpqn
      · exact le_trans (Nat.mul_le_mul_left p (Nat.sub_le q 1)) hpqn
      · exact le_trans (Nat.mul_le_mul_right q (Nat.sub_le p 1)) hpqn
      · unfold score; ring
      · unfold score; ring
      · intro he
        simp only [Prod.mk.injEq] at he
        have := he.1
        have h3 : p * (q - 1) < p * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · intro he
        simp only [Prod.mk.injEq] at he
        have := he.1
        have h3 : (p - 1) * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
  · intro u hu
    rcases hu with hu | hu
    · rw [hu]; exact Nat.zero_le _
    · obtain ⟨a, b, c, d, ha, hb, hc, hd, ha', hb', hc', hd', hab, hcd, h1, h2⟩ := hu
      rw [← hab]
      exact hv_upper n a b c d ha hb hc hd ha' hb' hc' hd' (by rw [hab, hcd]) h1 h2
