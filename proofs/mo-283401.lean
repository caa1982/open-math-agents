import OMAStatements.S_mo_283401
import Mathlib

open OMA.S_mo_283401

/-!
True as stated (the degree constraints are only on the side `A`, so selected edges may share their
`B` endpoints). For each left vertex `a` pick an edge `e a` of minimal weight `m a` among the edges at
`a` (there is one, since the mass `s a` at `a` is at least `1/2`). Then `m a * s a` is at most the
fractional cost at `a`. Let `k` be the floor of the total mass `S = sum s a` (so `k ≤ |A|`), and
let `T` be a `k`-set of left vertices minimizing the sum of `m`. By exchange, some threshold `c ≥ 0`
has `m ≤ c` on `T` and `m ≥ c` off `T`, whence `sum_T m ≤ sum_a m a * s a` (the difference is at least
`c (S - k) ≥ 0`, using `s ≤ 1`). Take `F = e '' T`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx0 hx1 hdeg
  classical
  have hne : ∀ a, (E.filter (fun e => e.1 = a)).Nonempty := by
    intro a
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := (hdeg a).1
    rw [h, Finset.sum_empty] at this
    linarith
  choose ea hea hmin using fun a => Finset.exists_min_image _ w (hne a)
  have heaE : ∀ a, ea a ∈ E := fun a => (Finset.mem_filter.1 (hea a)).1
  have hea1 : ∀ a, (ea a).1 = a := fun a => (Finset.mem_filter.1 (hea a)).2
  set s : A → ℝ := fun a => ∑ e ∈ E.filter (fun e => e.1 = a), x e with hs
  set m : A → ℝ := fun a => w (ea a) with hmdef
  have hm0 : ∀ a, 0 ≤ m a := fun a => hw _ (heaE a)
  have hfib : ∀ a, m a * s a ≤ ∑ e ∈ E.filter (fun e => e.1 = a), x e * w e := by
    intro a
    rw [hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have h1 := hmin a e he
    have h2 := hx0 e (Finset.mem_filter.1 he).1
    simp only [hmdef]
    nlinarith
  have hcost : ∑ e ∈ E, x e * w e = ∑ a, ∑ e ∈ E.filter (fun e => e.1 = a), x e * w e :=
    (Finset.sum_fiberwise E (fun e => e.1) (fun e => x e * w e)).symm
  have hmass : ∑ e ∈ E, x e = ∑ a, s a :=
    (Finset.sum_fiberwise E (fun e => e.1) x).symm
  set k := Nat.floor (∑ e ∈ E, x e) with hk
  have hS0 : 0 ≤ ∑ e ∈ E, x e := Finset.sum_nonneg hx0
  have hkS : (k : ℝ) ≤ ∑ e ∈ E, x e := Nat.floor_le hS0
  have hkA : k ≤ (Finset.univ : Finset A).card := by
    apply Nat.floor_le_of_le
    rw [hmass, Finset.card_univ]
    calc ∑ a, s a ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ => (hdeg a).2
      _ = (Fintype.card A : ℝ) := by simp
  obtain ⟨T, hT, hTmin⟩ := Finset.exists_min_image ((Finset.univ : Finset A).powersetCard k)
    (fun T => ∑ a ∈ T, m a) (Finset.powersetCard_nonempty.2 hkA)
  have hTk : T.card = k := (Finset.mem_powersetCard.1 hT).2
  have hex : ∀ a ∈ T, ∀ b ∉ T, m a ≤ m b := by
    intro a ha b hb
    by_contra hlt
    rw [not_le] at hlt
    have hT' : insert b (T.erase a) ∈ (Finset.univ : Finset A).powersetCard k := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha, hTk]
      have : 0 < k := hTk ▸ Finset.card_pos.2 ⟨a, ha⟩
      omega
    have h1 := hTmin _ hT'
    rw [Finset.sum_insert (fun h => hb (Finset.mem_of_mem_erase h))] at h1
    have h2 := Finset.add_sum_erase T m ha
    linarith
  obtain ⟨c, hc0, hcT, hcN⟩ : ∃ c : ℝ, 0 ≤ c ∧ (∀ a ∈ T, m a ≤ c) ∧ (∀ b ∉ T, c ≤ m b) := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, by simp [h], fun b _ => hm0 b⟩
    · refine ⟨T.sup' h m, ?_, fun a ha => Finset.le_sup' m ha, fun b hb => ?_⟩
      · obtain ⟨a, ha⟩ := h
        exact (hm0 a).trans (Finset.le_sup' m ha)
      · exact Finset.sup'_le h m fun a ha => hex a ha b hb
  have hkey : ∑ a ∈ T, m a ≤ ∑ a, m a * s a := by
    have h1 : ∑ a ∈ T, m a * (1 - s a) ≤ ∑ a ∈ T, c * (1 - s a) :=
      Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_right (hcT a ha) (by linarith [(hdeg a).2])
    have h2 : ∑ a ∈ Tᶜ, c * s a ≤ ∑ a ∈ Tᶜ, m a * s a :=
      Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_right (hcN a (Finset.mem_compl.1 ha)) (by linarith [(hdeg a).1])
    have e1 : ∑ a ∈ T, m a * (1 - s a) = ∑ a ∈ T, m a - ∑ a ∈ T, m a * s a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∑ a ∈ T, c * (1 - s a) = c * k - c * ∑ a ∈ T, s a := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hTk]
      simp only [nsmul_eq_mul, mul_one]
      ring
    have e3 : ∑ a ∈ Tᶜ, c * s a = c * ∑ a ∈ Tᶜ, s a := (Finset.mul_sum _ _ _).symm
    have e4 := Finset.sum_add_sum_compl T (fun a => m a * s a)
    have e5 := Finset.sum_add_sum_compl T s
    have hpos := mul_nonneg hc0 (sub_nonneg.2 hkS)
    rw [hmass] at hpos
    nlinarith
  have hinj : Set.InjOn ea T := fun a _ b _ h => by rw [← hea1 a, ← hea1 b, h]
  refine ⟨T.image ea, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
    exact heaE a
  · intro a
    refine Finset.card_le_one.2 fun e1 h1 e2 h2 => ?_
    obtain ⟨h1i, h1a⟩ := Finset.mem_filter.1 h1
    obtain ⟨h2i, h2a⟩ := Finset.mem_filter.1 h2
    obtain ⟨a1, -, rfl⟩ := Finset.mem_image.1 h1i
    obtain ⟨a2, -, rfl⟩ := Finset.mem_image.1 h2i
    rw [hea1] at h1a h2a
    rw [h1a, h2a]
  · rw [Finset.card_image_of_injOn hinj, hTk]
  · rw [Finset.sum_image hinj, hcost]
    exact hkey.trans (Finset.sum_le_sum fun a _ => hfib a)
