import OMAStatements.S_mo_479127
import Mathlib

open OMA.S_mo_479127

def F1 (g1 eg h1 eh : K) : K := (1 - eh) * g1 - (1 - eg) * h1
def F2 (g1 g2 eg kg h1 h2 eh kh : K) : K :=
  (1 - eh) * g2 - eh * kh * g1 - (1 - eg) * h2 + eg * kg * h1

theorem hbL (a1 a2 ka b1 b2 kb c1 c2 ec kc r1 r2 er kr t1 t2 et kt z1 z2 : K)
    (her : er = 1 ∨ er = -1) (het : et = 1 ∨ et = -1) (hec : ec = 1 ∨ ec = -1)
    (hz : ¬ (z1 = 0 ∧ z2 = 0))
    (hA1 : F1 r1 er a1 1 = 0) (hA1' : F2 r1 r2 er kr a1 a2 1 ka = 0)
    (hA2 : F1 r1 er b1 1 = -z1) (hA2' : F2 r1 r2 er kr b1 b2 1 kb = -z2)
    (hA3 : F1 r1 er c1 ec = ec * 1 * z1)
    (hA3' : F2 r1 r2 er kr c1 c2 ec kc = ec * 1 * (z2 + (kc - ka) * z1))
    (hB1 : F1 t1 et a1 1 = 1 * z1) (hB1' : F2 t1 t2 et kt a1 a2 1 ka = 1 * (z2 - kb * z1))
    (hB2 : F1 t1 et b1 1 = -(1 - 1) * z1)
    (hB2' : F2 t1 t2 et kt b1 b2 1 kb = -(1 - 1) * z2 - 1 * kb * z1)
    (hB3 : F1 t1 et c1 ec = 0) (hB3' : F2 t1 t2 et kt c1 c2 ec kc = 0) :
    z1 = 0 ∧ ec = 1 := by
  rcases her with rfl | rfl <;> rcases het with rfl | rfl <;> rcases hec with rfl | rfl <;>
    simp only [F1, F2] at * <;> ring_nf at * <;> grind


theorem hbN (a1 a2 ea ka b1 b2 eb kb q1 q2 eq kq r1 r2 er kr t1 t2 et kt z1 z2 : K)
    (hea : ea = 1 ∨ ea = -1) (heb : eb = 1 ∨ eb = -1)
    (her : er = 1 ∨ er = -1) (het : et = 1 ∨ et = -1)
    (hqe : eq = -1) (hq1 : q1 = 0) (hq2 : q2 = 0) (hz : ¬ (z1 = 0 ∧ z2 = 0)) (ha : ¬ (a1 = 0 ∧ a2 = 0 ∧ ea = 1 ∧ ka = 0))
    (hA1 : F1 r1 er a1 ea = 0) (hA1' : F2 r1 r2 er kr a1 a2 ea ka = 0)
    (hA2 : F1 r1 er b1 eb = -z1) (hA2' : F2 r1 r2 er kr b1 b2 eb kb = -z2)
    (hB1 : F1 t1 et a1 ea = eb * z1) (hB1' : F2 t1 t2 et kt a1 a2 ea ka = eb * (z2 - kb * z1))
    (hB2 : F1 t1 et b1 eb = -(1 - eb) * z1)
    (hB2' : F2 t1 t2 et kt b1 b2 eb kb = -(1 - eb) * z2 - eb * kb * z1)
    (hC1 : F1 q1 eq a1 ea = 0) (hC1' : F2 q1 q2 eq kq a1 a2 ea ka = 0)
    (hC2 : F1 q1 eq b1 eb = 0) (hC2' : F2 q1 q2 eq kq b1 b2 eb kb = 0) : False := by
  subst hqe hq1 hq2
  have h0 : a1 = 0 ∧ a2 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
    simp only [F1, F2] at hC1 hC1' hC2 hC2'; ring_nf at hC1 hC1' hC2 hC2'; grind
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
  rcases hea with rfl | rfl <;> rcases heb with rfl | rfl <;>
    rcases her with rfl | rfl <;> rcases het with rfl | rfl <;>
    simp only [F1, F2] at * <;> ring_nf at * <;> grind

theorem hbU (a1 a2 ea ka b1 b2 eb kb c1 c2 ec kc q1 q2 eq kq r1 r2 er kr t1 t2 et kt z1 z2 : K)
    (hea : ea = 1 ∨ ea = -1) (heb : eb = 1 ∨ eb = -1) (hec : ec = 1 ∨ ec = -1)
    (her : er = 1 ∨ er = -1) (het : et = 1 ∨ et = -1) (hkq : kq = 1 ∨ kq = -1)
    (hqe : eq = 1) (hq2 : q2 = 0) (hz : ¬ (z1 = 0 ∧ z2 = 0)) (ha : ¬ (a1 = 0 ∧ a2 = 0 ∧ ea = 1 ∧ ka = 0))
    (hA1 : F1 r1 er a1 ea = 0) (hA1' : F2 r1 r2 er kr a1 a2 ea ka = 0)
    (hA2 : F1 r1 er b1 eb = -z1) (hA2' : F2 r1 r2 er kr b1 b2 eb kb = -z2)
    (hA3 : F1 r1 er c1 ec = ec * ea * z1)
    (hA3' : F2 r1 r2 er kr c1 c2 ec kc = ec * ea * (z2 + (kc - ka) * z1))
    (hB1 : F1 t1 et a1 ea = eb * z1) (hB1' : F2 t1 t2 et kt a1 a2 ea ka = eb * (z2 - kb * z1))
    (hB2 : F1 t1 et b1 eb = -(1 - eb) * z1)
    (hB2' : F2 t1 t2 et kt b1 b2 eb kb = -(1 - eb) * z2 - eb * kb * z1)
    (hB3 : F1 t1 et c1 ec = 0) (hB3' : F2 t1 t2 et kt c1 c2 ec kc = 0)
    (hC1 : F1 q1 eq a1 ea = 0) (hC1' : F2 q1 q2 eq kq a1 a2 ea ka = 0)
    (hC2 : F1 q1 eq b1 eb = 0) (hC2' : F2 q1 q2 eq kq b1 b2 eb kb = 0)
    (hC3 : ¬ (F1 q1 eq c1 ec = 0 ∧ F2 q1 q2 eq kq c1 c2 ec kc = 0)) : False := by
  subst hqe hq2
  rcases hea with rfl | rfl
  · rcases heb with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hbL a1 a2 ka b1 b2 kb c1 c2 ec kc r1 r2 er kr t1 t2 et kt z1 z2
        her het hec hz hA1 hA1' hA2 hA2' hA3 hA3' hB1 hB1' hB2 hB2' hB3 hB3'
      rcases her with rfl | rfl <;> rcases het with rfl | rfl <;> rcases hkq with rfl | rfl <;>
        simp only [F1, F2] at * <;> ring_nf at * <;> grind
    · rcases hec with rfl | rfl <;> rcases her with rfl | rfl <;> rcases het with rfl | rfl <;>
        rcases hkq with rfl | rfl <;> simp only [F1, F2] at * <;> ring_nf at * <;> grind
  · rcases heb with rfl | rfl <;> rcases hec with rfl | rfl <;> rcases her with rfl | rfl <;>
      rcases het with rfl | rfl <;> rcases hkq with rfl | rfl <;>
      simp only [F1, F2] at * <;> ring_nf at * <;> grind

theorem hbI (a1 a2 ea ka b1 b2 eb kb c1 c2 ec kc q1 q2 eq kq r1 r2 er kr t1 t2 et kt z1 z2 : K)
    (hea : ea = 1 ∨ ea = -1) (heb : eb = 1 ∨ eb = -1) (hec : ec = 1 ∨ ec = -1)
    (her : er = 1 ∨ er = -1) (het : et = 1 ∨ et = -1)
    (hz : ¬ (z1 = 0 ∧ z2 = 0)) (ha : ¬ (a1 = 0 ∧ a2 = 0 ∧ ea = 1 ∧ ka = 0))
    (hqe : eq = 1) (hqk : kq = 0) (hq : ¬ (q1 = 0 ∧ q2 = 0))
    (hA1 : F1 r1 er a1 ea = 0) (hA1' : F2 r1 r2 er kr a1 a2 ea ka = 0)
    (hA2 : F1 r1 er b1 eb = -z1) (hA2' : F2 r1 r2 er kr b1 b2 eb kb = -z2)
    (hA3 : F1 r1 er c1 ec = ec * ea * z1)
    (hA3' : F2 r1 r2 er kr c1 c2 ec kc = ec * ea * (z2 + (kc - ka) * z1))
    (hB1 : F1 t1 et a1 ea = eb * z1) (hB1' : F2 t1 t2 et kt a1 a2 ea ka = eb * (z2 - kb * z1))
    (hB2 : F1 t1 et b1 eb = -(1 - eb) * z1)
    (hB2' : F2 t1 t2 et kt b1 b2 eb kb = -(1 - eb) * z2 - eb * kb * z1)
    (hB3 : F1 t1 et c1 ec = 0) (hB3' : F2 t1 t2 et kt c1 c2 ec kc = 0)
    (hC1 : F1 q1 eq a1 ea = 0) (hC1' : F2 q1 q2 eq kq a1 a2 ea ka = 0)
    (hC2 : F1 q1 eq b1 eb = 0) (hC2' : F2 q1 q2 eq kq b1 b2 eb kb = 0)
    (hC3 : ¬ (F1 q1 eq c1 ec = 0 ∧ F2 q1 q2 eq kq c1 c2 ec kc = 0)) : False := by
  subst hqe hqk
  have hab : ea = 1 ∧ eb = 1 := by
    rcases hea with rfl | rfl <;> rcases heb with rfl | rfl <;>
      simp only [F1, F2] at hC1 hC1' hC2 hC2' <;> ring_nf at hC1 hC1' hC2 hC2' <;> grind
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨rfl, rfl⟩ := hbL a1 a2 ka b1 b2 kb c1 c2 ec kc r1 r2 er kr t1 t2 et kt z1 z2
    her het hec hz hA1 hA1' hA2 hA2' hA3 hA3' hB1 hB1' hB2 hB2' hB3 hB3'
  rcases her with rfl | rfl <;> rcases het with rfl | rfl <;>
    simp only [F1, F2] at * <;> ring_nf at * <;> grind

theorem hbF1s (g1 eg h1 eh v1 : K) :
    F1 (g1 + (1 - eg) * v1) eg (h1 + (1 - eh) * v1) eh = F1 g1 eg h1 eh := by
  simp only [F1]; ring

theorem hbF2s (g1 g2 eg kg h1 h2 eh kh v1 v2 : K) :
    F2 (g1 + (1 - eg) * v1) (g2 + (1 - eg) * v2 - eg * kg * v1) eg kg
      (h1 + (1 - eh) * v1) (h2 + (1 - eh) * v2 - eh * kh * v1) eh kh =
    F2 g1 g2 eg kg h1 h2 eh kh := by
  simp only [F2]; ring

theorem hbAll (a1 a2 ea ka b1 b2 eb kb c1 c2 ec kc q1 q2 eq kq r1 r2 er kr t1 t2 et kt z1 z2 : K)
    (hea : ea = 1 ∨ ea = -1) (heb : eb = 1 ∨ eb = -1) (hec : ec = 1 ∨ ec = -1)
    (heq : eq = 1 ∨ eq = -1) (her : er = 1 ∨ er = -1) (het : et = 1 ∨ et = -1)
    (hz : ¬ (z1 = 0 ∧ z2 = 0)) (ha : ¬ (a1 = 0 ∧ a2 = 0 ∧ ea = 1 ∧ ka = 0))
    (hq : ¬ (q1 = 0 ∧ q2 = 0 ∧ eq = 1 ∧ kq = 0))
    (hA1 : F1 r1 er a1 ea = 0) (hA1' : F2 r1 r2 er kr a1 a2 ea ka = 0)
    (hA2 : F1 r1 er b1 eb = -z1) (hA2' : F2 r1 r2 er kr b1 b2 eb kb = -z2)
    (hA3 : F1 r1 er c1 ec = ec * ea * z1)
    (hA3' : F2 r1 r2 er kr c1 c2 ec kc = ec * ea * (z2 + (kc - ka) * z1))
    (hB1 : F1 t1 et a1 ea = eb * z1) (hB1' : F2 t1 t2 et kt a1 a2 ea ka = eb * (z2 - kb * z1))
    (hB2 : F1 t1 et b1 eb = -(1 - eb) * z1)
    (hB2' : F2 t1 t2 et kt b1 b2 eb kb = -(1 - eb) * z2 - eb * kb * z1)
    (hB3 : F1 t1 et c1 ec = 0) (hB3' : F2 t1 t2 et kt c1 c2 ec kc = 0)
    (hC1 : F1 q1 eq a1 ea = 0) (hC1' : F2 q1 q2 eq kq a1 a2 ea ka = 0)
    (hC2 : F1 q1 eq b1 eb = 0) (hC2' : F2 q1 q2 eq kq b1 b2 eb kb = 0)
    (hC3 : ¬ (F1 q1 eq c1 ec = 0 ∧ F2 q1 q2 eq kq c1 c2 ec kc = 0)) : False := by
  have h3 : (3 : K) = 0 := by decide
  have hsa : ¬ (a1 = 0 ∧ a2 = 0 ∧ ea = 1 ∧ ka = 0) → ∀ v1 v2 : K,
      ¬ (a1 + (1 - ea) * v1 = 0 ∧ a2 + (1 - ea) * v2 - ea * ka * v1 = 0 ∧ ea = 1 ∧ ka = 0) := by
    rintro h v1 v2 ⟨h1, h2, rfl, rfl⟩
    exact h ⟨by simpa using h1, by simpa using h2, rfl, rfl⟩
  rcases heq with rfl | rfl
  · have hk3 : ∀ x : K, x = 0 ∨ x = 1 ∨ x = -1 := by decide
    rcases hk3 kq with rfl | hk
    · exact hbI a1 a2 ea ka b1 b2 eb kb c1 c2 ec kc q1 q2 1 0 r1 r2 er kr t1 t2 et kt z1 z2
        hea heb hec her het hz ha rfl rfl (fun h => hq ⟨h.1, h.2, rfl, rfl⟩)
        hA1 hA1' hA2 hA2' hA3 hA3' hB1 hB1' hB2 hB2' hB3 hB3' hC1 hC1' hC2 hC2' hC3
    · refine hbU (a1 + (1 - ea) * (q2 * kq)) (a2 + (1 - ea) * (0) - ea * ka * (q2 * kq)) ea ka (b1 + (1 - eb) * (q2 * kq)) (b2 + (1 - eb) * (0) - eb * kb * (q2 * kq)) eb kb (c1 + (1 - ec) * (q2 * kq)) (c2 + (1 - ec) * (0) - ec * kc * (q2 * kq)) ec kc (q1 + (1 - 1) * (q2 * kq)) (q2 + (1 - 1) * (0) - 1 * kq * (q2 * kq)) 1 kq (r1 + (1 - er) * (q2 * kq)) (r2 + (1 - er) * (0) - er * kr * (q2 * kq)) er kr (t1 + (1 - et) * (q2 * kq)) (t2 + (1 - et) * (0) - et * kt * (q2 * kq)) et kt z1 z2 hea heb hec her het hk rfl ?_ hz (hsa ha _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_
      · rcases hk with rfl | rfl <;> ring
      all_goals first
        | (rw [hbF1s, hbF2s]; assumption)
        | (rw [hbF1s]; assumption)
        | (rw [hbF2s]; assumption)
  · refine hbN (a1 + (1 - ea) * (q1)) (a2 + (1 - ea) * (q2 + kq * q1) - ea * ka * (q1)) ea ka (b1 + (1 - eb) * (q1)) (b2 + (1 - eb) * (q2 + kq * q1) - eb * kb * (q1)) eb kb (q1 + (1 - -1) * (q1)) (q2 + (1 - -1) * (q2 + kq * q1) - (-1) * kq * (q1)) (-1) kq (r1 + (1 - er) * (q1)) (r2 + (1 - er) * (q2 + kq * q1) - er * kr * (q1)) er kr (t1 + (1 - et) * (q1)) (t2 + (1 - et) * (q2 + kq * q1) - et * kt * (q1)) et kt z1 z2 hea heb her het rfl (by linear_combination q1 * h3)
      (by linear_combination (q2 + kq * q1) * h3) hz (hsa ha _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [hbF1s]; assumption)
      | (rw [hbF2s]; assumption)

instance hb2Fin : Fintype G := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def X1 (g : G) : K := g.left.toAdd.1
def X2 (g : G) : K := g.left.toAdd.2
def Ee (g : G) : K := (g.right.1 : K)
def Kk (g : G) : K := g.right.2.toAdd

theorem hb_comm : ∀ g h : G, (comm g h).right = 1 ∧
    X1 (comm g h) = F1 (X1 g) (Ee g) (X1 h) (Ee h) ∧
    X2 (comm g h) = F2 (X1 g) (X2 g) (Ee g) (Kk g) (X1 h) (X2 h) (Ee h) (Kk h) := by
  decide +kernel

theorem hb_conj : ∀ g z : G, z.right = 1 →
    X1 (g * z * g⁻¹) = Ee g * X1 z ∧ X2 (g * z * g⁻¹) = Ee g * (X2 z + Kk g * X1 z) := by
  decide +kernel

theorem hb_zinv : ∀ z : G, z.right = 1 → X1 z⁻¹ = -X1 z ∧ X2 z⁻¹ = -X2 z := by
  decide +kernel

theorem hb_inv : ∀ g : G, Ee g⁻¹ = Ee g ∧ Kk g⁻¹ = -Kk g := by
  decide +kernel

theorem hb_E : ∀ g : G, Ee g = 1 ∨ Ee g = -1 := by
  decide +kernel

theorem hb_one : ∀ g : G, X1 g = 0 → X2 g = 0 → Ee g = 1 → Kk g = 0 → g = 1 := by
  decide +kernel

theorem hb_mul (g h : G) : Ee (g * h) = Ee g * Ee h ∧ Kk (g * h) = Kk g + Kk h := ⟨rfl, rfl⟩

theorem hb_zEK (z : G) (hz : z.right = 1) : Ee z = 1 ∧ Kk z = 0 := by
  simp only [Ee, Kk, hz]; exact ⟨rfl, rfl⟩

theorem hb_cid (x b d : G) : comm x (b⁻¹ * d) = b⁻¹ * (comm x b)⁻¹ * comm x d * b := by
  show x * (b⁻¹ * d) * x⁻¹ * (b⁻¹ * d)⁻¹ = b⁻¹ * (x * b * x⁻¹ * b⁻¹)⁻¹ * (x * d * x⁻¹ * d⁻¹) * b
  group

theorem OMA.solution : type_of% @OMA.S_mo_479127.main := by
  intro r11 t11 r12 t12 r21 t21 r22 t22 z _ hq _ _ _ _ ha _ hz hR
  obtain ⟨-, -, -, -, -, h6, h7, h8, -, -, h11, h12, h13, -, -, h16, h17, h18, -, -⟩ := hR
  have hA3G : comm r12 (t22⁻¹ * r21) =
      (t22⁻¹ * r21 * r22⁻¹) * z * (t22⁻¹ * r21 * r22⁻¹)⁻¹ := by
    rw [hb_cid, h8, h7]; group
  have hB3G : comm t12 (t22⁻¹ * r21) = 1 := by
    rw [hb_cid, h18, h17]; group
  have hC3G : comm t11 (t22⁻¹ * r21) ≠ 1 := by
    rw [hb_cid, h13, h12]
    intro h
    apply hz
    have : z = (t21 * t22) * (t22⁻¹ * 1⁻¹ * (t21⁻¹ * z * t21) * t22) * (t21 * t22)⁻¹ := by group
    rw [this, h]; group
  have hzV : z.right = 1 := by
    have h := (hb_comm r12 t22).1
    rw [h8, SemidirectProduct.inv_right, inv_eq_one] at h
    exact h
  obtain ⟨hEz, hKz⟩ := hb_zEK z hzV
  set c := t22⁻¹ * r21 with hc
  have hcomm1 := fun g h => (hb_comm g h).2.1
  have hcomm2 := fun g h => (hb_comm g h).2.2
  refine hbAll (X1 r22) (X2 r22) (Ee r22) (Kk r22) (X1 t22) (X2 t22) (Ee t22) (Kk t22)
    (X1 c) (X2 c) (Ee c) (Kk c) (X1 t11) (X2 t11) (Ee t11) (Kk t11)
    (X1 r12) (X2 r12) (Ee r12) (Kk r12) (X1 t12) (X2 t12) (Ee t12) (Kk t12) (X1 z) (X2 z)
    (hb_E _) (hb_E _) (hb_E _) (hb_E _) (hb_E _) (hb_E _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩; exact hz (hb_one z h1 h2 hEz hKz)
  · rintro ⟨h1, h2, h3, h4⟩; exact ha (hb_one _ h1 h2 h3 h4)
  · rintro ⟨h1, h2, h3, h4⟩; exact hq (hb_one _ h1 h2 h3 h4)
  · rw [← hcomm1, h6]; rfl
  · rw [← hcomm2, h6]; rfl
  · rw [← hcomm1, h8, (hb_zinv z hzV).1]
  · rw [← hcomm2, h8, (hb_zinv z hzV).2]
  · rw [← hcomm1, hA3G, (hb_conj _ z hzV).1, (hb_mul _ _).1, (hb_inv _).1]
  · rw [← hcomm2, hA3G, (hb_conj _ z hzV).2, (hb_mul _ _).1, (hb_inv _).1, (hb_mul _ _).2,
      (hb_inv _).2]; ring
  · have e : t22⁻¹ * z * t22 = t22⁻¹ * z * t22⁻¹⁻¹ := by rw [inv_inv]
    rw [← hcomm1, h16, e, (hb_conj _ z hzV).1, (hb_inv _).1]
  · have e : t22⁻¹ * z * t22 = t22⁻¹ * z * t22⁻¹⁻¹ := by rw [inv_inv]
    rw [← hcomm2, h16, e, (hb_conj _ z hzV).2, (hb_inv _).1, (hb_inv _).2]; ring
  · rw [← hcomm1, h18, hcomm1, F1, hEz, (hb_inv _).1]; ring
  · rw [← hcomm2, h18, hcomm2, F2, hEz, hKz, (hb_inv _).1, (hb_inv _).2]; ring
  · rw [← hcomm1, hB3G]; rfl
  · rw [← hcomm2, hB3G]; rfl
  · rw [← hcomm1, h11]; rfl
  · rw [← hcomm2, h11]; rfl
  · rw [← hcomm1, h13]; rfl
  · rw [← hcomm2, h13]; rfl
  · rintro ⟨h1, h2⟩
    exact hC3G (hb_one _ (by rw [hcomm1]; exact h1) (by rw [hcomm2]; exact h2)
      (by rw [Ee, (hb_comm _ _).1]; rfl) (by rw [Kk, (hb_comm _ _).1]; rfl))
