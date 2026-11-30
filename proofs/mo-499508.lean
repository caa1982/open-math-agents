import OMAStatements.S_mo_499508
import Mathlib

open OMA.S_mo_499508

open scoped Classical

open MeasureTheory ProbabilityTheory Set

theorem hb_le1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (f : Ω → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    0 ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ 1 := by
  refine ⟨integral_nonneg h0, ?_⟩
  by_cases hf : Integrable f μ
  · calc ∫ x, f x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono hf (integrable_const 1) h1
      _ ≤ 1 := by
        rcases eq_zero_or_isProbabilityMeasure μ with h | h
        · simp [h]
        · simp
  · rw [integral_undef hf]; norm_num

theorem hb_lt1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (f : Ω → ℝ) (h1 : ∀ x, f x ≤ 1) (hB : μ {x | f x < 1} ≠ 0) : ∫ x, f x ∂μ < 1 := by
  rcases eq_zero_or_isProbabilityMeasure μ with h | h
  · exact absurd (by simp [h]) hB
  by_cases hf : Integrable f μ
  · have hg : Integrable (fun x => 1 - f x) μ := (integrable_const 1).sub hf
    have hpos : 0 < ∫ x, (1 - f x) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun x => by have := h1 x; simp only [Pi.zero_apply]; linarith) hg]
      refine pos_iff_ne_zero.mpr (fun h => hB (measure_mono_null (fun x hx => ?_) h))
      simp only [Function.mem_support]
      have : f x < 1 := hx
      linarith
    rw [integral_sub (integrable_const 1) hf] at hpos
    simp at hpos
    linarith
  · rw [integral_undef hf]; norm_num

theorem hb_pos0 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (f : Ω → ℝ) (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hB : μ {x | 0 < f x} ≠ 0) : 0 < ∫ x, f x ∂μ := by
  have hint : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x))
  rw [integral_pos_iff_support_of_nonneg h0 hint]
  refine pos_iff_ne_zero.mpr (fun h => hB (measure_mono_null (fun x hx => ?_) h))
  exact ne_of_gt hx

theorem hb_condball (S : Set E) (hS : MeasurableSet S) (hSb : S ⊆ C) (a : E) (r : ℝ) (hr : 0 < r)
    (hsub : Metric.ball a r ⊆ S) (P : E → Prop) (hP : ∀ x ∈ Metric.ball a r, P x) :
    (cond volume S) {x | P x} ≠ 0 := by
  have hfin : volume S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hSb)
    exact (measure_closedBall_lt_top (x := (0 : E)) (r := 2)).ne
  have h1 : (cond volume S) (Metric.ball a r) ≠ 0 := by
    rw [cond_apply hS, inter_eq_right.mpr hsub]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hfin) (Metric.measure_ball_pos volume a hr).ne'
  exact fun h => h1 (measure_mono_null hP h)

theorem hb_mcond {X : Type*} [MeasurableSpace X] (S : Set (X × E)) (hS : MeasurableSet S)
    (g : X × E → ℝ) (hg : Measurable g) :
    Measurable (fun x => ∫ y, g (x, y) ∂(cond volume {y | (x, y) ∈ S})) := by
  have key : ∀ x, ∫ y, g (x, y) ∂(cond volume {y | (x, y) ∈ S}) =
      (volume (Prod.mk x ⁻¹' S)).toReal⁻¹ * ∫ y, S.indicator g (x, y) := by
    intro x
    have hs' : MeasurableSet {y | (x, y) ∈ S} := measurable_prodMk_left hS
    rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hs',
      ENNReal.toReal_inv, smul_eq_mul]
    congr 2
  simp_rw [key]
  exact ((measurable_measure_prodMk_left hS).ennreal_toReal.inv).mul
    ((hg.indicator hS).stronglyMeasurable.integral_prod_right').measurable

noncomputable def hbpt (a b : ℝ) : E := !₂[a, b]

theorem hb_dpt (a b c d : ℝ) : dist (hbpt a b) (hbpt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [hbpt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem hb_dz (z : E) (a b : ℝ) :
    dist z (hbpt a b) = Real.sqrt ((z 0 - a) ^ 2 + (z 1 - b) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [hbpt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem hb_nz (z : E) : ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

theorem hb_npt (a b : ℝ) : ‖hbpt a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [hb_nz]; simp [hbpt]

/-- lower bound on a distance from a lower bound on its square -/
theorem hb_ge (x t : ℝ) (ht : 0 ≤ t) (h : t ^ 2 ≤ x) : t ≤ Real.sqrt x :=
  Real.le_sqrt_of_sq_le h

theorem hb_le (x t : ℝ) (ht : 0 ≤ t) (h : x ≤ t ^ 2) : Real.sqrt x ≤ t := by
  rw [show t = Real.sqrt (t ^ 2) by rw [Real.sqrt_sq ht]]
  exact Real.sqrt_le_sqrt h

theorem hb_feas (l : List E) (y : E) : y ∈ feasible l ↔ y ∈ C ∧ ∀ c ∈ l, 2 ≤ dist y c := by
  simp [feasible, Metric.mem_ball, not_lt]

theorem hb_inC (y : E) : y ∈ C ↔ ‖y‖ ≤ 2 := by simp [C]

/-- if c is near a and a is far from b (both measured against 2) then c is far -/
theorem hb_far (c a c' a' : E) (ε : ℝ) (h1 : dist c a < ε) (h2 : dist c' a' < ε)
    (h : 2 + 2 * ε ≤ dist a a') : 2 ≤ dist c c' := by
  have := dist_triangle a c a'
  have := dist_triangle c c' a'
  rw [dist_comm a c] at *
  linarith

theorem hb_far1 (c a b : E) (ε : ℝ) (h1 : dist c a < ε) (h : 2 + ε ≤ dist a b) : 2 ≤ dist c b := by
  have := dist_triangle a c b
  rw [dist_comm a c] at this
  linarith

theorem hb_inball (c a : E) (ε : ℝ) (h1 : dist c a < ε) (h : ‖a‖ + ε ≤ 2) : c ∈ C := by
  rw [hb_inC]
  have := norm_le_norm_add_norm_sub' c a
  rw [← dist_eq_norm] at this
  linarith

noncomputable def hbF3 (c₁ c₂ c₃ : E) : ℝ :=
  ∫ c₄ : E, (if fits5 ![c₁, c₂, c₃, c₄] then (1 : ℝ) else 0) ∂(cond volume (feasible [c₁, c₂, c₃]))

noncomputable def hbF2 (c₁ c₂ : E) : ℝ :=
  ∫ c₃ : E, hbF3 c₁ c₂ c₃ ∂(cond volume (feasible [c₁, c₂]))

noncomputable def hbF1 (c₁ : E) : ℝ :=
  ∫ c₂ : E, hbF2 c₁ c₂ ∂(cond volume (feasible [c₁]))

theorem hb_p : p = ∫ c₁ : E, hbF1 c₁ ∂(cond volume C) := rfl

theorem hb_fitsClosed {X : Type*} [TopologicalSpace X] (v : X → Fin 4 → E)
    (hv : ∀ i, Continuous (fun x => v x i)) : IsClosed {x | fits5 (v x)} := by
  have hK : IsCompact C := isCompact_closedBall 0 2
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hK
  set T : Set (X × C) := {q | ∀ i : Fin 4, 2 ≤ dist (v q.1 i) (q.2 : E)} with hT
  have hTc : IsClosed T := by
    rw [hT, setOf_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const
      (((hv i).comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)))
  have heq : {x | fits5 (v x)} = Prod.fst '' T := by
    ext x
    constructor
    · rintro ⟨c5, hc5, h⟩
      exact ⟨(x, ⟨c5, hc5⟩), h, rfl⟩
    · rintro ⟨⟨y, c5⟩, h, rfl⟩
      exact ⟨c5, c5.2, h⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace T hTc

theorem hb_M3 : Measurable (fun x : (E × E) × E => hbF3 x.1.1 x.1.2 x.2) := by
  set S : Set (((E × E) × E) × E) := {q | q.2 ∈ feasible [q.1.1.1, q.1.1.2, q.1.2]} with hS
  have hSm : MeasurableSet S := by
    have : S = {q | dist q.2 0 ≤ 2} ∩ {q | 2 ≤ dist q.2 q.1.1.1} ∩ {q | 2 ≤ dist q.2 q.1.1.2} ∩
        {q | 2 ≤ dist q.2 q.1.2} := by
      ext q; simp [hS, hb_feas, C, Metric.mem_closedBall, and_assoc]
    rw [this]
    refine IsClosed.measurableSet ?_
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_ <;>
      exact isClosed_le (by fun_prop) (by fun_prop)
  set Fi : Set (((E × E) × E) × E) := {q | fits5 ![q.1.1.1, q.1.1.2, q.1.2, q.2]} with hFi
  have hFm : MeasurableSet Fi := by
    refine IsClosed.measurableSet (hb_fitsClosed (fun q : ((E × E) × E) × E =>
      ![q.1.1.1, q.1.1.2, q.1.2, q.2]) ?_)
    intro i; fin_cases i <;> simp <;> fun_prop
  have := hb_mcond S hSm (fun q => if q ∈ Fi then (1 : ℝ) else 0)
    (measurable_const.ite hFm measurable_const)
  exact this

theorem hb_M2 : Measurable (fun x : E × E => hbF2 x.1 x.2) := by
  set S : Set ((E × E) × E) := {q | q.2 ∈ feasible [q.1.1, q.1.2]} with hS
  have hSm : MeasurableSet S := by
    have : S = {q | dist q.2 0 ≤ 2} ∩ {q | 2 ≤ dist q.2 q.1.1} ∩ {q | 2 ≤ dist q.2 q.1.2} := by
      ext q; simp [hS, hb_feas, C, Metric.mem_closedBall, and_assoc]
    rw [this]
    refine IsClosed.measurableSet ?_
    refine (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) <;>
      exact isClosed_le (by fun_prop) (by fun_prop)
  have := hb_mcond S hSm (fun q => hbF3 q.1.1 q.1.2 q.2) hb_M3
  exact this

theorem hb_M1 : Measurable hbF1 := by
  set S : Set (E × E) := {q | q.2 ∈ feasible [q.1]} with hS
  have hSm : MeasurableSet S := by
    have : S = {q | dist q.2 0 ≤ 2} ∩ {q | 2 ≤ dist q.2 q.1} := by
      ext q; simp [hS, hb_feas, C, Metric.mem_closedBall]
    rw [this]
    refine IsClosed.measurableSet ?_
    refine IsClosed.inter ?_ ?_ <;> exact isClosed_le (by fun_prop) (by fun_prop)
  have := hb_mcond S hSm (fun q => hbF2 q.1 q.2) hb_M2
  exact this

theorem hb_B3 (c₁ c₂ c₃ : E) : 0 ≤ hbF3 c₁ c₂ c₃ ∧ hbF3 c₁ c₂ c₃ ≤ 1 :=
  hb_le1 _ _ (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)

theorem hb_B2 (c₁ c₂ : E) : 0 ≤ hbF2 c₁ c₂ ∧ hbF2 c₁ c₂ ≤ 1 :=
  hb_le1 _ _ (fun x => (hb_B3 c₁ c₂ x).1) (fun x => (hb_B3 c₁ c₂ x).2)

theorem hb_B1 (c₁ : E) : 0 ≤ hbF1 c₁ ∧ hbF1 c₁ ≤ 1 :=
  hb_le1 _ _ (fun x => (hb_B2 c₁ x).1) (fun x => (hb_B2 c₁ x).2)

theorem hb_feasClosed (l : List E) : IsClosed (feasible l) := by
  have : feasible l = C ∩ ⋂ c ∈ l, {y | 2 ≤ dist y c} := by
    ext y; simp [hb_feas]
  rw [this]
  exact Metric.isClosed_closedBall.inter
    (isClosed_biInter (fun c _ => isClosed_le continuous_const (continuous_id.dist continuous_const)))

theorem hb_feasC (l : List E) : feasible l ⊆ C := fun y hy => ((hb_feas l y).mp hy).1

theorem hb_fitm (c₁ c₂ c₃ : E) :
    Measurable (fun c₄ : E => if fits5 ![c₁, c₂, c₃, c₄] then (1 : ℝ) else 0) := by
  have h : MeasurableSet {c₄ : E | fits5 ![c₁, c₂, c₃, c₄]} := by
    refine IsClosed.measurableSet (hb_fitsClosed (fun c₄ : E => ![c₁, c₂, c₃, c₄]) ?_)
    intro i; fin_cases i <;> simp <;> fun_prop
  exact measurable_const.ite h measurable_const

theorem hb_d (a b c d t : ℝ) (ht : 0 ≤ t) (h : t ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2) :
    t ≤ dist (hbpt a b) (hbpt c d) := by
  rw [hb_dpt]; exact hb_ge _ _ ht h

theorem hb_n (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ (39 / 20) ^ 2) : ‖hbpt a b‖ + 1 / 20 ≤ 2 := by
  rw [hb_npt]
  have := hb_le _ (39 / 20) (by norm_num) h
  linarith


theorem hb_m3 (c₁ c₂ : E) : Measurable (fun c₃ => hbF3 c₁ c₂ c₃) := by
  have := hb_M3.comp (measurable_prodMk_left (x := (c₁, c₂)))
  simp only [Function.comp_def] at this
  exact this

theorem hb_m2 (c₁ : E) : Measurable (fun c₂ => hbF2 c₁ c₂) := by
  have := hb_M2.comp (measurable_prodMk_left (x := c₁))
  simp only [Function.comp_def] at this
  exact this

theorem hb_L4 (c₁ c₂ c₃ : E) (h1 : dist c₁ (hbpt (3 / 5) (9 / 5)) < 1 / 20)
    (h2 : dist c₂ (hbpt (-3 / 2) (11 / 10)) < 1 / 20)
    (h3 : dist c₃ (hbpt (-3 / 2) (-11 / 10)) < 1 / 20) : 0 < hbF3 c₁ c₂ c₃ := by
  have d14 := hb_d (3 / 5) (-9 / 5) (3 / 5) (9 / 5) (21 / 10) (by norm_num) (by norm_num)
  have d24 := hb_d (3 / 5) (-9 / 5) (-3 / 2) (11 / 10) (21 / 10) (by norm_num) (by norm_num)
  have d34 := hb_d (3 / 5) (-9 / 5) (-3 / 2) (-11 / 10) (21 / 10) (by norm_num) (by norm_num)
  have e1 := hb_d (3 / 5) (9 / 5) 2 0 (41 / 20) (by norm_num) (by norm_num)
  have e2 := hb_d (-3 / 2) (11 / 10) 2 0 (41 / 20) (by norm_num) (by norm_num)
  have e3 := hb_d (-3 / 2) (-11 / 10) 2 0 (41 / 20) (by norm_num) (by norm_num)
  have e4 := hb_d (3 / 5) (-9 / 5) 2 0 (41 / 20) (by norm_num) (by norm_num)
  have n4 := hb_n (3 / 5) (-9 / 5) (by norm_num)
  have hb5 : hbpt 2 0 ∈ C := by rw [hb_inC, hb_npt]; simp
  refine hb_pos0 _ _ (hb_fitm c₁ c₂ c₃) (fun x => by split_ifs <;> norm_num)
    (fun x => by split_ifs <;> norm_num) (hb_condball _ (hb_feasClosed _).measurableSet
      (hb_feasC _) (hbpt (3 / 5) (-9 / 5)) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    rw [hb_feas]
    refine ⟨hb_inball y _ _ hy n4, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hb_far _ _ _ _ _ hy h1 (by linarith)
    · exact hb_far _ _ _ _ _ hy h2 (by linarith)
    · exact hb_far _ _ _ _ _ hy h3 (by linarith)
  · intro y hy
    rw [Metric.mem_ball] at hy
    have hf : fits5 ![c₁, c₂, c₃, y] := by
      refine ⟨hbpt 2 0, hb5, ?_⟩
      intro i
      fin_cases i
      · exact hb_far1 _ _ _ _ h1 (by linarith)
      · exact hb_far1 _ _ _ _ h2 (by linarith)
      · exact hb_far1 _ _ _ _ h3 (by linarith)
      · exact hb_far1 _ _ _ _ hy (by linarith)
    simp [hf]

theorem hb_L3 (c₁ c₂ : E) (h1 : dist c₁ (hbpt (3 / 5) (9 / 5)) < 1 / 20)
    (h2 : dist c₂ (hbpt (-3 / 2) (11 / 10)) < 1 / 20) : 0 < hbF2 c₁ c₂ := by
  have d13 := hb_d (-3 / 2) (-11 / 10) (3 / 5) (9 / 5) (21 / 10) (by norm_num) (by norm_num)
  have d23 := hb_d (-3 / 2) (-11 / 10) (-3 / 2) (11 / 10) (21 / 10) (by norm_num) (by norm_num)
  have n3 := hb_n (-3 / 2) (-11 / 10) (by norm_num)
  have hm : Measurable (fun c₃ => hbF3 c₁ c₂ c₃) := hb_m3 c₁ c₂
  show 0 < ∫ c₃, hbF3 c₁ c₂ c₃ ∂(cond volume (feasible [c₁, c₂]))
  refine hb_pos0 _ _ hm (fun x => (hb_B3 c₁ c₂ x).1)
    (fun x => (hb_B3 c₁ c₂ x).2) (hb_condball _ (hb_feasClosed _).measurableSet
      (hb_feasC _) (hbpt (-3 / 2) (-11 / 10)) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    rw [hb_feas]
    refine ⟨hb_inball y _ _ hy n3, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hb_far _ _ _ _ _ hy h1 (by linarith)
    · exact hb_far _ _ _ _ _ hy h2 (by linarith)
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_L4 c₁ c₂ y h1 h2 hy

theorem hb_L2 (c₁ : E) (h1 : dist c₁ (hbpt (3 / 5) (9 / 5)) < 1 / 20) : 0 < hbF1 c₁ := by
  have d12 := hb_d (-3 / 2) (11 / 10) (3 / 5) (9 / 5) (21 / 10) (by norm_num) (by norm_num)
  have n2 := hb_n (-3 / 2) (11 / 10) (by norm_num)
  have hm : Measurable (fun c₂ => hbF2 c₁ c₂) := hb_m2 c₁
  show 0 < ∫ c₂, hbF2 c₁ c₂ ∂(cond volume (feasible [c₁]))
  refine hb_pos0 _ _ hm (fun x => (hb_B2 c₁ x).1)
    (fun x => (hb_B2 c₁ x).2) (hb_condball _ (hb_feasClosed _).measurableSet
      (hb_feasC _) (hbpt (-3 / 2) (11 / 10)) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    rw [hb_feas]
    refine ⟨hb_inball y _ _ hy n2, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact hb_far _ _ _ _ _ hy h1 (by linarith)
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_L3 c₁ y h1 hy

theorem hb_ppos : 0 < p := by
  have n1 := hb_n (3 / 5) (9 / 5) (by norm_num)
  rw [hb_p]
  refine hb_pos0 _ _ hb_M1 (fun x => (hb_B1 x).1) (fun x => (hb_B1 x).2)
    (hb_condball _ Metric.isClosed_closedBall.measurableSet subset_rfl
      (hbpt (3 / 5) (9 / 5)) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_inball y _ _ hy n1
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_L2 y hy

theorem hb_cover (z : E) (hz : z ∈ C) : dist z (hbpt (3 / 2) 0) ≤ 3 / 2 ∨
    dist z (hbpt 0 (3 / 2)) ≤ 3 / 2 ∨ dist z (hbpt (-3 / 2) 0) ≤ 3 / 2 ∨
    dist z (hbpt 0 (-3 / 2)) ≤ 3 / 2 := by
  rw [hb_inC, hb_nz] at hz
  have h4 : z 0 ^ 2 + z 1 ^ 2 ≤ 4 := by
    have := Real.sqrt_le_sqrt (le_refl (z 0 ^ 2 + z 1 ^ 2))
    have h0 : 0 ≤ z 0 ^ 2 + z 1 ^ 2 := by positivity
    calc z 0 ^ 2 + z 1 ^ 2 = (Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ 2 ^ 2 := by gcongr
      _ = 4 := by norm_num
  simp only [hb_dz]
  set x := z 0
  set y := z 1
  have key : ∀ a b : ℝ, b ^ 2 ≤ a ^ 2 → 0 ≤ a → a ^ 2 + b ^ 2 ≤ 4 → a ^ 2 + b ^ 2 ≤ 3 * a := by
    intro a b hab ha h
    by_contra hc
    push_neg at hc
    have h1 : (a ^ 2 + b ^ 2) ^ 2 ≤ 8 * a ^ 2 := by nlinarith
    have h2 : 9 * a ^ 2 < (a ^ 2 + b ^ 2) ^ 2 := by nlinarith
    nlinarith
  rcases le_total (y ^ 2) (x ^ 2) with hxy | hxy
  · rcases le_total 0 x with hx | hx
    · left
      have := key x y hxy hx h4
      exact hb_le _ _ (by norm_num) (by nlinarith)
    · right; right; left
      have := key (-x) y (by nlinarith) (by linarith) (by nlinarith)
      exact hb_le _ _ (by norm_num) (by nlinarith)
  · rcases le_total 0 y with hy | hy
    · right; left
      have := key y x hxy hy (by linarith)
      exact hb_le _ _ (by norm_num) (by nlinarith)
    · right; right; right
      have := key (-y) x (by nlinarith) (by linarith) (by nlinarith)
      exact hb_le _ _ (by norm_num) (by nlinarith)

theorem hb_nofit (c₁ c₂ c₃ c₄ : E) (h1 : dist c₁ (hbpt (3 / 2) 0) < 1 / 20)
    (h2 : dist c₂ (hbpt 0 (3 / 2)) < 1 / 20) (h3 : dist c₃ (hbpt (-3 / 2) 0) < 1 / 20)
    (h4 : dist c₄ (hbpt 0 (-3 / 2)) < 1 / 20) : ¬ fits5 ![c₁, c₂, c₃, c₄] := by
  rintro ⟨c5, hc5, h⟩
  have g1 := h 0
  have g2 := h 1
  have g3 := h 2
  have g4 := h 3
  simp at g1 g2 g3 g4
  rcases hb_cover c5 hc5 with k | k | k | k
  · have := dist_triangle c₁ (hbpt (3 / 2) 0) c5; rw [dist_comm c5] at k; linarith
  · have := dist_triangle c₂ (hbpt 0 (3 / 2)) c5; rw [dist_comm c5] at k; linarith
  · have := dist_triangle c₃ (hbpt (-3 / 2) 0) c5; rw [dist_comm c5] at k; linarith
  · have := dist_triangle c₄ (hbpt 0 (-3 / 2)) c5; rw [dist_comm c5] at k; linarith

theorem hb_N4 (c₁ c₂ c₃ : E) (h1 : dist c₁ (hbpt (3 / 2) 0) < 1 / 20)
    (h2 : dist c₂ (hbpt 0 (3 / 2)) < 1 / 20)
    (h3 : dist c₃ (hbpt (-3 / 2) 0) < 1 / 20) : hbF3 c₁ c₂ c₃ < 1 := by
  have d14 := hb_d 0 (-3 / 2) (3 / 2) 0 (21 / 10) (by norm_num) (by norm_num)
  have d24 := hb_d 0 (-3 / 2) 0 (3 / 2) (21 / 10) (by norm_num) (by norm_num)
  have d34 := hb_d 0 (-3 / 2) (-3 / 2) 0 (21 / 10) (by norm_num) (by norm_num)
  have n4 := hb_n 0 (-3 / 2) (by norm_num)
  refine hb_lt1 _ _ (fun x => by split_ifs <;> norm_num) (hb_condball _ (hb_feasClosed _).measurableSet
      (hb_feasC _) (hbpt 0 (-3 / 2)) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    rw [hb_feas]
    refine ⟨hb_inball y _ _ hy n4, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hb_far _ _ _ _ _ hy h1 (by linarith)
    · exact hb_far _ _ _ _ _ hy h2 (by linarith)
    · exact hb_far _ _ _ _ _ hy h3 (by linarith)
  · intro y hy
    rw [Metric.mem_ball] at hy
    simp [hb_nofit c₁ c₂ c₃ y h1 h2 h3 hy]

theorem hb_N3 (c₁ c₂ : E) (h1 : dist c₁ (hbpt (3 / 2) 0) < 1 / 20)
    (h2 : dist c₂ (hbpt 0 (3 / 2)) < 1 / 20) : hbF2 c₁ c₂ < 1 := by
  have d13 := hb_d (-3 / 2) 0 (3 / 2) 0 (21 / 10) (by norm_num) (by norm_num)
  have d23 := hb_d (-3 / 2) 0 0 (3 / 2) (21 / 10) (by norm_num) (by norm_num)
  have n3 := hb_n (-3 / 2) 0 (by norm_num)
  show ∫ c₃, hbF3 c₁ c₂ c₃ ∂(cond volume (feasible [c₁, c₂])) < 1
  refine hb_lt1 _ _ (fun x => (hb_B3 c₁ c₂ x).2) (hb_condball _ (hb_feasClosed _).measurableSet
      (hb_feasC _) (hbpt (-3 / 2) 0) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    rw [hb_feas]
    refine ⟨hb_inball y _ _ hy n3, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hb_far _ _ _ _ _ hy h1 (by linarith)
    · exact hb_far _ _ _ _ _ hy h2 (by linarith)
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_N4 c₁ c₂ y h1 h2 hy

theorem hb_N2 (c₁ : E) (h1 : dist c₁ (hbpt (3 / 2) 0) < 1 / 20) : hbF1 c₁ < 1 := by
  have d12 := hb_d 0 (3 / 2) (3 / 2) 0 (21 / 10) (by norm_num) (by norm_num)
  have n2 := hb_n 0 (3 / 2) (by norm_num)
  show ∫ c₂, hbF2 c₁ c₂ ∂(cond volume (feasible [c₁])) < 1
  refine hb_lt1 _ _ (fun x => (hb_B2 c₁ x).2) (hb_condball _ (hb_feasClosed _).measurableSet
      (hb_feasC _) (hbpt 0 (3 / 2)) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    rw [hb_feas]
    refine ⟨hb_inball y _ _ hy n2, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact hb_far _ _ _ _ _ hy h1 (by linarith)
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_N3 c₁ y h1 hy

theorem hb_plt : p < 1 := by
  have n1 := hb_n (3 / 2) 0 (by norm_num)
  rw [hb_p]
  refine hb_lt1 _ _ (fun x => (hb_B1 x).2)
    (hb_condball _ Metric.isClosed_closedBall.measurableSet subset_rfl
      (hbpt (3 / 2) 0) (1 / 20) (by norm_num) ?_ _ ?_)
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_inball y _ _ hy n1
  · intro y hy
    rw [Metric.mem_ball] at hy
    exact hb_N2 y hy

theorem OMA.solution : type_of% @OMA.S_mo_499508.main := ⟨hb_ppos, hb_plt⟩
