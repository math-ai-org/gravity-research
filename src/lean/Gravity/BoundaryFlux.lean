module
public import Gravity.TimeTest
public import Gravity.ScalarLocalization
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Space and time boundary terms in the variation on an open patch.
Spatial derivatives integrate to zero on each slice. The time derivative
can have a nonzero integral on a slice. -/
noncomputable section
@[expose] public section
namespace Gravity.BoundaryFlux
open TimeTest ScalarLocalization MeasureTheory Set Filter LegendreFlow
open scoped Topology

abbrev Field := ℝ → Patch → ℝ

def spatial (J : Fin 3 → Field) (s : ℝ) (x : Patch) :=
  ∑ i, fderiv ℝ (J i s) x (EuclideanSpace.single i 1)

theorem direction {f : Patch → ℝ} (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : Patch) :
    Integrable (fun x => fderiv ℝ f x v) ∧ (∫ x, fderiv ℝ f x v) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x v) :=
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left (g := fun A : Patch →L[ℝ] ℝ => A v) rfl)
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Patch => (1:ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using h.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => h.differentiable (by simp) x)
  exact ⟨hi,by simpa using e⟩

theorem space (J : Fin 3 → Field) (s : ℝ)
    (good : ∀ i, ContDiff ℝ 1 (J i s) ∧ HasCompactSupport (J i s)) :
    Integrable (spatial J s) ∧ (∫ x, spatial J s x) = 0 := by
  have h (i : Fin 3) := direction (good i).1 (good i).2 (EuclideanSpace.single i 1)
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  unfold spatial
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2

/-- The time component is linear in the test and its first derivative.
It is enough to extend its coefficients to a neighbourhood of the time
interval. No condition on the integral of the divergence is imposed. -/
def time (a b : ℝ) (F G : Field) (s : ℝ) (x : Patch) :=
  window a b s * F s x + deriv (window a b) s * G s x

theorem zero (a b : ℝ) (F G : Field) :
    time a b F G a = 0 ∧ time a b F G b = 0 := by
  obtain ⟨ha,hb,da,db⟩ := ends a b
  constructor <;> funext x <;> simp [time,ha,hb,da.deriv,db.deriv]

structure Current (a b : ℝ) where
  F : Field
  G : Field
  J : Fin 3 → Field
  dt : Field
  good : ∀ s ∈ uIcc a b, ∀ i, ContDiff ℝ 1 (J i s) ∧ HasCompactSupport (J i s)
  K : Set Patch
  compact : IsCompact K
  region : Set ℝ
  opened : IsOpen region
  cover : uIcc a b ⊆ region
  cont : ContinuousOn (time a b F G).uncurry (region ×ˢ univ)
  smooth : ContinuousOn dt.uncurry (region ×ˢ univ)
  support : ∀ s ∈ region, ∀ x ∉ K, time a b F G s x = 0
  derivative : ∀ s ∈ region, ∀ x, HasDerivAt (fun t => time a b F G t x) (dt s x) s

variable {a b : ℝ} (C : Current a b)

def div (s : ℝ) (x : Patch) := C.dt s x + spatial C.J s x

theorem compactTime {s : ℝ} (hs : s ∈ C.region) :
    Integrable (time a b C.F C.G s) := by
  have c : Continuous (time a b C.F C.G s) :=
    C.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hs,mem_univ x⟩)
  exact c.integrable_of_hasCompactSupport
    (HasCompactSupport.intro C.compact (C.support s hs))

theorem timeDerivative {s : ℝ} (hs : s ∈ C.region) :
    Integrable (C.dt s) ∧ HasDerivAt (fun t => ∫ x, time a b C.F C.G t x)
      (∫ x, C.dt s x) s := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (C.opened.mem_nhds hs)
  have compact := (isCompact_closedBall s r).prod C.compact
  have cont := C.smooth.mono (prod_mono sub (subset_univ C.K))
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn cont
  have bound : Integrable (C.K.indicator (fun _ => B)) :=
    (integrableOn_const (s := C.K) C.compact.measure_lt_top.ne).integrable_indicator C.compact.measurableSet
  have cd : Continuous (C.dt s) :=
    C.smooth.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hs,mem_univ x⟩)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.closedBall_mem_nhds s hr)
    ((C.opened.eventually_mem hs).mono fun t ht => (compactTime C ht).aestronglyMeasurable)
    (compactTime C hs) cd.aestronglyMeasurable ?_ bound
    (Eventually.of_forall fun x t ht => C.derivative t (sub ht) x)
  filter_upwards with x t ht
  by_cases hx : x ∈ C.K
  · rw [indicator_of_mem hx]
    exact hB (t,x) ⟨ht,hx⟩
  have dz : C.dt t x = 0 := (C.derivative t (sub ht) x).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      ((C.opened.eventually_mem (sub ht)).mono fun z hz => C.support z hz x hx))
  rw [indicator_of_notMem hx,dz,norm_zero]


theorem divergence {h : Field} (eq : ∀ s ∈ uIcc a b, ∀ x, h s x = div C s x) :
    (∀ s ∈ uIcc a b, Integrable (h s)) ∧
      ∃ J : ℝ → ℝ, J a = J b ∧ ∀ s ∈ uIcc a b, HasDerivAt J (∫ x, h s x) s := by
  have H (s : ℝ) (hs : s ∈ uIcc a b) :
      Integrable (h s) ∧ HasDerivAt (fun t => ∫ x, time a b C.F C.G t x)
        (∫ x, h s x) s := by
    obtain ⟨i,d⟩ := timeDerivative C (C.cover hs)
    obtain ⟨j,e⟩ := space C.J s (C.good s hs)
    rw [show h s = div C s from funext (eq s hs)]
    refine ⟨i.fun_add j, ?_⟩
    unfold div
    rw [integral_add i j,e,add_zero]
    exact d
  obtain ⟨ha,hb⟩ := zero a b C.F C.G
  exact ⟨fun s hs => (H s hs).1, _, by rw [ha,hb], fun s hs => (H s hs).2⟩

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Model E Q P W} {U : ℝ → E} {q : ℝ → Q} {raw flux : Field}

/-- The first-order density is varied at a fixed time. A change of
boundary convention has to be verified pointwise on the patch. -/
structure Variation (L : Model E Q P W) (U : ℝ → E) (a b : ℝ) (q : ℝ → Q)
    (raw flux : Field) : Prop where
  regular : ∀ s ∈ uIcc a b, DifferentiableAt ℝ (displacement a b q) s
  finite : IntervalIntegrable (displaced L U a b q) volume a b
  bulk : IntervalIntegrable (fun s => ∫ x, raw s x) volume a b
  boundary : IntervalIntegrable (fun s => ∫ x, flux s x) volume a b
  first : ∃ l : Field, (∀ s ∈ uIcc a b, Integrable (l s) ∧
    displaced L U a b q s = ∫ x, l s x) ∧
    (raw = l ∨ ∃ K : Current a b, ∀ s ∈ uIcc a b, ∀ x, raw s x - l s x = div K s x)
  fluxLaw : ∃ J : Current a b, ∀ s ∈ uIcc a b, ∀ x, flux s x = div J s x

theorem integrate (h : Variation L U a b q raw flux) :
    (∀ s ∈ uIcc a b, Integrable (flux s)) ∧
    Balance L U a b q (fun s => ∫ x, raw s x) (fun s => ∫ x, flux s x) := by
  obtain ⟨J,dj⟩ := h.fluxLaw
  obtain ⟨i,p⟩ := divergence J dj
  refine ⟨i,h.regular,h.finite,h.bulk,h.boundary,?_,p⟩
  obtain ⟨l,f,rfl | ⟨K,dk⟩⟩ := h.first
  · refine ⟨fun _ => 0,rfl,fun s hs => ?_⟩
    rw [(f s hs).2,sub_self]
    exact hasDerivAt_const _ _
  obtain ⟨j,k,e,d⟩ := divergence (h := fun s x => raw s x - l s x) K dk
  refine ⟨k,e,fun s hs => ?_⟩
  obtain ⟨z,hz⟩ := f s hs
  have g : Integrable (raw s) := by
    have aux := (j s hs).add z
    change Integrable ((raw s - l s) + l s) at aux
    rwa [sub_add_cancel] at aux
  have v := d s hs
  rw [integral_sub g z,← hz] at v
  exact v

end Gravity.BoundaryFlux
