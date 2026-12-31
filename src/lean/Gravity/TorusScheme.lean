module
public import Gravity.TorusEmbedding
public import Gravity.Continuation
public import Gravity.SpinAtlas

/-! The compact chart is exhausted independently of the data. Its boundary
is controlled in the Hilbert norm, without a pointwise eigenvalue test. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusScheme
open Filter Set TorusModes TorusEmbedding SpinContinuum SpinChart SpinRealization
open Realization LegendreFlow
open scoped Topology ContDiff

abbrev System := Model Phase H H H

def region (L : System) :=
  interior {x | ContDiffAt ℝ ∞ (energy L) x ∧ Regular L x}

def radius (m : ℕ) := ((m:ℝ)+1)⁻¹

theorem radiusPos (m : ℕ) : 0 < radius m := by unfold radius; positivity

def safe (L : System) (m : ℕ) :=
  ⋂ y ∈ (region L)ᶜ, {x : Phase | radius m ≤ dist x y}

theorem safeClosed (L : System) (m : ℕ) : IsClosed (safe L m) :=
  isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem inside (L : System) (m : ℕ) : safe L m ⊆ region L := by
  intro x hx
  by_contra h
  have e : radius m ≤ dist x x := mem_iInter₂.mp hx x h
  exact (radiusPos m).not_ge (by simpa using e)

theorem rowPos (m : ℕ) : 0 < rows m := by unfold rows; omega

/-- The calibration and unused row dimensions are fixed before choosing the data. -/
structure Profile where
  a : ∀ m, low m → ℝ
  b : ∀ m, low m → ℝ
  l : ∀ m, low m → ℝ

class Coding (p : outParam Profile) where
  extra : ℕ → ℕ
  axes : ∀ m, Modes m ≃ₗᵢ[ℂ] Modes m
  pair : ∀ m j, 2 * p.a m j * p.b m j = (rows m : ℝ)⁻¹

variable {profile : Profile} [Coding profile]
abbrev Sites (m : ℕ) := SpinAtlas.Sites (low m) (Fin (Coding.extra m))

def atlas (m : ℕ) := Classical.choice
  (SpinAtlas.build (Fin (Coding.extra m)) (rowPos m) (profile.a m) (profile.b m)
    (profile.l m) (Coding.pair m))

def chart (m : ℕ) : Chart (Modes m) (Sites m) (rows m) :=
  let U := Coding.axes m
  let C := (atlas m).chart
  { C with
    T := C.T.comp (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
    R := (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp C.R
    form := fun u v => (inner ℂ u v).im
    retract := fun x => by
      change U (C.R (C.T (U.symm x))) = _
      rw [C.retract,U.apply_symm_apply]
    pairing := fun x y => by
      change omega (C.T (U.symm x)) y = _ * (inner ℂ x (U (C.R y))).im
      rw [C.pairing,(atlas m).form,← U.inner_map_map (U.symm x),U.apply_symm_apply]
    transverse := fun x => C.transverse (U.symm x) }

def bound (m : ℕ) := (1/2:ℝ) / SpinStandard.scale (rows m)

def filtered (s m : ℕ) := (TorusModes.filter m).comp (embed s m)

def domain (L : System) (s m : ℕ) :=
  Metric.closedBall (0 : Modes m) (bound m) ∩ (filtered s m) ⁻¹' safe L m

theorem compact (L : System) (s m : ℕ) : IsCompact (domain L s m) :=
  (isCompact_closedBall _ _).inter_right ((safeClosed L m).preimage (filtered s m).continuous)

theorem regular (L : System) (s m : ℕ) (z : Modes m) (hz : z ∈ domain L s m) :
    ‖encode (chart m) z‖ < 1 := by
  have h := Metric.mem_closedBall.mp hz.1
  rw [dist_zero_right] at h
  have p := (le_div_iff₀ (SpinStandard.positive (rowPos m))).mp h
  rw [mul_comm] at p
  exact ((atlas m).small ((Coding.axes m).symm z) (by simpa using p)).trans (by norm_num)

theorem smooth (L : System) (s m : ℕ) :
    SmoothNear (domain L s m) (energy L ∘ filtered s m) := by
  intro z hz
  have h := (filtered s m).continuous.continuousAt
    (isOpen_interior.mem_nhds (inside L m hz.2))
  filter_upwards [h] with w hw
  have k : ContDiffAt ℝ ∞ (energy L) (filtered s m w) ∧ Regular L (filtered s m w) :=
    interior_subset hw
  exact k.1.comp w (filtered s m).contDiff.contDiffAt

def scheme (s : ℕ) (v : Phase → H) (l : H × H → ℝ) :
    Scheme (model s v l) Modes Sites where
  C := chart
  inverse m := (atlas m).smooth
  K := domain (model s v l) s
  compact := compact _ _
  regular := regular _ _
  embed := embed s
  filter := TorusModes.filter
  op := filterOp
  approx := filterApprox
  dense w := ⟨fun m => project s m w, seed s w⟩
  B := symplectic s
  pair := identity s v l
  form m z w := (form s m z w).symm
  smooth := smooth _ _

theorem nonexpansive (m : ℕ) (x y : Phase) :
    dist (TorusModes.filter m x) (TorusModes.filter m y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((TorusModes.filter m).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (filterOp m))

theorem uniform {K : Set Phase} (k : IsCompact K) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x ∈ K, dist (TorusModes.filter m x) x < ε := by
  have small : 0 < ε/3 := by positivity
  obtain ⟨t,_,ht,cover⟩ := k.finite_cover_balls small
  filter_upwards [(eventually_all_finite ht).mpr fun y _ =>
    Metric.tendsto_nhds.mp (filterApprox y) (ε/3) small] with m h
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover hx)
  have d := Metric.mem_ball.mp hxy
  refine (dist_triangle _ (TorusModes.filter m y) x).trans_lt ?_
  have dy := dist_triangle (TorusModes.filter m y) y x
  rw [dist_comm y x] at dy
  linarith [h y hy, nonexpansive m x y]

theorem grows : Tendsto bound atTop atTop := by
  have n : Tendsto rows atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by change m ≤ 8*m + 2; omega) tendsto_id
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have small : Tendsto (fun m => SpinStandard.scale (rows m)) atTop (𝓝 0) := by
    simpa [SpinStandard.scale,Function.comp_def] using (inv.div_const 2).sqrt.comp n
  apply tendsto_atTop.2
  intro b
  filter_upwards [(small.const_mul b).eventually (gt_mem_nhds
    (show b*0 < (1/2:ℝ) by simp))] with m h
  exact (le_div_iff₀ (SpinStandard.positive (rowPos m))).mpr (le_of_lt h)


theorem tube (L : System) (s : ℕ) {K : Set Phase} (k : IsCompact K) (sub : K ⊆ region L) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m in atTop, ∀ x ∈ K, ∀ z : Modes m,
      ‖embed s m z - x‖ ≤ r → z ∈ domain L s m := by
  obtain ⟨a,pa,margin⟩ := k.exists_cthickening_subset_open isOpen_interior sub
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn (continuousOn_id (s := K))
  have dec : Tendsto radius atTop (𝓝 0) :=
    (tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ)) (g := fun m => (m:ℝ)+1)
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have small : 0 < a/3 := by positivity
  refine ⟨a/3,small,?_⟩
  filter_upwards [uniform k small,dec.eventually (gt_mem_nhds small),
    grows.eventually (eventually_ge_atTop (a/3 + B))] with m approx δ big
  intro x hx z hz
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (normEmbed s m z).trans ((norm_le_norm_sub_add _ x).trans
      ((add_le_add hz (hB x hx)).trans big))
  · refine mem_iInter₂.mpr fun y hy => ?_
    change radius m ≤ dist (filtered s m z) y
    by_contra! h
    apply hy
    refine margin (Metric.mem_cthickening_of_dist_le y x a K hx ?_)
    have e := nonexpansive m (embed s m z) x
    rw [dist_eq_norm (embed s m z) x] at e
    have d := dist_triangle y (filtered s m z) x
    rw [dist_comm y (filtered s m z)] at d
    have f := dist_triangle (filtered s m z) (TorusModes.filter m x) x
    change dist (filtered s m z) (TorusModes.filter m x) ≤ _ at e
    change dist (filtered s m z) y < radius m at h
    change radius m < a/3 at δ
    linarith [approx x hx]

theorem tubePath (L : System) (s : ℕ) {U : ℝ → Phase} {T : Slab}
    (cont : ContinuousOn U T.closed) (ok : ∀ t, t ∈ T.closed → U t ∈ region L) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ∀ z : Modes m,
      ‖embed s m z - U t‖ ≤ r → z ∈ domain L s m := by
  obtain ⟨r,hr,near⟩ := tube L s (isCompact_Icc.image_of_continuousOn cont)
    (by rintro _ ⟨t,ht,rfl⟩; exact ok _ ht)
  exact ⟨r,hr,near.mono fun _ h t ht => h _ ⟨t,ht,rfl⟩⟩

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) (s : ℕ) (v : Phase → H) (l : H × H → ℝ)

def Stability (ι : Type) [Fintype ι] (U : ℝ → Phase) (T : Slab) (r b c d : ℝ) (δ : ℕ → ℝ) :=
  ∀ᶠ m in atTop, ∀ a : Slab, a.closed ⊆ T.closed → ∀ q : ℝ → Modes m,
    q 0 = project s m (U 0) →
    Trajectory (chart m) (domain (model s v l) s m) (restricted (scheme s v l) m) q a →
    (∀ t, t ∈ a.closed → ‖embed s m (q t) - U t‖ ≤ r) →
    ∃ A R w, Continuation.Estimate (scheme s v l) μ ι m
      (fun t => embed s m (q t) - U t) a b c d (δ m) A R w

theorem localData {U : ℝ → Phase} {T : Slab} {r b c d : ℝ} {δ : ℕ → ℝ} (pr : 0 < r)
    (cont : ContinuousOn U T.closed) (ok : ∀ t, t ∈ T.closed → U t ∈ region (model s v l))
    (est : Stability μ s v l ι U T r b c d δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m in atTop, Continuation.Local (scheme s v l) μ ι m
      (project s m (U 0)) U T ρ b c d (δ m) := by
  obtain ⟨a,ha,h⟩ := tubePath _ s cont ok
  have small : 0 < min a r := lt_min ha pr
  refine ⟨min a r,small,?_⟩
  filter_upwards [h,est,Metric.tendsto_nhds.mp (seed s (U 0)) _ small] with m insideTube cut near
  rw [dist_eq_norm] at near
  refine ⟨near,fun t ht y hy => insideTube t ht y (le_trans hy (min_le_left _ _)),?_,?_⟩
  · intro y hy
    have k : filtered s m y ∈ region (model s v l) := inside _ _ hy.2
    exact (show ContDiffAt ℝ ∞ (energy (model s v l)) (filtered s m y) ∧
      Regular (model s v l) (filtered s m y) from interior_subset k).1.differentiableAt
      (by simp)
  · intro u hu q init traj close
    exact cut u hu q init traj fun t h' => (close t h').trans (min_le_right _ _)
end Gravity.TorusScheme
