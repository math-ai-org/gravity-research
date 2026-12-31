module
public import Gravity.TorusStability

/-! Consistency on a smooth state. This estimate allows a polynomial
loss of derivatives, compensated by the Fourier tail. Stability uses
a separate, resolution-independent estimate. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusConsistency
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open Filter Set TorusModes TorusEmbedding TorusScheme TorusLegendre TorusGradient
open TorusStability TorusTail TorusEquation Realization LegendreFlow
open scoped Topology ContDiff ComplexInnerProductSpace

def constant := 1+2*unit
def cost (s m : ℕ) := (constant*m)^(s+1)
def loss (s : ℕ) := 2*(s+1)

theorem costPos (s m : ℕ) : 0 ≤ cost s m := by
  have h := unitPos
  unfold cost constant
  positivity

theorem factorCost (s m : ℕ) (i : low m) {r : ℕ} (hr : r ≤ s+1) :
    factor r i.val ≤ cost s m := by
  have h : ‖wave i.val‖ < 2*(m:ℝ) := i.prop
  have hp : 0 < m := by
    by_contra! z
    have e : m = 0 := by omega
    have em : (m:ℝ) = 0 := by exact_mod_cast e
    linarith [norm_nonneg (wave i.val)]
  have hu := unitPos
  have one : 1 ≤ (m:ℝ) := by exact_mod_cast hp
  have f : frequency i.val ≤ 2*unit*m := by
    change unit * ‖wave i.val‖ ≤ _
    linarith [mul_lt_mul_of_pos_left h hu]
  have a : 0 ≤ frequency i.val := mul_nonneg hu.le (norm_nonneg _)
  have b : weight i.val ≤ 1 + frequency i.val := by
    unfold weight
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have c : weight i.val ≤ constant*m := b.trans (by unfold constant; linarith)
  exact (pow_le_pow_right₀ (oneWeight _) hr).trans
    (pow_le_pow_left₀ (zero_le_one.trans (oneWeight _)) c _)

theorem embedBound (s m : ℕ) (z : Modes m) : ‖embed s m z‖ ≤ cost s m * ‖z‖ := by
  have h := costPos s m
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply,mul_pow,EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  let a : low m → ℝ := fun i => factor (s+1) i.val * (z i).re
  let b : low m → ℝ := fun i => factor s i.val * (z i).im
  change inner ℝ (extend m a) (extend m a) + inner ℝ (extend m b) (extend m b) ≤ _
  rw [dot,dot,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [get,get,← sq,← sq,Complex.sq_norm,Complex.normSq_apply,← sq,← sq,mul_add]
  unfold a b
  rw [mul_pow,mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pos _ _).le (factorCost s m i le_rfl) _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pos _ _).le (factorCost s m i (Nat.le_succ _)) _) (sq_nonneg _))

theorem filteredBound (s m : ℕ) (z : Modes m) :
    ‖filtered s m z‖ ≤ cost s m * ‖z‖ :=
  ((TorusModes.filter m).le_of_opNorm_le (filterOp m) _).trans
    (by rw [one_mul]; exact embedBound s m z)

theorem dual {s m : ℕ} (d : Phase →L[ℝ] ℝ) (z : Modes m)
    (h : ∀ w, symplectic s (embed s m z) (embed s m w) = d (filtered s m w)) :
    ‖embed s m z‖ ≤ cost s m ^ 2 * ‖d‖ := by
  have cz := h (Complex.I • z)
  rw [form,inner_smul_right,inner_self_eq_norm_sq_to_K] at cz
  have eq : ‖z‖^2 = d (filtered s m (Complex.I • z)) := by simpa [← Complex.ofReal_pow] using cz
  have h₁ := (le_abs_self _).trans (d.le_opNorm (filtered s m (Complex.I • z)))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (filteredBound _ _ _) (norm_nonneg _))
  rw [← eq,norm_smul,Complex.norm_I,one_mul,← mul_assoc,sq] at h₂
  have h₃ : ‖z‖ ≤ ‖d‖ * cost s m := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h]; exact mul_nonneg (norm_nonneg _) (costPos _ _)
    exact le_of_mul_le_mul_right h₂ h
  exact (embedBound _ _ z).trans ((mul_le_mul_of_nonneg_left h₃ (costPos _ _)).trans_eq
    (by ring))

theorem support (m : ℕ) (y : Phase) : hard m (TorusModes.filter m y) = TorusModes.filter m y := by
  have h (x : H) : multiplier (mask m) (maskBound m) (cut m x) = cut m x := by
    refine lp.ext (funext fun j => ?_)
    by_cases hj : j ∈ low m
    · simp [applyMul,mask,hj]
    · simp [cut,applyMul,stop hj]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext (h y.fst) (h y.snd))

variable (s : ℕ) (C : Coefficients)

def dH := fderiv ℝ (energy (system s C))

theorem compare {m : ℕ} {x v : Phase} (reg : project s m x ∈ domain (system s C) s m)
    (weakLaw : ∀ y, symplectic s v y = dH s C x y) :
    ‖rhs s C m x - TorusModes.filter m v‖ ≤
      cost s m ^ 2 * ‖dH s C (TorusModes.filter m x) - dH s C x‖ := by
  let z := project s m x
  have mem : z ∈ domain (system s C) s m := reg
  obtain ⟨J,solve⟩ := Continuation.solve
    (SpinStandard.chart (κ := low m) (rowPos m)) (embed s m) (symplectic s)
    (fun u w => (form _ _ _ _).symm)
  let L := system s C
  let u := J (fderiv ℝ (energy L ∘ filtered s m) z)
  have ham : ∀ w, (inner ℂ u w).im = fderiv ℝ (energy L ∘ filtered s m) z w := solve _
  have equal : embed s m u = rhs s C m x := by
    rw [equation s (velocity C) (action s C) mem ham]
    simp only [rhs,drift,z,partialSum,absorption]
  let w := project s m (TorusModes.filter m v)
  have e : embed s m w = TorusModes.filter m v := (partialSum _ _ _).trans (support m _)
  rw [← equal,← e,← map_sub]
  apply dual
  intro a
  have smooth : ContDiffAt ℝ ∞ (energy L) (filtered s m z) ∧ Regular L (filtered s m z) :=
    interior_subset (TorusScheme.inside L m mem.2)
  have chain := (smooth.1.differentiableAt (by simp)).hasFDerivAt.comp z (filtered s m).hasFDerivAt
  have h := ham a
  change (inner ℂ u a).im = _ at h
  rw [← form s m,chain.fderiv,ContinuousLinearMap.comp_apply,
    show filtered s m z = TorusModes.filter m x by
      rw [TorusScheme.filtered,ContinuousLinearMap.comp_apply,show z = project s m x from rfl,partialSum,absorption]] at h
  rw [map_sub,map_sub,e]
  change symplectic s (embed s m u) (embed s m a) -
    symplectic s (TorusModes.filter m v) (embed s m a) = _
  rw [h,adjoint,weakLaw]
  rfl


theorem gradientBound {K : Set Phase} (compact : IsCompact K) (ok : K ⊆ region (system s C)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m in atTop, ∀ x ∈ K,
      ‖dH s C (TorusModes.filter m x) - dH s C x‖ ≤ L * ‖TorusModes.filter m x - x‖ := by
  have localLip (x : K) : ∃ a : ℝ, 0 < a ∧ ∃ L : NNReal,
      LipschitzOnWith L (dH s C) (Metric.ball x.val (a+a)) := by
    have reg : ContDiffAt ℝ ∞ (energy (system s C)) x.val ∧ Regular (system s C) x.val :=
      interior_subset (ok x.prop)
    have h : ContDiffAt ℝ 1 (dH s C) x.val := reg.1.fderiv_right (by simp)
    obtain ⟨L,U,near,lip⟩ := h.exists_lipschitzOnWith
    obtain ⟨a,ha,small⟩ := Metric.mem_nhds_iff.mp near
    exact ⟨a/2,half_pos ha,L,lip.mono (by rw [add_halves]; exact small)⟩
  choose a ha L lip using localLip
  obtain ⟨A,hA⟩ := compact.elim_finite_subcover (fun x : K => Metric.ball x.val (a x))
    (fun _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (ha _)⟩)
  refine ⟨∑ y ∈ A, (L y : ℝ),Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  filter_upwards [(eventually_all_finite A.finite_toSet).mpr fun y _ =>
    TorusScheme.uniform compact (ha y)] with m small
  intro x hx
  obtain ⟨y,hy,close⟩ := mem_iUnion₂.mp (hA hx)
  have mem : TorusModes.filter m x ∈ Metric.ball y.val (a y+a y) :=
    (dist_triangle _ x _).trans_lt (add_lt_add (small y hy x hx) (Metric.mem_ball.mp close))
  have mem' : x ∈ Metric.ball y.val (a y+a y) :=
    (Metric.mem_ball.mp close).trans (lt_add_of_pos_right _ (ha y))
  rw [← dist_eq_norm,← dist_eq_norm]
  exact ((lip y).dist_le_mul _ mem _ mem').trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i => (L i : ℝ)) (fun _ _ => by positivity) hy) dist_nonneg)

theorem ratio (s r : ℕ) {m : ℕ} (hm : 0 < m) :
    cost s m ^ 2 * TorusTail.tail (r + loss s) m =
      TorusTail.tail r m * (constant/unit)^(loss s) := by
  have h := unitPos
  unfold cost TorusTail.tail
  rw [← pow_mul,mul_comm (s+1) 2,← loss,pow_add,div_pow,mul_pow,mul_pow unit _ (loss s)]
  field_simp

/-- Bounded Sobolev norms on the comparison curve, expressed without
reference to a cutoff or to the sequence of finite solutions. -/
def Bounded (U : ℝ → Phase) (T : Slab) (d : ℕ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ∈ T.closed → ∃ y, U t = smoother d y ∧ ‖y‖ ≤ A

theorem consistency {U V : ℝ → Phase} {T : Slab} {r : ℕ} (hr : 0 < r)
    (cont : ContinuousOn U T.closed) (ok : ∀ t, t ∈ T.closed → (U t).fst ∈ chartRegion s C)
    (reference : ∀ t, t ∈ T.closed → ∀ w, symplectic s (V t) w = dH s C (U t) w)
    (high : Bounded U T (r + loss s)) (speed : Bounded V T r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m in atTop, ∀ t, t ∈ T.closed →
      ‖rhs s C m (U t) - V t‖ ≤ TorusTail.tail r m * K := by
  have mem (t : ℝ) (ht : t ∈ T.closed) :=
    TorusLegendre.inside s C (x := U t) (ok t ht)
  obtain ⟨ρ,hρ,near⟩ := tubePath _ s cont mem
  obtain ⟨L,hL,lip⟩ := gradientBound s C (isCompact_Icc.image_of_continuousOn cont)
    (by rintro _ ⟨t,ht,rfl⟩; exact mem t ht)
  obtain ⟨A,hA,a⟩ := high
  obtain ⟨B,hB,b⟩ := speed
  have hu := unitPos
  have hc : 0 < constant := by unfold constant; positivity
  refine ⟨(constant/unit)^loss s * L * A + B,by positivity,?_⟩
  have small : Tendsto (fun m => TorusTail.tail (r + loss s) m * A) atTop (𝓝 0) := by
    simpa only [zero_mul] using (TorusTail.small (show 0 < r + loss s by omega)).mul_const A
  filter_upwards [eventually_gt_atTop 0,near,lip,small.eventually (gt_mem_nhds hρ)]
    with m hm tube diff low
  intro t ht
  obtain ⟨y,ey,hy⟩ := a t ht
  obtain ⟨z,ez,hz⟩ := b t ht
  have hp (n : ℕ) : 0 ≤ TorusTail.tail n m := by unfold TorusTail.tail; positivity
  have chart : project s m (U t) ∈ domain (system s C) s m := by
    apply tube t ht
    rw [partialSum,ey]
    exact (projection hm _ _).trans ((mul_le_mul_of_nonneg_left hy (hp _)).trans (le_of_lt low))
  have e := compare s C chart (reference t ht)
  have d := diff (U t) ⟨t,ht,rfl⟩
  have lower : ‖TorusModes.filter m (U t) - U t‖ ≤ TorusTail.tail (r + loss s) m * A := by
    rw [ey]
    exact (cutoff hm _ _).trans (mul_le_mul_of_nonneg_left hy (hp _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (TorusModes.filter m (V t)) _).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (e.trans (mul_le_mul_of_nonneg_left
      (d.trans (mul_le_mul_of_nonneg_left lower hL)) (sq_nonneg _))).trans_eq ?_
    linear_combination (L*A) * ratio s r hm
  · rw [ez]
    exact (cutoff hm _ _).trans (mul_le_mul_of_nonneg_left hz (hp _))

/-- It suffices to compare at ordinary test directions in finite support.
The tests concern the gauge-fixed Hamiltonian before constraint propagation. -/
theorem finiteTests {x v : Phase}
    (law : ∀ m w, symplectic s v (embed s m w) = dH s C x (embed s m w)) (w : Phase) :
    symplectic s v w = dH s C x w := by
  have h := seed s w
  exact tendsto_nhds_unique
    (((symplectic s v).continuous.tendsto w).comp h)
    ((((dH s C x).continuous.tendsto w).comp h).congr'
      (Eventually.of_forall fun m => (law m (project s m w)).symm))
end Gravity.TorusConsistency
