module
public import Gravity.ClockExtendedSlope

/-! Uniform convergence of velocities on the auxiliary interval gives
the differential equation in its interior. Iteration in the scale of
spaces then gives smooth time dependence. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExtension
open TorusModes TorusScheme TorusLegendre TorusEmbedding TorusConsistency
open TorusRealization TorusPhysical TorusLocalAtlas TorusDensityHessian
open ClockApprox (Operators Fast RegularSeed)
open ClockTangent (Stable Controlled linear coarse)
open SpatialEnergy (Op)
open Set Filter Topology LegendreFlow
open scoped ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s n m : ℕ} {C : TorusLegendre.Coefficients} {T : Slab} {B : ℝ}
  {U : ℝ → Phase} {A : TorusDensity.Atlas s C B} {hs : 3 ≤ s}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {L : ℕ → ℝ → Op Phase} {Z : ∀ m, ℝ → Modes m} {t a : ℝ}
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {X : Field} {I : Set ℝ}
open ClockTangent (Moves projectLower)
open ClockLinearODE (existsFlow)
open TorusTail (tail)
variable {v : ∀ m, ℝ → Modes m} {x : Phase} {r : ℕ}
variable {Y : ℕ → ℝ → Phase} {F : ℕ → ℝ → Phase} {g w : ℝ → Phase}

def velocity (s : ℕ) (C : TorusLegendre.Coefficients) (U : ℝ → Phase) (v : ∀ m, ℝ → Modes m)
    (r m : ℕ) (t : ℝ) := embed r m (linear s C (samplesAt s U m) t (v m t))

theorem Bundle.slopes (b : Bundle s C T U L) (y : Limit T v Y) (r : ℕ) (hi : Uniform (r+1) T v) :
    TendstoUniformlyOn (velocity s C U v r) (slope L Y r) atTop T.closed := by
  obtain ⟨K,k,d⟩ := hi
  have f : Fast T (fun m t => embed s m (samplesAt s U m t)) U := rates b.high s
  have e := (f.filter b.high).smooth b.continuous (f := TorusTaylor.hessian s C)
    fun t ht => (ClockApprox.grad (b.regular t ht)).fderiv_right (by simp)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (b.ideal y r) _ (half_pos he),d,
    e.priced (r+s+s+2) K k (half_pos he),band b.high b.continuous b.regular] with m g v' l o t ht
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le (g t ht) ?_).trans_eq
    (add_halves ε))
  rw [dist_comm,dist_eq_norm,velocity,linear,ClockHamilton.linearization,
    ClockApprox.matrixAt (C := C) (o t ht),← map_sub]
  let z := TorusTaylor.hessian s C (filtered s m (samplesAt s U m t))
  let u := TorusTaylor.hessian s C (U t)
  have eq : ClockApprox.matrix s m z (v m t) - ClockApprox.matrix s m u (v m t) =
      ClockApprox.matrix s m (z-u) (v m t) := by
    exact congrArg (fun A : Op (Modes m) => A (v m t)) (map_sub (ClockApprox.matrix s m) z u).symm
  rw [eq]
  have a := costPos (r+s+s+2) m
  refine (ClockApprox.matrixBound _ _ _ _ _).trans
    ((mul_le_mul_of_nonneg_left (v' t ht) (by positivity)).trans ?_)
  rw [mul_right_comm]
  exact l t ht

theorem Bundle.derivative (b : Bundle s C T U L) (path : Run s C U T a x v)
    (y : Limit T v Y) (ha : a ∈ T.closed) (hx : RegularSeed x) (r : ℕ) (ht : t ∈ T.core) :
    HasDerivAt (Y r) (slope L Y r t) t := by
  apply hasDerivAt_of_tendstoUniformlyOn (f := fun m u => embed r m (v m u)) isOpen_Ioo
    ((b.slopes y r (b.uniform path ha hx _)).mono Ioo_subset_Icc_self) _ _ ht
  · filter_upwards [path] with m h u hu
    exact (embed r m).hasFDerivAt.comp_hasDerivAt u (h.1 u (Ioo_subset_Icc_self hu))
  exact fun _ h => (y.strong r).tendsto_at (Ioo_subset_Icc_self h)

theorem Bundle.time (b : Bundle s C T U L) (path : Run s C U T a x v) (y : Limit T v Y)
    (ha : a ∈ T.closed) (hx : RegularSeed x) (r : ℕ) : ContDiffOn ℝ ∞ (Y r) T.core := by
  refine contDiffOn_infty.mpr ?_
  intro j
  induction j generalizing r with
  | zero => exact contDiffOn_zero.mpr ((y.continuous r).mono Ioo_subset_Icc_self)
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    have d (t : ℝ) (ht : t ∈ T.core) := b.derivative path y ha hx r ht
    have c : ContDiffOn ℝ j (L r) T.core := fun _ ht =>
      ((b.operators.time r _ (Ioo_subset_Icc_self ht)).of_le (by simp)).contDiffWithinAt
    exact ⟨fun t ht => (d t ht).differentiableAt.differentiableWithinAt,by simp,
      (c.clm_apply (ih (r+1))).congr (fun t ht => (d t ht).deriv)⟩
end Gravity.ClockExtension
