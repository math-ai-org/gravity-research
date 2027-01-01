module
public import Gravity.ClockLinearized

/-! Differentiate the off-shell identity. Terms where the variation
hits the metric or the scalar gradient multiply a vanishing residual. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockWave
open HarmonicJets (Index Vec Two)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusCoordinateField TorusUniform Set Filter Topology
variable {X : Field} {I : Set ℝ} {T : Slab} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → TorusADM.Shift} {u : Index → Event → ℝ}
open TorusBalance TorusStressBalance TorusConstraintWave TorusRules TorusCurvature
variable {p : Event} {κ : ℝ}
open TorusRegularPath (SpaceTime)
open scoped ContDiff
variable {A : ℝ → Field}

theorem mulZero {f g : ℝ → ℝ} {v : ℝ} (a : DifferentiableAt ℝ f 0)
    (b : HasDerivAt g v 0) (z : g 0 = 0) :
    HasDerivAt (fun r => f r * g r) (f 0 * v) 0 := by
  simpa only [z,mul_zero,zero_add] using a.hasDerivAt.fun_mul b

variable (l : Linearized T κ X A u) (g : Harmonic T X)
  (zero : ∀ q : Event, q.1 ∈ T.closed → ∀ i j, tensor κ X i j q = 0)
  (t : p.1 ∈ T.core)
include l g zero t

theorem balanceDerivative (k : Index) :
    HasDerivAt (fun r => balance (A r) (tensor κ (A r)) k p)
      (balance X (strain u) k p) 0 := by
  have e (i j b a d : Index) :
      HasDerivAt (fun r => M (A r) p i j * diff b (tensor κ (A r) a d) p)
        (M X p i j * diff b (strain u a d) p) 0 := by
    have h := exchange (l.reg p t a d)
      ((nearCore t).mono fun q hq => derivative l g (Ioo_subset_Icc_self hq) a d) b
    have z : diff b (tensor κ (A 0) a d) p = 0 := by
      rw [l.origin]
      exact diffZero ((nearCore t).mono fun q hq => zero q (Ioo_subset_Icc_self hq) a d) b
    simpa only [l.origin] using mulZero (l.metric p t i j) h z
  have w (j : Index) :
      HasDerivAt (fun r => TorusBalance.dm (A r) j p * tensor κ (A r) k j p)
        (TorusBalance.dm X j p * strain u k j p) 0 := by
    have z : tensor κ (A 0) k j p = 0 := by rw [l.origin]; exact zero p (Ioo_subset_Icc_self t) k j
    simpa only [l.origin] using mulZero (derivativeDM l t j) (derivative l g (Ioo_subset_Icc_self t) k j) z
  unfold balance
  exact (((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => e i j i k j).add
    (HasDerivAt.fun_sum fun j _ => w j)).const_mul 2).sub
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => e i j k i j)

theorem wave (r : ∀ i, smooth (u i) p)
    (eq : divergence X (gradient X) p = 0) (k : Index) : linearWave X (u k) p := by
  obtain ⟨V,a,hp⟩ := (l.domain p t).self_of_nhds
  rw [l.origin] at a
  refine homogeneous a hp ((nearCore t).mono fun q hq => g q (Ioo_subset_Icc_self hq)) r ?_ k
  intro b
  have z : divergence (A 0) (gradient (A 0)) p = 0 := by rw [l.origin,eq]
  have v := mulZero ((l.scalar p t b).const_mul (-4*κ)) (l.matter p t) z
  rw [mul_zero] at v
  apply (balanceDerivative l g zero t b).unique
  apply v.congr_of_eventuallyEq
  filter_upwards [l.domain p t] with y hy
  obtain ⟨J,m,n⟩ := hy
  exact offShell m n b

end Gravity.ClockWave
