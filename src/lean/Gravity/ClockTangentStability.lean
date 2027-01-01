module
public import Gravity.ClockRestrictedHessian
public import Gravity.ClockForcedDynamics
public import Gravity.ClockHessianTube

/-! Stability of the Hamiltonian propagator obtained by differentiating
the nonlinear cutoff orbit. The constants come from the continuum background. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
open TorusStability TorusFrozen TorusRealization TorusDynamical TorusGraph SpatialEnergy
variable {B b c : ℝ} {A : TorusDensity.Atlas s C B} {V : ℝ → Phase}
  {N : WaveData} {R : ℝ → Op G}

theorem stable (nz : B ≠ 0) (ref : Reference s C A U V T)
    (d : Linearization s C N U R T b c)
    (tr : FiniteFlow s C Z T) (rates : TorusOrders.Rapid s U Z T) :
    ∀ᶠ m in atTop, Stable s (linearization (restricted (resolution s C) m) (Z m)) T b c := by
  filter_upwards [tr,close s C rates ref.data ref.continuous (interiorPath s C nz ref) s]
    with m sol error
  refine ⟨fun t => (matrices N).S (U t),R,fun t => (matrices N).A (U t),
    fun _ ht => control s C d ht,d.derivative,?_⟩
  intro t ht x
  obtain ⟨L,bound,form⟩ := d.hessian t ht
  obtain ⟨v,law,e⟩ := form _ _ (TorusLinear.gradients m (embed s m x))
  exact split e bound ((restrictedDiff s C (sol t ht).1 x law).trans
    (mul_le_of_le_one_left (norm_nonneg _) (error t ht)))

theorem transport {D : ℝ → Modes m →L[ℝ] Modes m}
    (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 ≤ c) (st : Stable s D T b c)
    (F : ClockLinearODE.Flow T D) (x : Modes m) {a t : ℝ} (ha : a ∈ T.closed) (ht : t ∈ T.closed) :
    ‖embed s m (F.between a x t)‖ ≤ (Real.sqrt b * factor b c T) * ‖embed s m x‖ := by
  have h := forced hm hb hc (le_refl 0) st (F.moves a x)
    (by intro r _; simp) ha ht
  rw [show F.between a x a = x from F.right ha x,add_zero,mul_right_comm] at h
  exact h
end Gravity.ClockTangent
