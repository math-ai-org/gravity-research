module
public import Gravity.ClockTangentWeak
public import Gravity.ClockInsertionEstimates

/-! Identification of a weak continuum solution from the value at
insertion. In particular this supplies the forward convergence used
in the tests of the two Hamiltonian observables. -/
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
variable {k : ℕ} {x y : Phase}
open TorusDynamical TorusRealization
open TorusGradient (unit unitPos)
variable {a b c K A : ℝ} {q : ℝ → Modes m} {z : ℝ → Modes k}
variable {v : ∀ m, ℝ → Modes m}
open TorusFromData (Evolution)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusConcrete (model)
variable {n : ℕ} {B : ℝ} {D : Data} {X : Field}
variable {r : ℕ} {u : ∀ m, Modes m} {w : ∀ m, ℝ → Modes m}
variable {t l : ℝ} {p : ℕ}
  (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
  (tr : FiniteFlow (2*n) (model B h) Z T)
  (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)
variable {Y : ℝ → Phase}
include nz sol tr rates

theorem weakTrajectory (law : Weak (2*n) (model B h) T (TorusDynamical.lift B h X) Y)
    (ha : a ∈ T.closed) (ht : t ∈ T.closed) :
    evolution (2*n) (model B h) Z T (2*n) a (Y a) t = Y t := by
  obtain ⟨b,c,hb,hc,st⟩ := physicalOrders h nz sol tr rates n
  obtain ⟨K,_,g,ok⟩ := backgroundBounds h nz sol tr rates
  exact weakLimit _ _ hb hc st g ok tr law ha ht

theorem weakEnergy (law : Weak (2*n) (model B h) T (TorusDynamical.lift B h X) Y)
    (ha : a ∈ T.closed) (ht : t ∈ T.closed) :
    evolution (2*n) (model B h) Z T 0 a (smoother (2*n) (Y a)) t = smoother (2*n) (Y t) := by
  let v := packet (2*n) (model B h) Z T (2*n) a (Y a)
  have down (r : ℝ) (hr : r ∈ T.closed) :
      Tendsto (fun m => embed 0 m (v m r)) atTop (𝓝 (smoother (2*n) (Y r))) := by
    have f := (realizes h nz sol tr rates ha (le_refl n) (Y a)).tendsto_at hr
    rw [weakTrajectory h nz sol tr rates law ha hr] at f
    refine ((smoother (2*n)).continuous.continuousAt.tendsto.comp f).congr ?_
    intro m
    simpa only [zero_add] using! TorusOrders.lowerEmbed 0 (2*n) m (v m r)
  have l := follows _ _ tr ha (fun m => project (2*n) m (Y a))
  exact tendsto_nhds_unique ((propagates h nz sol tr rates (l.mono fun _ d => d.1)
    ha (Nat.zero_le n) (down _ ha)).tendsto_at ht) (down _ ht)

omit nz sol tr rates in
theorem testedVariation {g : ℝ} (hg : g ≠ 0)
    (bg : Evolution (TorusCauchyLimit.coupling g) D T X)
    (f : FiniteFlow (2*n) (model (TorusCauchyLimit.coupling g) h) Z T)
    (spec : Spectral (2*n) (TorusDynamical.lift (TorusCauchyLimit.coupling g) h X) Z T)
    (v : ClockProbe.Variation h g T X)
    (law : Weak (2*n) (model (TorusCauchyLimit.coupling g) h) T
      (TorusDynamical.lift (TorusCauchyLimit.coupling g) h X) v.phase) :
    ClockLocal.forward (model (TorusCauchyLimit.coupling g) h) Z v := by
  intro t ht
  have nz := TorusCauchyLimit.nonzero hg
  have e := (pushLimit h nz bg f spec (v.phase 0)).tendsto_at ht
  rw [weakTrajectory h nz bg f spec law T.zero ht] at e
  exact e
end Gravity.ClockTangent
