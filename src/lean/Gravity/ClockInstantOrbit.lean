module
public import Gravity.ClockInstantForm

/-! The perturbation solves a linear equation with smooth coefficients.
Only the initial velocity is used in the symplectic pairing. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox.Initial
open TorusModes TorusLegendre TorusScheme TorusTail
open TorusParseval (K Torus)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusConcrete (model)
open TorusCauchyLimit (coupling)
open HarmonicJets (Index)
open ClockSource (rate gauge adm)
open SpatialEnergy (Op)
open Filter Set Topology LegendreFlow
open scoped ContDiff
variable {s n : ℕ} {B g t : ℝ} {T S : Slab} {I : Set ℝ} {C : Coefficients}
  {L : ℕ → ℝ → Op Phase} {U V W : ℝ → Phase} {D : Data} {R : Field}

variable {h : 6 ≤ 2*n} {x : Phase} {j : K × Index}

structure Orbit (h : 6 ≤ 2*n) (g : ℝ) (T : Slab) (R : Field) (x : Phase) where
  I : Set ℝ
  u : ℝ → Phase
  sub : T.closed ⊆ I
  law : ClockSpatial.Variation (coupling g) h I R u
  start : smoother (2*n) (u 0) = x

variable (hg : g ≠ 0) (sol : Evolution (coupling g) D T R)
  (op : Operators (2*n) (model (coupling g) h) T (lift (coupling g) h R) L)
  (p : Orbit h g T R x)

include hg sol in
theorem orbit (h : 6 ≤ 2*n) (hx : RegularSeed x) : Nonempty (Orbit h g T R x) := by
  let inst := TorusSpinAxes.setup hg
  obtain ⟨I,u,sub,m,_,e⟩ := ClockSpatial.solution (profile := TorusCalibration.profile g)
    h (TorusCauchyLimit.nonzero hg) sol T.zero hx
  exact ⟨I,u,sub,m,e⟩

def Orbit.probe : ClockProbe.Variation h g T R :=
  ⟨_,_,p.u,p.law.tangent hg p.sub sol,
    fun t ht y => (p.law.jets (p := (t,y)) (p.sub ht)).atPoint.continuousAt,
    fun _ ht => p.law.differential (TorusCauchyLimit.nonzero hg) (p.sub ht)⟩

theorem Orbit.velocity :
    ∀ w, symplectic (2*n) (deriv p.u 0) w =
      TorusTaylor.hessian (2*n) (model (coupling g) h)
        (lift (coupling g) h R 0) (p.u 0) w := by
  obtain ⟨_,d,v⟩ := p.law.equation 0 (p.sub T.zero)
  rw [d.deriv]; exact v

theorem Orbit.derivative : HasDerivAt p.u (deriv p.u 0) 0 := by
  obtain ⟨_,d,_⟩ := p.law.equation 0 (p.sub T.zero)
  rwa [d.deriv]

include op in
theorem Orbit.transport {y : Phase} (e : smoother 2 y = x) :
    smoother (2*n) (deriv p.u 0) = smoother 1 (L 1 0 y) := by
  obtain ⟨w,_,a⟩ := p.law.smooth 1
  have b := a 0 (p.sub T.zero)
  have c : deriv p.u 0 = L (2*n) 0 (w 0) := by
    apply unique (s := 2*n)
    intro v
    rw [p.velocity, ClockExtension.law op T.zero, b]
  have d : smoother (2*n) (w 0) = smoother 1 y := by
    apply TorusOrders.injective 1
    rw [← TorusOrders.add,add_comm,TorusOrders.add,b,p.start,← e]
    exact TorusOrders.add 1 1 y
  have l := op.lower T.zero 0 (2*n) (w 0)
  rw [zero_add,d] at l
  rw [c,l]
  exact (op.lower T.zero 0 1 y).symm

end Gravity.ClockApprox.Initial
