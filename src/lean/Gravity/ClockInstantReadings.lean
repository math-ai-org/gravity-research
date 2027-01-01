module
public import Gravity.ClockInstantConstraint

/-! Local phase readings are smooth on the ADM chart. The vertical
Hamiltonian vector annihilates both readings there, before imposing
any evolution equation. -/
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

variable {h : 6 ≤ 2*n} {x y : Phase} {j : K × Index}
variable (hg : g ≠ 0) (sol : Evolution (coupling g) D T R)
  (op : Operators (2*n) (model (coupling g) h) T (lift (coupling g) h R) L)
  (p : Orbit h g T R x)
open TorusCauchyLimit (calibration nonzero)
open TorusPartial (Event diff)
open TorusCoordinateField (J G)
open ClockJoint (Vanishes Joint)
open ClockSlice (Flat)
open TorusCoefficients (order)
open HarmonicJets (Vec)
open scoped Matrix.Norms.Operator Matrix
variable (data : TorusCanonical.constraints (coupling g) D)

open ClockSlice (valid constraint)
open ClockLocal (site jet)
open ClockTranslation (Generates)
variable {P A : Phase}

def measured (h : 6 ≤ s) (B : ℝ) (z : Torus) (v : Vec) (b : Bool) (P : Phase) :=
  if b then ClockADM.lambda (order h) B P z v else constraint (order h) B P z v

theorem regularReading (h : 6 ≤ s) (k : valid (order h) P) (nz : B ≠ 0)
    (z : Torus) (v : Vec) (b : Bool) :
    ContDiffAt ℝ ∞ (measured h B z v b) P := by
  obtain ⟨_,_,m⟩ := ClockLocal.splitAt h k z
  cases b
  · let l := (ContinuousMap.evalCLM ℝ z : C(Torus,ClockLocal.Jet) →L[ℝ] ClockLocal.Jet).comp (jet h)
    have d := ClockLocal.smoothConstraint (y := jet h P z) nz m v
    apply (d.comp (f := l) P l.contDiff.contDiffAt).congr_of_eventuallyEq
    exact ((ClockLocal.regular h).eventually_mem k).mono fun _ a =>
      ClockLocal.constraintValue h nz a z v
  let l := (ContinuousMap.evalCLM ℝ z : C(Torus,TorusLocal.Point) →L[ℝ] TorusLocal.Point).comp (site h)
  exact (ClockLocal.smoothClock m B v).comp (f := l) P l.contDiff.contDiffAt

theorem fixedReading {s : ℕ} {h : 6 ≤ s} (k : valid (order h) P) (a : Generates h B P A j)
    (nz : B ≠ 0) (z : Torus) (v : Vec) (b : Bool) :
    fderiv ℝ (measured h B z v b) P A = 0 := by
  cases b
  · exact ClockTranslation.constant k a nz z v
  obtain ⟨_,_,m⟩ := ClockLocal.splitAt h k z
  let l := (ContinuousMap.evalCLM ℝ z : C(Torus,TorusLocal.Point) →L[ℝ] TorusLocal.Point).comp (site h)
  have d := ((ClockLocal.smoothClock m B v).differentiableAt (by simp)).hasFDerivAt.comp
    (f := l) P l.hasFDerivAt
  exact (DFunLike.congr_fun d.fderiv A).trans (ClockTranslation.fixedClock k a z v)

include hg sol in
theorem liftDiff (h : 6 ≤ s) : DifferentiableAt ℝ (lift (coupling g) h R) 0 := by
  obtain ⟨I,N,β,hi,j,u,a,_,eq⟩ := sol
  obtain ⟨J,o,k,w,f⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I R).mp u) a
  have d : TorusEuler.regular J R := fun r b y => TorusADM.chart (f r b y)
  obtain ⟨ref,_⟩ := TorusEuler.reference _ h (nonzero hg) o k w d
    (fun t ht => TorusWeakForm.weak (order h) _ o w d (k ht) (eq t ht))
  exact (ref.derivative 0 T.zero).differentiableAt

include p in
theorem Orbit.valid : ∀ᶠ t in 𝓝 (0:ℝ), valid (order h) (lift (coupling g) h R t) := by
  filter_upwards [p.law.opens.mem_nhds (p.sub T.zero)] with _ ht
  exact ClockSlice.regularLift h _ ⟨_,p.law.opens,ht,p.law.spacetime,p.law.adm⟩

end Gravity.ClockApprox.Initial
