module
public import Gravity.ClockSourceOperator
public import Gravity.ClockFilteredSources

/-! Smooth coefficients and the generating identities on the physical
orbit for both the ADM constraint and the translated clock momentum. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSource
open TorusModes TorusParseval TorusFrame TorusContinuous UnitAddTorus
open ClockProbe (probe)
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ComplexConjugate
variable {s n : ℕ} {T : Slab} {t : ℝ}
open TorusGradient (gradient)
open TorusGraph (Slot)
open TorusTail (smoother)
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusComposition (compose)
variable (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}
open TorusMultiplication (MatrixField operator action)
open TorusRegularPath (Smooth orbit)
open TorusShift (displacement)
open TorusTranslation (rotate)
open TorusEncoding (column)
open TorusBessel (lifted)
open SpatialEnergy (Op)
open ScalarLocalization (Patch)
variable {I : Set ℝ} {U : ℝ → Phase}
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open HarmonicJets (Index)
open TorusCoefficients (order)
variable {B : ℝ} {D : Data} {X : TorusSpacetime.Field}

def adm (B : ℝ) (i : Index) := ClockLocal.constraint B (ClockLocal.unit i)
def gauge (B : ℝ) (i : Index) (y : Jet) := ClockLocal.clock B (ClockLocal.unit i) (y none)

theorem background (sol : Evolution B D T X)
    (regular : ∀ x, ClockSlice.valid (order h) x → ∀ z, ContDiffAt ℝ ∞ F (jet h x z)) :
    Background h T.closed (lift B h X) F := by
  obtain ⟨_,_,_,o,sub,u,b,_⟩ := sol
  obtain ⟨J,a,j,w,k⟩ := TorusADMOpen.extend o sub ((TorusPointwise.equivalence _ _).mp u) b
  have v : TorusRegularPath.Smooth T.closed (TorusSpacetime.state s X) :=
    fun t ht => TorusSpacetime.smoothState w s t (j ht)
  have r := TorusMomentumPath.smooth h B v (fun _ ht =>
    TorusEuler.inside h w (fun _ hr z => TorusADM.chart (k _ hr z)) (j ht))
  refine ⟨v,r,?_⟩
  intro t ht
  filter_upwards [a.mem_nhds (j ht)] with y hy
  exact regular _ (ClockSlice.regularLift h B ⟨J,a,hy,w,k⟩)

theorem admBackground (nz : B ≠ 0) (sol : Evolution B D T X) (i : Index) :
    Background h T.closed (lift B h X) (adm B i) :=
  background h sol (fun _ r z => ClockLocal.smoothDensity h nz r (0,i) z)

theorem gaugeBackground (sol : Evolution B D T X) (i : Index) :
    Background h T.closed (lift B h X) (gauge B i) := by
  apply background h sol
  intro y hy z
  obtain ⟨_,_,a⟩ := ClockLocal.splitAt h hy z
  have c : ContDiff ℝ ∞ (fun y : Jet => y none) := by fun_prop
  exact (ClockLocal.smoothClock a B (ClockLocal.unit i)).comp (jet h y z) c.contDiffAt

theorem admLaw (nz : B ≠ 0) (sol : Evolution B D T X)
    (ht : t ∈ T.closed) (p : ℕ) (k : K) (i : Index) (w : Phase) :
    let y := lift B h X t
    symplectic 0 (smoother (2*p) (vector h p (adm B i) y k)) (smoother s w) =
      fderiv ℝ (ClockLocal.C h B (k,i)) y w :=
  generates h (admBackground h nz sol i) ht p k w

theorem gaugeLaw (sol : Evolution B D T X)
    (ht : t ∈ T.closed) (p : ℕ) (k : K) (i : Index) (w : Phase) :
    let y := lift B h X t
    symplectic 0 (smoother (2*p) (vector h p (gauge B i) y k)) (smoother s w) =
      fderiv ℝ (ClockLocal.G h B (k,i)) y w :=
  generates h (gaugeBackground h sol i) ht p k w

end Gravity.ClockSource
