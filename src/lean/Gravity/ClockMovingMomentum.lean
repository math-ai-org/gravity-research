module
public import Gravity.ClockTranslatedSymplectic

/-! Differentiate the translated momentum in a moving ADM basis.
Both the momentum and its testing direction contribute. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTranslation
open TorusFrame (Components)
open TorusLocal (Point)
open TorusWave (d Axis)
open Filter Topology
open scoped ContDiff
variable {q e u v : Components} {A S : Components → ℝ}
  {x y z : ℝ → Components} {p a b : Point} {B : ℝ}
open TorusCoordinates (Mat)
open TorusADM (Split Shift Spatial space)
open TorusTranslationForm (encode smoothShift)
open TorusJetDensity (base unpack)
open TorusCotangent (shift)
open TorusDensitized (H entry)
open TorusLocal (metric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix
variable {N : ℝ} {β : Shift}
open TorusParseval (Torus volume48 K Component)
open TorusModes (Phase symplectic lower)
open TorusTail (smoother)
open ClockLocal (site line)
open TorusGenerator (axis)
open TorusCoefficients (order)
open MeasureTheory Set
variable {s : ℕ} (h : 6 ≤ s) {P U W : Phase}
open ClockSlice (valid)
variable {h : 6 ≤ s}
open TorusContinuous (asZero)
open TorusBessel (add)
open TorusSynthesis (lowerZero)
open scoped RealInnerProductSpace

def form (B : ℝ) (p : Point) : Components →ₗ[ℝ] ℝ where
  toFun := translated B p
  map_add' := by
    intro v w
    have e (i : Axis) : wedge (density B) (drift i) (coords p) (v+w) (grad p i) =
        wedge (density B) (drift i) (coords p) v (grad p i) +
          wedge (density B) (drift i) (coords p) w (grad p i) := by
      simp only [wedge,map_add]; ring
    simp only [translated,e,dotProduct_add,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro r v
    have e (i : Axis) : wedge (density B) (drift i) (coords p) (r • v) (grad p i) =
        r * wedge (density B) (drift i) (coords p) v (grad p i) := by
      simp only [wedge,map_smul,smul_eq_mul]; ring
    change _ = r * translated B p v
    simp only [translated,e,dotProduct_smul,smul_eq_mul,← Finset.mul_sum,mul_sub]

def linear (k : Domain (coords p)) (B : ℝ) (a : Point) : Components →ₗ[ℝ] ℝ where
  toFun := delta B p a
  map_add' := fun v w => (translate k B a (v+w)).unique
    (((translate k B a v).add (translate k B a w)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => map_add (form B (p+r • a)) v w))
  map_smul' := by
    intro r v
    change _ = r * delta B p a v
    exact (translate k B a (r • v)).unique (((translate k B a v).const_mul r).congr_of_eventuallyEq
      (Eventually.of_forall fun y => map_smul (form B (p+y • a)) r v))

theorem basis (v : Components) : ∑ i : Component, v i • (Pi.single i 1 : Components) = v := by
  funext i; simp [Finset.sum_apply,Pi.single_apply]

theorem coefficients (f : Components →ₗ[ℝ] ℝ) (v : Components) :
    (∑ i : Component, v i * f (Pi.single i 1)) = f v := by
  simp only [← smul_eq_mul,← map_smul,← map_sum,basis]

theorem moving (k : Domain (coords p)) (B : ℝ) (a : Point) (l : HasDerivAt y v 0) :
    HasDerivAt (fun r => translated B (p+r • a) (y r))
      (delta B p a (y 0) + translated B p v) 0 := by
  have e := HasDerivAt.fun_sum (u := Finset.univ) (fun (i : Component) _ =>
    (hasDerivAt_pi.mp l i).fun_mul (translate k B a (Pi.single i 1)))
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at e
  change HasDerivAt (fun r => ∑ i : Component, y r i * form B (p+r • a) (Pi.single i 1))
    ((∑ i, v i * form B p (Pi.single i 1)) + ∑ i, y 0 i * linear k B a (Pi.single i 1)) 0 at e
  simp only [coefficients] at e
  rw [add_comm]
  exact e

theorem formCont {V : Torus → Components} (k : valid (order h) P) (B : ℝ) (l : Continuous V) :
    Continuous (fun z => translated B (site h P z) (V z)) := by
  have a (z) : Domain (value h P z) := k z
  have b : Continuous (fun z => site h P z none) :=
    (continuous_apply _).comp (site h P).continuous
  unfold translated
  exact (b.dotProduct l).sub (continuous_finsetSum _ fun i _ =>
    wedgeCont (cont h P) a B i l (contSlope h P i))

end Gravity.ClockTranslation
