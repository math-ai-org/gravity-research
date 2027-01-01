module
public import Gravity.ClockLocalRicci

/-! The ADM constraints as functions of the phase jet. The vector
constraint differentiates the translated momentum, including the
offset induced by the metric derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLocal
open TorusModes TorusContinuous TorusGradient
open TorusParseval (Torus volume48)
open TorusLocal (Point sample extract)
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusJetDensity (base unpack)
open TorusCauchy (dx)
open TorusGraph (Slot)
open TorusADM (Spatial Split Shift space)
open TorusCoordinates (Mat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {s : ℕ} (h : 6 ≤ s)
open HarmonicJets (Index Vec)
open TorusSliceMatter (volume)
open TorusCanonical (lowered)
open ClockSlice (valid phaseData)
variable {p : Point} {N B : ℝ} {β : Shift} (a : Split (base p) N β) (nz : B ≠ 0)
open TorusInduced (intrinsic firstKind)
open TorusGauss (localTerm riemann)
variable {x : Phase} (r : valid (order h) x)
variable {y : Jet} (m : Split (base (y none)) N β)

def pφ (p : Point) := p none 10
def scalarNorm (p : Point) := scalarGrad p ⬝ᵥ (Q p)⁻¹ *ᵥ scalarGrad p
def kinetic (B : ℝ) (p : Point) :=
  (mixed B p * mixed B p).trace / B - (mixed B p).trace ^ 2 / (2 * B)
def energy (B : ℝ) (y : Jet) :=
  radius (y none) * (kinetic B (y none) - B * ricci y) +
    (pφ (y none)) ^ 2 / (2 * radius (y none)) + radius (y none) / 2 * scalarNorm (y none)

def cov (B : ℝ) (i : Fin 3) (y : Jet) :=
  fderiv ℝ (mixed B) (y none) (y (some i)) + connection i (y none) * mixed B (y none) -
    mixed B (y none) * connection i (y none)

def momentum (B : ℝ) (j : Fin 3) (y : Jet) :=
  -2 * radius (y none) * (∑ i, cov B i y i j) + pφ (y none) * scalarGrad (y none) j

def constraint (B : ℝ) (f : Vec) (y : Jet) :=
  f 0 * energy B y + ∑ i : Fin 3, f i.succ * momentum B i y

theorem energyValue (B : ℝ) (z : Torus) :
    TorusCanonical.H B (phaseData (order h) B x r) z = energy B (jet h x z) := by
  rw [TorusCanonical.H,ricciValue h r B,TorusSliceMatter.norm,gradientValue h r B]
  rfl

include nz in
theorem covValue (z : Torus) (i : Fin 3) :
    TorusCanonical.derivative (phaseData (order h) B x r) z i
      (lowered B (phaseData (order h) B x r)) = cov B i (jet h x z) := by
  obtain ⟨_,_,k⟩ := r z
  rw [TorusCanonical.derivative,show lowered B (phaseData (order h) B x r) =
      (fun z => mixed B (site h x z)) from funext (mixedValue h B r),
    intrinsicValue h r B,chain h x z i (smoothMixed (p := site h x z) k nz)]
  rfl

include nz in
theorem momentumValue (z : Torus) (j : Fin 3) :
    TorusCanonical.Hi B (phaseData (order h) B x r) z j = momentum B j (jet h x z) := by
  simp only [TorusCanonical.Hi,covValue h nz r,gradientValue h r B]
  rfl

include nz r in
theorem constraintValue (z : Torus) (f : Vec) :
    ClockSlice.constraint (order h) B x z f = constraint B f (jet h x z) := by
  simp only [ClockSlice.constraint,dite_eq_left r,ClockSlice.pulse,energyValue h r B,
    momentumValue h nz r]
  rfl

end Gravity.ClockLocal
