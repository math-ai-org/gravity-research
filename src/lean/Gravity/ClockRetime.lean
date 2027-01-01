module
public import Gravity.ClockSliceRecover

/-! A lapse and shift pulse in the Cauchy chart. Exponential lapse
coordinates keep the path in the positive cone for both signs of r. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSlice
open TorusPartial TorusCoordinateField TorusBianchi
open TorusSpacetime (Field)
open HarmonicJets (Index Vec)
open TorusParseval (Torus)
open TorusADMOpen (time drift)
open TorusCauchy (Data dx lie)
open TorusADM (space Split Shift Spatial)
open TorusCoordinates (Mat)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix
variable {X : Field} {t : ℝ}
open TorusCauchy (position speed first)
open TorusInitialSlice (rawPosition rawSpeed)
open TorusCoordinates (raw)
open TorusJetDensity (tangent)
variable {D : Data}

open TorusCauchyLimit (coupling)
open TorusFromData (Evolution)
open TorusDynamical (lift)
open TorusCoefficients (order)

def retime (D : Data) (f : Torus → Vec) (r : ℝ) : Data := { D with
  N := fun z => D.N z * Real.exp (r * (f z 0 / D.N z))
  β := fun z => D.β z + r • ClockADM.spatial (f z)
  lapse := fun z => mul_pos (D.lapse z) (Real.exp_pos _) }

theorem start (f : Torus → Vec) : retime D f 0 = D :=
  dataEq rfl rfl rfl rfl (by simp [retime]) (by simp [retime])

theorem rates (D : Data) (f : Torus → Vec) (z : Torus) :
    HasDerivAt (fun r => (retime D f r).N z) (f z 0) 0 ∧
    HasDerivAt (fun r => (retime D f r).β z) (ClockADM.spatial (f z)) 0 := by
  constructor
  · have e : D.N z * (f z 0 / D.N z) = f z 0 := by
      have b := D.lapse z
      field_simp
    simpa [retime,e] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (f z 0 / D.N z)).exp.const_mul (D.N z))
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const
    (ClockADM.spatial (f z))).const_add (D.β z)

theorem fixed (D : Data) (f : Torus → Vec) (r B : ℝ) (z : Torus) (y : Vec) :
    pulse B (retime D f r) z y = pulse B D z y := rfl

variable {Y : ℝ → Field} {n : ℕ} {B : ℝ} {f : Torus → Vec}

def Vertical (Y : ℝ → Field) (t : ℝ) (D : Data) (f : Torus → Vec) :=
  ∀ᶠ r in 𝓝 (0:ℝ), Starts (retime D f r) (Y r) t

theorem atInsertion (h : 6 ≤ n) (nz : B ≠ 0)
    (a : ∀ᶠ r in 𝓝 (0:ℝ), chartAt (Y r) t) (r : Vertical Y t D f) : silent h B Y t := by
  constructor
  · intro z y
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [a,r] with w hw l
    rw [ClockADM.measure h nz hw, startGauge hw l]
    simp [ClockADM.multiplier]
  intro z y
  apply (hasDerivAt_const (0:ℝ) (pulse B D z y)).congr_of_eventuallyEq
  filter_upwards [a,r] with w hw l
  rw [liftConstraint h nz hw,measured,dite_eq_left hw,startCanonical hw l]
  exact fixed D f w B z y

theorem vertical (h : 6 ≤ n) {g : ℝ} {d : Data} {T : Slab} {s : ℝ}
    {u : Index → Event → ℝ} (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) (v : ClockWave.Tangent T (g^2) X Y u)
    (c : ∀ t ∈ T.closed, JetContinuous Y t)
    (hs : s ∈ T.closed) (r : Vertical Y s D f) (ht : t ∈ T.closed) :
    silent h (coupling g) Y t :=
  invariant h hg adm sol v c hs ht (atInsertion h (TorusCauchyLimit.nonzero hg) (v.charts s hs) r)

end Gravity.ClockSlice
