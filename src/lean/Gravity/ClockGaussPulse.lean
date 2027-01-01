module
public import Gravity.ClockGauss
public import Gravity.ClockPropagation

/-! A single invertible change of basis handles the four normal and
spatial constraint components and the four clock momenta. -/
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

open TorusCauchyLimit (coupling calibration)
open TorusFromData (Evolution)
open ClockWave (Tangent)
open ClockADM (multiplier)

def pulse (B : ℝ) (D : Data) (z : Torus) (f : Vec) :=
  f 0 * TorusCanonical.H B D z + ∑ i : Fin 3, f i.succ * TorusCanonical.Hi B D z i

def value (B : ℝ) (X : Field) (t : ℝ) (z : Torus) (f : Vec) : ℝ := by
  classical
  exact if a : chartAt X t then pulse B (data a) z f else 0

theorem conversion {B κ : ℝ} (cal : 2*B*κ = 1) (a : chartAt X t) (z : Torus) (f : Vec) :
    value B X t z f = -2 * time X t z *
      multiplier B (G X (t,z)) (ClockWave.projected κ X (t,z)) f := by
  have sp := split a z
  have sy : TorusPivot.Symmetric (G X (t,z)) := TorusTetrad.symmetry _
  have h := sp.lapse
  have eq : (∑ i : Fin 3, f i.succ * TorusCanonical.Hi B (data a) z i) =
      -2*B*volume X t z * ∑ i : Fin 3, f i.succ * ClockWave.projected κ X (t,z) i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [shift cal a];ring
  rw [value,dite_eq_left a,pulse,lapse cal a,eq,multiplier,ClockADM.row,ClockADM.readLapse sp,
    TorusCotangent.readShift sp,ClockADM.transverse,TorusCotangent.ratio sp sy]
  unfold volume
  field_simp
  ring

variable {g : ℝ} {D : Data} {Y : ℝ → Field} {u : Index → Event → ℝ} {T : Slab}

theorem equivalence (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) D)
    (sol : Evolution (coupling g) D T X) (v : Tangent T (g^2) X Y u) (ht : t ∈ T.closed)
    (z : Torus) :
    (∀ f, HasDerivAt (fun r => value (coupling g) (Y r) t z f) 0 0) ↔
      ∀ j, HasDerivAt (fun r => ClockWave.projected (g^2) (Y r) (t,z) j) 0 0 := by
  obtain ⟨I,o,m,w,b,_,harmonic,eq⟩ := ClockWave.background hg adm sol
  have a : chartAt X t := ⟨I,o,m ht,w,b⟩
  let c := fun r => ClockWave.projected (g^2) (Y r) (t,z)
  let δ := ClockWave.constraint X (time X) (drift X) u t z
  have d : HasDerivAt c δ 0 := hasDerivAt_pi.mpr
    (ClockWave.projectedDerivative v.toLinearized harmonic ht z a
      (v.continuous t ht z) (eq _ ht))
  have start : c 0 = 0 := by
    simp only [c,v.origin]
    funext j
    simp [ClockWave.projected,ClockWave.project,TorusEinstein.projection,TorusEinstein.reverse,
      TorusEinstein.trace,ClockWave.residualFactor,eq (t,z) ht]
  have sp := split (v.charts t ht).self_of_nhds z
  have sy : TorusPivot.Symmetric (G (Y 0) (t,z)) := TorusTetrad.symmetry _
  have ct : ContinuousAt (fun r => -2*time (Y r) t z) 0 :=
    continuousAt_const.mul ((ClockADM.smoothLapse sp).continuousAt.comp (f := fun r => G (Y r) (t,z))
      (v.continuous t ht z))
  have l (f : Vec) : HasDerivAt (fun r => value (coupling g) (Y r) t z f)
      (-2*time (Y 0) t z * multiplier (coupling g) (G (Y 0) (t,z)) δ f) 0 := by
    have h := ClockADM.differential sp sy (v.continuous t ht z) d start (coupling g) f
    apply (ClockADM.variationZero ct h (by simp [multiplier,start])).congr_of_eventuallyEq
    exact (v.charts t ht).mono fun r hr => conversion (calibration hg) hr z f
  have nz : -2*time (Y 0) t z ≠ 0 := mul_ne_zero (by norm_num) sp.lapse.ne'
  have k := ClockADM.nondegenerate sp sy (TorusCauchyLimit.nonzero hg) δ
  constructor
  · intro e j
    have p := k.mp (fun f => (mul_eq_zero.mp ((l f).unique (e f))).resolve_left nz)
    rw [p] at d
    exact hasDerivAt_pi.mp d j
  intro e f
  have p : δ = 0 := d.unique (hasDerivAt_pi.mpr e)
  simpa only [k.mpr p f,mul_zero] using l f

end Gravity.ClockSlice
