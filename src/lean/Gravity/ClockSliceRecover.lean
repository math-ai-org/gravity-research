module
public import Gravity.ClockSliceStart

/-! The momenta obtained from a completed Cauchy slice recover exactly
the prescribed spatial and scalar data. -/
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

variable (a : chartAt X t) (r : Starts D X t)
include r

theorem startQ (z : Torus) : (data a).q z = D.q z := by
  change space (G X (t,z)) = _
  rw [startMetric r]
  rfl

theorem startLie (z : Torus) (i j : Fin 3) :
    lie (data a) z i j = lie D z i j := by
  have y : (data a).β = D.β := funext (startShift r)
  simp only [lie,startQ a r,y]

theorem startK (z : Torus) : (data a).k z = D.k z := by
  ext i j
  have e := timeJet a z i j
  rw [startJet a r,TorusCauchy.fixed,TorusCauchy.fixed,startLie a r] at e
  have n : (data a).N z = D.N z := startTime r z
  rw [n] at e
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (D.lapse z).ne')
    (add_right_cancel e)

theorem startPi (z : Torus) : (data a).π z = D.π z := by
  have e := congrFun ((gradient a z).trans (startGradient a r z)) 0
  have n : (data a).N z = D.N z := startTime r z
  have b : (data a).β z = D.β z := startShift r z
  have l : (data a).φ = D.φ := funext (startScalar r)
  simp only [TorusCauchy.gradient,Fin.cons_zero,n,b,l,startQ a r,add_left_inj] at e
  have h := D.lapse z
  have p := Real.sqrt_pos.mpr (D.positive z).det_pos
  exact mul_left_cancel₀ h.ne' ((div_left_inj₀ p.ne').mp e)

theorem startData : data a = D :=
  dataEq (funext (startQ a r)) (funext (startK a r)) (funext (startScalar r))
    (funext (startPi a r)) (funext (startTime r)) (funext (startShift r))

theorem startCanonical : canonical a = D := by
  let k := fun z => correction X (t,z)
  have e : k = 0 := funext fun z => by simp [k,correction,startGauge a r]
  change adjust (data a) k = D
  rw [startData a r,e]
  exact dataEq rfl (by simp [adjust]) rfl rfl rfl rfl

end Gravity.ClockSlice
