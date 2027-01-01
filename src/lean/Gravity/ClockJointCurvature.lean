module
public import Gravity.ClockJointSpacetime

/-! Regularity of the differentiated Ricci and scalar terms. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockJoint
open HarmonicJets (Index)
open TorusParseval (Torus)
open TorusSpacetime (Field)
open TorusRegularPath (SpaceTime)
open TorusPartial TorusCoordinateField TorusRicci TorusJetDensity
open TorusBalance (gradient)
open TorusDensitized (entry)
open TorusBianchi (Region)
open TorusLocal (Point)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {I : Set ℝ} {X Z : Field} {p : Event} {t : ℝ} {Y : ℝ → Field}

theorem sum {f : Index → ℝ → Event → ℝ} (h : ∀ i, Joint (f i) p) :
    Joint (fun r q => ∑ i, f i r q) p := by
  change ContDiffAt ℝ ∞ (fun y : ℝ × SpaceTime => ∑ i, f i y.1 (shift p y.2)) _
  exact ContDiffAt.sum fun i _ => h i

theorem Joint.mul {f g : ℝ → Event → ℝ} (a : Joint f p) (b : Joint g p) :
    Joint (fun r q => f r q * g r q) p :=
  ContDiffAt.mul a b

variable (a : Joint (fun r => J (Y r)) p) (d : good (J (Y 0) p))
include a

theorem field (i : Index) : Joint (fun r => gradient (Y r) i) p :=
  a.comp (g := fun x => x (TorusCurrent.slot i) 10) (by fun_prop)

include d

theorem density (i j : Index) : Joint (fun r q => M (Y r) q i j) p :=
  (a.comp (TorusJetSmooth.metric d)).comp (entry i j).contDiff.contDiffAt

theorem contracted (i : Index) : Joint (fun r => TorusRicci.clock (Y r) i) p :=
  a.comp (contDiffAt_pi.mp (TorusJetSmooth.vector d) i)

theorem connection (k i j : Index) : Joint (fun r => christoffel (Y r) k i j) p :=
  (a.comp (contDiffAt_pi.mp (TorusJetSmooth.christoffel d) i)).comp
    (entry k j).contDiff.contDiffAt

theorem volume (i : Index) : Joint (fun r => TorusRicci.trace (Y r) i) p :=
  sum fun k => connection a d k i k

theorem contraction (i j : Index) :
    Joint (fun r q => (Γ (Y r) q i * Γ (Y r) q j).trace) p := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact sum fun k => sum fun l =>
    (connection a d k i l).mul (connection a d l j k)

theorem curvature (i j : Index) :
    Joint (fun r q => ricci (Y r) q i j) p :=
  ContDiffAt.sub (ContDiffAt.add
    (ContDiffAt.sub (sum fun k => (connection a d k i j).partial k)
      ((volume a d i).partial j))
    (sum fun k => (connection a d k i j).mul (volume a d k)))
    (contraction a d i j)

theorem source (κ : ℝ) (i j : Index) :
    ClockWave.regular (fun r => ClockWave.tensor κ (Y r) i j) p := by
  apply Joint.scalar
  exact ContDiffAt.add (ContDiffAt.mul contDiffAt_const (curvature a d i j))
    (ContDiffAt.mul contDiffAt_const ((field a i).mul (field a j)))

end Gravity.ClockJoint
