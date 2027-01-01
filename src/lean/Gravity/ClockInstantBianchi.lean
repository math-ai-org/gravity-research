module
public import Gravity.ClockInstantCurrent

/-! Contracted Bianchi at the slice. Spatial terms in the balance
vanish to first order. The scalar equation removes the source term. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockJoint
open HarmonicJets (Index Vec Two)
open TorusParseval (Torus)
open TorusSpacetime (Field)
open TorusRegularPath (SpaceTime)
open TorusPartial TorusCoordinateField
open ClockSlice (Flat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {z : Torus} {f g : ℝ → Event → ℝ} {p : Event} {Y : ℝ → Field}
open TorusADM (space Split Spatial)
open TorusCoordinates (Mat)
open TorusADMOpen (time drift)
open TorusJetDensity (good base)
open ClockADM (chartAt multiplier)
open ClockSlice (split correction term factor expansion)
variable {B κ : ℝ}
variable (a : Joint (fun r => J (Y r)) (0,z)) (c : chartAt (Y 0) 0)
open TorusBalance (gradient balance divergence dm)
open TorusDensitized (vol)
open TorusEinstein (residual)
open ClockWave (tensor projected)
variable {X : Field} {t : ℝ}

variable (jets : ∀ z, Joint (fun r => J (Y r)) (0,z)) (ch : Charts Y)
  (baseZero : ∀ z i j, Flat (fun r => tensor κ (Y r) i j (0,z)))
  (matter : Flat (fun r => divergence (Y r) (gradient (Y r)) (0,z)))

include jets ch baseZero
theorem spatialTerms (z : Torus) (k : Index) :
    Flat (fun r => ∑ i : Fin 3, ∑ j, M (Y r) (0,z) i.succ j *
      diff i.succ (tensor κ (Y r) k j) (0,z)) :=
  sumFlat fun i => sumFlat fun j =>
    ((tensorJoint jets ch κ z k j).spatial (fun y => baseZero y k j) i).mul
      (weighted jets ch z i.succ j).atPoint.continuousAt

theorem lowerTerms (z : Torus) (k : Index) :
    Flat (fun r => ∑ j, dm (Y r) j (0,z) * tensor κ (Y r) k j (0,z)) :=
  sumFlat fun j => (baseZero z k j).mul
    (sum fun i => (weighted jets ch z j i).partial i).atPoint.continuousAt

theorem traceTerms (z : Torus) (k : Index) :
    Flat (fun r => (∑ i, ∑ j, M (Y r) (0,z) i j * diff k (tensor κ (Y r) i j) (0,z)) -
      (if k = 0 then ∑ i, ∑ j, M (Y r) (0,z) i j * diff 0 (tensor κ (Y r) i j) (0,z)
       else 0)) := by
  cases k using Fin.cases with
  | zero => simp [Flat,hasDerivAt_const]
  | succ k =>
    simp only [Fin.succ_ne_zero,ite_false,sub_zero]
    exact sumFlat fun i => sumFlat fun j =>
      ((tensorJoint jets ch κ z i j).spatial (fun y => baseZero y i j) k).mul
        (weighted jets ch z i j).atPoint.continuousAt

include matter
theorem principalZero (k : Index) : Flat (fun r => principal κ (Y r) k (0,z)) := by
  have e := ((spatialTerms jets ch baseZero z k).add (lowerTerms jets ch baseZero z k)).mul
    (continuousAt_const (y := (2:ℝ)))
  refine flatCongr ((flatSub (bianchi (κ := κ) jets ch matter k) e).add
    (traceTerms jets ch baseZero z k)) (Eventually.of_forall fun r => ?_)
  simp only [principal,balance]
  rw [Fin.sum_univ_succ (f := fun i => ∑ j, M (Y r) (0,z) i j *
    diff i (tensor κ (Y r) k j) (0,z))]
  ring

theorem projectedZero (k : Index) : Vanishes (fun r q => projected κ (Y r) q k) z := by
  have e := (currentRate jets ch baseZero z k).zero (principalZero jets ch baseZero matter k)
  apply (e.mul (factorJoint (jets z) ch.self_of_nhds)).congr
  exact ch.mono fun _ a y => normalize κ a y k

end Gravity.ClockJoint
