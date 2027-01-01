module
public import Gravity.ClockInstantChart

/-! The normal projection is the time component of the density
in the contracted Bianchi identity, with its trace removed. -/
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

def current (κ : ℝ) (X : Field) (k : Index) (q : Event) :=
  2 * (∑ j, M X q 0 j * tensor κ X k j q) -
    (if k = 0 then ∑ i, ∑ j, M X q i j * tensor κ X i j q else 0)

def convert (X : Field) (q : Event) := -time X q.1 q.2 / (4 * vol (G X q))

theorem factorJoint (a : Joint (fun r => J (Y r)) (0,z)) (c : chartAt (Y 0) 0) :
    Joint (fun r => convert (Y r)) (0,z) := by
  have s := TorusCotangent.negative (split c z) (TorusTetrad.symmetry _)
  have d : ContDiffAt ℝ ∞ vol (G (Y 0) (0,z)) :=
    (TorusDensitized.smoothDet.contDiffAt.neg).sqrt (neg_ne_zero.mpr s.ne)
  exact ContDiffAt.div (ContDiffAt.neg (lapseJoint a c))
    ((constant 4).mul ((metricJoint a).comp d))
    (mul_ne_zero (by norm_num) (by simp only [TorusPartial.center]; exact (TorusDensitized.positive s).ne'))

theorem twice (κ : ℝ) (X : Field) (p : Event) (i j : Index) :
    tensor κ X i j p = 2 * residual κ X p i j := by
  unfold tensor TorusConstraintWave.combine TorusBianchi.ricComponent TorusStressBalance.square
    gradient TorusEinstein.residual
  ring

theorem normalize (κ : ℝ) (m : chartAt X t) (z : Torus) (k : Index) :
    projected κ X (t,z) k = convert X (t,z) * current κ X k (t,z) := by
  let p : Event := (t,z)
  have h := split m z
  have s : TorusPivot.Symmetric (G X p) := TorusTetrad.symmetry _
  have sym (i j : Index) : residual κ X p i j = residual κ X p j i := by
    obtain ⟨I,o,ht,w,b⟩ := m
    unfold TorusEinstein.residual
    rw [TorusRicci.symmetric (p := p) o w ht (TorusADM.chart h) i j]
    ring
  change TorusEinstein.projection (TorusEinstein.normal (time X t z) (drift X t z))
    (TorusEinstein.reverse (G X p) (residual κ X p)) k = _
  rw [TorusSpatialConstraint.normalProjection h s,TorusSpatialConstraint.projected s
    (TorusADM.invertible h s) _ sym]
  have row : (∑ j, M X p 0 j * tensor κ X k j p) =
      2 * vol (G X p) * ∑ j, residual κ X p k j * (G X p)⁻¹ j 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [twice,TorusConnection.symInv s j 0]
    change vol (G X p) * (G X p)⁻¹ 0 j * _ = _
    ring
  have tr : (∑ i, ∑ j, M X p i j * tensor κ X i j p) =
      2 * vol (G X p) * TorusEinstein.trace (G X p)⁻¹ (residual κ X p) := by
    simp only [TorusEinstein.trace,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [twice]
    change vol (G X p) * (G X p)⁻¹ i j * _ = _
    ring
  have l : vol (G X p) ≠ 0 := (TorusDensitized.positive (TorusCotangent.negative h s)).ne'
  rw [current,convert,row,tr]
  change -time X t z * _ = -time X t z / (4 * vol (G X p)) * _
  by_cases e : k = 0 <;> simp only [e,ite_true,ite_false] <;> field_simp <;> ring

end Gravity.ClockJoint
