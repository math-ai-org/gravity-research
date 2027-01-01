module
public import Gravity.ClockSliceConnection
public import Gravity.ClockNormalProjection

/-! Exact conversion of all four projections on arbitrary spacetime
slices, with no use of the reduced or unreduced field equations. -/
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

open TorusContraction TorusEinstein TorusSpatialConstraint
open TorusGaussTrace (alongNormal)
open TorusPivot (Symmetric)
open TorusRicci (ricci)

theorem skew (a : chartAt X t) (z : Torus) :
    Skew (G X (t,z))⁻¹ (TorusBianchi.curvature X (t,z)) := by
  obtain ⟨_,o,ht,u,b⟩ := a
  have s := TorusBianchi.region o u b
  intro i j k l
  have m := curvatureSkew s (p := (t,z)) ht i j k l
  change (TorusBianchi.curvature X (t,z) i j * TorusDensitized.H (G X (t,z))) k l =
    -(TorusBianchi.curvature X (t,z) i j * TorusDensitized.H (G X (t,z))) l k at m
  simp only [TorusDensitized.H,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← mul_neg] at m
  exact mul_left_cancel₀ (TorusDensitized.positive (TorusJetDensity.regular
    (s.chart (t,z) ht))).ne' m

theorem sliceSkew (a : chartAt X t) (z : Torus) : TorusGaussTrace.Skew (data a) z := by
  intro i j k l
  simp only [TorusGaussTrace.raised,metric a,curvature a]
  exact skew a z i.succ j.succ k l

def mismatch (κ : ℝ) (D : Data) (z : Torus) (i : Index) :=
  TorusGaussTrace.projected D z i - κ * TorusSliceMatter.source D z i

theorem projectionLaw (a : chartAt X t) (κ : ℝ) (z : Torus) (j : Index) :
    ClockWave.projected κ X (t,z) j = -time X t z * mismatch κ (data a) z j := by
  let p : Event := (t,z)
  obtain ⟨_,o,ht,u,b⟩ := id a
  have s := TorusBianchi.region o u b
  have l : Symmetric (G X p) := TorusTetrad.symmetry _
  have det := TorusADM.invertible (split a z) l
  have v : Symmetric (ric (TorusBianchi.curvature X p)) := fun i k =>
    (ricciValue s (p := p) ht i k).trans (contraction s ht k i).symm
  have e : ricci X p = fun i k => ric (TorusBianchi.curvature X p) i k :=
    funext fun i => funext fun k => (ricciValue s (p := p) ht i k).symm
  have k : projection ((G X p)⁻¹ 0) (reverse (G X p) (TorusEinstein.residual κ X p)) j =
      projection ((G X p)⁻¹ 0) (einstein X p) j -
        κ * projection ((G X p)⁻¹ 0) (stress X p) j := by
    simp only [projection,difference,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  change projection (normal (time X t z) (drift X t z))
    (reverse (G X p) (TorusEinstein.residual κ X p)) j = _
  rw [normalProjection (split a z) l,k,einstein,stress,e,
    spatialProjection l det (anti X p) (skew a z) v,matterProjection l det,
    mismatch,TorusGaussTrace.projected,TorusSliceMatter.source,metric a,curvature a,gradient a]

variable {B κ : ℝ} (cal : 2 * B * κ = 1)
include cal

theorem shift (a : chartAt X t) (z : Torus) (i : Fin 3) :
    TorusCanonical.Hi B (data a) z i =
      -2 * B * volume X t z * ClockWave.projected κ X (t,z) i.succ := by
  rw [TorusADMConstraint.momentum cal (regular a) z (sliceSkew a z),projectionLaw a]
  change 2 * B * volume X t z * time X t z * mismatch κ (data a) z i.succ = _
  ring

theorem lapse (a : chartAt X t) (z : Torus) :
    TorusCanonical.H B (data a) z =
      -2 * B * volume X t z / time X t z *
        (TorusADM.normal (drift X t z) ⬝ᵥ ClockWave.projected κ X (t,z)) := by
  rw [TorusADMConstraint.hamiltonian cal (regular a) z (sliceSkew a z)]
  have e := TorusSliceMatter.shift (data a) z (ClockWave.projected κ X (t,z))
  rw [show drift X t z = (data a).β z from rfl,← e]
  simp only [alongNormal,projectionLaw a,mismatch,mul_sub,Finset.sum_sub_distrib,
    mul_left_comm ((data a).β z _) (-time X t z),mul_left_comm ((data a).β z _) κ,← Finset.mul_sum]
  rw [show TorusSliceMatter.volume (data a) z = volume X t z from rfl]
  have pos := (split a z).lapse
  field_simp
  ring

end Gravity.ClockSlice
