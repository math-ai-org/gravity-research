module
public import Gravity.ClockSpatialMomentum

/-! All the canonical data, including the scalar momentum, are read
on the same Hamiltonian lift, also away from the harmonic surface. -/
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

open TorusCoefficients (order)
open TorusDynamical (lift)
open TorusHamiltonian (mom)
open TorusSpacetime (jet)
open TorusFrame (Components)
open TorusCanonical (P)
open TorusModes (Phase)
variable {B : ℝ} {s : ℕ}

theorem current (a : chartAt X t) (z : Torus) :
    -TorusCurrent.current (G X (t,z)) (w X (t,z)) 0 = (canonical a).π z := by
  have e := TorusSliceMatter.time (data a) z
  rw [metric a,gradient a] at e
  have v := TorusCotangent.volEq (split a z) (TorusTetrad.symmetry _)
  change -(TorusDensitized.vol (G X (t,z)) * ((G X (t,z))⁻¹ *ᵥ w X (t,z)) 0) = (data a).π z
  rw [e,v,TorusSliceMatter.velocity]
  change -(time X t z * volume X t z * (-((data a).π z / volume X t z) / time X t z)) = _
  have b := (split a z).lapse
  have c : 0 < volume X t z := TorusSliceMatter.positive (data a) z
  field_simp

def Matches (h : 3 ≤ s) (B : ℝ) (y : Phase) (D : Data) :=
  ∀ z, TorusSiteRead.q h y z = D.q z ∧
    TorusChain.position h y.fst z 10 = D.φ z ∧
    TorusSiteRead.pi h B y z = GraphSites.pairs (TorusSliceMatter.volume D z • P B D z) ∧
    mom h y z 10 = D.π z

theorem liftMatches (h : 6 ≤ s) (nz : B ≠ 0) (a : chartAt X t) :
    Matches (order h) B (lift B h X t) (canonical a) := by
  obtain ⟨I,o,ht,u,b⟩ := id a
  have reg : TorusEuler.regular I X := fun y hy z => TorusADM.chart (b y hy z)
  intro z
  have p := fun v => TorusPointMomentum.point h nz o u reg ht v z
  refine ⟨?_,?_,?_,?_⟩
  · rw [TorusSiteRead.q,TorusPhysicalMomentum.metric h u ht]
    rfl
  · change TorusChain.position (order h) (TorusSpacetime.state s X t) z 10 = _
    rw [TorusSpacetime.original _ u ht]
    rfl
  · have e : TorusSiteRead.d (order h) (lift B h X t) z =
        TorusPhysicalMomentum.spatialJet (jet X t z) :=
      funext (TorusPointMomentum.spatial h o u ht z)
    rw [TorusSiteRead.pi,e,TorusPhysicalMomentum.metric h u ht]
    exact read a z p
  have l := p (TorusDisplacement.scalar 1)
  have k := TorusCurrent.flux (x := jet X t z) B (b t ht z) 0
  refine Eq.trans ?_ (k.trans (current a z))
  simpa only [TorusDisplacement.scalar,dotProduct,Pi.single_apply,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using! l.symm

end Gravity.ClockSlice
