module
public import Gravity.TorusADMFlux

/-! The continuous momentum sampled by the graph agrees with the
ADM expression on harmonic jets of the same lifted solution. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPhysicalMomentum
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusJetDensity TorusTranslationForm TorusCoefficients TorusCotangent
open TorusSpacetime TorusBlocks TorusConnection GraphSites
open TorusADM (space Shift Spatial Split)
open TorusCoordinates (Mat)
open TorusParseval (Torus)
open TorusRecovery (spacetime)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

theorem inverseEncode {Y : Mat} (y : Y.IsSymm) :
    unpack (encode Y) = Y := by
  have s : HarmonicDensity.Sym (TorusCoordinates.entries Y,0) := fun _ _ => y.apply _ _
  change Matrix.of (TorusCoordinates.raw (TorusCoordinates.pack
    (TorusCoordinates.entries Y,0))).1 = _
  rw [TorusCoordinates.right s]
  rfl

theorem trace (Y P : Spatial) (y : Y.IsSymm) :
    (P * Y).trace = ∑ i, ∑ j, P i j * Y i j := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun i _ => by rw [y.apply]

def spatialJet (x : TorusLocal.Point) := fun i : Fin 3 => tangent x i.succ

variable {B N : ℝ} {β : Shift} {x : TorusLocal.Point}

theorem derivative (d : good x) (c : gauge x = 0) (B : ℝ) {U : Mat} (u : U.IsSymm) :
    fderiv ℝ (TorusLocal.integrand B TorusTetrad.localFrame) x (put none (encode U)) =
    TorusJetCoefficients.pairing (TorusJetCoefficients.flux B (connection x) 0 0)
      (fderiv ℝ TorusDensitized.H (base x) U) := by
  have h : encode U 10 = 0 := rfl
  have e := TorusMetricVariation.differentiated d B h 0
  rw [TorusJetCoefficients.momentum,c,inverseEncode u] at e
  exact e

theorem harmonic (a : Split (base x) N β) (c : gauge x = 0) :
    contracted (base x)⁻¹ (connection x) = 0 := by
  have s : TorusPivot.Symmetric (base x) := TorusTetrad.symmetry _
  have e := TorusConnection.gauge (negative a s) s (TorusJetDensity.sym x)
  have g : base x *ᵥ contracted (base x)⁻¹ (connection x) = 0 := e.symm.trans c
  apply (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (TorusADM.invertible a s)))
  rw [g,Matrix.mulVec_zero]

def adm (B N : ℝ) (x : TorusLocal.Point) := TorusADMFlux.momentum B (space (base x))
  (TorusADMFlux.second N (connection x))

theorem covector (a : Split (base x) N β) (c : gauge x = 0)
    {b : TorusFrame.Components}
    (h : ∀ v, fderiv ℝ (TorusLocal.integrand B TorusTetrad.localFrame) x (put none v) =
      b ⬝ᵥ v) : pi B (base x) (spatialJet x) b = pairs (adm B N x) := by
  have s : TorusPivot.Symmetric (base x) := TorusTetrad.symmetry _
  have e (v : Fin 6 → ℝ) :
      pi B (base x) (spatialJet x) b ⬝ᵥ v = pairs (adm B N x) ⬝ᵥ v := by
    have y := GraphSites.symmetric v
    have u : (lift β (GraphSites.sym v)).IsSymm := by
      change (lift β (GraphSites.sym v))ᵀ = _
      simp only [TorusCotangent.lift,Matrix.transpose_mul,Matrix.transpose_transpose,y.eq,Matrix.mul_assoc]
    rw [dual,translated,readShift a]
    dsimp only
    rw [← h,derivative (TorusADM.chart a) c B u,GraphSites.pairing,← trace _ _ y]
    exact TorusADMFlux.identify a s (TorusJetDensity.sym x) (harmonic a c) B y
  funext i
  simpa [dotProduct,Pi.single_apply] using e (Pi.single i 1)

variable {s : ℕ} {I : Set ℝ} {X : Field} {t : ℝ}

theorem metric (h : 6 ≤ s) (u : Smooth I X) (t0 : t ∈ I) (B : ℝ) (z : Torus) :
    TorusHamiltonian.metric (order h) (TorusDynamical.lift B h X t) z =
      spacetime X t z := by
  change TorusLocal.metric (TorusChain.position (order h) (state s X t) z) = _
  rw [original _ u t0]
  rfl

theorem site (h : 6 ≤ s) (nz : B ≠ 0) (o : IsOpen I) (u : Smooth I X)
    (r : TorusEuler.regular I X) (t0 : t ∈ I) (z : Torus)
    (a : Split (spacetime X t z) N β) (c : gauge (jet X t z) = 0) :
    TorusSiteRead.pi (order h) B (TorusDynamical.lift B h X t) z =
      pairs (adm B N (jet X t z)) := by
  have e : TorusSiteRead.d (order h) (TorusDynamical.lift B h X t) z =
      spatialJet (jet X t z) := funext (TorusPointMomentum.spatial h o u t0 z)
  rw [TorusSiteRead.pi,e,metric h u t0]
  exact covector (x := jet X t z) a c fun v => TorusPointMomentum.point h nz o u r t0 v z

end Gravity.TorusPhysicalMomentum
