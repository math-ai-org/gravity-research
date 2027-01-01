module
public import Gravity.ClockTraceShift
public import Gravity.ClockSpatialFlux

/-! Identify the momenta which enter the canonical constraints directly
from the time derivatives of the eleven-field density. -/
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

open TorusCanonical (P lowered)
open TorusSliceMatter (volume)
open TorusPhysicalMomentum (adm)
open TorusTranslationForm (pi dual translated encode)
open TorusJetDensity (base tangent gauge)
open TorusFrame (Components)
open TorusCoefficients (order)

def correction (X : Field) (p : Event) :=
  (TorusADM.normal (drift X p.1 p.2) ⬝ᵥ C X p) / (4 * time X p.1 p.2)

def canonical (a : chartAt X t) := adjust (data a) (fun z => correction X (t,z))

theorem changeP (B : ℝ) (D : Data) (k : Torus → ℝ) (z : Torus) :
    P B (adjust D k) z = P B D z - (2*B*k z) • (D.q z)⁻¹ := by
  have e := congrArg (fun M : Spatial => M * (D.q z)⁻¹) (lowerAdd B D k z)
  have d := isUnit_iff_ne_zero.mpr (D.positive z).det_pos.ne'
  change (P B (adjust D k) z * D.q z) * (D.q z)⁻¹ =
    (P B D z * D.q z - (2*B*k z) • (1:Spatial)) * (D.q z)⁻¹ at e
  simpa only [sub_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ d,mul_one,Matrix.smul_mul,
    one_mul] using e

theorem changeDensity (B : ℝ) (a : chartAt X t) (z : Torus) :
    TorusSliceMatter.volume (canonical a) z • P B (canonical a) z =
      adm B (time X t z) (J X (t,z)) +
        (B * TorusDensitized.H (G X (t,z)) 0 0 * (TorusADM.normal (drift X t z) ⬝ᵥ C X (t,z)) / 2)
          • ((data a).q z)⁻¹ := by
  have sy : TorusPivot.Symmetric (G X (t,z)) := TorusTetrad.symmetry _
  rw [canonical,changeP,show ∀ k, TorusSliceMatter.volume (adjust (data a) k) z =
    TorusSliceMatter.volume (data a) z from fun _ => rfl,smul_sub,TorusCanonical.agrees,second a,
    TorusCotangent.ratio (split a z) sy,sub_eq_add_neg,smul_smul,← neg_smul]
  congr 1
  change _ • ((data a).q z)⁻¹ = _ • ((data a).q z)⁻¹
  congr 1
  rw [correction]
  change -(Real.sqrt (space (G X (t,z))).det * (2*B*(_ / (4 * time X t z)))) = _
  have n := (split a z).lapse
  field_simp
  ring

theorem read {B : ℝ} {b : Components} (a : chartAt X t) (z : Torus)
    (h : ∀ v, fderiv ℝ (TorusLocal.integrand B TorusTetrad.localFrame) (J X (t,z))
      (TorusBlocks.put none v) = b ⬝ᵥ v) :
    TorusTranslationForm.pi B (G X (t,z)) (TorusPhysicalMomentum.spatialJet (J X (t,z))) b =
      GraphSites.pairs (TorusSliceMatter.volume (canonical a) z • P B (canonical a) z) := by
  let x := J X (t,z)
  have sp : Split (base x) (time X t z) (drift X t z) := split a z
  have s : TorusPivot.Symmetric (base x) := TorusTetrad.symmetry _
  rw [changeDensity]
  funext i
  let Y := GraphSites.sym (Pi.single i 1)
  have y := GraphSites.symmetric (Pi.single i 1)
  have u : (TorusCotangent.lift (drift X t z) Y).IsSymm := by
    change (TorusCotangent.lift (drift X t z) Y)ᵀ = _
    simp only [Y,TorusCotangent.lift,Matrix.transpose_mul,Matrix.transpose_transpose,y.eq,Matrix.mul_assoc]
  have e := TorusMetricVariation.differentiated (TorusADM.chart sp) B
    (show encode (TorusCotangent.lift (drift X t z) Y) 10 = 0 from rfl) 0
  rw [show TorusCurrent.slot 0 = none from rfl,TorusPhysicalMomentum.inverseEncode u] at e
  have pair (M : Spatial) : GraphSites.pairs M i = (M * Y).trace := by
    rw [TorusPhysicalMomentum.trace _ _ y,← GraphSites.pairing]
    simp [dotProduct,Pi.single_apply]
  rw [pair,add_mul,Matrix.trace_add,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  change TorusTranslationForm.translated B (base x) (TorusPhysicalMomentum.spatialJet x) b Y = _
  rw [TorusTranslationForm.translated,TorusCotangent.readShift sp]
  dsimp only
  rw [← h,e]
  exact ClockADM.physical sp s (TorusJetDensity.sym x) B (gauge x) y

end Gravity.ClockSlice
